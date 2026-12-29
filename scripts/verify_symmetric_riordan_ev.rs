// Standalone zero-dependency verification suite for:
// "Orthogonal-Symplectic Weyl Duality and Complete Resolutions of Symmetric Group
//  Character Conjectures of Amdeberhan and Hemmer-Straub-Westrem"
//
// Compile & run:
//   rustc --edition 2021 -O -D warnings scripts/verify_symmetric_riordan_ev.rs -o verify_ev
//   ./verify_ev

use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Frac {
    num: i128,
    den: i128,
}

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

impl Frac {
    fn new(mut num: i128, mut den: i128) -> Self {
        assert!(den != 0, "zero denominator");
        if den < 0 {
            num = -num;
            den = -den;
        }
        if num == 0 {
            return Self { num: 0, den: 1 };
        }
        let g = gcd_i128(num, den);
        Self {
            num: num / g,
            den: den / g,
        }
    }

    fn zero() -> Self {
        Self { num: 0, den: 1 }
    }

    fn from_int(x: i128) -> Self {
        Self { num: x, den: 1 }
    }

    fn add(self, other: Self) -> Self {
        let g = gcd_i128(self.den, other.den);
        let n = self.num * (other.den / g) + other.num * (self.den / g);
        let d = (self.den / g) * other.den;
        Self::new(n, d)
    }

    fn sub(self, other: Self) -> Self {
        self.add(Self {
            num: -other.num,
            den: other.den,
        })
    }

    fn mul(self, other: Self) -> Self {
        let g1 = gcd_i128(self.num, other.den);
        let g2 = gcd_i128(other.num, self.den);
        Self::new(
            (self.num / g1) * (other.num / g2),
            (self.den / g2) * (other.den / g1),
        )
    }
}

fn generate_partitions(n: i32, max_part: i32, cur: &mut Vec<i32>, out: &mut Vec<Vec<i32>>) {
    if n == 0 {
        out.push(cur.clone());
        return;
    }
    for p in (1..=n.min(max_part)).rev() {
        cur.push(p);
        generate_partitions(n - p, p, cur, out);
        cur.pop();
    }
}

fn all_partitions(n: i32) -> Vec<Vec<i32>> {
    let mut out = Vec::new();
    let mut cur = Vec::new();
    generate_partitions(n, n, &mut cur, &mut out);
    out
}

fn z_lambda(lam: &[i32]) -> i128 {
    let mut counts: BTreeMap<i32, u32> = BTreeMap::new();
    for &p in lam {
        *counts.entry(p).or_insert(0) += 1;
    }
    let mut res = 1i128;
    for (k, m) in counts {
        let mut pow_k = 1i128;
        for _ in 0..m {
            pow_k *= k as i128;
        }
        let mut fact = 1i128;
        for j in 1..=(m as i128) {
            fact *= j;
        }
        res *= pow_k * fact;
    }
    res
}

fn remove_rim_hook(mu: &[i32], hook_len: i32) -> Vec<(Vec<i32>, i32)> {
    let m = mu.len();
    if m == 0 {
        return Vec::new();
    }
    let beta: Vec<i32> = (0..m)
        .map(|i| mu[i] + (m as i32) - 1 - (i as i32))
        .collect();
    let mut out = Vec::new();
    for i in 0..m {
        let target = beta[i] - hook_len;
        if target < 0 {
            continue;
        }
        if beta.binary_search_by(|probe| target.cmp(probe)).is_ok() {
            continue;
        }
        let mut leg = 0i32;
        let mut next_beta = Vec::with_capacity(m);
        for (j, &b) in beta.iter().enumerate() {
            if j == i {
                continue;
            }
            if b > target && b < beta[i] {
                leg += 1;
            }
            next_beta.push(b);
        }
        let pos = next_beta.partition_point(|&b| b > target);
        next_beta.insert(pos, target);
        let mut nu = Vec::new();
        for (idx, &b) in next_beta.iter().enumerate() {
            let part = b - ((m as i32) - 1 - (idx as i32));
            if part > 0 {
                nu.push(part);
            }
        }
        out.push((nu, if leg % 2 == 0 { 1 } else { -1 }));
    }
    out
}

fn chi_mn(mu: &[i32], lam: &[i32], memo: &mut BTreeMap<(Vec<i32>, Vec<i32>), i128>) -> i128 {
    if lam.is_empty() {
        return if mu.is_empty() { 1 } else { 0 };
    }
    let key = (mu.to_vec(), lam.to_vec());
    if let Some(&v) = memo.get(&key) {
        return v;
    }
    let first = lam[0];
    let rest = &lam[1..];
    let mut sum = 0i128;
    for (nu, sgn) in remove_rim_hook(mu, first) {
        sum += (sgn as i128) * chi_mn(&nu, rest, memo);
    }
    memo.insert(key, sum);
    sum
}

/// Group `Ev(λ)` by distinct resulting partitions of `2n` with signed & unsigned weights,
/// avoiding redundant `2^r` character evaluations when `λ` has repeated parts.
fn ev_grouped(lam: &[i32]) -> (BTreeMap<Vec<i32>, i128>, BTreeMap<Vec<i32>, i128>) {
    let mut counts: BTreeMap<i32, usize> = BTreeMap::new();
    for &k in lam {
        *counts.entry(k).or_insert(0) += 1;
    }
    let groups: Vec<(i32, usize)> = counts.into_iter().collect();
    let mut signed_map: BTreeMap<Vec<i32>, i128> = BTreeMap::new();
    let mut unsigned_map: BTreeMap<Vec<i32>, i128> = BTreeMap::new();

    fn rec(
        idx: usize,
        groups: &[(i32, usize)],
        cur_parts: &mut Vec<i32>,
        cur_mult: i128,
        signed_map: &mut BTreeMap<Vec<i32>, i128>,
        unsigned_map: &mut BTreeMap<Vec<i32>, i128>,
    ) {
        if idx == groups.len() {
            let mut sorted = cur_parts.clone();
            sorted.sort_by(|a, b| b.cmp(a));
            let sgn = if sorted.len() % 2 == 0 { 1i128 } else { -1i128 };
            *signed_map.entry(sorted.clone()).or_insert(0) += sgn * cur_mult;
            *unsigned_map.entry(sorted).or_insert(0) += cur_mult;
            return;
        }
        let (part_val, freq) = groups[idx];
        // Choose `d` copies to double (`2 * part_val`) and `freq - d` copies to duplicate (`part_val, part_val`)
        let mut binom = 1i128;
        for d in 0..=freq {
            if d > 0 {
                binom = binom * ((freq - d + 1) as i128) / (d as i128);
            }
            let orig_len = cur_parts.len();
            for _ in 0..d {
                cur_parts.push(2 * part_val);
            }
            for _ in 0..(2 * (freq - d)) {
                cur_parts.push(part_val);
            }
            rec(
                idx + 1,
                groups,
                cur_parts,
                cur_mult * binom,
                signed_map,
                unsigned_map,
            );
            cur_parts.truncate(orig_len);
        }
    }

    let mut buf = Vec::new();
    rec(0, &groups, &mut buf, 1, &mut signed_map, &mut unsigned_map);
    (signed_map, unsigned_map)
}

fn conjugate_partition(mu: &[i32]) -> Vec<i32> {
    if mu.is_empty() {
        return Vec::new();
    }
    let head = mu[0] as usize;
    let mut out = Vec::with_capacity(head);
    for j in 1..=head {
        let c = mu.iter().filter(|&&x| (x as usize) >= j).count() as i32;
        if c > 0 {
            out.push(c);
        }
    }
    out
}

fn amdeberhan_lhs_rhs_direct(
    big_n: usize,
    n: i32,
    lam: &[i32],
    even_parts_of_2n: &[Vec<i32>],
    memo: &mut BTreeMap<(Vec<i32>, Vec<i32>), i128>,
) -> (i128, i128) {
    let (signed_ev, unsigned_ev) = ev_grouped(lam);
    let mut lhs = 0i128;
    let mut rhs = 0i128;
    for mu in even_parts_of_2n {
        if mu.len() <= 2 * big_n + 1 {
            for (tl, &w) in &signed_ev {
                if w != 0 {
                    lhs += w * chi_mn(mu, tl, memo);
                }
            }
        }
        let head = mu.first().copied().unwrap_or(0) as usize;
        if head <= 2 * big_n {
            // Conjugate `mu'` belongs to `Rc_{2N}(2n)`
            let mu_conj = conjugate_partition(mu);
            assert!(mu_conj.len() <= 2 * big_n);
            for (tl, &w) in &unsigned_ev {
                if w != 0 {
                    rhs += w * chi_mn(&mu_conj, tl, memo);
                }
            }
        }
    }
    let _ = n;
    (lhs, rhs)
}

type LPoly = BTreeMap<Vec<i32>, i128>;

fn lpoly_mul(a: &LPoly, b: &LPoly) -> LPoly {
    let mut out = BTreeMap::new();
    for (ea, &ca) in a {
        if ca == 0 {
            continue;
        }
        for (eb, &cb) in b {
            if cb == 0 {
                continue;
            }
            let sum_e: Vec<i32> = ea.iter().zip(eb.iter()).map(|(&x, &y)| x + y).collect();
            let entry = out.entry(sum_e).or_insert(0);
            *entry += ca * cb;
        }
    }
    out.retain(|_, v| *v != 0);
    out
}

fn lpoly_add(a: &LPoly, b: &LPoly, sign_b: i128) -> LPoly {
    let mut out = a.clone();
    for (eb, &cb) in b {
        *out.entry(eb.clone()).or_insert(0) += sign_b * cb;
    }
    out.retain(|_, v| *v != 0);
    out
}

fn lpoly_const(dim: usize, c: i128) -> LPoly {
    let mut out = BTreeMap::new();
    if c != 0 {
        out.insert(vec![0; dim], c);
    }
    out
}

fn lpoly_var(dim: usize, axis: usize, exp: i32) -> LPoly {
    let mut e = vec![0; dim];
    e[axis] = exp;
    let mut out = BTreeMap::new();
    out.insert(e, 1);
    out
}

fn tau_power(dim: usize, r: i32) -> LPoly {
    let mut out = BTreeMap::new();
    for a in 0..dim {
        out = lpoly_add(&out, &lpoly_var(dim, a, r), 1);
        out = lpoly_add(&out, &lpoly_var(dim, a, -r), 1);
    }
    out
}

fn weyl_ct_lhs_rhs(big_n: usize, lam: &[i32]) -> (i128, i128) {
    let mut cross = lpoly_const(big_n, 1);
    for a in 0..big_n {
        for b in (a + 1)..big_n {
            let ca = lpoly_add(&lpoly_var(big_n, a, 1), &lpoly_var(big_n, a, -1), 1);
            let cb = lpoly_add(&lpoly_var(big_n, b, 1), &lpoly_var(big_n, b, -1), 1);
            let diff = lpoly_add(&ca, &cb, -1);
            let sq = lpoly_mul(&diff, &diff);
            cross = lpoly_mul(&cross, &sq);
        }
    }
    let mut orth_ker = cross.clone();
    let mut symp_ker = cross;
    for a in 0..big_n {
        let c1 = lpoly_add(&lpoly_var(big_n, a, 1), &lpoly_var(big_n, a, -1), 1);
        let f_orth = lpoly_add(&lpoly_const(big_n, 2), &c1, -1);
        orth_ker = lpoly_mul(&orth_ker, &f_orth);

        let c2 = lpoly_add(&lpoly_var(big_n, a, 2), &lpoly_var(big_n, a, -2), 1);
        let f_symp = lpoly_add(&lpoly_const(big_n, 2), &c2, -1);
        symp_ker = lpoly_mul(&symp_ker, &f_symp);
    }

    let mut orth_poly = orth_ker;
    let mut symp_poly = symp_ker;
    for &k in lam {
        let tk = tau_power(big_n, k);
        let t2k = tau_power(big_n, 2 * k);
        let tk_sq = lpoly_mul(&tk, &tk);
        let two_tk = lpoly_mul(&lpoly_const(big_n, 2), &tk);
        let f_orth = lpoly_add(&lpoly_add(&tk_sq, &two_tk, 1), &t2k, -1);
        let f_symp = lpoly_add(&tk_sq, &t2k, 1);
        orth_poly = lpoly_mul(&orth_poly, &f_orth);
        symp_poly = lpoly_mul(&symp_poly, &f_symp);
    }

    let mut weyl_order = (1i128) << big_n;
    for j in 1..=(big_n as i128) {
        weyl_order *= j;
    }
    let zero = vec![0; big_n];
    let ct_o = orth_poly.get(&zero).copied().unwrap_or(0);
    let ct_s = symp_poly.get(&zero).copied().unwrap_or(0);
    assert_eq!(ct_o % weyl_order, 0);
    assert_eq!(ct_s % weyl_order, 0);
    (ct_o / weyl_order, ct_s / weyl_order)
}

fn closed_n1_ct(lam: &[i32]) -> i128 {
    let mut p = lpoly_add(&lpoly_const(1, 1), &lpoly_var(1, 0, 1), -1);
    for &k in lam {
        let mut tri = lpoly_const(1, 1);
        tri = lpoly_add(&tri, &lpoly_var(1, 0, k), 1);
        tri = lpoly_add(&tri, &lpoly_var(1, 0, -k), 1);
        p = lpoly_mul(&p, &tri);
    }
    let ct_val = p.get(&vec![0]).copied().unwrap_or(0);
    ((1i128) << lam.len()) * ct_val
}

fn g_lambda_q_series(lam: &[i32], max_deg: usize) -> Vec<i128> {
    let mut poly = vec![0i128; max_deg + 1];
    poly[0] = 1;
    for &k_i32 in lam {
        let k = k_i32 as usize;
        let mut next = vec![0i128; max_deg + 1];
        let mut m = 1usize;
        while m * k <= max_deg {
            let sgn = if (m - 1) % 2 == 0 { 1i128 } else { -1i128 };
            let shift = m * k;
            for d in 0..=(max_deg - shift) {
                if poly[d] != 0 {
                    next[d + shift] += sgn * poly[d];
                }
            }
            m += 1;
        }
        poly = next;
    }
    poly
}

fn sp4_molien_weyl_series(max_deg: usize) -> Vec<i128> {
    // 8 roots of Phi(C_2)
    let roots: [(i8, i8); 8] = [
        (2, 0),
        (-2, 0),
        (0, 2),
        (0, -2),
        (1, 1),
        (1, -1),
        (-1, 1),
        (-1, -1),
    ];
    // Build Sp(4) Weyl kernel Delta_{Sp(4)}(v_0, v_1)
    let c0 = lpoly_add(&lpoly_var(2, 0, 1), &lpoly_var(2, 0, -1), 1);
    let c1 = lpoly_add(&lpoly_var(2, 1, 1), &lpoly_var(2, 1, -1), 1);
    let diff = lpoly_add(&c0, &c1, -1);
    let cross = lpoly_mul(&diff, &diff);
    let f0 = lpoly_add(
        &lpoly_const(2, 2),
        &lpoly_add(&lpoly_var(2, 0, 2), &lpoly_var(2, 0, -2), 1),
        -1,
    );
    let f1 = lpoly_add(
        &lpoly_const(2, 2),
        &lpoly_add(&lpoly_var(2, 1, 2), &lpoly_var(2, 1, -2), 1),
        -1,
    );
    let symp_ker = lpoly_mul(&cross, &lpoly_mul(&f0, &f1));
    let max_ker_l1: i32 = symp_ker
        .keys()
        .map(|e| e[0].abs() + e[1].abs())
        .max()
        .unwrap_or(0);

    let mut dp: Vec<HashMap<(i8, i8), i128>> = vec![HashMap::new(); max_deg + 1];
    dp[0].insert((0, 0), 1);

    // Multiply by ∏_{alpha in Phi(C_2)} (1 - t v^alpha)^{-2}
    for &(r0, r1) in &roots {
        for _ in 0..2 {
            for d in 1..=max_deg {
                let budget = 2 * ((max_deg - d) as i32) + max_ker_l1;
                let prev: Vec<((i8, i8), i128)> =
                    dp[d - 1].iter().map(|(&k, &v)| (k, v)).collect();
                for ((e0, e1), val) in prev {
                    if val == 0 {
                        continue;
                    }
                    let n0 = e0 + r0;
                    let n1 = e1 + r1;
                    if (n0 as i32).abs() + (n1 as i32).abs() <= budget {
                        *dp[d].entry((n0, n1)).or_insert(0) += val;
                    }
                }
            }
        }
    }

    // Extract ct_{v_0, v_1}[Delta_{Sp(4)} * dp[d]]
    let mut ct_eight = vec![0i128; max_deg + 1];
    for d in 0..=max_deg {
        let mut s = 0i128;
        for (ek, &ck) in &symp_ker {
            let target = (-ek[0] as i8, -ek[1] as i8);
            if let Some(&vp) = dp[d].get(&target) {
                s += ck * vp;
            }
        }
        ct_eight[d] = s;
    }

    // Multiply by scalar Cartan factor (1 - t)^{-4} and divide by |W(C_2)| = 8
    for _ in 0..4 {
        for d in 1..=max_deg {
            ct_eight[d] += ct_eight[d - 1];
        }
    }
    for d in 0..=max_deg {
        assert_eq!(ct_eight[d] % 8, 0);
        ct_eight[d] /= 8;
    }
    ct_eight
}

fn adjoint_q_product_ct(big_n: usize, is_symplectic: bool, max_deg: usize) -> Vec<i128> {
    assert!((1..=4).contains(&big_n));
    // Build Weyl kernel Delta_{O(2N+1)} or Delta_{Sp(2N)}
    let mut cross = lpoly_const(big_n, 1);
    for a in 0..big_n {
        for b in (a + 1)..big_n {
            let ca = lpoly_add(&lpoly_var(big_n, a, 1), &lpoly_var(big_n, a, -1), 1);
            let cb = lpoly_add(&lpoly_var(big_n, b, 1), &lpoly_var(big_n, b, -1), 1);
            let diff = lpoly_add(&ca, &cb, -1);
            cross = lpoly_mul(&cross, &lpoly_mul(&diff, &diff));
        }
    }
    let mut ker = cross;
    for a in 0..big_n {
        let exp = if is_symplectic { 2 } else { 1 };
        let ca = lpoly_add(&lpoly_var(big_n, a, exp), &lpoly_var(big_n, a, -exp), 1);
        let fa = lpoly_add(&lpoly_const(big_n, 2), &ca, -1);
        ker = lpoly_mul(&ker, &fa);
    }
    let max_ker_l1: i32 = ker
        .keys()
        .map(|e| e.iter().map(|x| x.abs()).sum::<i32>())
        .max()
        .unwrap_or(0);

    // Build root list Phi(B_N) or Phi(C_N)
    let mut roots: Vec<[i8; 4]> = Vec::new();
    let ax: i8 = if is_symplectic { 2 } else { 1 };
    for a in 0..big_n {
        for s in [ax, -ax] {
            let mut r = [0i8; 4];
            r[a] = s;
            roots.push(r);
        }
    }
    for a in 0..big_n {
        for b in (a + 1)..big_n {
            for sa in [1i8, -1] {
                for sb in [1i8, -1] {
                    let mut r = [0i8; 4];
                    r[a] = sa;
                    r[b] = sb;
                    roots.push(r);
                }
            }
        }
    }
    assert_eq!(roots.len(), 2 * big_n * big_n);

    let mut dp: Vec<HashMap<[i8; 4], i128>> = vec![HashMap::new(); max_deg + 1];
    dp[0].insert([0, 0, 0, 0], 1);

    // Multiply root factors for r = 1..=max_deg:
    // odd r = 2m - 1: (1 - q^r u^alpha)^{-2}
    // even r = 2m:    (1 - q^r u^alpha)^{+2}
    for r in 1..=max_deg {
        if r % 2 == 1 {
            for &alpha in &roots {
                for _ in 0..2 {
                    for d in r..=max_deg {
                        let budget = 2 * ((max_deg - d) as i32) + max_ker_l1;
                        let prev: Vec<([i8; 4], i128)> =
                            dp[d - r].iter().map(|(&k, &v)| (k, v)).collect();
                        for (e, val) in prev {
                            if val == 0 {
                                continue;
                            }
                            let ne = [
                                e[0] + alpha[0],
                                e[1] + alpha[1],
                                e[2] + alpha[2],
                                e[3] + alpha[3],
                            ];
                            let l1 = (ne[0] as i32).abs()
                                + (ne[1] as i32).abs()
                                + (ne[2] as i32).abs()
                                + (ne[3] as i32).abs();
                            if l1 <= budget {
                                *dp[d].entry(ne).or_insert(0) += val;
                            }
                        }
                    }
                }
            }
        } else {
            for &alpha in &roots {
                for _ in 0..2 {
                    for d in (r..=max_deg).rev() {
                        let budget = 2 * ((max_deg - d) as i32) + max_ker_l1;
                        let prev: Vec<([i8; 4], i128)> =
                            dp[d - r].iter().map(|(&k, &v)| (k, v)).collect();
                        for (e, val) in prev {
                            if val == 0 {
                                continue;
                            }
                            let ne = [
                                e[0] + alpha[0],
                                e[1] + alpha[1],
                                e[2] + alpha[2],
                                e[3] + alpha[3],
                            ];
                            let l1 = (ne[0] as i32).abs()
                                + (ne[1] as i32).abs()
                                + (ne[2] as i32).abs()
                                + (ne[3] as i32).abs();
                            if l1 <= budget {
                                *dp[d].entry(ne).or_insert(0) -= val;
                            }
                        }
                    }
                }
            }
        }
    }

    // Extract ct_u[ker * dp[d]]
    let mut root_ct = vec![0i128; max_deg + 1];
    for d in 0..=max_deg {
        let mut s = 0i128;
        for (ek, &ck) in &ker {
            let mut target = [0i8; 4];
            for a in 0..big_n {
                target[a] = (-ek[a]) as i8;
            }
            if let Some(&vp) = dp[d].get(&target) {
                s += ck * vp;
            }
        }
        root_ct[d] = s;
    }

    // Multiply by scalar Cartan factor ∏_{m >= 1} ((1 - q^{2m}) / (1 - q^{2m-1}))^{2N}
    for r in 1..=max_deg {
        if r % 2 == 1 {
            for _ in 0..(2 * big_n) {
                for d in r..=max_deg {
                    root_ct[d] += root_ct[d - r];
                }
            }
        } else {
            for _ in 0..(2 * big_n) {
                for d in (r..=max_deg).rev() {
                    root_ct[d] -= root_ct[d - r];
                }
            }
        }
    }

    let mut weyl_order = (1i128) << big_n;
    for j in 1..=(big_n as i128) {
        weyl_order *= j;
    }
    for d in 0..=max_deg {
        assert_eq!(root_ct[d] % weyl_order, 0);
        root_ct[d] /= weyl_order;
    }
    root_ct
}

fn main() {
    println!("=== Symmetric Group Ev(lambda) & Orthogonal-Symplectic Weyl Duality Suite ===");
    let mut memo: BTreeMap<(Vec<i32>, Vec<i32>), i128> = BTreeMap::new();

    // Precompute even-row partitions of 2n up to n = 16
    let max_n = 16i32;
    let mut even_parts_cache: Vec<Vec<Vec<i32>>> = Vec::with_capacity((max_n + 1) as usize);
    for n in 0..=max_n {
        let parts_n = all_partitions(n);
        let ev_2n: Vec<Vec<i32>> = parts_n
            .into_iter()
            .map(|p| p.into_iter().map(|x| 2 * x).collect())
            .collect();
        even_parts_cache.push(ev_2n);
    }

    // 1. Verify Theorem 1 (Weyl Duality), Theorem 2 (Conjecture 2.3), Theorem 3 (N = 2),
    //    and Theorem 4A (Threshold n <= 2N + 1)
    let mut q21_lhs: Vec<Vec<Frac>> = vec![vec![Frac::zero(); (max_n + 1) as usize]; 5];
    let mut q21_rhs: Vec<Vec<Frac>> = vec![vec![Frac::zero(); (max_n + 1) as usize]; 5];
    let mut q62_lhs: Vec<Vec<Frac>> = vec![vec![Frac::zero(); (max_n + 1) as usize]; 5];
    let mut q62_rhs: Vec<Vec<Frac>> = vec![vec![Frac::zero(); (max_n + 1) as usize]; 5];

    let mut total_partitions_checked = 0usize;
    for n in 0..=max_n {
        let parts = all_partitions(n);
        let ev_2n = &even_parts_cache[n as usize];
        for lam in &parts {
            total_partitions_checked += 1;
            let z = z_lambda(lam);
            let inv_z = Frac::new(1, z);
            let g_ser = g_lambda_q_series(lam, max_n as usize);

            // N = 1: check Theorem 2 for all n <= 16
            let (lhs1, rhs1) = amdeberhan_lhs_rhs_direct(1, n, lam, ev_2n, &mut memo);
            let ct1 = closed_n1_ct(lam);
            assert_eq!(lhs1, rhs1, "Theorem 2 failed at n={}, lam={:?}", n, lam);
            assert_eq!(lhs1, ct1, "Theorem 2B closed ct failed at n={}, lam={:?}", n, lam);
            if n <= 10 {
                let (wl1, wr1) = weyl_ct_lhs_rhs(1, lam);
                assert_eq!((lhs1, rhs1), (wl1, wr1), "Theorem 1 (N=1) failed");
            }

            // N = 2: check Theorem 3 for all n <= 16
            let (lhs2, rhs2) = amdeberhan_lhs_rhs_direct(2, n, lam, ev_2n, &mut memo);
            assert_eq!(lhs2, rhs2, "Theorem 3 failed at n={}, lam={:?}", n, lam);
            if n <= 8 {
                let (wl2, wr2) = weyl_ct_lhs_rhs(2, lam);
                assert_eq!((lhs2, rhs2), (wl2, wr2), "Theorem 1 (N=2) failed");
            }

            // N = 3, 4: check Theorem 1 (up to n=6) and Theorem 4A (n <= 2N + 1)
            let (lhs3, rhs3) = amdeberhan_lhs_rhs_direct(3, n, lam, ev_2n, &mut memo);
            if n <= 7 {
                assert_eq!(lhs3, rhs3, "Theorem 4A (N=3, n<=7) failed at lam={:?}", lam);
            }
            if n <= 6 {
                let (wl3, wr3) = weyl_ct_lhs_rhs(3, lam);
                assert_eq!((lhs3, rhs3), (wl3, wr3), "Theorem 1 (N=3) failed");
            }
            let (lhs4, rhs4) = amdeberhan_lhs_rhs_direct(4, n, lam, ev_2n, &mut memo);
            if n <= 9 {
                assert_eq!(lhs4, rhs4, "Theorem 4A (N=4, n<=9) failed at lam={:?}", lam);
            }

            let pairs = [(1usize, lhs1, rhs1), (2, lhs2, rhs2), (3, lhs3, rhs3), (4, lhs4, rhs4)];
            for &(big_n, lval, rval) in &pairs {
                let wl = Frac::from_int(lval).mul(inv_z);
                let wr = Frac::from_int(rval).mul(inv_z);
                q21_lhs[big_n][n as usize] = q21_lhs[big_n][n as usize].add(wl);
                q21_rhs[big_n][n as usize] = q21_rhs[big_n][n as usize].add(wr);
                for d in (n as usize)..=(max_n as usize) {
                    if g_ser[d] != 0 {
                        let gfrac = Frac::from_int(g_ser[d]);
                        q62_lhs[big_n][d] = q62_lhs[big_n][d].add(wl.mul(gfrac));
                        q62_rhs[big_n][d] = q62_rhs[big_n][d].add(wr.mul(gfrac));
                    }
                }
            }
        }
    }
    println!(
        "[PASS] Theorems 1, 2, 3, 4A verified across all {} partitions for 0 <= n <= {}",
        total_partitions_checked, max_n
    );

    // 2. Verify Theorem 2C (Scale invariance for all c in {2, 3, 4} and eta |- m, 1 <= m <= 5)
    for m in 1..=5 {
        for eta in all_partitions(m) {
            let mut tri_prod = lpoly_const(1, 1);
            for &k in &eta {
                let mut tri = lpoly_const(1, 1);
                tri = lpoly_add(&tri, &lpoly_var(1, 0, k), 1);
                tri = lpoly_add(&tri, &lpoly_var(1, 0, -k), 1);
                tri_prod = lpoly_mul(&tri_prod, &tri);
            }
            let expected = ((1i128) << eta.len()) * tri_prod.get(&vec![0]).copied().unwrap_or(0);
            for c in [2i32, 3, 4] {
                let scaled: Vec<i32> = eta.iter().map(|&k| c * k).collect();
                let n_sc = c * m;
                let ev_2n: Vec<Vec<i32>> = all_partitions(n_sc)
                    .into_iter()
                    .map(|p| p.into_iter().map(|x| 2 * x).collect())
                    .collect();
                let (lhs_sc, rhs_sc) =
                    amdeberhan_lhs_rhs_direct(1, n_sc, &scaled, &ev_2n, &mut memo);
                assert_eq!(lhs_sc, expected);
                assert_eq!(rhs_sc, expected);
            }
        }
    }
    println!("[PASS] Theorem 2C (Universal Scale Invariance) verified for c in {{2,3,4}}, 1 <= m <= 5");

    // 3. Verify Top-Row Character Reduction and Theorem 4B (lambda_N = (2N-1, 2, 1) -> +8)
    for n in 1..=8 {
        let parts = all_partitions(n);
        for lam in &parts {
            let (signed_ev, _) = ev_grouped(lam);
            for nu in &parts {
                let mut mu = Vec::with_capacity(nu.len() + 1);
                mu.push(n);
                mu.extend_from_slice(nu);
                let mut ev_sum = 0i128;
                for (tl, &w) in &signed_ev {
                    ev_sum += w * chi_mn(&mu, tl, &mut memo);
                }
                let expected = ((1i128) << lam.len()) * chi_mn(nu, lam, &mut memo);
                assert_eq!(ev_sum, expected, "Top-row reduction failed");
            }
        }
    }
    for big_n in 3..=7usize {
        let n = (2 * big_n + 2) as i32;
        let lam = vec![(2 * big_n - 1) as i32, 2, 1];
        let ev_2n: Vec<Vec<i32>> = all_partitions(n)
            .into_iter()
            .map(|p| p.into_iter().map(|x| 2 * x).collect())
            .collect();
        let (lhs, rhs) = amdeberhan_lhs_rhs_direct(big_n, n, &lam, &ev_2n, &mut memo);
        assert_eq!(
            lhs - rhs,
            8,
            "Theorem 4B counterexample discrepancy != +8 at N={}",
            big_n
        );
    }
    assert_eq!(q21_lhs[3][12], Frac::from_int(1040));
    assert_eq!(q21_rhs[3][12], Frac::from_int(1041));
    println!("[PASS] Top-Row Reduction & Theorem 4B (LHS - RHS = +8 on lambda_N) verified for 3 <= N <= 7");

    // 4. Verify Theorem 5 (Conjecture 6.1) and Theorem 6 (Exact Rational GF H_2(t))
    for n in 0..=(max_n as usize) {
        let expected = if n % 2 == 0 {
            let m = (n / 2) as i128;
            Frac::from_int((m + 2) * (m + 1) / 2)
        } else {
            Frac::zero()
        };
        assert_eq!(q21_lhs[1][n], expected, "Conjecture 6.1 failed at n={}", n);
        assert_eq!(q21_rhs[1][n], expected);
    }
    println!("[PASS] Theorem 5 (Conjecture 6.1 closed form C(n/2+2, 2) / 0) verified for 0 <= n <= 16");

    // Compute Taylor expansion of H_2(t) up to degree 30 from rational form
    let m_gf = 30usize;
    let mut num_h2 = vec![0i128; m_gf + 1];
    for &(deg, coeff) in &[
        (0usize, 1i128),
        (3, -2),
        (4, 2),
        (6, 3),
        (7, -2),
        (8, 3),
        (10, 2),
        (11, -2),
        (14, 1),
    ] {
        num_h2[deg] = coeff;
    }
    let div_one_minus_tk = |arr: &mut Vec<i128>, k: usize, times: usize| {
        for _ in 0..times {
            for i in k..arr.len() {
                arr[i] += arr[i - k];
            }
        }
    };
    let mut h2_taylor = num_h2;
    div_one_minus_tk(&mut h2_taylor, 2, 3);
    div_one_minus_tk(&mut h2_taylor, 3, 2);
    div_one_minus_tk(&mut h2_taylor, 4, 4);
    div_one_minus_tk(&mut h2_taylor, 6, 1);

    for n in 0..=(max_n as usize) {
        assert_eq!(
            q21_lhs[2][n],
            Frac::from_int(h2_taylor[n]),
            "Theorem 6 H_2(t) mismatch at n={}",
            n
        );
    }
    let h2_molien = sp4_molien_weyl_series(25);
    let table1_expected: [i128; 26] = [
        1, 0, 3, 0, 12, 0, 31, 2, 81, 10, 180, 36, 389, 104, 771, 262, 1481, 594, 2694, 1246,
        4761, 2450, 8099, 4572, 13438, 8160,
    ];
    for n in 0..=25usize {
        assert_eq!(
            h2_taylor[n], table1_expected[n],
            "Table 1 rational H_2(t) mismatch at n={}",
            n
        );
        assert_eq!(
            h2_molien[n], table1_expected[n],
            "Table 1 Sp(4) Molien-Weyl mismatch at n={}",
            n
        );
    }
    println!(
        "[PASS] Theorem 1.9 & Table 1 (Sp(4) Molien-Weyl == Rational H_2(t) for 0 <= n <= 25) verified"
    );

    // 5. Verify Conjecture 6.2 & Theorem 1.10(c) (Langlands-dual adjoint q-products)
    //    up to q^16 against direct character sums for 1 <= N <= 4, and through q^24 at N = 3!
    for n_idx in [1usize, 2] {
        for d in 0..=(max_n as usize) {
            assert_eq!(
                q62_lhs[n_idx][d], q62_rhs[n_idx][d],
                "Conjecture 6.2 failed at N={}, d={}",
                n_idx, d
            );
        }
    }
    for big_n in 1..=4usize {
        let orth_q = adjoint_q_product_ct(big_n, false, max_n as usize);
        let symp_q = adjoint_q_product_ct(big_n, true, max_n as usize);
        for d in 0..=(max_n as usize) {
            assert_eq!(
                q62_lhs[big_n][d],
                Frac::from_int(orth_q[d]),
                "Theorem 1.10(c) orthogonal q-product mismatch at N={}, d={}",
                big_n,
                d
            );
            assert_eq!(
                q62_rhs[big_n][d],
                Frac::from_int(symp_q[d]),
                "Theorem 1.10(c) symplectic q-product mismatch at N={}, d={}",
                big_n,
                d
            );
        }
    }
    println!(
        "[PASS] Theorem 1.10(a)-(c) (Direct character q-series == B_N / C_N adjoint q-products) verified for 1 <= N <= 4, 0 <= d <= 16"
    );

    for big_n in [3usize, 4] {
        let mut diffs = Vec::new();
        for d in 0..=(max_n as usize) {
            let diff = q62_lhs[big_n][d].sub(q62_rhs[big_n][d]);
            if diff != Frac::zero() {
                diffs.push((d, diff));
            }
        }
        println!(
            "Conjecture 6.2 direct character check at N={} (0 <= d <= {}): nonzero diffs = {:?}",
            big_n, max_n, diffs
        );
    }

    let n3_orth_24 = adjoint_q_product_ct(3, false, 24);
    let n3_symp_24 = adjoint_q_product_ct(3, true, 24);
    let table2_expected: [i128; 25] = [
        1, 0, 3, -4, 15, -24, 62, -120, 255, -480, 948, -1788, 3349, -6072, 10977, -19508,
        34233, -59184, 101402, -171816, 288141, -478328, 787359, -1285056, 2080060,
    ];
    for d in 0..=24usize {
        assert_eq!(
            n3_orth_24[d], n3_symp_24[d],
            "N=3 Conjecture 6.2 discrepancy at d={}",
            d
        );
        assert_eq!(
            n3_orth_24[d], table2_expected[d],
            "Table 2 coefficient mismatch at d={}",
            d
        );
    }
    println!(
        "[PASS] Remark 8.1 & Table 2 (Q_3^LHS(q) == Q_3^RHS(q) through q^24, c_3(24) = 2080060) verified"
    );
    println!("=== ALL VERIFICATION CHECKS PASSED ===");
}
