import Mathlib

open scoped BigOperators

namespace PrimeSeedExponents

private theorem negOne_ne_one {q : ℕ} (hq : 2 < q) : (-1 : ZMod q) ≠ 1 := by
  intro h
  have hz : ((2 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination -h
  exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp hz))

private theorem dvd_iff_pow_eq_negOne {q b e : ℕ} :
    q ∣ b ^ e + 1 ↔ (b : ZMod q) ^ e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff (b ^ e + 1) q]
  push_cast
  exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩

/-- The order has exactly one more factor of two than any exponent giving minus one. -/
private theorem twoPartOrder {q : ℕ} (hq : 2 < q) {x : ZMod q} {e : ℕ}
    (he : x ^ e = -1) : padicValNat 2 (orderOf x) = padicValNat 2 e + 1 := by
  have hsign := negOne_ne_one hq
  have he0 : e ≠ 0 := by
    rintro rfl
    exact hsign (by simpa using he.symm)
  have hn : ¬ orderOf x ∣ e := by
    intro hd
    exact hsign (he.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have hpow : x ^ (2 * e) = 1 := by
    rw [Nat.mul_comm, pow_mul, he]
    norm_num
  obtain ⟨m, hm⟩ := orderOf_dvd_of_pow_eq_one hpow
  have hnonzero : 2 * e ≠ 0 := mul_ne_zero (by decide) he0
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hnonzero (by simpa using hm)
  have ho0 : orderOf x ≠ 0 := by
    intro ho
    exact hnonzero (by simpa [ho] using hm)
  have hmodd : ¬ 2 ∣ m := by
    rintro ⟨k, rfl⟩
    apply hn
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      2 * e = orderOf x * (2 * k) := hm
      _ = 2 * (orderOf x * k) := by ring
  have hval := padicValNat.mul (p := 2) ho0 hm0
  rw [← hm, padicValNat.eq_zero_of_not_dvd hmodd, add_zero] at hval
  rw [padicValNat.mul (p := 2) (by decide) he0, padicValNat.self (by decide : 1 < 2)] at hval
  omega

private theorem valuation_neighbors {p : ℕ} (hp12 : p % 12 = 11) :
    2 ≤ padicValNat 2 (p + 1) ∧ 1 ≤ padicValNat 2 (p - 1) :=
  ⟨(padicValNat_dvd_iff_le (p := 2) (n := 2) (by omega)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega)),
    (padicValNat_dvd_iff_le (p := 2) (n := 1) (by omega)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega))⟩

/-- The exact two-adic valuations of the exponents when q + 1 = 2 * p^b,
with an exponent attaining each valuation. -/
theorem seed_valuations {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hp12 : p % 12 = 11)
    (hb : 0 < b) (hshape : q + 1 = 2 * p ^ b) :
    Even b ∧
    q ∣ p ^ (q / 2) + 1 ∧
    q ∣ 2 ^ ((q / 2) / 2 ^ padicValNat 2 b) + 1 ∧
    (∀ a : ℕ, q ∣ 2 ^ a + 1 →
      padicValNat 2 a + 1 = padicValNat 2 (p + 1) + padicValNat 2 (p - 1)) ∧
    (∀ e : ℕ, q ∣ p ^ e + 1 →
      padicValNat 2 e + 1 = padicValNat 2 (p + 1) + padicValNat 2 (p - 1) +
        padicValNat 2 b) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hp11 : 11 ≤ p := by omega
  have hp4 : p % 4 = 3 := by omega
  have hp3 : p % 3 = 2 := by omega
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hlarge : p ≤ p ^ b := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ b := Nat.pow_le_pow_right (by omega) hb
  have hq2 : 2 < q := by omega
  have hq4 : q % 4 = 1 := by
    have hod := Nat.odd_iff.mp (show Odd (p ^ b) from hpOdd.pow)
    omega
  have hpd : p ∣ q + 1 := by
    rw [hshape]
    exact dvd_mul_of_dvd_right (dvd_pow_self p hb.ne') 2
  have hqCast : (q : ZMod p) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (q + 1) p).mpr hpd
    push_cast at hz
    linear_combination hz
  have hqMod : (q : ℤ) % p = (-1 : ℤ) % p := by
    apply (ZMod.intCast_eq_intCast_iff' (q : ℤ) (-1) p).mp
    simpa using hqCast
  have hLeg : legendreSym q (p : ℤ) = -1 := by
    rw [← legendreSym.quadratic_reciprocity_one_mod_four (p := q) (q := p) hq4 (by omega)]
    calc
      legendreSym p (q : ℤ) = legendreSym p ((q : ℤ) % p) := legendreSym.mod p _
      _ = legendreSym p ((-1 : ℤ) % p) := by rw [hqMod]
      _ = legendreSym p (-1) := (legendreSym.mod p (-1)).symm
      _ = -1 := by rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hp4]
  have hEuler : (p : ZMod q) ^ (q / 2) = -1 := by
    have h := legendreSym.eq_pow q (p : ℤ)
    rw [hLeg] at h
    simpa using h.symm
  have hbEven : Even b := by
    by_contra hn
    have hbOdd : Odd b := Nat.not_even_iff_odd.mp hn
    have hpCast : (p : ZMod 3) = -1 := by
      calc
        (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by simp
        _ = -1 := by rw [hp3]; decide
    have hpPow : (p : ZMod 3) ^ b = -1 := by
      rw [hpCast]
      exact hbOdd.neg_one_pow
    have hcast := congrArg (fun n : ℕ => (n : ZMod 3)) hshape
    push_cast at hcast
    rw [hpPow] at hcast
    have htmp : (2 : ZMod 3) * -1 = 1 := by decide
    rw [htmp] at hcast
    have hz : (q : ZMod 3) = 0 := by linear_combination hcast
    have hq3 := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp
      ((ZMod.natCast_eq_zero_iff q 3).mp hz)
    omega
  have hHalf : q / 2 = p ^ b - 1 := by omega
  have hval : padicValNat 2 (q / 2) + 1 =
      padicValNat 2 (p + 1) + padicValNat 2 (p - 1) + padicValNat 2 b := by
    rw [hHalf]
    apply padicValNat.pow_two_sub_one (by omega) ?_ hb.ne' hbEven
    intro hd
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have hbase : (2 : ZMod q) * (p : ZMod q) ^ b = 1 := by
    have heq := congrArg (fun n : ℕ => (n : ZMod q)) hshape
    push_cast at heq
    simpa using heq.symm
  have hexponent : q ∣ 2 ^ ((q / 2) / 2 ^ padicValNat 2 b) + 1 := by
    let m := 2 ^ padicValNat 2 b
    let a := (q / 2) / m
    let k := b / m
    obtain ⟨hpPlus, hpMinus⟩ := valuation_neighbors hp12
    have hm : m ∣ q / 2 :=
      (padicValNat_dvd_iff_le (p := 2) (by omega : q / 2 ≠ 0)).mpr (by omega)
    have hma : m * a = q / 2 := Nat.mul_div_cancel' hm
    have hmk : m * k = b := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hk : Odd k := by
      apply Nat.not_even_iff_odd.mp
      simpa only [k, m, even_iff_two_dvd, ← Nat.factorization_def b Nat.prime_two] using
        Nat.not_dvd_ordCompl Nat.prime_two hb.ne'
    have hab : b * a = (q / 2) * k := by
      rw [← hma, ← hmk]
      ac_rfl
    have hsign : (p : ZMod q) ^ (b * a) = -1 := by
      rw [hab, pow_mul, hEuler]
      exact hk.neg_one_pow
    have heq := congrArg (fun t : ZMod q => t ^ a) hbase
    rw [mul_pow, ← pow_mul, one_pow, hsign] at heq
    apply dvd_iff_pow_eq_negOne.mpr
    change (2 : ZMod q) ^ a = -1
    linear_combination -heq
  refine ⟨hbEven, dvd_iff_pow_eq_negOne.mpr hEuler, hexponent, ?_⟩
  constructor
  · intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
      exact (not_le_of_gt hq2) (Nat.le_of_dvd (by decide) ha)
    have heq := congrArg (fun t : ZMod q => t^a) hbase
    have hsign : (2 : ZMod q) ^ a = -1 := by
      simpa using dvd_iff_pow_eq_negOne.mp ha
    rw [mul_pow, ← pow_mul, Nat.mul_comm b a, one_pow, hsign] at heq
    have hs : (p : ZMod q)^(a*b) = -1 := by linear_combination -heq
    have hl := twoPartOrder hq2 hs
    have hr := twoPartOrder hq2 hEuler
    rw [padicValNat.mul (p := 2) ha0 hb.ne'] at hl
    omega
  · intro e he
    have hl := twoPartOrder hq2 (dvd_iff_pow_eq_negOne.mp he)
    have hr := twoPartOrder hq2 hEuler
    omega

/-- If a is two modulo four and e is even but not divisible by eight, neither
prime-power factor has a prime divisor q for which q + 1 = 2^u * p^b. -/
theorem no_smooth_seed {p q u b a e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp12 : p % 12 = 11) (hu : 0 < u) (hshape : q + 1 = 2 ^ u * p ^ b)
    (ha4 : a % 4 = 2) (he : Even e) (he8 : ¬ 8 ∣ e) :
    (¬ q ∣ 2 ^ a + 1) ∧ (¬ q ∣ p ^ e + 1) := by
  by_cases hu1 : u = 1
  · subst u
    rw [pow_one] at hshape
    have hb : 0 < b := by
      by_contra! hb
      have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, mul_one] at hshape
      have := hq.two_le
      omega
    obtain ⟨hbEven, _, _, haVal, heVal⟩ := seed_valuations hp hq hp12 hb hshape
    obtain ⟨hpPlus, hpMinus⟩ := valuation_neighbors hp12
    have hbVal : 1 ≤ padicValNat 2 b :=
      (padicValNat_dvd_iff_le (p := 2) (n := 1) hb.ne').mp (even_iff_two_dvd.mp hbEven)
    constructor
    · intro hd
      have hv := haVal a hd
      have ha0 : a ≠ 0 := by omega
      have h4 : 4 ∣ a := (padicValNat_dvd_iff_le (p := 2) (n := 2) ha0).mpr (by omega)
      have := Nat.mod_eq_zero_of_dvd h4
      omega
    · intro hd
      have hv := heVal e hd
      have he0 : e ≠ 0 := fun h => he8 (h ▸ dvd_zero 8)
      exact he8 ((padicValNat_dvd_iff_le (p := 2) (n := 3) he0).mpr (by omega))
  · have h4 : 4 ∣ q + 1 := by
      rw [hshape]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ u by omega)) _
    have hq4 : q % 4 = 3 := by
      have := Nat.mod_eq_zero_of_dvd h4
      omega
    let : Fact q.Prime := ⟨hq⟩
    have forbid {x n : ℕ} (hn : Even n) (hd : q ∣ x ^ n + 1) : False := by
      obtain ⟨k, rfl⟩ := hn
      have hsq : ((x : ZMod q) ^ k) ^ 2 = -1 := by
        rw [← pow_mul, Nat.mul_two]
        exact dvd_iff_pow_eq_negOne.mp hd
      exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq hq4
    exact ⟨forbid (Nat.even_iff.mpr (by omega)), forbid he⟩

/-- In the product identity for a unitary perfect number with one repeated odd
prime p, each such q is supplied by the successor of exactly one larger prime. -/
theorem smooth_prime_has_unique_larger_supplier {n p q u b : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hp12 : p % 12 = 11)
    (hq : q ∈ n.primeFactors) (hqp : p < q) (hu : 0 < u)
    (hshape : q + 1 = 2 ^ u * p ^ b)
    (ha4 : n.factorization 2 % 4 = 2) (heEven : Even (n.factorization p))
    (he8 : ¬ 8 ∣ n.factorization p)
    (hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ p → n.factorization r = 1)
    (hbalance : (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)) = 2 * n) :
    ∃! r, r ∈ n.primeFactors ∧ q < r ∧ q ∣ r + 1 := by
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hqTwo : 2 < q := by omega
  let f (r : ℕ) := r ^ n.factorization r + 1
  change (∏ r ∈ n.primeFactors, f r) = 2 * n at hbalance
  obtain ⟨hbin, hodd⟩ := no_smooth_seed hp hqPrime hp12 hu hshape ha4 heEven he8
  have hd : q ∣ ∏ r ∈ n.primeFactors, f r :=
    hbalance ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
  obtain ⟨r, hr, hrf⟩ := (Prime.dvd_finsetProd_iff hqPrime.prime _).mp hd
  have hr2 : r ≠ 2 := fun h => hbin (h ▸ hrf)
  have hrp : r ≠ p := fun h => hodd (h ▸ hrf)
  have hrD : q ∣ r + 1 := by simpa [f, hsimple r hr hr2 hrp] using hrf
  have hrPrime := Nat.prime_of_mem_primeFactors hr
  have hqr : q < r := by
    have hqOdd := Nat.odd_iff.mp (hqPrime.odd_of_ne_two (by omega))
    have hrOdd := Nat.odd_iff.mp (hrPrime.odd_of_ne_two hr2)
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hrD
    have hne : q ≠ r := by
      intro heq
      subst r
      have hone : q ∣ 1 := by
        have h := Nat.dvd_sub hrD (dvd_refl q)
        simpa using h
      exact hqPrime.not_dvd_one hone
    omega
  refine ⟨r, ⟨hr, hqr, hrD⟩, ?_⟩
  rintro s ⟨hs, hqs, hsD⟩
  by_contra hsr
  have hsf : q ∣ f s := by
    simpa [f, hsimple s hs (by omega) (by omega)] using hsD
  have hsq : q ^ 2 ∣ ∏ t ∈ n.primeFactors, f t := by
    rw [pow_two, ← Finset.mul_prod_erase _ f hr]
    exact Nat.mul_dvd_mul hrf (hsf.trans (Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hsr, hs⟩)))
  have hnoTwo : ¬ q ∣ 2 := fun h => (not_le_of_gt hqTwo) (Nat.le_of_dvd (by decide) h)
  rw [hbalance] at hsq
  have hv := (hqPrime.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn)).mp hsq
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnoTwo, hsimple q hq (by omega) (by omega)] at hv
  omega

end PrimeSeedExponents

#print axioms PrimeSeedExponents.seed_valuations
#print axioms PrimeSeedExponents.no_smooth_seed
#print axioms PrimeSeedExponents.smooth_prime_has_unique_larger_supplier
