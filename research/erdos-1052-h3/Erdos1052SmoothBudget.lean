import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-! Exponent bounds for the smooth successors in the eleven-prime branch of Erdős 1052. -/

open scoped BigOperators

namespace SmoothElevenBudget

private theorem filtered_card_mul_le_sum {α : Type*} (s : Finset α) (f : α → ℕ) (K : ℕ) :
    (s.filter fun x => K < f x).card * (K + 1) ≤ ∑ x ∈ s, f x := by
  classical
  calc
    _ = ∑ _ ∈ s.filter (fun x => K < f x), (K + 1) := by simp
    _ ≤ ∑ x ∈ s.filter (fun x => K < f x), f x := by
      exact Finset.sum_le_sum (fun x hx => Nat.succ_le_of_lt (Finset.mem_filter.mp hx).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)

private theorem tail_third {m B t : ℕ} (hm : 0 < m) (ht : t * (3 * B / m + 1) ≤ B) :
    3 * t < m := by
  have hstrict : 3 * B < m * (3 * B / m + 1) := Nat.lt_mul_div_succ _ hm
  by_contra! h
  have h1 := Nat.mul_le_mul_right (3 * B / m + 1) h
  have h2 := Nat.mul_le_mul_left 3 ht
  rw [mul_assoc] at h1
  omega

/-- Two sum bounds control the number of distinct positive pairs. -/
theorem cube_card_le {α : Type*} (s : Finset α) (u v : α → ℕ) {A E : ℕ}
    (hpos : ∀ x ∈ s, 0 < u x ∧ 0 < v x)
    (hinj : Set.InjOn (fun x => (u x, v x)) ↑s)
    (hA : (∑ x ∈ s, u x) ≤ A) (hE : (∑ x ∈ s, v x) ≤ E) :
    s.card ^ 3 ≤ 27 * A * E := by
  classical
  let m := s.card
  by_cases hm : m = 0
  · simp [m, hm]
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  let U := 3 * A / m
  let V := 3 * E / m
  let L := s.filter fun x => u x ≤ U ∧ v x ≤ V
  let Hu := s.filter fun x => U < u x
  let Hv := s.filter fun x => V < v x
  have hunion : s ⊆ (L ∪ Hu) ∪ Hv := by
    intro x hx
    by_cases hu : u x ≤ U <;> by_cases hv : v x ≤ V <;>
      simp [L, Hu, Hv, hx, hu, hv, lt_of_not_ge]
  have hcard : m ≤ L.card + Hu.card + Hv.card := calc
    m ≤ ((L ∪ Hu) ∪ Hv).card := Finset.card_le_card hunion
    _ ≤ (L ∪ Hu).card + Hv.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have hL : L.card ≤ U * V := by
    let f := fun x => (u x, v x)
    have hembed : L.image f ⊆ Finset.Icc 1 U ×ˢ Finset.Icc 1 V := by
      intro pair hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hxs, hu, hv⟩ := Finset.mem_filter.mp hx
      obtain ⟨hu0, hv0⟩ := hpos x hxs
      simp [f, hu, hv, Nat.succ_le_of_lt hu0, Nat.succ_le_of_lt hv0]
    have hinjL : Set.InjOn f ↑L := hinj.mono (Finset.filter_subset _ _)
    simpa [Finset.card_image_of_injOn hinjL] using Finset.card_le_card hembed
  have hu : 3 * Hu.card < m :=
    tail_third hmpos ((filtered_card_mul_le_sum s u U).trans hA)
  have hv : 3 * Hv.card < m :=
    tail_third hmpos ((filtered_card_mul_le_sum s v V).trans hE)
  have hmul : m ≤ 3 * (U * V) := by omega
  have hU : U * m ≤ 3 * A := Nat.div_mul_le_self _ _
  have hV : V * m ≤ 3 * E := Nat.div_mul_le_self _ _
  calc
    s.card ^ 3 = m * (m * m) := by dsimp [m]; ring
    _ ≤ (3 * (U * V)) * (m * m) := Nat.mul_le_mul_right _ hmul
    _ = 3 * ((U * m) * (V * m)) := by ring
    _ ≤ 3 * ((3 * A) * (3 * E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hU hV)
    _ = 27 * A * E := by ring

/-- The product of the successors of selected simple prime divisors divides n.
The 11-component supplies the factor of two needed to cancel the right-hand side. -/
theorem selected_successors_dvd {n : ℕ} (S : Finset ℕ) (h11 : 11 ∈ n.primeFactors)
    (hS : ∀ q ∈ S, q ∈ n.primeFactors ∧ 11 < q ∧ n.factorization q = 1)
    (hbalance : (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)) = 2 * n) :
    (∏ q ∈ S, (q + 1)) ∣ n := by
  let f := fun r : ℕ => r ^ n.factorization r + 1
  change (∏ q ∈ n.primeFactors, f q) = 2 * n at hbalance
  have h11S : 11 ∉ S := fun h => (lt_irrefl 11) (hS 11 h).2.1
  have hsub : insert 11 S ⊆ n.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact h11
    · exact (hS q hq).1
  have hprod : (∏ q ∈ S, f q) = ∏ q ∈ S, (q + 1) := by
    apply Finset.prod_congr rfl
    intro q hq
    simp [f, (hS q hq).2.2]
  have he : 2 ∣ f 11 := by
    have ho : Odd (11 ^ n.factorization 11) := (show Odd (11 : ℕ) by decide).pow
    exact Nat.dvd_iff_mod_eq_zero.mpr (by dsimp [f]; have := Nat.odd_iff.mp ho; omega)
  have hd := Finset.prod_dvd_prod_of_subset (insert 11 S) n.primeFactors f hsub
  rw [hbalance, Finset.prod_insert h11S, hprod] at hd
  exact Nat.dvd_of_mul_dvd_mul_left (by decide)
    ((Nat.mul_dvd_mul he (dvd_refl (∏ q ∈ S, (q + 1)))).trans hd)

private theorem sum_padic_le {r n : ℕ} (hr : r.Prime) (hn : n ≠ 0) (S : Finset ℕ)
    (hd : (∏ q ∈ S, (q + 1)) ∣ n) :
    (∑ q ∈ S, padicValNat r (q + 1)) ≤ padicValNat r n := by
  have hp : (∏ q ∈ S, (q + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have h := ((Nat.factorization_le_iff_dvd hp hn).mpr hd) r
  rw [Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)] at h
  simpa only [Nat.factorization_def _ hr] using h

/-- A joint bound on all smooth successors and a cubic bound on those with a factor 11. -/
theorem smooth_successors_cubic {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (h11 : 11 ∈ n.primeFactors)
    (hS : ∀ q ∈ S, q ∈ n.primeFactors ∧ 11 < q ∧ n.factorization q = 1)
    (hshape : ∀ q ∈ S, q + 1 = 2 ^ padicValNat 2 (q + 1) * 11 ^ padicValNat 11 (q + 1))
    (hbalance : (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)) = 2 * n) :
    S.card ^ 3 ≤ 27 * padicValNat 2 n * (padicValNat 11 n + S.card) ∧
    (S.filter fun q => 11 ∣ q + 1).card ^ 3 ≤ 27 * padicValNat 2 n * padicValNat 11 n := by
  let u := fun q : ℕ => padicValNat 2 (q + 1)
  let v := fun q : ℕ => padicValNat 11 (q + 1)
  have hu : ∀ q ∈ S, 0 < u q := by
    intro q hq
    have hqPrime := Nat.prime_of_mem_primeFactors (hS q hq).1
    have hqOdd := Nat.odd_iff.mp (hqPrime.odd_of_ne_two (by have := (hS q hq).2.1; omega))
    have hd : 2 ^ 1 ∣ q + 1 := Nat.dvd_iff_mod_eq_zero.mpr (by simp; omega)
    have hval := (padicValNat_dvd_iff_le (p := 2) (Nat.succ_ne_zero q)).mp hd
    exact hval
  have prime11 : Nat.Prime 11 := by decide
  let : Fact (Nat.Prime 11) := ⟨prime11⟩
  have hd := selected_successors_dvd S h11 hS hbalance
  have ha := sum_padic_le Nat.prime_two hn S hd
  have he := sum_padic_le prime11 hn S hd
  constructor
  · refine cube_card_le S u (fun q => v q + 1) (fun q hq => ⟨hu q hq, Nat.succ_pos _⟩) ?_ ha ?_
    · intro x hx y hy hxy
      have hab := Prod.mk.inj hxy
      have h1 := hshape x hx
      have h2 := hshape y hy
      change x + 1 = 2 ^ u x * 11 ^ v x at h1
      change y + 1 = 2 ^ u y * 11 ^ v y at h2
      have hv : v x = v y := Nat.add_right_cancel hab.2
      rw [hab.1, hv, ← h2] at h1
      omega
    · rw [Finset.sum_add_distrib]
      simpa [v] using Nat.add_le_add_right he S.card
  · let T := S.filter fun q => 11 ∣ q + 1
    have hsub : T ⊆ S := Finset.filter_subset _ _
    have hsu : (∑ q ∈ T, u q) ≤ padicValNat 2 n :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)).trans ha
    have hsv : (∑ q ∈ T, v q) ≤ padicValNat 11 n :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)).trans he
    apply cube_card_le T u v ?_ ?_ hsu hsv
    · intro q hq
      obtain ⟨hqS, hqd⟩ := Finset.mem_filter.mp hq
      have hv : 1 ≤ v q := (padicValNat_dvd_iff_le (p := 11) (n := 1)
        (Nat.succ_ne_zero q)).mp (by simpa using hqd)
      exact ⟨hu q hqS, hv⟩
    · intro x hx y hy hxy
      have hab := Prod.mk.inj hxy
      have h1 := hshape x (hsub hx)
      have h2 := hshape y (hsub hy)
      change x + 1 = 2 ^ u x * 11 ^ v x at h1
      change y + 1 = 2 ^ u y * 11 ^ v y at h2
      rw [hab.1, hab.2, ← h2] at h1
      omega

private theorem odd_sum_bound (T : Finset ℕ) (hT : ∀ t ∈ T, 5 ≤ t ∧ t % 2 = 1) :
    T.card * (T.card + 4) ≤ ∑ t ∈ T, t := by
  classical
  revert hT
  refine Finset.strongInductionOn T ?_
  intro T ih hT
  by_cases he : T = ∅
  · simp [he]
  have hne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  let k := T.max' hne
  have hk : k ∈ T := T.max'_mem hne
  let f (t : ℕ) := (t - 5) / 2
  have hinj : Set.InjOn f ↑T := by
    intro a ha b hb hab
    have ha' := hT a ha
    have hb' := hT b hb
    dsimp [f] at hab
    omega
  have hsub : T.image f ⊆ Finset.range (f k + 1) := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    have hle : a ≤ k := T.le_max' a ha
    simp [f]
    omega
  have hcard : T.card ≤ f k + 1 := by
    simpa only [Finset.card_range, Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub
  have hkcard : 2 * T.card + 3 ≤ k := by
    dsimp [f] at hcard
    have := (hT k hk).1
    omega
  have hrec := ih (T.erase k) (Finset.erase_ssubset hk) (fun t ht => hT t (Finset.mem_of_mem_erase ht))
  have herase : (T.erase k).card + 1 = T.card := Finset.card_erase_add_one hk
  calc
    T.card * (T.card + 4) = (T.erase k).card * ((T.erase k).card + 4) + (2 * T.card + 3) := by
      rw [← herase]
      ring
    _ ≤ (∑ t ∈ T.erase k, t) + k := Nat.add_le_add hrec hkcard
    _ = _ := Finset.sum_erase_add _ _ hk

/-- Distinct Mersenne primes above 11 use distinct odd exponents starting at five. -/
theorem mersenne_successors_quadratic {n : ℕ} (hn : n ≠ 0) (T : Finset ℕ)
    (h11 : 11 ∈ n.primeFactors)
    (hT : ∀ q ∈ T, q ∈ n.primeFactors ∧ 11 < q ∧ n.factorization q = 1)
    (hshape : ∀ q ∈ T, q + 1 = 2 ^ padicValNat 2 (q + 1))
    (hbalance : (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)) = 2 * n) :
    T.card * (T.card + 4) ≤ padicValNat 2 n := by
  let u (q : ℕ) := padicValNat 2 (q + 1)
  have hinj : Set.InjOn u ↑T := by
    intro q hq r hr he
    have hq' := hshape q hq
    have hr' := hshape r hr
    change q + 1 = 2 ^ u q at hq'
    change r + 1 = 2 ^ u r at hr'
    rw [he, ← hr'] at hq'
    omega
  have hcost : ∀ x ∈ T.image u, 5 ≤ x ∧ x % 2 = 1 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    have hpow : q + 1 = 2 ^ u q := hshape q hq
    have hq11 := (hT q hq).2.1
    have hu4 : 4 ≤ u q := by
      by_contra! hlt
      have hle := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show u q ≤ 3 by omega)
      change 2 ^ u q ≤ 8 at hle
      omega
    have hqMersenne : mersenne (u q) = q := by
      unfold mersenne
      omega
    have hp : (u q).Prime := Nat.Prime.of_mersenne (by
      rw [hqMersenne]
      exact Nat.prime_of_mem_primeFactors (hT q hq).1)
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    exact ⟨by omega, hodd⟩
  have hmass := odd_sum_bound (T.image u) hcost
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hmass
  exact hmass.trans (sum_padic_le Nat.prime_two hn T (selected_successors_dvd T h11 hT hbalance))

/-- Count bounds for the exact set of primes in the catalogue step. -/
theorem target_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) :
    let P := n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1
    let S := P.filter fun q => 1 + q = 2 ^ padicValNat 2 (1 + q) * 11 ^ padicValNat 11 (1 + q)
    let M := (S.filter fun q => ¬ 11 ∣ q + 1).card
    M * (M + 4) ≤ padicValNat 2 n ∧
    S.card ^ 3 ≤ 27 * padicValNat 2 n * (n.factorization 11 + S.card) ∧
    (S.filter fun q => 11 ∣ q + 1).card ^ 3 ≤ 27 * padicValNat 2 n * n.factorization 11 := by
  intro P S M
  have h11 : 11 ∈ n.primeFactors :=
    (show Nat.Prime 11 by decide).mem_primeFactors
      ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans ((hunique 11).mpr rfl).2.2) hn.2.ne'
  have hS : ∀ q ∈ S, q ∈ n.primeFactors ∧ 11 < q ∧ n.factorization q = 1 :=
    fun q hq => Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
  have hshape : ∀ q ∈ S, q + 1 = 2 ^ padicValNat 2 (q + 1) * 11 ^ padicValNat 11 (q + 1) := by
    intro q hq
    simpa only [Nat.add_comm 1 q] using (Finset.mem_filter.mp hq).2
  have hbal : (∏ r ∈ n.primeFactors, (r ^ n.factorization r + 1)) = 2 * n := by
    simpa only [Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  constructor
  · apply mersenne_successors_quadratic hn.2.ne' _ h11 ?_ ?_ hbal
    · exact fun q hq => hS q (Finset.mem_filter.mp hq).1
    · intro q hq
      obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hq
      simpa [padicValNat.eq_zero_of_not_dvd hnot] using hshape q hmem
  · rw [Nat.factorization_def n (by decide : Nat.Prime 11)]
    exact smooth_successors_cubic hn.2.ne' S h11 hS hshape hbal

/-- Both exponent cutoffs used to bound the contribution of the two repeated prime powers. -/
theorem target_lower_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hunique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he6 : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (ha4 : padicValNat 2 n % 4 = 2) (ha20 : padicValNat 2 n % 20 ≠ 10)
    (ha28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (havoid : ∀ k ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) :
    22 ≤ padicValNat 2 n ∧ 58 ≤ n.factorization 11 := by
  let a := padicValNat 2 n
  let e := n.factorization 11
  change a % 4 = 2 at ha4
  change e % 4 = 2 at he4
  have hbal : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n := by
    simpa only [Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : r ∈ n.primeFactors)
      (hd : p ∣ r ^ n.factorization r + 1) : p ∣ n := by
    have h := hd.trans (Finset.dvd_prod_of_mem (fun x => x ^ n.factorization x + 1) hr)
    rw [hbal] at h
    rcases hp.dvd_mul.mp h with h2 | h
    · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)).elim
    · exact h
  have hsimple {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hd
    by_contra h
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne' (k := 2)).mpr (by omega)
    exact hp11 ((hunique p).mp ⟨hp, hp2, hsq⟩)
  have h11 : 11 ∈ n.primeFactors :=
    (show Nat.Prime 11 by decide).mem_primeFactors
      ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans ((hunique 11).mpr rfl).2.2) hn.2.ne'
  have hc : Odd (e / 2) := Nat.odd_iff.mpr (by omega)
  have h61 : 61 ∣ n := hdvd (by norm_num) (by decide) h11 (by
    change 61 ∣ 11 ^ e + 1
    have heven : e = 2 * (e / 2) := by omega
    conv_rhs => rw [heven, pow_mul]
    have h := Odd.nat_add_dvd_pow_add_pow hc (x := 11 ^ 2) (y := 1)
    exact (show 61 ∣ 11 ^ 2 + 1 by decide).trans (by simpa only [one_pow] using h))
  have hp61 : Nat.Prime 61 := by norm_num
  have h61fac := hsimple hp61 (by decide) (by decide) h61
  have h31 : 31 ∣ n := hdvd (by norm_num) (by decide) (hp61.mem_primeFactors h61 hn.2.ne')
    (by rw [h61fac]; decide)
  have hp31 : Nat.Prime 31 := by norm_num
  have h31fac := hsimple hp31 (by decide) (by decide) h31
  have h31mem := hp31.mem_primeFactors h31 hn.2.ne'
  have h32 : 2 ^ 5 ∣ n := by
    have hsmall : ∀ q ∈ ({31} : Finset ℕ),
        q ∈ n.primeFactors ∧ 11 < q ∧ n.factorization q = 1 := by
      intro q hq
      obtain rfl := Finset.mem_singleton.mp hq
      exact ⟨h31mem, by decide, h31fac⟩
    have h := selected_successors_dvd ({31} : Finset ℕ) h11 hsmall hbal
    simpa using h
  have ha5 : 5 ≤ a := (padicValNat_dvd_iff_le (p := 2) hn.2.ne').mp h32
  have ha13 (h : a = 6 ∨ a = 18) : 13 ∣ n := by
    have h2fac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
    have h2n : 2 ∣ n := by
      have := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne' (k := 1)).mpr (by omega)
      simpa using this
    apply hdvd (by norm_num) (by decide) (Nat.prime_two.mem_primeFactors h2n hn.2.ne')
    rw [h2fac]
    rcases h with h | h <;> rw [h] <;> decide
  constructor
  · change 22 ≤ a
    by_contra! h
    exact h13 (ha13 (by dsimp [a] at *; omega))
  · change 58 ≤ e
    by_contra! h
    let t : Fin 29 := ⟨e / 2, by omega⟩
    have finite : ∀ t : Fin 29, 3 ≤ t.val → t.val % 2 = 1 →
        ∃ k ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), k ∣ t.val := by decide
    obtain ⟨k, hk, hd⟩ := finite t (by dsimp [t, e]; omega) (Nat.odd_iff.mp hc)
    exact havoid k hk hd

end SmoothElevenBudget

#print axioms SmoothElevenBudget.cube_card_le
#print axioms SmoothElevenBudget.selected_successors_dvd
#print axioms SmoothElevenBudget.smooth_successors_cubic
#print axioms SmoothElevenBudget.mersenne_successors_quadratic
#print axioms SmoothElevenBudget.target_bounds
#print axioms SmoothElevenBudget.target_lower_exponents
