import InvolutionMomentExtension

/-! Degree and toggle identities for the independent dimension-five moment proof.
The rank-six Fourier base theorem remains a separate certification task. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock.Moment

abbrev Word (d : ℕ) := Fin d → ZMod 2

def mono {d : ℕ} (s : Finset (Fin d)) (x : Word d) : ZMod 2 :=
  ∏ i ∈ s, x i

theorem mono_insert {d : ℕ} (s : Finset (Fin d)) (i : Fin d) (x : Word d) :
    mono (insert i s) x = x i * mono s x := by
  classical
  unfold mono
  by_cases h : i ∈ s
  · rw [Finset.insert_eq_of_mem h]
    have hp : (∏ j ∈ s, x j) = x i * ∏ j ∈ s.erase i, x j := by
      rw [← Finset.prod_insert (Finset.notMem_erase i s), Finset.insert_erase h]
    rw [hp, ← mul_assoc]
    have hh : x i * x i = x i := by
      generalize x i = y
      fin_cases y
      · change (0:ZMod 2)*0=0; simp
      · change (1:ZMod 2)*1=1; simp
    rw [hh]
  · rw [Finset.prod_insert h]

theorem mono_sum_missing {d : ℕ} (s : Finset (Fin d)) (h : s.card < d) :
    ∑ x : Word d, mono s x = 0 := by
  classical
  have hs (x : Word d) :
      mono s x = ∏ i : Fin d, if i ∈ s then x i else 1 := by
    unfold mono
    rw [← Finset.prod_filter]
    simp
  simp_rw [hs]
  rw [← Fintype.prod_sum (fun i : Fin d => fun z : ZMod 2 => if i ∈ s then z else 1)]
  obtain ⟨i, hi⟩ := away_from_small_fin s h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]
  exact ZMod.natCast_self 2
where
  away_from_small_fin (s : Finset (Fin d)) (h : s.card < d) :
      ∃ i : Fin d, i ∉ s := by
    by_contra! h'
    have he := Finset.eq_univ_of_forall h'
    rw [he, Finset.card_univ, Fintype.card_fin] at h
    omega

def poly {d : ℕ} (P : Finset (Finset (Fin d))) (c : Finset (Fin d) → ZMod 2)
    (x : Word d) : ZMod 2 :=
  ∑ s ∈ P, c s * mono s x

/-- Every quadratic polynomial has zero binary Gram moments in d≥5,
because each summand is a monomial involving at most four variables. -/
theorem quadratic_binary_gram_zero {d : ℕ} (hd : 5 ≤ d)
    (P : Finset (Finset (Fin d))) (c : Finset (Fin d) → ZMod 2)
    (hP : ∀ s ∈ P, s.card ≤ 2) (i j : Fin d) :
    ∑ x : Word d, x i * x j * poly P c x = 0 := by
  classical
  unfold poly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  calc
    _ = c s * ∑ x : Word d, mono (insert i (insert j s)) x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [mono_insert, mono_insert]
      ring
    _ = 0 := by
      rw [mono_sum_missing, mul_zero]
      have h1 := Finset.card_insert_le i (insert j s)
      have h2 := Finset.card_insert_le j s
      have h3 := hP s hs
      omega

/-- Characteristic functions implement ordinary subsets; inclusion or exclusion
of zero does not affect coordinate-weighted moments. -/
def firstFun {d : ℕ} (f : Word d → ZMod 2) (i : Fin d) : ZMod 4 :=
    ∑ x : Word d, bitLift (x i) * bitLift (f x)

def secondFun {d : ℕ} (f : Word d → ZMod 2) (i j : Fin d) : ZMod 2 :=
    ∑ x : Word d, x i * x j * f x

theorem low_bitLift (a : ZMod 2) : lowScalar (bitLift a) = a := by
  fin_cases a
  · change lowScalar (bitLift 0)=0; decide
  · change lowScalar (bitLift 1)=1; decide

theorem lowScalar_mul (a b : ZMod 4) :
    lowScalar (a*b) = lowScalar a * lowScalar b := by
  fin_cases a <;> fin_cases b <;> decide

theorem firstFun_low {d : ℕ} (f : Word d → ZMod 2) (i : Fin d) :
    lowScalar (firstFun f i) = secondFun f i i := by
  unfold firstFun secondFun
  simp_rw [map_sum, lowScalar_mul, low_bitLift]
  apply Finset.sum_congr rfl
  intro x hx
  have h : x i * x i = x i := by
    generalize x i = y
    fin_cases y
    · change (0:ZMod 2)*0=0; simp
    · change (1:ZMod 2)*1=1; simp
  rw [h]

theorem secondFun_add {d : ℕ} (f q : Word d → ZMod 2) (i j : Fin d) :
    secondFun (f+q) i j = secondFun f i j + secondFun q i j := by
  unfold secondFun
  simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem quadratic_toggle_preserves_binary {d : ℕ} (hd : 5 ≤ d)
    (f : Word d → ZMod 2)
    (P : Finset (Finset (Fin d))) (c : Finset (Fin d) → ZMod 2)
    (hP : ∀ s ∈ P, s.card ≤ 2) (i j : Fin d) :
    secondFun (f + poly P c) i j = secondFun f i j := by
  rw [secondFun_add]
  have h := quadratic_binary_gram_zero hd P c hP i j
  rw [show secondFun (poly P c) i j = 0 from h, add_zero]

/-- Integer-bit XOR lifts to an exact modulo-four correction identity. -/
theorem firstFun_add {d : ℕ} (f q : Word d → ZMod 2) (i : Fin d) :
    firstFun (f+q) i = firstFun f i + firstFun q i -
      doubleScalar (∑ x : Word d, x i * f x * q x) := by
  classical
  unfold firstFun
  simp_rw [Pi.add_apply, bitLift_add, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x hx
  simp_rw [doubleScalar_bitLift, bitLift_mul]
  ring

def corr4 {d : ℕ} (f q : Word d → ZMod 2) (i : Fin d) : ZMod 4 :=
  firstFun (f+q) i - firstFun f i

theorem corr4_even {d : ℕ} (f q : Word d → ZMod 2) (i : Fin d)
    (hq : secondFun q i i = 0) :
    lowScalar (corr4 f q i) = 0 := by
  unfold corr4
  rw [map_sub, firstFun_low, firstFun_low, secondFun_add, hq, add_zero, sub_self]

theorem corr4_polar {d : ℕ} (f q r : Word d → ZMod 2) (i : Fin d) :
    corr4 f (q+r) i = corr4 f q i + corr4 f r i -
      doubleScalar (∑ x : Word d, x i * q x * r x) := by
  unfold corr4
  rw [firstFun_add f (q+r), firstFun_add q r, firstFun_add f q, firstFun_add f r]
  have h : (∑ x : Word d, x i * f x * (q+r) x) =
      (∑ x : Word d, x i * f x * q x) + (∑ x : Word d, x i * f x * r x) := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [h, map_add]
  ring

def corr2 {d : ℕ} (f q : Word d → ZMod 2) (i : Fin d) : ZMod 2 :=
  halfScalar (corr4 f q i)

/-- High-bit correction polarization. No claim that the dimension-five
surjectivity base has been reduced to a finite graph enumeration. -/
theorem corr2_polar {d : ℕ} (f q r : Word d → ZMod 2) (i : Fin d)
    (hq : secondFun q i i = 0) (hr : secondFun r i i = 0) :
    corr2 f (q+r) i = corr2 f q i + corr2 f r i -
      ∑ x : Word d, x i * q x * r x := by
  have hqr : secondFun (q+r) i i = 0 := by rw [secondFun_add, hq, hr, add_zero]
  apply doubleScalar_inj
  rw [map_sub, map_add]
  unfold corr2
  rw [double_half_scalar _ (corr4_even f (q+r) i hqr),
      double_half_scalar _ (corr4_even f q i hq),
      double_half_scalar _ (corr4_even f r i hr)]
  exact corr4_polar f q r i

#print axioms mono_sum_missing
#print axioms quadratic_binary_gram_zero
#print axioms quadratic_toggle_preserves_binary
#print axioms firstFun_add
#print axioms corr2_polar
end NaturalClock.Moment
