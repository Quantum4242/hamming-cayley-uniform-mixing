import QuaternaryBits

/-! Modulo-four XOR expansion and quadratic compression of involution moments. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock
namespace Moment

def bitLift (a : ZMod 2) : ZMod 4 := if a = 0 then 0 else 1

theorem bitLift_mul (a b : ZMod 2) :
    bitLift (a*b) = bitLift a * bitLift b := by
  fin_cases a <;> fin_cases b <;> decide

theorem bitLift_add (a b : ZMod 2) :
    bitLift (a+b) = bitLift a + bitLift b - doubleScalar (a*b) := by
  fin_cases a <;> fin_cases b <;> decide

theorem doubleScalar_bitLift (a : ZMod 2) :
    doubleScalar a = 2 * bitLift a := by
  fin_cases a <;> decide

/-- Sum of pairwise products with each unordered pair included once. -/
def pairs {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ZMod 2) : ZMod 2 :=
  ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), f i * f j

theorem pairs_empty {ι : Type*} [LinearOrder ι] (f : ι → ZMod 2) :
    pairs ∅ f = 0 := by simp [pairs]

theorem pairs_insert {ι : Type*} [LinearOrder ι] (s : Finset ι) (a : ι)
    (ha : a ∉ s) (f : ι → ZMod 2) :
    pairs (insert a s) f = pairs s f + f a * (∑ i ∈ s, f i) := by
  classical
  unfold pairs
  rw [Finset.sum_insert ha]
  have H (i : ι) (hi : i ∈ s) :
      (∑ j ∈ (insert a s).filter (fun j => i < j), f i * f j) =
      (∑ j ∈ s.filter (fun j => i < j), f i * f j) +
        if i < a then f i * f a else 0 := by
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.sum_insert (by simp [ha]), add_comm]
    · simp
  have H' : (∑ i ∈ s, ∑ j ∈ (insert a s).filter (fun j => i < j), f i * f j) =
      (∑ i ∈ s, ∑ j ∈ s.filter (fun j => i < j), f i * f j) +
      ∑ i ∈ s, if i < a then f i * f a else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl H
  rw [H']
  have hFilter : (insert a s).filter (fun j => a < j) = s.filter (fun j => a < j)  := by rw [Finset.filter_insert]; simp
  rw [hFilter, Finset.mul_sum, Finset.sum_filter]
  have hSplit : (∑ j ∈ s, if a < j then f a * f j else 0) +
      (∑ i ∈ s, if i < a then f i * f a else 0) =
      f a * ∑ i ∈ s, f i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : a ≠ i := fun e => ha (e ▸ hi)
    rcases lt_or_gt_of_ne hn with h | h
    · simp [h, not_lt_of_ge h.le]
    · simp [h, not_lt_of_ge h.le, mul_comm]
  rw [add_left_comm, hSplit, Finset.mul_sum]

/-- A symbolic identity, valid for any finite number of bits. -/
theorem xor_mod_four {ι : Type*} [LinearOrder ι] (s : Finset ι) (f : ι → ZMod 2) :
    bitLift (∑ i ∈ s, f i) =
      (∑ i ∈ s, bitLift (f i)) - doubleScalar (pairs s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitLift, pairs]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, bitLift_add, ih, pairs_insert s a ha, map_add,
      Finset.sum_insert ha]
    ring

def first {d : ℕ} (I : Finset (Fin d → ZMod 2)) (i : Fin d) : ZMod 4 :=
  ∑ r ∈ I, bitLift (r i)

def second {d : ℕ} (I : Finset (Fin d → ZMod 2)) (i j : Fin d) : ZMod 2 :=
  ∑ r ∈ I, r i * r j

def phaseMoment {d : ℕ} (I : Finset (Fin d → ZMod 2)) (a : Fin d → ZMod 2) : ZMod 4 :=
  ∑ r ∈ I, bitLift (∑ i, a i * r i)

/-- The actual parity phase of arbitrary ordinary involution subsets depends only
on the mod-four first moments and mod-two second moments. No dimension bound. -/
theorem phaseMoment_eq {d : ℕ} (I : Finset (Fin d → ZMod 2)) (a : Fin d → ZMod 2) :
    phaseMoment I a =
    (∑ i, bitLift (a i) * first I i) -
      doubleScalar (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin d => i < j),
        a i * a j * second I i j) := by
  classical
  unfold phaseMoment first second
  simp only [xor_mod_four Finset.univ, bitLift_mul, pairs, Finset.sum_sub_distrib,
    ← map_sum]
  congr 1
  · rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  · apply congrArg doubleScalar
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring

/-- A candidate inverse-design condition for phase targets, once a moment
realization has been selected. -/
theorem phase_target_iff {d : ℕ} {K : Type*} (I : Finset (Fin d → ZMod 2))
    (a b : K → Fin d → ZMod 2) (j : K → ZMod 4) :
    (∀ v, j v - (phaseMoment I (b v) - phaseMoment I (a v)) = 2) ↔
    (∀ v, j v -
      ((∑ i, (bitLift (b v i) - bitLift (a v i)) * first I i) -
       doubleScalar (∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
       (b v i * b v k - a v i * a v k) * second I i k)) = 2) := by
  classical
  simp_rw [phaseMoment_eq]
  have H (v : K) :
      (∑ i, bitLift (b v i) * first I i) - (∑ i, bitLift (a v i) * first I i) =
      ∑ i, (bitLift (b v i)-bitLift (a v i)) * first I i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => (sub_mul _ _ _).symm)
  have H' (v : K) :
      (∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
        b v i * b v k * second I i k) -
      (∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
        a v i * a v k * second I i k) =
      ∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
        (b v i * b v k - a v i * a v k) * second I i k := by
    simp_rw [← Finset.sum_sub_distrib, sub_mul]
  have hEq (v : K) :
      j v - (((∑ i, bitLift (b v i) * first I i) -
      doubleScalar (∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
        b v i * b v k * second I i k)) -
      ((∑ i, bitLift (a v i) * first I i) -
      doubleScalar (∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
        a v i * a v k * second I i k))) =
      j v - ((∑ i, (bitLift (b v i) - bitLift (a v i)) * first I i) -
      doubleScalar (∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
        (b v i * b v k - a v i * a v k) * second I i k)) := by
    rw [← H, ← H', map_sub]
    ring
  simp_rw [hEq]

#print axioms xor_mod_four
#print axioms phaseMoment_eq
#print axioms phase_target_iff
end Moment
end NaturalClock
