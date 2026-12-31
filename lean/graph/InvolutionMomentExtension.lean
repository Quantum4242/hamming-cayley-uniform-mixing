import InvolutionMomentLift

/-! Dimension extension of the zero-free ordinary moment-image theorem.
The lower-dimensional full-image hypothesis is explicit; this module proves the
step constructively without enumerating subsets, not the dimension-five base. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock.Moment

def AllMoments (d : ℕ) : Prop :=
  ∀ (L : Fin d → ZMod 4) (B : Fin d → Fin d → ZMod 2),
    ∃ I : Finset (Fin d → ZMod 2), 0 ∉ I ∧
      (∀ i, first I i = L i) ∧ (∀ i j, i < j → second I i j = B i j)

def prepend {d : ℕ} (b : ZMod 2) : (Fin d → ZMod 2) ↪ (Fin (d+1) → ZMod 2) where
  toFun := fun x i => Fin.cases b x i
  inj' := by
    intro x y h
    funext i
    have he := congrFun h i.succ
    simpa using he

theorem prepend_zero {d : ℕ} (b : ZMod 2) (x : Fin d → ZMod 2) :
    prepend b x 0 = b := by
  change Fin.cases b x 0 = b
  simp

theorem prepend_succ {d : ℕ} (b : ZMod 2) (x : Fin d → ZMod 2) (i : Fin d) :
    prepend b x i.succ = x i := by
  change Fin.cases b x i.succ = x i
  simp

theorem prepend_disjoint {d : ℕ} (I J : Finset (Fin d → ZMod 2)) :
    Disjoint (I.map (prepend 0)) (J.map (prepend 1)) := by
  apply Finset.disjoint_left.mpr
  intro r hI hJ
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hI
  obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hJ
  have h := congrFun he 0
  simp [prepend_zero] at h

def mergeLayers {d : ℕ} (I J : Finset (Fin d → ZMod 2)) :
    Finset (Fin (d+1) → ZMod 2) := I.map (prepend 0) ∪ J.map (prepend 1)

theorem mergeLayers_zero_free {d : ℕ} {I J : Finset (Fin d → ZMod 2)}
    (hI : 0 ∉ I) :
    0 ∉ mergeLayers I J := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, ha, he⟩ := Finset.mem_map.mp h
    have hA : a = 0 := by
      funext i
      have hh := congrFun he i.succ
      simpa [prepend_succ] using hh
    exact hI (hA ▸ ha)
  · obtain ⟨b, hb, he⟩ := Finset.mem_map.mp h
    have hh := congrFun he 0
    simp [prepend_zero] at hh

theorem mergeLayers_first_head {d : ℕ} (I J : Finset (Fin d → ZMod 2)) :
    first (mergeLayers I J) 0 = (J.card : ZMod 4) := by
  unfold first mergeLayers
  rw [Finset.sum_union (prepend_disjoint I J), Finset.sum_map, Finset.sum_map]
  simp [prepend_zero, bitLift]

theorem mergeLayers_first_succ {d : ℕ} (I J : Finset (Fin d → ZMod 2)) (i : Fin d) :
    first (mergeLayers I J) i.succ = first I i + first J i := by
  unfold first mergeLayers
  rw [Finset.sum_union (prepend_disjoint I J), Finset.sum_map, Finset.sum_map]
  simp [prepend_succ]

theorem mergeLayers_second_head {d : ℕ} (I J : Finset (Fin d → ZMod 2)) (i : Fin d) :
    second (mergeLayers I J) 0 i.succ = (∑ r ∈ J, r i) := by
  unfold second mergeLayers
  rw [Finset.sum_union (prepend_disjoint I J), Finset.sum_map, Finset.sum_map]
  simp [prepend_zero, prepend_succ]

theorem mergeLayers_second_succ {d : ℕ} (I J : Finset (Fin d → ZMod 2)) (i j : Fin d) :
    second (mergeLayers I J) i.succ j.succ = second I i j + second J i j := by
  unfold second mergeLayers
  rw [Finset.sum_union (prepend_disjoint I J), Finset.sum_map, Finset.sum_map]
  simp [prepend_succ]

/-- A full ordinary subset moment image propagates from dimension d≥4
to d+1. The proof only uses subsets of at most six vertices in the new layer
and subtracts their moments from the target in the old layer. -/
theorem allMoments_succ {d : ℕ} (hd : 4 ≤ d) (H : AllMoments d) : AllMoments (d+1) := by
  intro L B
  have hsize : 8 < Fintype.card (Fin d → ZMod 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    calc
      8 < 2^4 := by decide
      _ ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  have htwo (x : Fin d → ZMod 2) : x+x=0 := by
    funext i
    change x i+x i=0
    generalize x i = y
    fin_cases y <;> decide
  obtain ⟨J, hJ1, hJ2⟩ := subset_card_xor htwo hsize (L 0) (fun i => B 0 i.succ)
  obtain ⟨I, hI0, hI1, hI2⟩ :=
    H (fun i => L i.succ - first J i)
      (fun i j => B i.succ j.succ - second J i j)
  refine ⟨mergeLayers I J, mergeLayers_zero_free hI0, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [mergeLayers_first_head] using hJ1
    · rw [mergeLayers_first_succ, hI1]
      ring
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j _ => ?_) j
      · simp
      · rw [mergeLayers_second_head]
        have h := congrFun hJ2 j
        simpa [Finset.sum_apply] using h
    · refine Fin.cases ?_ (fun j hlt => ?_) j
      · simp
      · rw [mergeLayers_second_succ, hI2 _ _ (by simpa using hlt)]
        ring

/-- Thus only the dimension-five base is needed for all d≥5. -/
theorem allMoments_from_five (H : AllMoments 5) {d : ℕ} (hd : 5 ≤ d) :
    AllMoments d := by
  induction d, hd using Nat.le_induction with
  | base => exact H
  | succ d hd ih => exact allMoments_succ (by omega) ih

#print axioms allMoments_succ
#print axioms allMoments_from_five
end NaturalClock.Moment

namespace NaturalClock.Moment

def phaseLinear {d : ℕ} (L : Fin d → ZMod 4)
    (B : Fin d → Fin d → ZMod 2) (a b : Fin d → ZMod 2) : ZMod 4 :=
  (∑ i, (bitLift (b i) - bitLift (a i)) * L i) -
  doubleScalar (∑ i, ∑ k ∈ Finset.univ.filter (fun k : Fin d => i < k),
    (b i * b k - a i * a k) * B i k)

theorem moment_phaseLinear_congr {d : ℕ} {I : Finset (Fin d → ZMod 2)}
    {L : Fin d → ZMod 4} {B : Fin d → Fin d → ZMod 2}
    (hL : ∀ i, first I i = L i) (hB : ∀ i j, i < j → second I i j = B i j)
    (a b : Fin d → ZMod 2) :
    phaseLinear (first I) (second I) a b = phaseLinear L B a b := by
  unfold phaseLinear
  simp_rw [hL]
  congr 1
  apply congrArg doubleScalar
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro k hk
  rw [hB i k (Finset.mem_filter.mp hk).2]

/-- If all d-dimensional moment syndromes are attainable, the linear phase
conditions are not just necessary, but sufficient to choose ordinary disjoint
involution labels. The full dimension-five base is explicitly not hidden here. -/
theorem inverse_design_iff {d : ℕ} (H : AllMoments d) {K : Type*}
    (a b : K → Fin d → ZMod 2) (j : K → ZMod 4) :
    (∃ I : Finset (Fin d → ZMod 2), 0 ∉ I ∧
      ∀ v, j v - (phaseMoment I (b v) - phaseMoment I (a v)) = 2) ↔
    (∃ (L : Fin d → ZMod 4) (B : Fin d → Fin d → ZMod 2),
      ∀ v, j v - phaseLinear L B (a v) (b v) = 2) := by
  constructor
  · rintro ⟨I,hI,h⟩
    exact ⟨first I, second I, (phase_target_iff I a b j).mp h⟩
  · rintro ⟨L,B,h⟩
    obtain ⟨I,hI,hL,hB⟩ := H L B
    refine ⟨I,hI,(phase_target_iff I a b j).mpr ?_⟩
    intro v
    change j v - phaseLinear (first I) (second I) (a v) (b v)=2
    rw [moment_phaseLinear_congr hL hB, h]

#print axioms moment_phaseLinear_congr
#print axioms inverse_design_iff
end NaturalClock.Moment
