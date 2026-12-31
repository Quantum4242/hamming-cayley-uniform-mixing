import RelationApproxRandom
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Caratheodory

/-! Compact finite parametrization of the complete phase-mixture hull.
This removes the closure in the arbitrary-precision random-time test. -/
noncomputable section
open Finset Set Classical
open scoped BigOperators
namespace RelationDecisionBridge
open RelationKernel CyclePilotPhaseCriterion
variable {G I:Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype I]

def phaseMixture (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (k:ℕ) (a:stdSimplex ℝ (Fin k) × (Fin k→I→Circle)) : G→ℝ :=
  ∑ j, a.1.val j • centeredFeature C w (a.2 j)

theorem phaseMixture_continuous (C:Finset G)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ) (k:ℕ) :
    Continuous (phaseMixture C w k) := by
  unfold phaseMixture
  apply continuous_finsetSum _
  intro j hj
  exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).smul
    ((feature_continuous C w).comp ((continuous_apply j).comp continuous_snd))

theorem phase_hull_finite_union (C:Finset G)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ) :
    convexHull ℝ (Set.range (centeredFeature C w)) =
      ⋃ k:Fin (Fintype.card G+2),Set.range (phaseMixture C w k.val) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J,hJ,y,p,hy,hind,hp,hm,hs⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let _ : Fintype J := hJ
    have hj : Fintype.card J≤Fintype.card G+1 := hind.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1 |>.trans (by simp))
    let k : Fin (Fintype.card G+2) := ⟨Fintype.card J,by omega⟩
    let e := Fintype.equivFin J
    choose z hz using fun j=>hy ⟨j,rfl⟩
    have hp' : (fun i:Fin k.val=>p (e.symm i))∈stdSimplex ℝ (Fin k.val) := by
      refine ⟨fun i=>(hp (e.symm i)).le,?_⟩
      rw [Fintype.sum_equiv e.symm _ p (fun _=>rfl),hm]
    refine Set.mem_iUnion.mpr ⟨k,⟨(⟨_,hp'⟩,fun i=>z (e.symm i)),?_⟩⟩
    unfold phaseMixture
    change (∑ i:Fin k.val,p (e.symm i) • centeredFeature C w (z (e.symm i)))=x
    simp_rw [hz]
    rw [Fintype.sum_equiv e.symm _ (fun j=>p j • y j) (fun _=>rfl),hs]
  · intro hx
    obtain ⟨k,a,rfl⟩ := Set.mem_iUnion.mp hx
    exact mem_convexHull_of_exists_fintype a.1.val
      (fun j=>centeredFeature C w (a.2 j)) a.1.property.1 a.1.property.2
      (fun j=>⟨a.2 j,rfl⟩) rfl

theorem phase_hull_compact (C:Finset G)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ) :
    IsCompact (convexHull ℝ (Set.range (centeredFeature C w))) := by
  rw [phase_hull_finite_union]
  exact isCompact_iUnion (fun k=>isCompact_range (phaseMixture_continuous C w k.val))

/-- Approximate random-time mixing iff a bounded finite exact mixture on
the phase torus has zero centered feature. The phase times need not
themselves be exactly attainable. -/
theorem approximate_random_finite_phase_iff (C:Finset G) (h0:0∉C)
    (hs:∀ x∈C,-x∈C) (β:I→ℝ) (hβ:LinearIndependent ℚ β)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ)) :
    ApproxRandom C ↔ ∃ k:Fin (Fintype.card G+2),
       ∃ a:stdSimplex ℝ (Fin k.val) × (Fin k.val→I→Circle), phaseMixture C w k.val a=0 := by
  rw [approximate_random_iff C h0 hs β hβ w hw,(phase_hull_compact C w).isClosed.closure_eq,
    phase_hull_finite_union]
  simp only [Set.mem_iUnion,Set.mem_range]

#print axioms phaseMixture_continuous
#print axioms phase_hull_finite_union
#print axioms phase_hull_compact
#print axioms approximate_random_finite_phase_iff
end RelationDecisionBridge
