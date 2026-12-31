import RelationLaurentReadout
import CyclePilotOrdinaryDecision
import FiniteRootClosure

/-! Direct adapter to the earlier QWM-06 v1.0.0 decision theorem.
The old algebraic factor proof is imported, not reproved. The actual
Cayley graph polynomial is computed by the new local relation contraction.
Only the existing arithmetic premise is explicit here. -/
noncomputable section
open Finset Classical AddMonoidAlgebra UniqueFactorizationMonoid
open scoped BigOperators
namespace RelationDecisionBridge
open RelationKernel
open CyclePilotSpectralInput CyclePilotLaurentShift CyclePilotLaurentTime
  CyclePilotCharacterWindow CyclePilotPhaseCriterion CyclePilotOrdinaryDecision
  CyclePilotSchanuelRank CyclePilotLaurentCommonFactors
variable {G I : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype I]

/-- The two separately certified APIs agree on the *same* group algebra,
and use the same torus coordinates. -/
theorem eval_compat (z : I→Circle) (p : RelLaurent (I→ℤ)) :
    CyclePilotLaurentTime.eval z p = RelationLaurentEval.eval z p := by
  rfl

theorem timePhase_compat (β:I→ℝ) (t:ℝ) :
    CyclePilotPhaseCriterion.timePhase β t = RelationLaurentEval.timePhase β t := rfl

theorem freq_compat (β:I→ℝ) (w:I→ℤ) :
    CyclePilotCharacterWindow.freq β w = gapFreq β w := rfl

variable (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)

include h0 hs

/-- Positive physical time; finite factor and sign certificate has
no quantified observation time. The singleton case is trivial. -/
theorem every_cayley_ordinary_test (hSC:SchanuelRank) (hn:1<Fintype.card G) :
    ∃ d:ℕ, 0<d ∧ ∃ b:Fin d→CyclePilotSpectralInput.RA,
    ∃ w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→Fin d→ℤ,
      LinearIndependent ℚ (fun i=>(b i:ℝ)) ∧
      (∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=
        (gapFreq (fun j=>(b j:ℝ)) (w i k):ℂ)) ∧
      ∃ sh:Fin d→ℤ, ∃ r:MvPolynomial (Fin d) CyclePilotSpectralInput.CA,
        collisionLaurent (orbitOrders C) (orbitMap C) w w * single sh 1 = toLaurent r ∧
        ((∃ t:ℝ,0<t ∧ ∀ x y:G, ‖CyclePilotMatrix.evolution
          ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 =
          1/(Fintype.card G:ℝ)) ↔ ∃ f∈factors r, OrdinaryTest (fun _:Unit=>r) f) := by
  obtain ⟨d,hd,b,w,hb,hw⟩ := local_gap_coordinates (orbitOrders C) (orbitSteps C)
    (orbitSteps_symm C)
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let β := fun i=>(b i:ℝ)
  let target := fun _:Unit=>collisionLaurent (orbitOrders C) (orbitMap C) w w
  have hne : target () ≠ 0 := cayley_laurent_nonzero C h0 hs β w hw hn
  obtain ⟨sh,r,hshift⟩ := shift_to_ordinary (target ())
  have hiff := ordinary_test_iff hSC β hb (fun i=>realCA (b i)*imaginaryCA)
    (fun _=>rfl) (freqCA b) (freqCA_eq b) target () hne
    (fun _=>sh) (fun _=>r) (fun _=>hshift)
  refine ⟨d,hd,b,w,hb,hw,sh,r,hshift,?_⟩
  rw [← hiff]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  have he : targetZero target (timePhase β t) ↔
      eval (timePhase β t) (target ())=0 := by
    constructor
    · exact fun h=>h ()
    · intro h s; cases s; exact h
  rw [he,eval_compat,timePhase_compat]
  exact (cayley_laurent_at_time C h0 hs β w hw t).symm

#print axioms eval_compat
#print axioms timePhase_compat
#print axioms freq_compat
#print axioms every_cayley_ordinary_test
end RelationDecisionBridge
