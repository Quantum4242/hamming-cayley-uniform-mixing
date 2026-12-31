import RelationLaurentPhysical

/-! Algebraic pointwise observables for supporting-face recursion, and
the exact weighted two-clock certificate for finite observation laws. -/
noncomputable section
open Finset Classical Complex
open scoped BigOperators
namespace RelationKernel
open RelationLaurentEval
variable {G ν I:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
variable [Fintype ν] [Fintype I]

theorem cayley_laurent_prob (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:ν→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (t:ℝ) (g:G) :
    eval (timePhase β t) (probLaurent (orbitOrders C) (orbitMap C) w g) =
    (cayleyProb C t g:ℂ) := by
  rw [eval_probLaurent,torusAmp_time _ _ _ _ hw]
  have he : localAmp (orbitOrders C) (orbitSteps C) t =
      fun i x=>anchorPhase (orbitOrders C) (orbitSteps C) t i *
        gapAmp (orbitOrders C) (orbitSteps C) t i x := by
    funext i x; exact localAmp_gap _ _ _ _ _
  have hp := quotient_prob (orbitOrders C) (orbitMap C) (orbitSteps C)
    (orbitSteps_zero C h0) (orbitMap_inj C) t g
  rw [he,prob_scaled _ _ _ (anchorPhase_unit _ _ t),orbit_target_eq C hs,
    ← NaturalClock.ordinary_cayley_adj C h0 hs] at hp
  exact congrArg Complex.ofReal hp

def centeredLaurent (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (g:G) : RelLaurent (ν→ℤ) :=
  probLaurent (orbitOrders C) (orbitMap C) w g -
    AddMonoidAlgebra.single 0 (1/(Fintype.card G:RelationKernel.CA))

theorem centeredLaurent_eval (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (z:ν→Circle) (g:G) :
    eval z (centeredLaurent C w g)=
    ((prob (orbitMap C) (torusAmp (orbitOrders C) w z) g - 1/(Fintype.card G:ℝ)):ℂ) := by
  rw [centeredLaurent,map_sub,eval_probLaurent,eval_single,wordPhase_zero,Circle.coe_one,mul_one]
  push_cast
  rfl

theorem centeredLaurent_actual (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:ν→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (t:ℝ) (g:G) :
    eval (timePhase β t) (centeredLaurent C w g) =
      ((cayleyProb C t g - 1/(Fintype.card G:ℝ)):ℂ) := by
  rw [centeredLaurent,map_sub,cayley_laurent_prob C h0 hs β w hw,
    eval_single,wordPhase_zero,Circle.coe_one,mul_one]
  push_cast
  rfl

theorem cayley_laurent_finite_law (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:ν→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (t:I→ℝ) (p:I→ℝ) (hp:∑ i,p i=1) :
    (∑ i,∑ j,(p i:ℂ)*(p j:ℂ) *
      eval (Sum.elim (timePhase β (t i)) (timePhase β (t j)))
        (jointLaurent (orbitOrders C) (orbitMap C) w))=0 ↔
    ∀ x y:G, ∑ i,p i*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) (t i) x y‖^2 =
    1/(Fintype.card G:ℝ) := by
  simp_rw [cayley_laurent_two_time C h0 hs β w hw,← every_cayley_joint_Gram C h0 hs]
  exact every_cayley_finite_law C h0 hs t p hp

theorem cayley_laurent_nonzero (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:ν→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (hn:1<Fintype.card G) :
    collisionLaurent (orbitOrders C) (orbitMap C) w w ≠ 0 := by
  intro h
  have hmix := (cayley_laurent_at_time C h0 hs β w hw 0).mp (by rw [h,map_zero])
  have he := hmix 0 0
  simp [CyclePilotMatrix.evolution] at he
  omega

theorem eval_continuous (P:RelLaurent (ν→ℤ)) :
    Continuous (fun z:ν→Circle => eval z P) := by
  simp_rw [eval_sum]
  apply continuous_finsetSum _
  intro a ha
  apply Continuous.const_mul
  have h : Continuous (fun z:ν→Circle=>wordPhase z a) := by
    unfold wordPhase
    apply continuous_finsetProd _
    intro i hi
    exact (continuous_apply i).zpow (a i)
  exact (show Continuous (fun c:Circle=>(c:ℂ)) from continuous_subtype_val).comp h

theorem centered_feature_continuous (C:Finset G)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→ν→ℤ) :
    Continuous (fun z:ν→Circle => fun g:G =>
      prob (orbitMap C) (torusAmp (orbitOrders C) w z) g - 1/(Fintype.card G:ℝ)) := by
  apply continuous_pi
  intro g
  have h := Complex.continuous_re.comp (eval_continuous (centeredLaurent C w g))
  have he : (fun z:ν→Circle => (eval z (centeredLaurent C w g)).re) =
      (fun z:ν→Circle => prob (orbitMap C) (torusAmp (orbitOrders C) w z) g - 1/(Fintype.card G:ℝ)) := by
    funext z
    rw [centeredLaurent_eval]
    norm_cast
  exact he ▸ h

#print axioms eval_continuous
#print axioms centered_feature_continuous
#print axioms cayley_laurent_prob
#print axioms centeredLaurent_eval
#print axioms centeredLaurent_actual
#print axioms cayley_laurent_finite_law
#print axioms cayley_laurent_nonzero
end RelationKernel
