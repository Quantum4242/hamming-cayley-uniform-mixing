import RelationRandomDecision

/-! Arbitrarily accurate finite random-time laws have the same torus
closed-hull criterion. This explicitly identifies the operational
approximation notion, rather than just a symbolic closure equality. -/
noncomputable section
open Set Finset Classical
open scoped BigOperators
namespace RelationDecisionBridge
open RelationKernel CyclePilotPhaseCriterion
variable {G I:Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype I]

def ApproxRandom (C:Finset G) : Prop :=
  ∀ ε:ℝ,0<ε→∃ (J:Type) (_:Fintype J) (t p:J→ℝ),
    (∀ j,0<t j) ∧ (∀ j,0≤p j) ∧ (∑ j,p j)=1 ∧
    ∀ x y:G, |(∑ j,p j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) (t j) x y‖^2)-
      1/(Fintype.card G:ℝ)|<ε

theorem feature_weighted {J:Type} [Fintype J] (C:Finset G) (h0:0∉C)
    (hs:∀ x∈C,-x∈C) (β:I→ℝ)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (t p:J→ℝ) (hp:∑ j,p j=1) (x y:G) :
    (∑ j,p j • centeredFeature C w (timePhase β (t j))) (y-x) =
      (∑ j,p j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) (t j) x y‖^2)-
      1/(Fintype.card G:ℝ) := by
  rw [Finset.sum_apply]
  simp_rw [Pi.smul_apply,smul_eq_mul,feature_time C h0 hs β w hw,
    mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul,cayleyProb,
    ← NaturalClock.ordinary_translation C h0 hs]

theorem approximate_random_iff (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:I→ℝ) (hβ:LinearIndependent ℚ β)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ)) :
    ApproxRandom C ↔
      (0:G→ℝ)∈closure (convexHull ℝ (Set.range (centeredFeature C w))) := by
  classical
  rw [← approx_random_closed_hull C w β hβ 0 le_rfl]
  let A := (centeredFeature C w ∘ timePhase β) '' Ioi (0:ℝ)
  change ApproxRandom C ↔ (0:G→ℝ)∈closure (convexHull ℝ A)
  constructor
  · intro h
    apply Metric.mem_closure_iff.mpr
    intro ε he
    obtain ⟨J,hJ,t,p,ht,hp,hm,hh⟩ := h ε he
    let _ : Fintype J := hJ
    let v := ∑ j,p j • centeredFeature C w (timePhase β (t j))
    have hv : v∈convexHull ℝ A := by
      refine mem_convexHull_of_exists_fintype p (fun j=>centeredFeature C w (timePhase β (t j)))
        hp hm (fun j=>⟨t j,ht j,rfl⟩) rfl
    refine ⟨v,hv,?_⟩
    rw [dist_pi_lt_iff he]
    intro g
    -- Use the un-simplified equality at 0,g to avoid changing the group coordinate.
    have H' := feature_weighted C h0 hs β w hw t p hm 0 g
    rw [sub_zero] at H'
    change v g = _ at H'
    simpa [Real.dist_eq,H',abs_sub_comm] using hh 0 g
  · intro h ε he
    obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp h ε he
    obtain ⟨J,hJ,y,p,hy,_,hp,hm,hv'⟩ := eq_pos_convex_span_of_mem_convexHull hv
    let _ : Fintype J := hJ
    choose t ht hty using fun j=>hy ⟨j,rfl⟩
    have hf (j:J) : centeredFeature C w (timePhase β (t j)) = y j := hty j
    have H : (∑ j,p j • centeredFeature C w (timePhase β (t j)))=v := by
      simpa only [hf] using hv'
    refine ⟨J,hJ,t,p,ht,fun j=>(hp j).le,hm,?_⟩
    intro x g
    have hread := feature_weighted C h0 hs β w hw t p hm x g
    rw [H] at hread
    have hdist := (dist_pi_lt_iff he).mp hd (g-x)
    simpa [Real.dist_eq,hread,abs_sub_comm] using hdist

#print axioms feature_weighted
#print axioms approximate_random_iff
end RelationDecisionBridge
