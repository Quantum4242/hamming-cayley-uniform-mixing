import RelationDecisionBridge
import RelationTorusFourier
import CyclePilotOrbitClosure
import Mathlib.Analysis.Convex.Topology

/-! The same algebraic feature map also handles arbitrary-precision
instantaneous and randomized mixing. Use QWM-06's already proved dense
positive-orbit closure; no transcendence input is needed here. -/
noncomputable section
open Finset Classical Set
open scoped BigOperators
namespace RelationDecisionBridge
open RelationKernel CyclePilotLaurentTime CyclePilotPhaseCriterion
  CyclePilotOrbitClosure CyclePilotApproxCriterion
variable {G I:Type} [Fintype G] [DecidableEq G] [AddCommGroup G] [Fintype I]

def centeredFeature (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (z:I→Circle) (g:G) : ℝ :=
  prob (orbitMap C) (torusAmp (orbitOrders C) w z) g-1/(Fintype.card G:ℝ)

theorem feature_coe (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (z:I→Circle) (g:G) :
    eval z (centeredLaurent C w g)=(centeredFeature C w z g:ℂ) := by
  rw [eval_compat,centeredLaurent_eval]
  simp [centeredFeature]

theorem feature_continuous (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ) :
    Continuous (centeredFeature C w) := centered_feature_continuous C w

theorem feature_time (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:I→ℝ) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ))
    (t:ℝ) (g:G) :
    centeredFeature C w (timePhase β t) g=cayleyProb C t g-1/(Fintype.card G:ℝ) := by
  apply Complex.ofReal_injective
  rw [← feature_coe,eval_compat,timePhase_compat,centeredLaurent_actual C h0 hs β w hw]
  push_cast
  rfl

theorem phase_all_legal (β:I→ℝ) (hβ:LinearIndependent ℚ β) (z:I→Circle) : legal β z := by
  intro a ha
  have h : CyclePilotCharacterWindow.freq β a =
      CyclePilotCharacterWindow.freq β 0 := by
    simpa [CyclePilotCharacterWindow.freq] using ha
  have hz := freq_injective β hβ h
  simp [hz]

theorem full_torus_closure (β:I→ℝ) (hβ:LinearIndependent ℚ β) (B:ℝ) (hB:0≤B) :
    closure ((timePhase β) '' Ioi B)=Set.univ := by
  rw [legal_phase_closure β B hB]
  ext z
  simp [relationSpace,phase_all_legal β hβ]

theorem feature_uniform (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (z:I→Circle) :
    eval z (collisionLaurent (orbitOrders C) (orbitMap C) w w)=0 ↔
      centeredFeature C w z=0 := by
  rw [eval_compat,torus_collision_uniform_iff]
  constructor
  · intro h
    funext g
    exact sub_eq_zero.mpr (h g)
  · intro h g
    exact sub_eq_zero.mp (congrFun h g)

def ApproxInstant (C:Finset G) : Prop :=
  ∀ ε:ℝ,0<ε → ∃ t:ℝ,0<t ∧ ∀ x y:G,
    |‖CyclePilotMatrix.evolution ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2
      -1/(Fintype.card G:ℝ)|<ε

theorem approximate_instant_iff (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (β:I→ℝ) (hβ:LinearIndependent ℚ β)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (hw:∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=(gapFreq β (w i k):ℂ)) :
    ApproxInstant C ↔ ∃ z:I→Circle,
      eval z (collisionLaurent (orbitOrders C) (orbitMap C) w w)=0 := by
  classical
  let F := centeredFeature C w
  have hF : Continuous F := feature_continuous C w
  have hcl : IsClosed (Set.range F) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hF).isClosed
  constructor
  · intro h
    have hm : (0:G→ℝ) ∈ closure (Set.range F) := by
      apply Metric.mem_closure_iff.mpr
      intro ε he
      obtain ⟨t,ht,hh⟩ := h ε he
      refine ⟨F (timePhase β t),Set.mem_range_self _,?_⟩
      rw [dist_pi_lt_iff he]
      intro g
      simpa [F,feature_time C h0 hs β w hw,Real.dist_eq,cayleyProb,abs_sub_comm] using hh 0 g
    rw [hcl.closure_eq] at hm
    obtain ⟨z,hz⟩ := hm
    exact ⟨z,(feature_uniform C w z).mpr hz⟩
  · rintro ⟨z,hz⟩ ε he
    have hFz : F z=0 := (feature_uniform C w z).mp hz
    have hm : z∈closure ((timePhase β) '' Ioi (0:ℝ)) := by
      rw [full_torus_closure β hβ 0 le_rfl]; trivial
    obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp hF.continuousAt ε he
    obtain ⟨z',⟨t,ht,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hm δ hδ
    have hh := hcont (by simpa [dist_comm] using hd)
    rw [hFz] at hh
    refine ⟨t,ht,?_⟩
    intro x y
    have hg := (dist_pi_lt_iff he).mp hh (y-x)
    have hread : ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 =
      cayleyProb C t (y-x) := congrArg (fun z:ℂ=>‖z‖^2)
      (NaturalClock.ordinary_translation C h0 hs t x y)
    rw [hread]
    simpa [F,feature_time C h0 hs β w hw,Real.dist_eq] using hg

/-- Positive actual-time features are dense in the full torus image.
This is also the common input for the approximate randomized hull. -/
theorem feature_orbit_closure (C:Finset G) (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (β:I→ℝ) (hβ:LinearIndependent ℚ β) (B:ℝ) (hB:0≤B) :
    closure ((centeredFeature C w ∘ timePhase β) '' Ioi B)=Set.range (centeredFeature C w) := by
  let F := centeredFeature C w
  have hF:Continuous F := feature_continuous C w
  have hclosed : IsClosed (Set.range F) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image hF).isClosed
  change closure ((fun t=>F (timePhase β t)) '' Ioi B)=Set.range F
  rw [← Set.image_image F (timePhase β)]
  apply le_antisymm (closure_minimal (Set.image_subset_range _ _) hclosed)
  rw [← Set.image_univ,← full_torus_closure β hβ B hB]
  exact image_closure_subset_closure_image hF

theorem approx_random_closed_hull (C:Finset G)
    (w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→I→ℤ)
    (β:I→ℝ) (hβ:LinearIndependent ℚ β) (B:ℝ) (hB:0≤B) :
    closure (convexHull ℝ ((centeredFeature C w ∘ timePhase β) '' Ioi B)) =
      closure (convexHull ℝ (Set.range (centeredFeature C w))) := by
  let A := (centeredFeature C w ∘ timePhase β) '' Ioi B
  let P := Set.range (centeredFeature C w)
  have he : closure A=P := feature_orbit_closure C w β hβ B hB
  change closure (convexHull ℝ A)=closure (convexHull ℝ P)
  apply le_antisymm
  · apply closure_mono
    apply convexHull_mono
    rw [← he]
    exact subset_closure
  · apply closure_minimal _ isClosed_closure
    apply convexHull_min (𝕜:=ℝ) _ ((convex_convexHull ℝ A).closure)
    rw [← he]
    exact closure_mono (subset_convexHull ℝ A)

#print axioms phase_all_legal
#print axioms full_torus_closure
#print axioms feature_uniform
#print axioms approximate_instant_iff
#print axioms feature_orbit_closure
#print axioms approx_random_closed_hull
end RelationDecisionBridge
