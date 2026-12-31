import RelationCompactMixture

/-! One graph-derived coordinate system certifies the complete two by two
(single/random time by exact/arbitrarily accurate) mixing framework.
The two exact criteria use the pre-existing QWM-06 arithmetic input;
the approximation criteria are unconditional. -/
noncomputable section
open Set Finset Classical AddMonoidAlgebra UniqueFactorizationMonoid
open scoped BigOperators
namespace RelationDecisionBridge
open RelationKernel CyclePilotSpectralInput CyclePilotSchanuelRank
  CyclePilotPhaseCriterion CyclePilotLaurentTime CyclePilotLaurentShift
  CyclePilotOrdinaryDecision CyclePilotHalfAngle CenteredFaceCore OracleAssembly
  BoundedRows TimeDomain InverseDecisionStep DomainConvexTrace
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem every_cayley_four_modes (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (hn:1<Fintype.card G) (hSC:SchanuelRank) (zero:Bool) :
    ∃ d:ℕ,0<d ∧ ∃ b:Fin d→CyclePilotSpectralInput.RA,
    ∃ w:∀ i:OrbitIdx C,ZMod (orbitOrders C i)→Fin d→ℤ,
      LinearIndependent ℚ (fun j=>(b j:ℝ)) ∧
      (∀ i k,gapLambda (orbitOrders C) (orbitSteps C) i k=
          (gapFreq (fun j=>(b j:ℝ)) (w i k):ℂ)) ∧
      (∃ sh:Fin d→ℤ,∃ r:MvPolynomial (Fin d) CyclePilotSpectralInput.CA,
        collisionLaurent (orbitOrders C) (orbitMap C) w w * single sh 1=toLaurent r ∧
        ((∃ t:ℝ,0<t ∧ ∀ x y:G, ‖CyclePilotMatrix.evolution
          ((SimpleGraph.addCayley (↑C:Set G)).adjMatrix ℂ) t x y‖^2 =
          1/(Fintype.card G:ℝ)) ↔ ∃ f∈factors r,OrdinaryTest (fun _:Unit=>r) f)) ∧
      (∃ Q:List (G→CyclePilotSpectralInput.RA)→Set (Fin d→Circle),
        (∀ rows,RootDescription conjCA (rowTargets (centeredLaurent C w) rows)
          (freqCA b) (Q rows)) ∧
        ∃ ans:Bool,∃ k:ℕ,k≤Fintype.card G ∧
          Trace (fun rows=>sectionSet ((centeredFeature C w ∘ squarePhase) ''
            augmentZero (Q rows) (centeredFeature C w) (rowSlice rows) zero)
              (rowSlice rows)) [] ans k ∧
          (∀ neg,ans=true ↔ CayleyOrdinaryLaw C neg zero)) ∧
      (ApproxInstant C ↔ ∃ z:Fin d→Circle,
        eval z (collisionLaurent (orbitOrders C) (orbitMap C) w w)=0) ∧
      (ApproxRandom C ↔ ∃ k:Fin (Fintype.card G+2),
        ∃ a:stdSimplex ℝ (Fin k.val) × (Fin k.val→Fin d→Circle),
          phaseMixture C w k.val a=0) := by
  obtain ⟨d,hd,b,w,hb,hw,sh,r,hr,hi⟩ := every_cayley_ordinary_test C h0 hs hSC hn
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let β := fun j=>(b j:ℝ)
  obtain ⟨Q,hQ,ans,k,hk,tr,ha⟩ := algebraic_domain_trace hSC β hb
    (fun i=>realCA (b i)*imaginaryCA) (fun _=>rfl) (freqCA b) (freqCA_eq b)
    (centeredFeature C w) (feature_continuous C w) (centeredLaurent C w)
    (feature_coe C w) zero
  exact ⟨d,hd,b,w,hb,hw,⟨sh,r,hr,hi⟩,⟨Q,hQ,ans,k,hk,tr,fun neg=>(ha neg).trans
    (cayley_borel_hull C h0 hs β w hw neg zero).symm⟩,
    approximate_instant_iff C h0 hs β hb w hw,
    approximate_random_finite_phase_iff C h0 hs β hb w hw⟩

#print axioms every_cayley_four_modes
end RelationDecisionBridge
