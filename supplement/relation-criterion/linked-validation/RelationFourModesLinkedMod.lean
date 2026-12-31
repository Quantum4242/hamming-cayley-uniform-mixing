module
public import OAI.NumberTheory.Transcendence.Schanuel
public import CyclePilotOpenAISchanuelInterface
public import RelationFourModes

/-! Linked entry point: arithmetic is discharged by the named upstream
checked theorem, not assumed locally. Requires the pinned external closure. -/
noncomputable section
open Set Finset Classical AddMonoidAlgebra UniqueFactorizationMonoid
open scoped BigOperators
namespace RelationDecisionBridge
open RelationKernel CyclePilotSpectralInput CyclePilotSchanuelRank
  CyclePilotPhaseCriterion CyclePilotLaurentTime CyclePilotLaurentShift
  CyclePilotOrdinaryDecision CyclePilotHalfAngle CenteredFaceCore OracleAssembly
  BoundedRows TimeDomain InverseDecisionStep DomainConvexTrace
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

public theorem linked_schanuel_rank : CyclePilotSchanuelRank.SchanuelRank :=
  CyclePilotOpenAISchanuelInterface.rank_of_published
    OAI.NumberTheory.Transcendence.schanuel

public theorem every_cayley_four_modes_linked (C:Finset G) (h0:0∉C) (hs:∀ x∈C,-x∈C)
    (hn:1<Fintype.card G) (zero:Bool) :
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
          phaseMixture C w k.val a=0) :=
  every_cayley_four_modes C h0 hs hn linked_schanuel_rank zero

#print axioms linked_schanuel_rank
#print axioms every_cayley_four_modes_linked
end RelationDecisionBridge
