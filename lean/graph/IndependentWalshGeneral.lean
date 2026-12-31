import IndependentWalshBasisTransport
import IndependentWalshFourModes
import IndependentWalshFastest

/-! Final arbitrary-basis formulation: the four mixing notions, dyadic
classification and sharp fastest-time bound, all for actual ordinary Cayley
graphs. The coordinate change is itself a certified group automorphism. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge MeasureTheory
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh
open SwitchCorrelation RelationKernel RelationDecisionBridge
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem addEquiv_approx_instant (S:Finset G) (e:G≃+G) (h0:0∉S) (hs:∀ x∈S,-x∈S):
    ApproxInstant S↔ApproxInstant (S.image e) := by
  constructor
  · intro h ε hε
    obtain ⟨t,ht,hu⟩:=h ε hε
    refine ⟨t,ht,?_⟩
    intro x y
    have hh:=hu (e.symm x) (e.symm y)
    rw [addEquiv_evolution S e h0 hs,e.apply_symm_apply,e.apply_symm_apply] at hh
    exact hh
  · intro h ε hε
    obtain ⟨t,ht,hu⟩:=h ε hε
    refine ⟨t,ht,?_⟩
    intro x y
    rw [addEquiv_evolution S e h0 hs]
    exact hu _ _

theorem addEquiv_approx_random (S:Finset G) (e:G≃+G) (h0:0∉S) (hs:∀ x∈S,-x∈S):
    ApproxRandom S↔ApproxRandom (S.image e) := by
  constructor
  · intro h ε hε
    obtain ⟨J,hJ,t,w,ht,hw,hm,hu⟩:=h ε hε
    let _ : Fintype J:=hJ
    refine ⟨J,hJ,t,w,ht,hw,hm,?_⟩
    intro x y
    have hh:=hu (e.symm x) (e.symm y)
    simp_rw [addEquiv_evolution S e h0 hs,e.apply_symm_apply] at hh
    exact hh
  · intro h ε hε
    obtain ⟨J,hJ,t,w,ht,hw,hm,hu⟩:=h ε hε
    let _ : Fintype J:=hJ
    refine ⟨J,hJ,t,w,ht,hw,hm,?_⟩
    intro x y
    simp_rw [addEquiv_evolution S e h0 hs]
    exact hu _ _

theorem addEquiv_ordinaryLaw (S:Finset G) (e:G≃+G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (neg zero:Bool): CayleyOrdinaryLaw S neg zero ↔ CayleyOrdinaryLaw (S.image e) neg zero := by
  constructor
  · rintro ⟨μ,hμ,hdom,hu⟩
    refine ⟨μ,hμ,hdom,?_⟩
    intro x y
    have hh:=hu (e.symm x) (e.symm y)
    simp_rw [addEquiv_evolution S e h0 hs,e.apply_symm_apply] at hh
    exact hh
  · rintro ⟨μ,hμ,hdom,hu⟩
    refine ⟨μ,hμ,hdom,?_⟩
    intro x y
    simp_rw [addEquiv_evolution S e h0 hs]
    exact hu _ _

variable {d k:ℕ}

theorem arbitrary_basis_borel_lock (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (hBasis:independentDirections S E)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ g:M4 d k,(∫ t,cayleyProb S t g ∂μ)=1/(Fintype.card (M4 d k):ℝ)):
    ∀ᵐ t ∂μ,allAxisClocks (pairReps (basisNormalized S E)) t := by
  have h' := (addEquiv_borel_uniform S (mixedBasisLift E).symm h0 hs μ).mp h
  let S':=basisNormalized S E
  have hs':∀ x∈S',-x∈S' := image_symm S (mixedBasisLift E).symm hs
  have hC:=connections_eq S' hs'
  have hh:=axis_borel_lock (pairReps S') (involReps S') (pair_disjoint S') (invol_disjoint S')
    (normalized_pairRep_axis S E hBasis)
    (by rw [hC]; exact image_nonzero S (mixedBasisLift E).symm h0)
    (by rw [hC]; exact hs') μ
  rw [hC] at hh
  exact hh h'

theorem arbitrary_basis_fastest_bound (S:Finset (M4 d 0)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (hBasis:independentDirections S E)
    (hne:(pairReps (basisNormalized S E)).Nonempty) (t:ℝ) (ht:0<t)
    (hu:∀ x y:M4 d 0,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d 0))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d 0):ℝ)⁻¹):
    Real.pi/(4*(2:ℝ)^((d-3)/2))≤t := by
  obtain ⟨s₀,hs₀⟩:=hne
  obtain ⟨i,hi⟩:=normalized_pairRep_axis S E hBasis s₀ hs₀
  exact fastest_clock_bound _ (pair_disjoint _) i s₀ hs₀ hi t ht
    ((arbitrary_basis_pure_ium S h0 hs E hBasis t).mp hu)

theorem arbitrary_basis_four_modes (S:Finset (M4 d 0)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (hBasis:independentDirections S E)
    (hne:(pairReps (basisNormalized S E)).Nonempty):
    let compatible := axisCompatible (pairReps (basisNormalized S E))
    ((∃ t:ℝ,0<t ∧ ∀ x y:M4 d 0,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d 0))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d 0):ℝ)⁻¹) ↔ compatible) ∧
    (CayleyOrdinaryLaw S false false ↔ compatible) ∧
    (ApproxInstant S ↔ compatible) ∧ (ApproxRandom S ↔ compatible) := by
  dsimp only
  let S':=basisNormalized S E
  let P:=pairReps S'
  let I:=involReps S'
  obtain ⟨s₀,hs₀⟩:=hne
  obtain ⟨i,hi⟩:=normalized_pairRep_axis S E hBasis s₀ hs₀
  have hs':∀ x∈S',-x∈S' := image_symm S (mixedBasisLift E).symm hs
  have hC:connections P I=S' := connections_eq S' hs'
  have hh:=pure_axis_four_modes P I (pair_disjoint S') (invol_disjoint S')
    (normalized_pairRep_axis S E hBasis)
    (by rw [hC]; exact image_nonzero S (mixedBasisLift E).symm h0)
    (by rw [hC]; exact hs') i s₀ hs₀ hi
  rw [hC] at hh
  simp_rw [addEquiv_ium S (mixedBasisLift E).symm h0 hs,
    addEquiv_ordinaryLaw S (mixedBasisLift E).symm h0 hs,
    addEquiv_approx_instant S (mixedBasisLift E).symm h0 hs,
    addEquiv_approx_random S (mixedBasisLift E).symm h0 hs]
  exact hh

#print axioms addEquiv_approx_instant
#print axioms addEquiv_approx_random
#print axioms addEquiv_ordinaryLaw
#print axioms arbitrary_basis_borel_lock
#print axioms arbitrary_basis_fastest_bound
#print axioms arbitrary_basis_four_modes
end NaturalClock.IndependentWalsh
