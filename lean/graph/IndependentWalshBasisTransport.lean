import IndependentWalshBasisLift

/-! Transfer from arbitrary binary bases of parity directions to coordinate-axis
normal form, preserving actual propagator matrix entries and probabilities. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Operator
namespace NaturalClock.IndependentWalsh
open RelationKernel SwitchCorrelation
variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem image_nonzero (S:Finset G) (e:G≃+G) (h0:0∉S):0∉S.image e := by
  intro h
  obtain ⟨x,hx,he⟩:=Finset.mem_image.mp h
  have hx0:x=0:=e.injective (he.trans (map_zero e).symm)
  exact h0 (hx0 ▸ hx)

theorem image_symm (S:Finset G) (e:G≃+G) (hs:∀ x∈S,-x∈S):
    ∀ x∈S.image e,-x∈S.image e := by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨-y,hs y hy,map_neg e y⟩

theorem addEquiv_reindex_adj (S:Finset G) (e:G≃+G):
    (Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv) (CayleyPhysical.adj S) =
      CayleyPhysical.adj (S.image e) := by
  ext i j
  change CayleyPhysical.adj S (e.symm i) (e.symm j)=CayleyPhysical.adj (S.image e) i j
  unfold CayleyPhysical.adj
  have he : e.symm j-e.symm i∈S ↔ j-i∈S.image e := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨_,h,by rw [map_sub,e.apply_symm_apply,e.apply_symm_apply]⟩
    · intro h
      obtain ⟨s,hs,he⟩:=Finset.mem_image.mp h
      have h' : s=e.symm j-e.symm i := by
        apply e.injective
        rw [map_sub,e.apply_symm_apply,e.apply_symm_apply]
        exact he
      exact h' ▸ hs
  simp [he]

theorem addEquiv_evolution (S:Finset G) (e:G≃+G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (x y:G):
    CyclePilotMatrix.evolution ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) t x y =
    CyclePilotMatrix.evolution ((SimpleGraph.addCayley (↑(S.image e):Set G)).adjMatrix ℂ) t (e x) (e y) := by
  rw [ordinary_cayley_adj S h0 hs,ordinary_cayley_adj _ (image_nonzero S e h0) (image_symm S e hs)]
  let R := Matrix.reindexAlgEquiv ℂ ℂ e.toEquiv
  have hRc : Continuous R := by
    change Continuous (fun M:Matrix G G ℂ=>M.submatrix e.symm e.symm)
    exact continuous_id.matrix_submatrix _ _
  unfold CyclePilotMatrix.evolution
  have h:=NormedSpace.map_exp R hRc ((Complex.I*(t:ℂ)) • CayleyPhysical.adj S)
  rw [map_smul,show R (CayleyPhysical.adj S)=_ from addEquiv_reindex_adj S e] at h
  have hh:=congrArg (fun M:Matrix G G ℂ=>M (e x) (e y)) h
  change NormedSpace.exp ((Complex.I*(t:ℂ)) • CayleyPhysical.adj S)
    (e.symm (e x)) (e.symm (e y)) = _ at hh
  rw [e.symm_apply_apply,e.symm_apply_apply] at hh
  exact hh

theorem addEquiv_ium (S:Finset G) (e:G≃+G) (h0:0∉S) (hs:∀ x∈S,-x∈S) (t:ℝ):
    (∀ x y:G, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set G)).adjMatrix ℂ) t x y‖^2=(Fintype.card G:ℝ)⁻¹) ↔
    (∀ x y:G, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(S.image e):Set G)).adjMatrix ℂ) t x y‖^2=(Fintype.card G:ℝ)⁻¹) := by
  constructor
  · intro h x y
    have hh:=h (e.symm x) (e.symm y)
    rw [addEquiv_evolution S e h0 hs,e.apply_symm_apply,e.apply_symm_apply] at hh
    exact hh
  · intro h x y
    rw [addEquiv_evolution S e h0 hs]
    exact h _ _

theorem addEquiv_prob (S:Finset G) (e:G≃+G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (t:ℝ) (g:G):cayleyProb S t g=cayleyProb (S.image e) t (e g) := by
  unfold cayleyProb
  rw [addEquiv_evolution S e h0 hs,map_zero]

theorem addEquiv_borel_uniform (S:Finset G) (e:G≃+G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (μ:Measure ℝ) :
    (∀ g:G,(∫ t,cayleyProb S t g ∂μ)=1/(Fintype.card G:ℝ)) ↔
    (∀ g:G,(∫ t,cayleyProb (S.image e) t g ∂μ)=1/(Fintype.card G:ℝ)) := by
  constructor
  · intro h g
    have hh:=h (e.symm g)
    simp_rw [addEquiv_prob S e h0 hs,e.apply_symm_apply] at hh
    exact hh
  · intro h g
    simp_rw [addEquiv_prob S e h0 hs]
    exact h _

variable {d k:ℕ}

def basisNormalized (S:Finset (M4 d k)) (E:V 2 d ≃ₗ[ZMod 2] V 2 d):Finset (M4 d k) :=
  S.image (mixedBasisLift E).symm

def independentDirections (S:Finset (M4 d k)) (E:V 2 d ≃ₗ[ZMod 2] V 2 d):Prop :=
  ∀ x∈S,low x.1≠0→∃ i:Fin d,low x.1=E (ebit i)

theorem pairRep_nonzero_low (S:Finset (M4 d k)) (x:M4 d k)
    (hx:x∈pairReps S):low x.1≠0 := by
  intro h
  have h1:x.1+x.1=0:=by rw [←double_low,h,map_zero]
  have h2:x.2+x.2=0:=by
    funext i; change x.2 i+x.2 i=0; generalize x.2 i=y; fin_cases y <;> rfl
  have hsum:x+x=0:=Prod.ext h1 h2
  have he : x= -x:=eq_neg_of_add_eq_zero_left hsum
  have hh: Fintype.equivFin (M4 d k) x<Fintype.equivFin (M4 d k) (-x) :=
    (Finset.mem_filter.mp hx).2
  rw [←he] at hh
  exact lt_irrefl _ hh

theorem normalized_pairRep_axis (S:Finset (M4 d k)) (E:V 2 d ≃ₗ[ZMod 2] V 2 d)
    (hBasis:independentDirections S E) :
    ∀ s∈pairReps (basisNormalized S E),∃ i:Fin d,low s.1=ebit i := by
  intro s hs
  have hne:=pairRep_nonzero_low _ _ hs
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hs).1
  have hlow := low_mixedBasisLift_symm E x
  have hxne : low x.1≠0 := by
    intro hz
    rw [hlow,hz,map_zero] at hne
    exact hne rfl
  obtain ⟨i,hi⟩:=hBasis x hx hxne
  exact ⟨i,by rw [hlow,hi,LinearEquiv.symm_apply_apply]⟩

theorem arbitrary_basis_ium (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (hBasis:independentDirections S E) (t:ℝ):
    (∀ x y:M4 d k, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
    allAxisClocks (pairReps (basisNormalized S E)) t ∧
      ∀ a y, ‖∑ b:V 2 k,lowPhase (involSpectrum (involReps (basisNormalized S E)))
        (basisOffsetWalsh (pairReps (basisNormalized S E))) t a b*ch b y‖^2=(2:ℝ)^k := by
  rw [addEquiv_ium S (mixedBasisLift E).symm h0 hs]
  let S':=basisNormalized S E
  have hs':∀ x∈S',-x∈S' := image_symm S (mixedBasisLift E).symm hs
  have hC:=connections_eq S' hs'
  have hh:=axis_ium_iff (pairReps S') (involReps S') (pair_disjoint S') (invol_disjoint S')
    (normalized_pairRep_axis S E hBasis)
    (by rw [hC]; exact image_nonzero S (mixedBasisLift E).symm h0)
    (by rw [hC]; exact hs') t
  rw [hC] at hh
  exact hh

theorem arbitrary_basis_pure_ium (S:Finset (M4 d 0)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (hBasis:independentDirections S E) (t:ℝ):
    (∀ x y:M4 d 0, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d 0))).adjMatrix ℂ) t x y‖^2=
      (Fintype.card (M4 d 0):ℝ)⁻¹) ↔ allAxisClocks (pairReps (basisNormalized S E)) t := by
  rw [addEquiv_ium S (mixedBasisLift E).symm h0 hs]
  let S':=basisNormalized S E
  have hs':∀ x∈S',-x∈S' := image_symm S (mixedBasisLift E).symm hs
  have hC:=connections_eq S' hs'
  have hh:=pure_axis_ium_iff (pairReps S') (involReps S') (pair_disjoint S') (invol_disjoint S')
    (normalized_pairRep_axis S E hBasis)
    (by rw [hC]; exact image_nonzero S (mixedBasisLift E).symm h0)
    (by rw [hC]; exact hs') t
  rw [hC] at hh
  exact hh

theorem arbitrary_basis_pure_borel (S:Finset (M4 d 0)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (E:V 2 d ≃ₗ[ZMod 2] V 2 d) (hBasis:independentDirections S E)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]:
    (∀ g:M4 d 0,(∫ t,cayleyProb S t g ∂μ)=1/(Fintype.card (M4 d 0):ℝ)) ↔
      ∀ᵐ t ∂μ,allAxisClocks (pairReps (basisNormalized S E)) t := by
  rw [addEquiv_borel_uniform S (mixedBasisLift E).symm h0 hs μ]
  let S':=basisNormalized S E
  have hs':∀ x∈S',-x∈S' := image_symm S (mixedBasisLift E).symm hs
  have hC:=connections_eq S' hs'
  have hh:=pure_axis_borel_iff (pairReps S') (involReps S') (pair_disjoint S') (invol_disjoint S')
    (normalized_pairRep_axis S E hBasis)
    (by rw [hC]; exact image_nonzero S (mixedBasisLift E).symm h0)
    (by rw [hC]; exact hs') μ
  rw [hC] at hh
  exact hh

#print axioms addEquiv_reindex_adj
#print axioms addEquiv_evolution
#print axioms addEquiv_ium
#print axioms addEquiv_prob
#print axioms addEquiv_borel_uniform
#print axioms pairRep_nonzero_low
#print axioms normalized_pairRep_axis
#print axioms arbitrary_basis_ium
#print axioms arbitrary_basis_pure_ium
#print axioms arbitrary_basis_pure_borel
end NaturalClock.IndependentWalsh
