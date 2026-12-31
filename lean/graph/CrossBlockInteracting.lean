import CrossBlockExplicitBase

/-! A single cross-block involution creates a random-only uniform
family for every number of blocks at least two. This proof never scans
the involution choices or the large product graph. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation SwitchProduct SwitchIntegerData SwitchClockLogic RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace CrossBlock
variable {K:Type} [Fintype K] [DecidableEq K] [Nontrivial K]
set_option maxHeartbeats 1500000

def goodProduct : Finset (K→G) := productConn (fun _=>Ibase)
def crossBit : K→G := fun _=>xbit
def explicitConn : Finset (K→G) := insert crossBit goodProduct

theorem cross_ne_zero : (crossBit:K→G)≠0 := by
  intro h; let k:K:=Classical.choice inferInstance
  exact (show xbit≠0 by decide) (congrFun h k)
theorem cross_torsion : (crossBit:K→G)+crossBit=0 := by
  funext k
  exact (show xbit+xbit=0 by decide)

theorem cross_not_in_product : (crossBit:K→G)∉goodProduct := by
  intro h
  obtain ⟨k,_,hk⟩:=Finset.mem_biUnion.mp h
  obtain ⟨s,_,hv⟩:=Finset.mem_image.mp hk
  obtain ⟨j,hj⟩:=exists_ne k
  have h':xbit=0 := by simpa [crossBit,embed_apply,hj] using (congrFun hv j).symm
  exact (show xbit≠0 by decide) h'

theorem explicit_nonzero : 0∉(explicitConn:Finset (K→G)) := by
  simp [explicitConn,cross_ne_zero (K:=K),Ne.symm (cross_ne_zero (K:=K)),goodProduct,product_nonzero]

theorem explicit_symm : ∀ s∈(explicitConn:Finset (K→G)),-s∈explicitConn := by
  intro s hs
  rcases Finset.mem_insert.mp hs with h|h
  · subst s
    have hh : -(crossBit:K→G)=crossBit := (eq_neg_of_add_eq_zero_left (cross_torsion (K:=K))).symm
    rw [hh]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (product_symm _ _ h)

theorem product_uniform_corr (t:ℝ) (ht:locked t) (e:K→G) (hne:e≠0) :
    physicalCorr pairB goodProduct t e=0 := by
  obtain ⟨k,hk⟩ : ∃ k,e k≠0 := by
    by_contra! h; exact hne (funext h)
  rw [goodProduct,product_corr]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (block_uniform_corr t ht _ hk)

theorem cross_phase_insert (t:ℝ) (a:K→G) :
    physicalPhase pairB explicitConn t a =
      physicalPhase pairB goodProduct t a*Complex.exp (Complex.I*(t:ℂ)*pairB a crossBit) := by
  unfold physicalPhase explicitConn CayleyPhysical.lam
  rw [Finset.sum_insert cross_not_in_product,mul_add,Complex.exp_add,mul_comm]

theorem cross_char_pm (a:K→G) : pairB a crossBit=1∨pairB a crossBit= -1 := by
  apply roots_two
  rw [pow_two,←pairB_symm crossBit a,←pairB_add,cross_torsion,layer_bzero pairB pairB_add pairB_unit]

theorem plus_same_corr (t:ℝ) (e:K→G) (he:pairB e crossBit=1) :
    physicalCorr pairB explicitConn t e=physicalCorr pairB goodProduct t e := by
  unfold physicalCorr correlation
  apply Finset.sum_congr rfl
  intro a _
  rw [cross_phase_insert,cross_phase_insert,pairB_add,he,mul_one,map_mul]
  set z:=Complex.exp (Complex.I*(t:ℂ)*pairB a crossBit)
  have hu : z*conj z=1 := by
    dsimp [z]
    rcases cross_char_pm a with h|h <;>
      rw [h,Complex.mul_conj,←Complex.sq_norm,Complex.norm_exp] <;>
      simp [Complex.mul_re,Complex.mul_im]
  calc
    _=physicalPhase pairB goodProduct t (a+e)*conj (physicalPhase pairB goodProduct t a)*(z*conj z):=by ring
    _=_:=by rw [hu,mul_one]

theorem explicit_borel_locks (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ x y:K→G,(∫ t,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(explicitConn:Finset (K→G)):Set (K→G))).adjMatrix ℂ) t x y‖^2 ∂μ) =
        (Fintype.card (K→G):ℝ)⁻¹) : ∀ᵐ t ∂μ,locked t := by
  let k:K:=Classical.choice inferInstance
  have he:pairB (embed k lock) (crossBit:K→G)=1 :=
    lock_char_trivial k crossBit cross_torsion
  have hread (t:ℝ):(physicalCorr pairB explicitConn t (embed k lock)).re =
      (64:ℝ)^(Fintype.card K)*forcing t := by
    rw [plus_same_corr t _ he,goodProduct,norm_product,prod_single,normCorr,← Complex.ofReal_ofNat,← Complex.ofReal_pow,Complex.mul_re]
    simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re,lock_corr]
    ring
  have h0:=real_corr_moment pairB pairB_add pairB_symm pairB_unit pairB_sum
    explicitConn explicit_nonzero explicit_symm μ
    (fun g=>by simpa [cayleyProb,one_div] using h 0 g)
    (embed k lock) (embed_ne k lock (by decide))
  simp_rw [hread,integral_const_mul] at h0
  have hz:=(mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun t=>forcing_nonneg t) (forcing_integrable μ)).mp hz] with t ht
  exact (forcing_zero t).mp ht

theorem half_explicit (a:K→G) :
    physicalPhase pairB explicitConn (Real.pi/2) a=Complex.I*pairB a crossBit := by
  rw [cross_phase_insert,goodProduct,product_phase]
  simp_rw [base_half_phase]
  simp only [Finset.prod_const_one,one_mul]
  apply EighthClock.half_involution
  rcases cross_char_pm a with h|h <;> simp [h]

theorem canonical_char (e:K→G) :
   pairB e (EighthClock.displacement (pairReps (explicitConn:Finset (K→G))) (involReps explicitConn))
       =pairB e crossBit := by
  let S:Finset (K→G):=explicitConn
  let P:=pairReps S
  let I:=involReps S
  have hs:=connections_eq S explicit_symm
  have hh (a:K→G):physicalPhase pairB S (Real.pi/2) a =
      EighthClock.globalFactor P I*pairB a (EighthClock.displacement P I) := by
    have h:=EighthClock.half_phase pairB pairB_add pairB_symm pairB_unit exp4_prod P I
       (pair_disjoint S) (invol_disjoint S) a
    rw [show connections P I=S from hs] at h
    exact h
  have hzero:=hh 0
  change physicalPhase pairB explicitConn (Real.pi/2) 0 = _ at hzero
  rw [half_explicit,layer_bzero pairB pairB_add pairB_unit,layer_bzero pairB pairB_add pairB_unit,mul_one,mul_one] at hzero
  have he:=hh e
  change physicalPhase pairB explicitConn (Real.pi/2) e = _ at he
  rw [half_explicit,←hzero] at he
  exact (mul_left_cancel₀ Complex.I_ne_zero he).symm

theorem explicit_borel_exists :
    ∃ μ:Measure ℝ,IsProbabilityMeasure μ ∧
      (∀ x y:K→G,(∫ t,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(explicitConn:Finset (K→G)):Set (K→G))).adjMatrix ℂ) t x y‖^2 ∂μ) =
        (Fintype.card (K→G):ℝ)⁻¹) := by
  let S:Finset (K→G):=explicitConn
  have h:=EighthClock.odd_eighth_borel_iff pairB pairB_add pairB_symm pairB_unit pairB_sum exp4_prod
    (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S)
    (by rw [connections_eq S explicit_symm]; exact explicit_symm)
    (by rw [connections_eq S explicit_symm]; exact explicit_nonzero)
  rw [connections_eq S explicit_symm] at h
  have hh : ∀ e:K→G,e≠0→pairB e (EighthClock.displacement (pairReps S) (involReps S))=1→
      physicalCorr pairB S (Real.pi/8) e=0 := by
    intro e h0 he
    change pairB e (EighthClock.displacement (pairReps explicitConn) (involReps explicitConn))=1 at he
    rw [canonical_char] at he
    change physicalCorr pairB explicitConn (Real.pi/8) e=0
    rw [plus_same_corr _ _ he,product_uniform_corr]
    · exact (locked_iff_eighth _).mpr ⟨0,by simp⟩
    · exact h0
  obtain ⟨μ,hμ,_,hu⟩:=h.mpr hh
  exact ⟨μ,hμ,hu⟩

#print axioms cross_not_in_product
#print axioms explicit_borel_locks
#print axioms half_explicit
#print axioms canonical_char
#print axioms explicit_borel_exists
end CrossBlock
