import EighthClockGraph
import StructuralBorelCore
import StructuralSwitchProductCore

/-! Arbitrarily many switch blocks, coupled by *any* two-torsion
connections in the full product group. The previously certified positive
forcing observable survives all these couplings at every real time. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation SwitchProduct SwitchIntegerData SwitchClockLogic RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace CrossBlock
set_option maxHeartbeats 1000000
variable {K:Type} [Fintype K] [DecidableEq K]

def bare : Finset (K→G) := productConn (fun _=>∅)
def augmented (J:Finset (K→G)) : Finset (K→G) := bare ∪ J

theorem bare_no_torsion (s:K→G) (h:s∈bare) : s+s≠0 := by
  obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp h
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hi
  intro ha
  have hz' : z∈base := by simpa [conn] using hz
  have hv : ∀ z:G,z∈base → z+z≠0 := by decide
  exact hv z hz' (by simpa [Pi.add_apply,embed_apply] using congrFun ha i)

theorem augmentation_disjoint (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) :
    Disjoint (bare:Finset (K→G)) J := by
  apply Finset.disjoint_left.mpr
  intro s hs hj
  exact bare_no_torsion s hs (hJ s hj)

theorem augmented_nonzero (J:Finset (K→G)) (hJ:0∉J) : 0∉augmented J := by
  simpa [augmented,bare] using And.intro (product_nonzero (fun _:K=>∅)) hJ

theorem augmented_symm (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) :
    ∀ s∈augmented J,-s∈augmented J := by
  intro s hs
  rcases Finset.mem_union.mp hs with h|h
  · exact Finset.mem_union_left _ (product_symm _ s h)
  · have hh : -s=s := (eq_neg_of_add_eq_zero_left (hJ s h)).symm
    exact Finset.mem_union_right _ (hh.symm ▸ h)

def couplingPhase (J:Finset (K→G)) (t:ℝ) (a:K→G) : ℂ :=
  Complex.exp (Complex.I*(t:ℂ)*∑ s∈J,pairB a s)

theorem phase_augmented (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) (t:ℝ) (a:K→G) :
    physicalPhase pairB (augmented J) t a=
      physicalPhase pairB bare t a * couplingPhase J t a := by
  unfold physicalPhase CayleyPhysical.lam augmented couplingPhase
  rw [Finset.sum_union (augmentation_disjoint J hJ),mul_add,Complex.exp_add]

theorem phase_shift_trivial (J:Finset (K→G)) (e a:K→G)
    (h:∀ s∈J,pairB e s=1) (t:ℝ) :
    couplingPhase J t (a+e)=couplingPhase J t a := by
  unfold couplingPhase
  have hh : (∑ s∈J,pairB (a+e) s) = ∑ s∈J,pairB a s := Finset.sum_congr rfl (fun s hs=>by rw [pairB_add,h s hs,mul_one])
  rw [hh]

theorem coupling_unit (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) (t:ℝ) (a:K→G) :
    couplingPhase J t a * conj (couplingPhase J t a)=1 := by
  have hr (s:K→G) (hs:s∈J): (pairB a s).im=0 := by
    have hz:pairB a s ^2=1 := by
      rw [pow_two,←pairB_symm s a,←pairB_add,hJ s hs,layer_bzero pairB pairB_add pairB_unit]
    rcases roots_two _ hz with h|h <;> simp [h]
  unfold couplingPhase
  rw [Complex.mul_conj,←Complex.sq_norm,Complex.norm_exp]
  have hsum:(∑ s∈J,pairB a s).im=0 := by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero hr
  simp [Complex.mul_re,Complex.mul_im,hsum]

theorem corr_augmentation (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) (t:ℝ) (e:K→G)
    (he:∀ s∈J,pairB e s=1) :
    physicalCorr pairB (augmented J) t e=physicalCorr pairB bare t e := by
  unfold physicalCorr correlation
  apply Finset.sum_congr rfl
  intro a _
  rw [phase_augmented J hJ,phase_augmented J hJ,phase_shift_trivial J e a he,map_mul]
  calc
    _= physicalPhase pairB bare t (a+e)*conj (physicalPhase pairB bare t a)*
      (couplingPhase J t a*conj (couplingPhase J t a)):=by ring
    _=_:=by rw [coupling_unit J hJ,mul_one]

theorem lock_char_trivial (k:K) (s:K→G) (hs:s+s=0) : pairB (embed k lock) s=1 := by
  rw [pairB_symm,b_embed]
  have hcoord := congrFun hs k
  change s k+s k=0 at hcoord
  have h:∀ z:G,z+z=0→dot z lock=0 := by decide
  simp [b,h _ hcoord]

theorem augmented_lock_corr (J:Finset (K→G)) (hJ:∀ s∈J,s+s=0) (t:ℝ) (k:K) :
    (physicalCorr pairB (augmented J) t (embed k lock)).re=
       (64:ℝ)^(Fintype.card K)*forcing t := by
  rw [corr_augmentation J hJ _ _ (fun s hs=>lock_char_trivial k s (hJ s hs)),bare,
    norm_product,prod_single,normCorr,←Complex.ofReal_ofNat,←Complex.ofReal_pow,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.div_ofReal_re,lock_corr]
  ring

theorem forcing_integrable (μ:Measure ℝ) [IsFiniteMeasure μ] : Integrable forcing μ := by
  have hc : Continuous forcing := by unfold forcing; fun_prop
  have hbound : ∀ t:ℝ,‖forcing t‖≤2 := by
    intro t
    rw [Real.norm_of_nonneg (forcing_nonneg t)]
    unfold forcing
    have hc1:=Real.cos_le_one (8*t)
    have hc2:=Real.neg_one_le_cos (8*t)
    have hsq:Real.cos (8*t)^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (by linarith:0≤Real.cos (8*t)+1)]
    have hh:Real.cos (8*t)^2-Real.cos (8*t)+4≤6 := by linarith
    have hh' := mul_le_mul (show Real.cos (8*t)+1≤2 by linarith) hh
      (by nlinarith [sq_nonneg (Real.cos (8*t)-1/2)]) (by norm_num:0≤(2:ℝ))
    linarith
  exact Integrable.of_bound hc.aestronglyMeasurable 2 (Filter.Eventually.of_forall hbound)

theorem augmented_borel_forces_clock [Nonempty K] (J:Finset (K→G))
    (h0:0∉J) (hJ:∀ s∈J,s+s=0) (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (h:∀ x y:K→G,(∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(augmented J):Set (K→G))).adjMatrix ℂ) t x y‖^2 ∂μ)
        =(Fintype.card (K→G):ℝ)⁻¹) : ∀ᵐ t ∂μ,locked t := by
  let k:K:=Classical.choice inferInstance
  have hz:=real_corr_moment pairB pairB_add pairB_symm pairB_unit
    (by intro a; by_cases ha:a=0 <;> simpa [ha] using pairB_sum a)
    (augmented J) (augmented_nonzero J h0) (augmented_symm J hJ) μ
    (fun g=>by simpa [cayleyProb,one_div] using h 0 g) (embed k lock) (embed_ne k lock (by decide))
  simp_rw [augmented_lock_corr J hJ,integral_const_mul] at hz
  have he := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by norm_num))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun t=>forcing_nonneg t) (forcing_integrable μ)).mp he] with t ht
  exact (forcing_zero t).mp ht

#print axioms bare_no_torsion
#print axioms phase_augmented
#print axioms corr_augmentation
#print axioms augmented_lock_corr
#print axioms augmented_borel_forces_clock
end CrossBlock
