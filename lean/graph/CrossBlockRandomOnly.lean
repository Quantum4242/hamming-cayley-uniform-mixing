import CrossBlockInteracting

/-! A single odd displacement witness with nonzero product of signed
one-block Fourier sums obstructs IUM throughout the forced clock set. -/
noncomputable section
open Finset Classical NaturalClock SwitchCorrelation SwitchProduct SwitchIntegerData SwitchClockLogic RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace CrossBlock
variable {K:Type} [Fintype K] [DecidableEq K] [Nontrivial K]
set_option maxHeartbeats 1500000

def witness (k:K) : K→G := fun j=>if j=k then EE else xbit

theorem witness_char (k:K) : pairB (witness k) crossBit= -1 := by
  unfold pairB crossBit witness
  rw [Finset.prod_eq_single k]
  · simp [xbit_char,show dot EE xbit=2 by decide,show (2:ZMod 4)≠0 by decide]
  · intro j hj hne
    simp [hne,xbit_char,show dot xbit xbit=0 by decide]
  · simp

theorem witness_ne (k:K) : witness k≠0 := by
  intro h
  exact (show EE≠0 by decide) (by simpa [witness] using congrFun h k)

def weightedProduct (t:ℝ) (e:K→G) : ℂ :=
    ∑ a:K→G,pairB a crossBit*
       (physicalPhase pairB goodProduct t (a+e)*conj (physicalPhase pairB goodProduct t a))

theorem weighted_product (t:ℝ) (e:K→G) :
    weightedProduct t e=∏ k,weightedBlock t (e k) := by
  unfold weightedProduct weightedBlock goodProduct
  simp_rw [pairB,product_phase,map_prod,←Finset.prod_mul_distrib]
  simp_rw [crossBit,Pi.add_apply]
  exact (Fintype.prod_sum (fun k (a:G)=>b a xbit*(physicalPhase b (conn Ibase) t (a+e k)*conj (physicalPhase b (conn Ibase) t a)))).symm

theorem minus_factor (z:ℂ) (hz:z=1∨z= -1) (t:ℝ) :
    Complex.exp (Complex.I*(t:ℂ)*(z*(-1)))*conj (Complex.exp (Complex.I*(t:ℂ)*z)) =
      (Real.cos (2*t):ℂ)-Complex.I*(Real.sin (2*t):ℂ)*z := by
  rcases hz with h|h <;> rw [h] <;>
    rw [←Complex.exp_conj,map_mul,map_mul,Complex.conj_I,Complex.conj_ofReal] <;>
    norm_num <;> rw [←Complex.exp_add]
  · rw [show -(Complex.I*(t:ℂ))+ -(Complex.I*(t:ℂ))=-(2*(t:ℂ))*Complex.I by ring,
          Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  · rw [show Complex.I*(t:ℂ)+Complex.I*(t:ℂ)=(2*(t:ℂ))*Complex.I by ring,
          Complex.exp_mul_I]
    ring

theorem minus_corr (t:ℝ) (e:K→G) (he:pairB e crossBit= -1) :
    physicalCorr pairB explicitConn t e =
      (Real.cos (2*t):ℂ)*physicalCorr pairB goodProduct t e -
        Complex.I*(Real.sin (2*t):ℂ)*weightedProduct t e := by
  unfold physicalCorr correlation weightedProduct
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [cross_phase_insert,cross_phase_insert,pairB_add,he,map_mul]
  have h := minus_factor _ (cross_char_pm a) t
  calc
    _= physicalPhase pairB goodProduct t (a+e)*conj (physicalPhase pairB goodProduct t a)*
      (Complex.exp (Complex.I*(t:ℂ)*(pairB a crossBit*(-1)))*conj (Complex.exp (Complex.I*(t:ℂ)*pairB a crossBit))) := by ring
    _=_:=by rw [h];ring

theorem explicit_locked_witness (t:ℝ) (ht:locked t) (k:K) :
    physicalCorr pairB explicitConn t (witness k)≠0 := by
  rw [minus_corr t _ (witness_char k),product_uniform_corr t ht _ (witness_ne k),
    weighted_product,mul_zero,zero_sub]
  have hsin : Real.sin (2*t)≠0:=by
    intro hz; have hh:=locked_sin_sq ht; rw [hz] at hh; norm_num at hh
  apply neg_ne_zero.mpr
  apply mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin))
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  unfold witness
  split_ifs
  · exact (weighted_nonzero t ht).2
  · exact (weighted_nonzero t ht).1

theorem explicit_no_instantaneous (t:ℝ) :
    ¬∀ x y:K→G,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(explicitConn:Finset (K→G)):Set (K→G))).adjMatrix ℂ) t x y‖^2 =
        (Fintype.card (K→G):ℝ)⁻¹ := by
  intro hu
  have h := finite_mixture_iff_corr (G:=K→G) (J:=Unit) pairB pairB_add pairB_symm pairB_unit
    pairB_sum explicitConn explicit_nonzero explicit_symm (fun _=>t) (fun _=>1) (by simp)
  have hzero:∀ e:K→G,e≠0→physicalCorr pairB explicitConn t e=0 :=
    (by simpa using h : _ ↔ _).mp hu
  let k:K:=Classical.choice inferInstance
  have hlock:locked t := by
    let μ:=Measure.dirac t
    have hp : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
    letI:IsProbabilityMeasure μ:=hp
    have he:∀ x y:K→G,(∫ u,‖CyclePilotMatrix.evolution
       ((SimpleGraph.addCayley (↑(explicitConn:Finset (K→G)):Set (K→G))).adjMatrix ℂ) u x y‖^2 ∂μ)=
        (Fintype.card (K→G):ℝ)⁻¹ := by
       intro x y
       rw [show μ=Measure.dirac t from rfl,integral_dirac]
       exact hu x y
    have hh:=explicit_borel_locks μ he
    have hm:MeasurableSet {t:ℝ|locked t} := by
      unfold locked; exact (isClosed_eq (by fun_prop : Continuous (fun t:ℝ=>Real.cos (8*t))) continuous_const).measurableSet
    exact (ae_dirac_iff hm).mp hh
  exact explicit_locked_witness t hlock k (hzero _ (witness_ne k))

#print axioms weighted_product
#print axioms minus_factor
#print axioms minus_corr
#print axioms explicit_locked_witness
#print axioms explicit_no_instantaneous
end CrossBlock
