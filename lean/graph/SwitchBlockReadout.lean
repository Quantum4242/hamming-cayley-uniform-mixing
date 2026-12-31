import SwitchClockReadout

/-! Symbolic reduction of the literal seed's integer histogram to only two
clock-dependent autocorrelations. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace SwitchIntegerData
open SwitchCorrelation SwitchClockLogic
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem hist_reduce (z:ℂ) (hz:z^4= -1) (c:Fin 8→ℤ) :
    (∑ j:Fin 8,(c j:ℂ)*z^j.val)=
      ∑ j:Fin 4,((c ⟨j.val,by omega⟩-c ⟨j.val+4,by omega⟩:ℤ):ℂ)*z^j.val := by
  rw [Fin.sum_univ_add (a:=4) (b:=4)]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 : Fin.castAdd 4 j = (⟨j.val,by omega⟩:Fin 8) := by apply Fin.ext; rfl
  have h2 : Fin.natAdd 4 j = (⟨j.val+4,by omega⟩:Fin 8) := by apply Fin.ext; simp [Nat.add_comm]
  rw [h1,h2]
  simp only [Int.cast_sub,pow_add,hz]
  ring

theorem block_hist (e:G) (l:L) (t:ℝ) (ht:locked t) :
    (∑ a∈univ.filter (fun a:G=>low a=l), root t ^ gap a e)=
      ∑ j:Fin 4,(reduced e l j:ℂ)*root t ^ j.val := by
  simp_rw [power_res _ (root_eight ht)]
  rw [fiber_hist _ univ (fun a=>residue (gap a e)) (fun j=>root t ^ j.val) (by simp)]
  have hcount (j:Fin 8):
      (((univ.filter (fun a:G=>low a=l)).filter (fun a=>residue (gap a e)=j)).card:ℂ)=
      (blockCount e l j:ℂ) := by
    unfold blockCount
    rw [Finset.filter_filter]
    simp_rw [res_eq]
    simp
  simp_rw [hcount]
  exact hist_reduce (root t) (root_four ht) (blockCount e l)

theorem odd_block_readout (e:G) (l:L) (t:ℝ) (ht:locked t) (he:evenD e=false) :
    ∑ a∈univ.filter (fun a:G=>low a=l), root t ^ gap a e=(expected e l:ℂ) := by
  rw [block_hist e l t ht]
  simp_rw [odd_table e he]
  rw [Finset.sum_eq_single (0:Fin 4)]
  · simp
  · intro j hj hne; simp [hne]
  · simp

theorem even_corr_locked (I:Finset R) (e:G) (t:ℝ) (ht:locked t)
    (he:evenD e=true) (hn:e≠0) : physicalCorr b (conn I) t e=0 := by
  rw [root_readout]
  simp_rw [delta_even I _ e he,power_res _ (root_eight ht)]
  rw [fiber_hist univ univ (fun a=>residue (gap a e)) (fun j=>root t ^ j.val) (by simp)]
  have hcount (j:Fin 8):
      ((univ.filter (fun a:G=>residue (gap a e)=j)).card:ℂ)=(totalCount e j:ℂ) := by
    unfold totalCount
    simp_rw [res_eq]
    simp
  simp_rw [hcount]
  rw [hist_reduce _ (root_four ht)]
  change (∑ j:Fin 4,(totalReduced e j:ℂ)*root t ^ j.val)=0
  simp_rw [even_table e hn he]
  simp

theorem odd_corr_locked (I:Finset R) (e:G) (t:ℝ) (ht:locked t)
    (he:evenD e=false) : physicalCorr b (conn I) t e=
    ∑ l:L,(expected e l:ℂ)*root t ^ lowDelta I e l := by
  rw [root_readout]
  rw [←Finset.sum_fiberwise univ low (fun a:G=>root t^delta I a e)]
  apply Finset.sum_congr rfl
  intro l hl
  calc
    _ = ∑ a∈univ.filter (fun a:G=>low a=l),
      root t^gap a e*root t^lowDelta I e l := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [delta_block,(Finset.mem_filter.mp ha).2,zpow_add₀ (root_ne t)]
    _ = _ := by rw [← Finset.sum_mul,odd_block_readout e l t ht he]

theorem zero_corr_locked (I:Finset R) (e:G) (t:ℝ) (ht:locked t)
    (he:evenD e=false) (hc:cls e=0) : physicalCorr b (conn I) t e=0 := by
  rw [odd_corr_locked I e t ht he]
  simp [expected,hc]

theorem exception_sum (I:Finset R) (e:G) (t:ℝ) (ht:locked t) (he:evenD e=false)
    (hc:cls e=1 ∨ cls e=2) :
    physicalCorr b (conn I) t e =
      ∑ l:L,(expected e l:ℂ)*root t ^ (-((mc I).val*A l+(nc I).val*B l)) := by
  rw [odd_corr_locked I e t ht he]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h:evenLow l=true
  · rw [exceptional_lowDelta I e l (by rcases hc with h'|h' <;> omega) h]
  · have hz:evenLow l=false:=by cases hh:evenLow l <;> simp_all
    simp [expected,hz]

theorem cos_pair (t:ℝ) (k:ℤ) :
    root t ^ k+root t ^ (-k)=2*(Real.cos ((k:ℝ)*(2*t)):ℂ) := by
  simp_rw [root_pow]
  rw [show Complex.I*↑(2*t)*(k:ℂ) = ↑((k:ℝ)*(2*t))*Complex.I by push_cast;ring,
    show Complex.I*↑(2*t)*(↑(-k):ℂ) = ↑(-((k:ℝ)*(2*t)))*Complex.I by push_cast;ring,
    Complex.exp_mul_I,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_cos,
    ←Complex.ofReal_sin,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  push_cast; ring
theorem sin_pair (t:ℝ) (k:ℤ) :
    root t ^ (-k)-root t ^ k= -2*Complex.I*(Real.sin ((k:ℝ)*(2*t)):ℂ) := by
  simp_rw [root_pow]
  rw [show Complex.I*↑(2*t)*(k:ℂ) = ↑((k:ℝ)*(2*t))*Complex.I by push_cast;ring,
    show Complex.I*↑(2*t)*(↑(-k):ℂ) = ↑(-((k:ℝ)*(2*t)))*Complex.I by push_cast;ring,
    Complex.exp_mul_I,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_cos,
    ←Complex.ofReal_sin,←Complex.ofReal_sin,Real.cos_neg,Real.sin_neg]
  push_cast; ring

theorem first_corr_locked (I:Finset R) (e:G) (t:ℝ) (ht:locked t) (he:evenD e=false)
    (hc:cls e=1) :
    physicalCorr b (conn I) t e=32*(P (mc I) (nc I) t:ℂ) := by
  rw [exception_sum I e t ht he (Or.inl hc)]
  let m:ℤ:=(mc I).val
  let n:ℤ:=(nc I).val
  have hh : (∑ l:L,(expected e l:ℂ)*root t ^ (-(m*A l+n*B l))) =
      8*(root t^(-m)+root t^m)*(root t^(-n)+root t^n) := by
    norm_num [Fin.sum_univ_succ,expected,hc,evenLow,A,B] 
    simp only [neg_add,neg_neg,sub_eq_add_neg,zpow_add₀ (root_ne t),mul_one,mul_neg_one,zpow_neg]
    ring
  change (∑ l:L,(expected e l:ℂ)*root t ^ (-(m*A l+n*B l)))=_
  rw [hh,add_comm (root t^(-m)),add_comm (root t^(-n)),cos_pair,cos_pair]
  unfold P m n
  push_cast
  ring

theorem second_corr_locked (I:Finset R) (e:G) (t:ℝ) (ht:locked t) (he:evenD e=false)
    (hc:cls e=2) :
    physicalCorr b (conn I) t e=32*(Q (mc I) (nc I) t:ℂ) := by
  rw [exception_sum I e t ht he (Or.inr hc)]
  let m:ℤ:=(mc I).val
  let n:ℤ:=(nc I).val
  have hh : (∑ l:L,(expected e l:ℂ)*root t ^ (-(m*A l+n*B l))) =
      -8*(root t^(-m)-root t^m)*(root t^(-n)-root t^n) := by
    norm_num [Fin.sum_univ_succ,expected,hc,evenLow,A,B]
    simp only [neg_add,neg_neg,sub_eq_add_neg,zpow_add₀ (root_ne t),mul_one,mul_neg_one,zpow_neg]
    ring
  change (∑ l:L,(expected e l:ℂ)*root t ^ (-(m*A l+n*B l)))=_
  rw [hh,sin_pair,sin_pair]
  unfold Q m n
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms hist_reduce
#print axioms odd_block_readout
#print axioms odd_corr_locked
#print axioms first_corr_locked
#print axioms second_corr_locked
end SwitchIntegerData
