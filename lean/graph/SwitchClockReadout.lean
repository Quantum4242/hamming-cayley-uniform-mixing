import SwitchSpectrum
import SwitchFastTable
import SwitchClockLogic

/-! Fixed-block Fourier contraction and a nonnegative time-lock observable. -/
noncomputable section
open Finset Classical
open scoped BigOperators ComplexConjugate
namespace SwitchIntegerData
open SwitchCorrelation SwitchClockLogic
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def root (t:ℝ) : ℂ := Complex.exp (Complex.I*(2*t:ℝ))
theorem root_ne (t:ℝ) : root t≠0 := Complex.exp_ne_zero _
theorem root_pow (t:ℝ) (k:ℤ) : root t ^ k =
    Complex.exp (Complex.I*(2*t:ℝ)*(k:ℂ)) := by
  unfold root
  rw [←Complex.exp_int_mul]; congr 1; ring

theorem root_four {t:ℝ} (ht:locked t) : root t ^ 4 = -1 := by
  unfold root
  rw [←Complex.exp_nat_mul]
  push_cast
  have hc : Real.cos (8*t)= -1 := ht
  have hs : Real.sin (8*t)=0 := by nlinarith [Real.sin_sq_add_cos_sq (8*t)]
  rw [show (4:ℂ)*(Complex.I*(2*(t:ℂ)))=↑(8*t)*Complex.I by push_cast;ring,
    Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,hc,hs]
  simp

theorem root_eight {t:ℝ} (ht:locked t) : root t ^ 8=1 := by
  rw [show (8:ℕ)=4*2 by decide,pow_mul,root_four ht]; norm_num

theorem power_mod8 (z:ℂ) (hz:z^8=1) (k:ℤ) : z^k=z^(k%8) := by
  have hn:z≠0 := by intro h; simp [h] at hz
  have hh:k=k%8+8*(k/8) := by omega
  conv_lhs => rw [hh,zpow_add₀ hn,zpow_mul]
  norm_num [hz]

def residue (k:ℤ) : Fin 8 := ⟨(k%8).toNat,by omega⟩
theorem res_val (k:ℤ) : ((residue k).val:ℤ)=k%8 := by
  unfold residue; simp; omega
theorem res_eq (k:ℤ) (j:Fin 8) : residue k=j ↔ k%8=j.val := by
  constructor
  · intro h
    rw [←res_val k,h]
  · intro h
    apply Fin.ext
    exact_mod_cast (res_val k).trans h

theorem power_res (z:ℂ) (hz:z^8=1) (k:ℤ) : z^k=z^(residue k).val := by
  rw [power_mod8 z hz k,←res_val k,zpow_natCast]

theorem fiber_hist {α β:Type*} [DecidableEq β] (s:Finset α) (r:Finset β)
    (g:α→β) (f:β→ℂ) (hg:∀ a∈s,g a∈r) :
    (∑ a∈s,f (g a))=∑ j∈r,((s.filter fun a=>g a=j).card:ℂ)*f j := by
  rw [← Finset.sum_fiberwise_of_maps_to hg (fun a=>f (g a))]
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = ∑ a∈s.filter (fun a=>g a=j), f j := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem root_readout (I:Finset R) (t:ℝ) (e:G) :
    physicalCorr b (conn I) t e=∑ a:G,root t ^ delta I a e := by
  rw [phase_corr_exact]; simp_rw [root_pow]

theorem lock_corr (I:Finset R) (t:ℝ) :
    (physicalCorr b (conn I) t lock).re=64*forcing t := by
  rw [phase_corr_exact]
  simp_rw [delta_even I _ lock (by decide)]
  have hg : ∀ a∈(univ:Finset G),gap a lock∈({0,4,-4,12,-12}:Finset ℤ) := by
    intro a ha
    have h:=lock_gaps a
    simpa using h
  rw [fiber_hist univ _ (fun a=>gap a lock) (fun k=>Complex.exp (Complex.I*(2*t:ℝ)*(k:ℂ))) hg]
  have hhist (k:ℤ): ((univ.filter fun a:G=>gap a lock=k).card:ℂ)=(absCount k:ℂ):=rfl
  simp_rw [hhist]
  obtain ⟨h0,h1,h2,h3,h4⟩:=lock_counts
  norm_num [h0,h1,h2,h3,h4,show (0:ℤ)≠4 by decide,show (0:ℤ)≠ -4 by decide]
  simp only [Complex.add_re,Complex.mul_re,
    Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,Complex.neg_re,Complex.neg_im]
  norm_num
  rw [show 2*t*12=3*(8*t) by ring,Real.cos_three_mul]
  unfold forcing
  ring

theorem invol_factor_even (I:Finset R) (a e:G) (he:evenD e=true) :
    delta I a e=gap a e := delta_even I a e he

def lowDelta (I:Finset R) (e:G) (l:L) : ℤ :=
    ∑ r∈I,(sgn (join l 0+e) r-sgn (join l 0) r)/2
theorem sgn_low : ∀ (a:G) (r:R),sgn a r=sgn (join (low a) 0) r := by decide
theorem add_low : ∀ (a e:G),low (a+e)=low (join (low a) 0+e) := by decide
theorem delta_block (I:Finset R) (a e:G) :
    delta I a e=gap a e+lowDelta I e (low a) := by
  unfold delta lowDelta
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [sgn_low (a+e) r,add_low,←sgn_low (join (low a) 0+e) r,sgn_low a r]

def firstPair : Finset R := {0,5}
def secondPair : Finset R := {2,3}
def mc (I:Finset R) : Fin 3 := ⟨(I∩firstPair).card,by
  have h:=card_le_card (inter_subset_right : I ∩ firstPair ⊆ firstPair)
  have hh:firstPair.card=2:=by decide
  omega⟩
def nc (I:Finset R) : Fin 3 := ⟨(I∩secondPair).card,by
  have h:=card_le_card (inter_subset_right : I ∩ secondPair ⊆ secondPair)
  have hh:secondPair.card=2:=by decide
  omega⟩

-- The only checks involving an involution are per direction and per low
-- word, not per arbitrary involution subset.
theorem exceptional_delta_atom : ∀ (e:G) (l:L) (r:R), cls e≠0 → evenLow l=true →
    (sgn (join l 0+e) r-sgn (join l 0) r)/2 =
    -((if r∈firstPair then A l else 0)+(if r∈secondPair then B l else 0)) := by decide

theorem exceptional_lowDelta (I:Finset R) (e:G) (l:L) (he:cls e≠0) (hl:evenLow l=true) :
    lowDelta I e l= -((mc I).val*A l+(nc I).val*B l) := by
  unfold lowDelta
  simp_rw [exceptional_delta_atom e l _ he hl, Finset.sum_neg_distrib,Finset.sum_add_distrib,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rfl

#print axioms root_four
#print axioms fiber_hist
#print axioms lock_corr
#print axioms delta_block
#print axioms exceptional_lowDelta
end SwitchIntegerData
