import EighthClockBorel
import WalshPermutationMarginal

/-! Outer low-row interference: weighted cover and retained autocorrelations
without a unit-modulus assumption on the row. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 1000000

def lowRow (f:V 4 d→ℂ) (v:Bit d) (a:Bit d) : ℂ :=
  ch (walshLift a) (walshLift v)*walshHigh f a v

theorem row_corr_zero (g:Bit d→ℂ) :
    correlation g 0=(∑ a:Bit d,‖g a‖^2:ℝ) := by
  unfold correlation
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [add_zero,Complex.mul_conj,←Complex.sq_norm]; push_cast; rfl

theorem constant_fourier_iff (c:Bit d→ℂ) :
    (∀ y:Bit d,∑ e:Bit d,c e*ch e y=1) ↔
      c 0=1 ∧ (∀ e:Bit d,e≠0→c e=0) := by
  classical
  have ho : ∀ x:Bit d,∑ y:Bit d,ch x y=(@ite ℂ (x=0) (Classical.propDecidable _) (Fintype.card (Bit d):ℂ) 0) := by
    intro x; rw [vector_sum]; simp [ZMod.card]
  have hn:(Fintype.card (Bit d):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro hf
    have hc (e:Bit d): (if -e=0 then (Fintype.card (Bit d):ℂ) else 0)=(Fintype.card (Bit d):ℂ)*c e := by
      have hh:=fourier_inversion (G:=Bit d) ch ch_add_left ch_symm ho c e
      simp_rw [hf,one_mul,ho] at hh
      by_cases h:-e=0 <;> simpa [h] using hh
    constructor
    · have h:=hc 0
      simp only [neg_zero,if_true] at h
      exact mul_left_cancel₀ hn (h.symm.trans (mul_one _).symm)
    · intro e he
      have h:=hc e
      rw [if_neg (neg_ne_zero.mpr he)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hn
  · rintro ⟨h0,hz⟩ y
    rw [Finset.sum_eq_single 0]
    · rw [h0,layer_bzero (G:=Bit d) ch ch_add_left walsh_ch_unit,mul_one]
    · intro e _ he; rw [hz e he,zero_mul]
    · simp

theorem arbitrary_row_flat_iff (g:Bit d→ℂ) :
    (∀ y:Bit d,‖∑ a:Bit d,g a*ch a y‖^2=1) ↔
      (∑ a:Bit d,‖g a‖^2=1) ∧
      (∀ e:Bit d,e≠0 →correlation g e=0) := by
  have hE (y:Bit d):(∑ e:Bit d,correlation g e*ch e y)=(‖∑ a:Bit d,g a*ch a y‖^2:ℝ) := by
    rw [←fourierEnergy_corr (G:=Bit d) ch ch_add_left walsh_ch_unit]
    unfold fourierEnergy energy
    rw [Complex.mul_conj,←Complex.sq_norm]
  have hh := constant_fourier_iff (correlation g)
  simp_rw [hE,←Complex.ofReal_one,Complex.ofReal_inj,row_corr_zero] at hh
  simpa only [Complex.ofReal_inj] using hh

def shiftedLow {d:ℕ} (g:Bit d→ℂ) (r:Bit d) (a:Bit d) : ℂ := g a*ch a r

theorem character_shift_corr (g:Bit d→ℂ) (r e:Bit d) :
    correlation (shiftedLow g r) e=ch e r*correlation g e := by
  unfold correlation shiftedLow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [ch_add_left,map_mul]
  calc
    _=ch e r*(g (a+e)*conj (g a))*(ch a r*conj (ch a r)) := by ring
    _=_ := by rw [walsh_ch_unit,mul_one]

theorem two_row_corr_criterion (g:Bit d→ℂ) (r:Bit d) :
    (∀ y:Bit d, (‖∑ a:Bit d,g a*ch a y‖^2+
      ‖∑ a:Bit d,shiftedLow g r a*ch a y‖^2)/2=1) ↔
    ((∑ a:Bit d,‖g a‖^2)=1 ∧
      ∀ e:Bit d,e≠0 → ch e r=1 → correlation g e=0) := by
  classical
  let c:Bit d→ℂ := fun e=>(1+ch e r)/2*correlation g e
  have hsign (e:Bit d):ch e r=1 ∨ ch e r= -1 := walsh_binary_pm e r
  have hE (y:Bit d): (∑ e:Bit d,c e*ch e y) =
      (((‖∑ a:Bit d,g a*ch a y‖^2+
      ‖∑ a:Bit d,shiftedLow g r a*ch a y‖^2)/2:ℝ):ℂ) := by
    have hh (u:Bit d→ℂ) : fourierEnergy ch u y=(‖∑ a:Bit d,u a*ch a y‖^2:ℝ) := by
      unfold fourierEnergy energy; rw [Complex.mul_conj,←Complex.sq_norm]
    rw [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_ofNat]
    rw [←hh g,←hh (shiftedLow g r),fourierEnergy_corr (G:=Bit d) ch ch_add_left walsh_ch_unit,
      fourierEnergy_corr (G:=Bit d) ch ch_add_left walsh_ch_unit,←Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    rw [character_shift_corr]
    unfold c; ring
  have hc0 : c 0 = (∑ a:Bit d,‖g a‖^2:ℝ) := by
    have hb : ch (0:Bit d) r=1 := layer_bzero (G:=Bit d) ch ch_add_left walsh_ch_unit r
    dsimp [c]; rw [hb,row_corr_zero]
    norm_num
  have hh:=constant_fourier_iff c
  simp_rw [hE,hc0,←Complex.ofReal_one,Complex.ofReal_inj] at hh
  rw [hh]
  apply and_congr_right
  intro _
  constructor
  · intro h e he hs
    have hz:=h e he
    dsimp [c] at hz
    rw [hs,show (1+1:ℂ)/2=1 by norm_num,one_mul] at hz
    exact hz
  · intro h e he
    dsimp [c]
    rcases hsign e with hs|hs
    · rw [h e he hs,mul_zero]
    · rw [hs]; ring

#print axioms constant_fourier_iff
#print axioms arbitrary_row_flat_iff
#print axioms character_shift_corr
#print axioms two_row_corr_criterion
end EighthClock
