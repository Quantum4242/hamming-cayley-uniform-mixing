import WalshPermutationGraph

/-! Parseval readout for actual low-parity probability marginals. -/
noncomputable section
open Finset BentFourier BentCayleyBridge RelationKernel
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 500000

theorem walsh_parseval {d:ℕ} (g:Bit d→ℂ) :
    (∑ y:Bit d,‖∑ a:Bit d,g a*ch a y‖^2)=(2:ℝ)^d * ∑ a:Bit d,‖g a‖^2 := by
  classical
  have hc (x:Bit d): (∑ y:Bit d,ch x y) = if x=0 then (Fintype.card (Bit d):ℂ) else 0 := by
    rw [vector_sum]; simp [ZMod.card]
  have he : (∑ y:Bit d,fourierEnergy ch g y)=
      (2:ℂ)^d*correlation g 0 := by
    simp_rw [fourierEnergy_corr (G:=Bit d) ch ch_add_left walsh_ch_unit]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,vector_sum]
    rw [Finset.sum_eq_single 0]
    · simp [mul_comm]
    · intro x hx hx0; simp [hx0]
    · simp
  have hh (z:Bit d) : fourierEnergy ch g z=(‖∑ a:Bit d,g a*ch a z‖^2:ℝ) := by
    unfold fourierEnergy energy
    rw [Complex.mul_conj,←Complex.sq_norm]
  have hg : correlation g 0=(∑ a:Bit d,‖g a‖^2:ℝ) := by
    unfold correlation
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [add_zero,Complex.mul_conj,←Complex.sq_norm]; push_cast; rfl
  simp_rw [hh,hg] at he
  exact_mod_cast he

def walshHigh {d:ℕ} (f:V 4 d→ℂ) (a v:Bit d) : ℂ :=
  ((2:ℂ)^d)⁻¹ * ∑ h:Bit d,f (walshJoin a h)*ch h v

theorem walsh_normalized_amplitude {d:ℕ} (f:V 4 d→ℂ) (v y:Bit d) :
    ((2:ℂ)^d)⁻¹ * walshAmplitude f (walshJoin v y) =
      ∑ a:Bit d,(ch (walshLift a) (walshLift v)*walshHigh f a v)*ch a y := by
  rw [walsh_split,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  unfold walshHigh
  ring

theorem walsh_marginal {d:ℕ} (f:V 4 d→ℂ) (v:Bit d) :
    (∑ y:Bit d,‖((2:ℂ)^d)⁻¹ * walshAmplitude f (walshJoin v y)‖^2)=
        (2:ℝ)^d* ∑ a:Bit d,‖walshHigh f a v‖^2 := by
  simp_rw [walsh_normalized_amplitude]
  rw [walsh_parseval]
  simp [norm_mul,ch_norm]

theorem walsh_physical_marginal {d:ℕ} (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:ℝ) (v:Bit d) :
    (2:ℝ)^d*(∑ y:Bit d,cayleyProb S t (-walshJoin v y)) =
      ∑ a:Bit d,‖walshHigh (SwitchCorrelation.physicalPhase ch S t) a v‖^2 := by
  classical
  let f := SwitchCorrelation.physicalPhase ch S t
  have hm := walsh_marginal f v
  have hb (x:V 4 d) : (∑ y:V 4 d,ch x y)= if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum]; simp [ZMod.card]
  have hc : (Fintype.card (V 4 d):ℝ)=((2:ℝ)^d)^2 := by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    push_cast; rw [←pow_mul]; rw [show d*2=2*d by omega,pow_mul]; norm_num
  have hp (y:Bit d) :
      ‖((2:ℂ)^d)⁻¹ * walshAmplitude f (walshJoin v y)‖^2=
        ((2:ℝ)^d)^2 * cayleyProb S t (-walshJoin v y) := by
    have hh := SwitchCorrelation.physical_fourier_readout
      (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb S h0 hs t (walshJoin v y)
    change _=fourierEnergy ch f _ at hh
    unfold fourierEnergy energy at hh
    rw [Complex.mul_conj,←Complex.sq_norm] at hh
    have hh' : (Fintype.card (V 4 d):ℝ)^2*cayleyProb S t (-walshJoin v y)=
        ‖walshAmplitude f (walshJoin v y)‖^2 := by exact_mod_cast hh
    rw [norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,mul_pow,←hh',hc]
    have hne : (2:ℝ)^d≠0 := by positivity
    field_simp
  simp_rw [hp,←Finset.mul_sum] at hm
  have hpos : (2:ℝ)^d>0 := by positivity
  change _=∑ a:Bit d,‖walshHigh f a v‖^2
  exact (mul_left_cancel₀ hpos.ne' (by simpa [pow_two,mul_assoc] using hm))

#print axioms walsh_parseval
#print axioms walsh_normalized_amplitude
#print axioms walsh_marginal
#print axioms walsh_physical_marginal
end NaturalClock
