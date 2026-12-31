import LayeredCorrelation

/-! Exact phases of one order-four pair and one involution at π/4. -/
noncomputable section
open scoped ComplexConjugate
namespace NaturalClock

def clockC : ℂ := Complex.I * (Real.pi:ℂ)/4
def pairPhase (z:ℂ) : ℂ := Complex.exp (clockC*(z+conj z))
def involPhase (z:ℂ) : ℂ := Complex.exp (clockC*z)

theorem roots_two (z:ℂ) (h:z^2=1) : z=1 ∨ z= -1 := by
  have he : (z-1)*(z+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp he with h1|h2
  · left; exact sub_eq_zero.mp h1
  · right; exact eq_neg_of_add_eq_zero_left h2

theorem roots_four (z:ℂ) (hz:z^4=1) :
    z=1 ∨ z= -1 ∨ z=Complex.I ∨ z= -Complex.I := by
  have h : (z^2-1)*(z^2+1)=0 := by linear_combination hz
  rcases mul_eq_zero.mp h with h1|h2
  · rcases roots_two z (sub_eq_zero.mp h1) with a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
  · have he : (z-Complex.I)*(z+Complex.I)=0 := by
      linear_combination h2-Complex.I_sq
    rcases mul_eq_zero.mp he with a|a
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp a)))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left a)))

theorem exp_clock_double : Complex.exp (2*clockC)=Complex.I := by
  unfold clockC
  rw [show 2*(Complex.I*(Real.pi:ℂ)/4)=(Real.pi:ℂ)/2*Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

theorem exp_clock_negdouble : Complex.exp (-2*clockC)= -Complex.I := by
  unfold clockC
  rw [show -2*(Complex.I*(Real.pi:ℂ)/4)= -(Real.pi:ℂ)/2*Complex.I by ring]
  exact Complex.exp_neg_pi_div_two_mul_I

theorem pair_one : pairPhase 1=Complex.I := by
  unfold pairPhase
  simp only [map_one]
  convert exp_clock_double using 1
  ring

theorem pair_negone : pairPhase (-1)= -Complex.I := by
  unfold pairPhase
  simp only [map_neg,map_one]
  convert exp_clock_negdouble using 1
  ring

theorem pair_I : pairPhase Complex.I=1 := by
  unfold pairPhase
  simp

theorem pair_negI : pairPhase (-Complex.I)=1 := by
  unfold pairPhase
  simp

theorem pair_neg (z:ℂ) (hz:z^4=1) :
    pairPhase (-z)=pairPhase z*(-1)*z^2 := by
  rcases roots_four z hz with h|h|h|h <;> rw [h] <;>
    simp [pair_one,pair_negone,pair_I,pair_negI,Complex.I_sq]

theorem invol_neg (z:ℂ) (hz:z^2=1) :
    involPhase (-z)=involPhase z*(-Complex.I)*z := by
  rcases roots_two z hz with h|h
  · rw [h]
    simp only [involPhase,mul_neg_one,mul_one]
    rw [← exp_clock_negdouble, ← Complex.exp_add]
    congr 1
    ring
  · rw [h,neg_neg]
    simp only [involPhase,mul_neg_one,mul_one]
    calc
      _ = Complex.exp (-clockC)*Complex.exp (2*clockC) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      _ = _ := by rw [exp_clock_double]; ring

theorem pairPhase_unit (z:ℂ) (hz:z^4=1) :
    pairPhase z*conj (pairPhase z)=1 := by
  rcases roots_four z hz with h|h|h|h <;> rw [h] <;>
    simp [pair_one,pair_negone,pair_I,pair_negI,← pow_two,Complex.I_sq]

theorem involPhase_unit (z:ℂ) (hz:z^2=1) :
    involPhase z*conj (involPhase z)=1 := by
  rcases roots_two z hz with h|h <;> rw [h] <;>
    unfold involPhase clockC <;>
    rw [Complex.mul_conj,← Complex.sq_norm,Complex.norm_exp] <;>
    simp [Complex.div_re,Complex.mul_re]

#print axioms roots_four
#print axioms pair_neg
#print axioms invol_neg
#print axioms pairPhase_unit
#print axioms involPhase_unit
end NaturalClock
