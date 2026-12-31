import HammingQuotientPhysical

/-! Exact Hamming natural-clock phases, using the actual exponential readout. -/
noncomputable section
open Finset BentFourier Classical
open scoped BigOperators ComplexConjugate
namespace NaturalClock

def rootPhase {q : ℕ} (ζ : ℂ) (z : ZMod q) : ℂ := if z=0 then 1 else ζ
def hammingPhase {q d : ℕ} (ζ : ℂ) (x : V q d) : ℂ :=
  ∏ i : Fin d, rootPhase ζ (x i)

def binaryScale : ℂ := (1+Complex.I)*Complex.exp (-(Complex.I*((Real.pi/4 : ℝ):ℂ)))
def quaternaryScale : ℂ := 2*Complex.exp (-(Complex.I*((Real.pi/4 : ℝ):ℂ)))

theorem binary_scalar (z:ZMod 2) :
    scalarStep 2 (Real.pi/4) z = binaryScale * rootPhase Complex.I z := by
  rw [scalarStep_formula]
  have he : Complex.exp (Complex.I*((Real.pi/4 : ℝ):ℂ)*(2:ℂ)) = Complex.I := by
    push_cast
    rw [show Complex.I * ((Real.pi:ℂ)/4)*2 = (Real.pi:ℂ)/2*Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  norm_num at he ⊢
  rw [he]
  unfold binaryScale rootPhase
  by_cases hz : z=0
  · simp [hz]; ring
  · simp [hz]
    push_cast
    have hI : (1+Complex.I)*Complex.I = Complex.I-1 := by
      rw [add_mul, one_mul, ← pow_two, Complex.I_sq]
      ring
    linear_combination -(Complex.exp (-(Complex.I*((Real.pi:ℂ)/4)))) * Complex.I_sq

theorem quaternary_scalar (z:ZMod 4) :
    scalarStep 4 (Real.pi/4) z = quaternaryScale * rootPhase (-1) z := by
  rw [scalarStep_formula]
  have he : Complex.exp (Complex.I*((Real.pi/4 : ℝ):ℂ)*(4:ℂ)) = -1 := by
    push_cast
    rw [show Complex.I * ((Real.pi:ℂ)/4)*4 = (Real.pi:ℂ)*Complex.I by ring]
    exact Complex.exp_pi_mul_I
  norm_num at he ⊢
  rw [he]
  unfold quaternaryScale rootPhase
  by_cases hz : z=0 <;> simp [hz] <;> ring

def ternaryRoot : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)
def ternaryScale : ℂ := (2+ternaryRoot)*Complex.exp (-(Complex.I*((2*Real.pi/9 : ℝ):ℂ)))

theorem ternaryRoot_sum : 1+ternaryRoot+ternaryRoot^2=0 := by
  have h : IsPrimitiveRoot ternaryRoot 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  simpa [Finset.sum_range_succ] using h.geom_sum_eq_zero (by decide)

theorem ternary_scalar (z:ZMod 3) :
    scalarStep 3 (2*Real.pi/9) z = ternaryScale * rootPhase ternaryRoot z := by
  rw [scalarStep_formula]
  have he : Complex.exp (Complex.I*((2*Real.pi/9 : ℝ):ℂ)*(3:ℂ)) = ternaryRoot := by
    unfold ternaryRoot
    push_cast
    congr 1
    ring
  norm_num at he ⊢
  rw [he]
  unfold ternaryScale rootPhase
  by_cases hz : z=0
  · simp [hz]; push_cast; ring
  · simp [hz]
    push_cast
    linear_combination -(Complex.exp (-(Complex.I*(2*(Real.pi:ℂ)/9)))) * ternaryRoot_sum

variable {q d : ℕ} [NeZero q]
variable {W : Type*} [Fintype W] [DecidableEq W] [AddCommGroup W]

theorem hamming_quotient_phase (π : V q d →+ W)
    (hinj : Set.InjOn π ↑(hamDirections (q:=q) (d:=d)))
    (h0 : 0∉(hamDirections (q:=q) (d:=d)).image π)
    (t : ℝ) (γ ζ : ℂ) (hphase : ∀ z : ZMod q, scalarStep q t z=γ*rootPhase ζ z)
    (w : W) :
    CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(hamDirections.image π) : Set W)).adjMatrix ℂ)
        t 0 w =
      (((q:ℂ)^d)⁻¹ * γ^d) *
        ∑ y ∈ (Finset.univ.filter fun z => π z=w), hammingPhase ζ y := by
  rw [hamming_quotient_readout π hinj h0]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  simp_rw [hphase,Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold hammingPhase
  ring

theorem binary_quotient_phase {d:ℕ} (π : V 2 d →+ W)
    (hinj : Set.InjOn π ↑(hamDirections (q:=2) (d:=d)))
    (h0 : 0∉(hamDirections (q:=2) (d:=d)).image π) (w:W) :
    CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(hamDirections.image π) : Set W)).adjMatrix ℂ)
        (Real.pi/4) 0 w =
      (((2:ℂ)^d)⁻¹ * binaryScale^d) *
        ∑ y ∈ (Finset.univ.filter fun z => π z=w), hammingPhase Complex.I y :=
  hamming_quotient_phase π hinj h0 _ _ _ binary_scalar w

theorem quaternary_quotient_phase {d:ℕ} (π : V 4 d →+ W)
    (hinj : Set.InjOn π ↑(hamDirections (q:=4) (d:=d)))
    (h0 : 0∉(hamDirections (q:=4) (d:=d)).image π) (w:W) :
    CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(hamDirections.image π) : Set W)).adjMatrix ℂ)
        (Real.pi/4) 0 w =
      (((4:ℂ)^d)⁻¹ * quaternaryScale^d) *
        ∑ y ∈ (Finset.univ.filter fun z => π z=w), hammingPhase (-1) y :=
  hamming_quotient_phase π hinj h0 _ _ _ quaternary_scalar w

theorem ternary_quotient_phase {d:ℕ} (π : V 3 d →+ W)
    (hinj : Set.InjOn π ↑(hamDirections (q:=3) (d:=d)))
    (h0 : 0∉(hamDirections (q:=3) (d:=d)).image π) (w:W) :
    CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(hamDirections.image π) : Set W)).adjMatrix ℂ)
        (2*Real.pi/9) 0 w =
      (((3:ℂ)^d)⁻¹ * ternaryScale^d) *
        ∑ y ∈ (Finset.univ.filter fun z => π z=w), hammingPhase ternaryRoot y :=
  hamming_quotient_phase π hinj h0 _ _ _ ternary_scalar w

#print axioms binary_scalar
#print axioms quaternary_scalar
#print axioms hamming_quotient_phase
#print axioms binary_quotient_phase
#print axioms quaternary_quotient_phase
#print axioms ternaryRoot_sum
#print axioms ternary_scalar
#print axioms ternary_quotient_phase
end NaturalClock
