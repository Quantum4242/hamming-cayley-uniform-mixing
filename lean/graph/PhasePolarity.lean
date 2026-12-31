import FiberReadout
import Mathlib.Tactic.FinCases

/-! Explicit polarization of the binary and ternary natural Hamming kernels. -/
noncomputable section
open Finset Classical BentFourier AddChar
open scoped BigOperators ComplexConjugate
namespace NaturalClock

def binaryPair (x y : ZMod 2) : ℂ := if x*y=0 then 1 else -1

theorem binary_coordinate_polar (x y : ZMod 2) :
    rootPhase Complex.I (x+y) =
      rootPhase Complex.I x * rootPhase Complex.I y * binaryPair x y := by
  fin_cases x <;> fin_cases y
  · change (1:ℂ)=1*1*1; norm_num
  · change Complex.I=1*Complex.I*1; ring
  · change Complex.I=Complex.I*1*1; ring
  · change (1:ℂ)=Complex.I*Complex.I*(-1)
    rw [← pow_two,Complex.I_sq]; norm_num

theorem binary_add_left (x z y : ZMod 2) :
    binaryPair (x+z) y = binaryPair x y * binaryPair z y := by
  fin_cases x <;> fin_cases z <;> fin_cases y <;>
    first
    | change (1:ℂ)=1*1; norm_num
    | change (-1:ℂ)=1*(-1); norm_num
    | change (-1:ℂ)=(-1)*1; norm_num
    | change (1:ℂ)=(-1)*(-1); norm_num

theorem binary_add_right (x y z : ZMod 2) :
    binaryPair x (y+z) = binaryPair x y * binaryPair x z := by
  simp only [binaryPair,mul_comm x]
  exact binary_add_left y z x

theorem binary_zero_pair (y:ZMod 2) : binaryPair 0 y=1 := by simp [binaryPair]

theorem binary_root_unit (x:ZMod 2) :
    rootPhase Complex.I x * conj (rootPhase Complex.I x)=1 := by
  by_cases h : x=0
  · simp [rootPhase,h]
  · simp [rootPhase,h,← pow_two,Complex.I_sq]

def binaryPolar {d:ℕ} (x y: V 2 d) : ℂ :=
  ∏ i, binaryPair (x i) (y i)

theorem binary_vec_polar {d:ℕ} (x y:V 2 d) :
    hammingPhase Complex.I (x+y)=
      hammingPhase Complex.I x*hammingPhase Complex.I y*binaryPolar x y := by
  simp only [hammingPhase,binaryPolar,Pi.add_apply,binary_coordinate_polar,
    Finset.prod_mul_distrib]

theorem binary_vec_add_left {d:ℕ} (x z y:V 2 d) :
    binaryPolar (x+z) y=binaryPolar x y*binaryPolar z y := by
  simp [binaryPolar,binary_add_left,Finset.prod_mul_distrib]

theorem binary_vec_add_right {d:ℕ} (x y z:V 2 d) :
    binaryPolar x (y+z)=binaryPolar x y*binaryPolar x z := by
  simp [binaryPolar,binary_add_right,Finset.prod_mul_distrib]

theorem binary_vec_zero {d:ℕ} (y:V 2 d) : binaryPolar 0 y=1 := by
  simp [binaryPolar,binary_zero_pair]

theorem binary_phase_zero {d:ℕ} : hammingPhase Complex.I (0:V 2 d)=1 := by
  simp [hammingPhase,rootPhase]

theorem binary_phase_unit {d:ℕ} (x:V 2 d) :
    hammingPhase Complex.I x*conj (hammingPhase Complex.I x)=1 := by
  simp [hammingPhase,map_prod,← Finset.prod_mul_distrib,binary_root_unit]

def ternaryPair (x y:ZMod 3) : ℂ := chi (2*x*y)

theorem ternary_root_char (x:ZMod 3) :
    rootPhase ternaryRoot x=chi (x*x) := by
  have h1 : chi (1:ZMod 3)=ternaryRoot := by
    change ZMod.stdAddChar (1:ZMod 3)=ternaryRoot
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    change Complex.exp (2*(Real.pi:ℂ)*Complex.I*((1:ZMod 3).val:ℂ)/3)=ternaryRoot
    rw [show (1:ZMod 3).val=1 by decide, Nat.cast_one,mul_one]
    rfl
  fin_cases x
  · change (1:ℂ)=chi (0:ZMod 3)
    exact (map_zero_eq_one _).symm
  · change ternaryRoot=chi (1:ZMod 3)
    exact h1.symm
  · change ternaryRoot=chi (1:ZMod 3)
    exact h1.symm

theorem ternary_coordinate_polar (x y:ZMod 3) :
    rootPhase ternaryRoot (x+y) =
      rootPhase ternaryRoot x*rootPhase ternaryRoot y*ternaryPair x y := by
  simp_rw [ternary_root_char,ternaryPair,← map_add_eq_mul]
  congr 1
  ring

theorem ternary_add_left (x z y:ZMod 3) :
    ternaryPair (x+z) y=ternaryPair x y*ternaryPair z y := by
  unfold ternaryPair
  rw [← map_add_eq_mul]
  congr 1
  ring

theorem ternary_add_right (x y z:ZMod 3) :
    ternaryPair x (y+z)=ternaryPair x y*ternaryPair x z := by
  unfold ternaryPair
  rw [← map_add_eq_mul]
  congr 1
  ring

theorem ternary_zero_pair (y:ZMod 3) : ternaryPair 0 y=1 := by
  simp [ternaryPair]

theorem ternary_root_unit (x:ZMod 3) :
    rootPhase ternaryRoot x * conj (rootPhase ternaryRoot x) = 1 := by
  rw [ternary_root_char,Complex.mul_conj,← Complex.sq_norm]
  change (↑(‖ZMod.stdAddChar (x*x)‖^2):ℂ)=1
  rw [ZMod.stdAddChar_apply]
  simp

def ternaryPolar {d:ℕ} (x y: V 3 d) : ℂ := ∏ i, ternaryPair (x i) (y i)

theorem ternary_vec_polar {d:ℕ} (x y:V 3 d) :
    hammingPhase ternaryRoot (x+y)=
      hammingPhase ternaryRoot x*hammingPhase ternaryRoot y*ternaryPolar x y := by
  simp only [hammingPhase,ternaryPolar,Pi.add_apply,ternary_coordinate_polar,
    Finset.prod_mul_distrib]

theorem ternary_vec_add_left {d:ℕ} (x z y:V 3 d) :
    ternaryPolar (x+z) y=ternaryPolar x y*ternaryPolar z y := by
  simp [ternaryPolar,ternary_add_left,Finset.prod_mul_distrib]

theorem ternary_vec_add_right {d:ℕ} (x y z:V 3 d) :
    ternaryPolar x (y+z)=ternaryPolar x y*ternaryPolar x z := by
  simp [ternaryPolar,ternary_add_right,Finset.prod_mul_distrib]

theorem ternary_vec_zero {d:ℕ} (y:V 3 d) : ternaryPolar 0 y=1 := by
  simp [ternaryPolar,ternary_zero_pair]

theorem ternary_phase_zero {d:ℕ} : hammingPhase ternaryRoot (0:V 3 d)=1 := by
  simp [hammingPhase,rootPhase]

theorem ternary_phase_unit {d:ℕ} (x:V 3 d) :
    hammingPhase ternaryRoot x*conj (hammingPhase ternaryRoot x)=1 := by
  simp [hammingPhase,map_prod,← Finset.prod_mul_distrib,ternary_root_unit]

theorem normSq_exp_I_mul (r : ℝ) : Complex.normSq (Complex.exp (Complex.I*(r:ℂ)))=1 := by
  rw [← Complex.sq_norm,mul_comm,Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem normSq_exp_neg_I_mul (r : ℝ) : Complex.normSq (Complex.exp (-(Complex.I*(r:ℂ))))=1 := by
  rw [← mul_neg, ← Complex.ofReal_neg]
  exact normSq_exp_I_mul (-r)

theorem binaryScale_norm : Complex.normSq binaryScale=2 := by
  unfold binaryScale
  rw [Complex.normSq_mul,normSq_exp_neg_I_mul,mul_one]
  norm_num [Complex.normSq_apply]

theorem quaternaryScale_norm : Complex.normSq quaternaryScale=4 := by
  unfold quaternaryScale
  rw [Complex.normSq_mul,normSq_exp_neg_I_mul,mul_one]
  norm_num [Complex.normSq_apply]

theorem ternaryRoot_unit : ternaryRoot*conj ternaryRoot=1 := by
  simpa [rootPhase] using ternary_root_unit (1:ZMod 3)

theorem ternaryRoot_conj : conj ternaryRoot=ternaryRoot^2 := by
  have hn : ternaryRoot ≠ 0 := Complex.exp_ne_zero _
  have h : IsPrimitiveRoot ternaryRoot 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  apply mul_left_cancel₀ hn
  rw [ternaryRoot_unit, ← pow_succ',h.pow_eq_one]

theorem ternaryScale_norm : Complex.normSq ternaryScale=3 := by
  unfold ternaryScale
  rw [Complex.normSq_mul,normSq_exp_neg_I_mul,mul_one]
  have hu := ternaryRoot_unit
  rw [ternaryRoot_conj] at hu
  have he : (2+ternaryRoot)*conj (2+ternaryRoot)=3 := by
    simp only [map_add,map_ofNat,ternaryRoot_conj]
    linear_combination 2*ternaryRoot_sum + hu
  rw [Complex.mul_conj] at he
  exact_mod_cast he

#print axioms binary_coordinate_polar
#print axioms binary_vec_polar
#print axioms binary_vec_add_left
#print axioms binary_vec_add_right
#print axioms binary_phase_unit
#print axioms ternary_coordinate_polar
#print axioms ternary_vec_polar
#print axioms ternary_vec_add_left
#print axioms ternary_vec_add_right
#print axioms ternary_phase_unit
#print axioms binaryScale_norm
#print axioms ternaryScale_norm
#print axioms quaternaryScale_norm
end NaturalClock
