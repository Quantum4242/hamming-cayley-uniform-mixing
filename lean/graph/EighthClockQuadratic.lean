import EighthClockSectorGraph
import WalshPermutationClock

/-! The actual odd-eighth high spectral row is a quadratic Boolean phase.
Its polarization is the signed coefficient matrix reduced modulo two. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 800000

def bitInt (x:ZMod 2) : ℤ := if x=0 then 0 else 1

theorem bitInt_xor (x y:ZMod 2) :
    bitInt (x+y)=bitInt x+bitInt y-2*bitInt x*bitInt y := by
  fin_cases x <;> fin_cases y <;> decide

theorem bitInt_mod (x:ZMod 2) : (bitInt x:ZMod 2)=x := by
  by_cases h:x=0
  · simp [bitInt,h]
  · have h1:x=1 := by
      fin_cases x
      · exact False.elim (h rfl)
      · rfl
    simp [bitInt,h1,show (1:ZMod 2)≠0 by decide]

def qExp (n:Bit d→ℤ) (x:Bit d) : ℤ :=
  -∑ p:Bit d,n p*bitInt (dot p x)

def quadraticRow (n:Bit d→ℤ) (x:Bit d) : ℂ :=
  Complex.I ^ qExp n x

def gramMap (n:Bit d→ℤ) (x:Bit d) : Bit d :=
  ∑ p:Bit d,((n p:ZMod 2)*dot p x) • p

theorem dot_add_right_local (p x y:Bit d) : dot p (x+y)=dot p x+dot p y := by
  unfold dot
  simp_rw [Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem gramMap_add (n:Bit d→ℤ) (x y:Bit d) :
    gramMap n (x+y)=gramMap n x+gramMap n y := by
  unfold gramMap
  simp_rw [dot_add_right_local,mul_add,add_smul,Finset.sum_add_distrib]

theorem gramMap_zero (n:Bit d→ℤ) : gramMap n 0=0 := by
  unfold gramMap dot
  simp

theorem phase_exp_add (n:Bit d→ℤ) (x y:Bit d) :
    qExp n (x+y)=qExp n x+qExp n y+2*∑ p:Bit d,n p*bitInt (dot p x)*bitInt (dot p y) := by
  unfold qExp
  simp_rw [dot_add_right_local, bitInt_xor,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hh (p:Bit d):n p*(2*bitInt (dot p x)*bitInt (dot p y))=2*(n p*bitInt (dot p x)*bitInt (dot p y)) := by ring
  simp_rw [hh,←Finset.mul_sum]
  ring

theorem quadraticRow_polar (n:Bit d→ℤ) (x y:Bit d) :
    quadraticRow n (x+y)=quadraticRow n x*quadraticRow n y*ch (gramMap n x) y := by
  unfold quadraticRow
  rw [phase_exp_add,zpow_add₀ Complex.I_ne_zero,zpow_add₀ Complex.I_ne_zero,zpow_mul,show (Complex.I:ℂ)^(2:ℤ)=-1 by norm_num [Complex.I_sq],walsh_neg_one_int]
  congr 1
  rw [walshBinary_cast,gramMap,walsh_dot_sum]
  congr 2
  push_cast
  simp_rw [walsh_dot_smul,bitInt_mod]

theorem quadraticRow_norm (n:Bit d→ℤ) (x:Bit d) : ‖quadraticRow n x‖=1 := by
  unfold quadraticRow
  rw [norm_zpow,Complex.norm_I,one_zpow]

theorem quadraticRow_unit (n:Bit d→ℤ) (x:Bit d) :
    quadraticRow n x*conj (quadraticRow n x)=1 := by
  rw [Complex.mul_conj,←Complex.sq_norm,quadraticRow_norm]
  norm_num

theorem phase_q_model (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (a h:Bit d) :
    physicalPhase ch S (Real.pi/8) (walshJoin a h)=
      physicalPhase ch S (Real.pi/8) (walshJoin a 0)*quadraticRow (walshCoeff S a) h := by
  classical
  unfold physicalPhase
  rw [walsh_lam S hs a h,walsh_lam S hs a 0]
  have hb (p:Bit d):ch p 0=1 := by simp [ch]
  simp_rw [hb,mul_one]
  have hbit (p:Bit d): ch p h-1= -2*(bitInt (dot p h):ℂ) := by
    rw [walshBinary_cast]
    by_cases hz:dot p h=0 <;> simp [bitInt,bsign,hz] <;> ring
  rw [show (∑ r∈involReps S,ch (walshLift a) r.val)+2*∑ p:Bit d,(walshCoeff S a p:ℂ)*ch p h =
    (∑ r∈involReps S,ch (walshLift a) r.val)+2*∑ p:Bit d,(walshCoeff S a p:ℂ)+
    ∑ p:Bit d,2*(walshCoeff S a p:ℂ)*(ch p h-1) by
    simp_rw [mul_assoc (2:ℂ),Finset.mul_sum,mul_sub,mul_one,Finset.sum_sub_distrib];ring]
  rw [mul_add,Complex.exp_add]
  congr 1
  unfold quadraticRow qExp
  conv_rhs => rw [←Complex.exp_pi_div_two_mul_I,←Complex.exp_int_mul]
  congr 1
  simp_rw [hbit]
  push_cast
  have he (p:Bit d) : (2:ℂ)*(walshCoeff S a p:ℂ)*(-2*(bitInt (dot p h):ℂ)) =
    -4*((walshCoeff S a p:ℂ)*(bitInt (dot p h):ℂ)) := by ring
  simp_rw [he,←Finset.mul_sum]
  ring

#print axioms quadraticRow_polar
#print axioms quadraticRow_unit
#print axioms phase_q_model
end EighthClock
