import TorsionCoordinates
import BasisParityReadout
import Mathlib.Tactic

/-! Low/high binary coordinate isomorphism of character labels, and its exact Fourier splitting. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock.IndependentWalsh

def liftBit (a:ZMod 2) : ZMod 4 := if a=0 then 0 else 1
def highBit (x:ZMod 4) : ZMod 2 := if x=0 ∨ x=1 then 0 else 1
def lift {d:ℕ} (a:V 2 d): V 4 d:= fun i=>liftBit (a i)
def high {d:ℕ} (x:V 4 d): V 2 d:= fun i=>highBit (x i)

theorem scalar_encode_decode (x:ZMod 4): liftBit (lowScalar x)+doubleScalar (highBit x)=x := by
  fin_cases x <;> rfl

theorem scalar_low_encode (a h:ZMod 2): lowScalar (liftBit a+doubleScalar h)=a := by
  fin_cases a <;> fin_cases h <;> rfl

theorem scalar_high_encode (a h:ZMod 2): highBit (liftBit a+doubleScalar h)=h := by
  fin_cases a <;> fin_cases h <;> rfl

def bitsEquiv {d:ℕ} : (V 2 d × V 2 d) ≃ V 4 d where
  toFun s := lift s.1+double s.2
  invFun x := (low x, high x)
  left_inv := by
    rintro ⟨a,h⟩
    apply Prod.ext <;> funext i
    · exact scalar_low_encode (a i) (h i)
    · exact scalar_high_encode (a i) (h i)
  right_inv x := by funext i; exact scalar_encode_decode (x i)

def charLabel {d k:ℕ} (a h:V 2 d) (b:V 2 k): M4 d k :=
  (lift a+double h,b)

def tripleEquiv {d k:ℕ} : ((V 2 d × V 2 d) × V 2 k) ≃ M4 d k :=
  Equiv.prodCongr bitsEquiv (Equiv.refl _)

theorem charLabel_add_double {d k:ℕ} (a h p:V 2 d) (b:V 2 k):
    charLabel a h b+((double p,0):M4 d k)=charLabel a (h+p) b := by
  simp [charLabel,map_add,add_assoc]

theorem chi_double (h:ZMod 2) (x:ZMod 4): chi (doubleScalar h*x)=chi (h*lowScalar x) :=
  chi_four_double h x

theorem ch_double {d:ℕ} (h:V 2 d) (x:V 4 d): ch (double h) x=ch h (low x) := by
  unfold ch
  apply Finset.prod_congr rfl
  intro i hi
  exact chi_double (h i) (x i)

theorem mixed_label_factor {d k:ℕ} (a h:V 2 d) (b:V 2 k) (z:M4 d k) :
    mixedB (charLabel a h b) z=ch (lift a) z.1*ch h (low z.1)*ch b z.2 := by
  unfold mixedB charLabel
  rw [ch_add_left,ch_double]

#print axioms bitsEquiv
#print axioms tripleEquiv
#print axioms charLabel_add_double
#print axioms chi_double
#print axioms ch_double
#print axioms mixed_label_factor
end NaturalClock.IndependentWalsh
