import WalshPermutationParity
import Mathlib.Data.Fintype.Powerset

/-! Local four-offset geometry for dimension three, with a discrete signed
coefficient. The local certificate ranges over one parity direction and
its eight bit offsets; the inverse-pair restriction makes at most four
eligible offsets. No entire graph or connection set is enumerated. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

def scalarSign4 (z:ZMod 4) : ℤ := if z=0 then 1 else if z=2 then -1 else 0

theorem walsh_ch4_sign (z:ZMod 4) : walshSign (chi z)=scalarSign4 z := by
  have h (z:ZMod 4) : chi z = Complex.exp ((Real.pi:ℂ)*Complex.I*(z.val:ℂ)/2) := by
    simp only [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    change Complex.exp (2*(Real.pi:ℂ)*Complex.I*↑z.val/4)=_
    congr 1; ring
  have h0 : chi (0:ZMod 4)=1 := by simp
  have h1 : chi (1:ZMod 4)=Complex.I := by
    rw [h,show (1:ZMod 4).val=1 by decide,Nat.cast_one,mul_one]
    rw [show (Real.pi:ℂ)*Complex.I/2=(Real.pi:ℂ)/2*Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  have h2 : chi (2:ZMod 4)= -1 := by
    rw [h,show (2:ZMod 4).val=2 by decide,Nat.cast_ofNat]
    rw [show (Real.pi:ℂ)*Complex.I*2/2=(Real.pi:ℂ)*Complex.I by ring]
    exact Complex.exp_pi_mul_I
  have h3 : chi (3:ZMod 4)= -Complex.I := by
    rw [h,show (3:ZMod 4).val=3 by decide,Nat.cast_ofNat]
    rw [show (Real.pi:ℂ)*Complex.I*3/2=(Real.pi:ℂ)*Complex.I+(Real.pi:ℂ)/2*Complex.I by ring,
      Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_pi_div_two_mul_I]
    ring
  have hi : Complex.I≠1 := by intro h; have hh:=congrArg Complex.im h; norm_num at hh
  have hj : Complex.I≠ -1 := by intro h; have hh:=congrArg Complex.im h; norm_num at hh
  have hk : -Complex.I≠1 := by intro h; have hh:=congrArg Complex.im h; norm_num at hh
  fin_cases z
  · change walshSign (chi (0:ZMod 4))=scalarSign4 0; simp [h0,walshSign,scalarSign4]
  · change walshSign (chi (1:ZMod 4))=scalarSign4 1; norm_num [h1,walshSign,scalarSign4,hi,hj] <;> decide
  · change walshSign (chi (2:ZMod 4))=scalarSign4 2; norm_num [h2,walshSign,scalarSign4] <;> decide
  · change walshSign (chi (3:ZMod 4))=scalarSign4 3; norm_num [h3,walshSign,scalarSign4,hi,hj,hk] <;> decide

theorem walshSign_computable {d:ℕ} (a:Bit d) (x:V 4 d) :
    walshSign (ch (walshLift a) x)=scalarSign4 (dot (walshLift a) x) := by
  rw [show ch (walshLift a) x=chi (dot (walshLift a) x) from char_mul_sum _ _,walsh_ch4_sign]

def offsetWord (p h:Bit 3) : V 4 3 := fun i=>((p i).val+2*(h i).val:ℕ)

theorem offsetWord_join (p h:Bit 3) : offsetWord p h=walshJoin p h := by
  funext i
  change ((p i).val+2*(h i).val:ℕ)=((p i).val:ZMod 4)+doubleScalar (h i)
  generalize p i=x
  generalize h i=y
  fin_cases x <;> fin_cases y <;> rfl

def localSigned (p:Bit 3) (T:Finset (Bit 3)) (a:Bit 3) : ℤ :=
  ∑ h∈T,scalarSign4 (dot (walshLift a) (offsetWord p h))

def localActive (p:Bit 3) (T:Finset (Bit 3)) : Finset (Bit 3) :=
  Finset.univ.filter (fun a=>a≠0∧localSigned p T a≠0)

theorem localSigned_zero_row (p:Bit 3) (T:Finset (Bit 3)) :
    localSigned p T 0=(T.card:ℤ) := by
  unfold localSigned
  have he : walshLift (0:Bit 3)=0 := rfl
  rw [he]
  simp [dot,scalarSign4]

theorem local_four_offset_geometry :
    ∀ (p:Bit 3) (T:Finset (Bit 3)),
      (p≠0 ∧ (∀ h:Bit 3,h∈T → h+p∉T) ∧ T.card%2=0) →
      (T.card≤4 ∧
        (localActive p T).card=(if T.card=2 then 1 else 0) ∧
        ∀ a:Bit 3,a∈localActive p T → localSigned p T a=2 ∨ localSigned p T a= -2) := by
  decide

#print axioms walsh_ch4_sign
#print axioms walshSign_computable
#print axioms offsetWord_join
#print axioms localSigned_zero_row
#print axioms local_four_offset_geometry
end NaturalClock
