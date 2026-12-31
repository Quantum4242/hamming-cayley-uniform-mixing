import Q1Field

/-! Coordinate reduction, doubling and signed phase of a Z4-code.
    No choice of Smith normal form or independent generators. -/
noncomputable section
open Finset BentFourier AddChar
open scoped BigOperators
namespace NaturalClock
def lowScalar : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2∣4) (ZMod 2)).toAddMonoidHom

def doubleScalar : ZMod 2 →+ ZMod 4 where
  toFun z := if z=0 then 0 else 2
  map_zero' := by simp
  map_add' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide

def halfScalar (z:ZMod 4) : ZMod 2 := if z=2 then 1 else 0

theorem low_double_scalar (z:ZMod 2) : lowScalar (doubleScalar z)=0 := by
  fin_cases z <;> decide

theorem double_low_scalar (z:ZMod 4) : doubleScalar (lowScalar z)=z+z := by
  fin_cases z <;> decide

theorem double_half_scalar (z:ZMod 4) (h:lowScalar z=0) : doubleScalar (halfScalar z)=z := by
  fin_cases z
  · change (0:ZMod 4)=0
    rfl
  · exact False.elim ((by decide : lowScalar (1:ZMod 4)≠0) h)
  · change (2:ZMod 4)=2
    rfl
  · exact False.elim ((by decide : lowScalar (3:ZMod 4)≠0) h)

theorem doubleScalar_inj : Function.Injective doubleScalar := by
  intro x y h
  fin_cases x <;> fin_cases y
  · rfl
  · exact False.elim ((by decide : (0:ZMod 4)≠2) h)
  · exact False.elim ((by decide : (2:ZMod 4)≠0) h)
  · rfl

def low {d:ℕ} : V 4 d →+ V 2 d where
  toFun x i := lowScalar (x i)
  map_zero' := by funext i; exact map_zero lowScalar
  map_add' x y := by funext i; exact map_add lowScalar (x i) (y i)

def double {d:ℕ} : V 2 d →+ V 4 d where
  toFun x i := doubleScalar (x i)
  map_zero' := by funext i; exact map_zero doubleScalar
  map_add' x y := by funext i; exact map_add doubleScalar (x i) (y i)

def half {d:ℕ} (x:V 4 d) : V 2 d := fun i => halfScalar (x i)

theorem double_inj {d:ℕ} : Function.Injective (double (d:=d)) := by
  intro x y h
  funext i
  exact doubleScalar_inj (congrFun h i)

theorem low_double {d:ℕ} (x:V 2 d) : low (double x)=0 := by
  funext i; exact low_double_scalar (x i)

theorem double_low {d:ℕ} (x:V 4 d) : double (low x)=x+x := by
  funext i; exact double_low_scalar (x i)

theorem double_half {d:ℕ} (x:V 4 d) (hx:low x=0) : double (half x)=x := by
  funext i; exact double_half_scalar (x i) (congrFun hx i)

def bsign (x : ZMod 2) : ℤ := if x=0 then 1 else -1
def qsign1 (x : ZMod 4) : ℤ := if x=0 then 1 else -1
def qsign {d:ℕ} (x:V 4 d) : ℤ := ∏ i, qsign1 (x i)

theorem bsign_add (x y:ZMod 2) : bsign (x+y)=bsign x*bsign y := by
  fin_cases x <;> fin_cases y <;> decide

theorem qsign1_shift (x:ZMod 4) (z:ZMod 2) :
    qsign1 (x+doubleScalar z)=qsign1 x*bsign ((1+lowScalar x)*z) := by
  fin_cases x <;> fin_cases z <;> decide

theorem bsign_char (x:ZMod 2) : (bsign x:ℂ)=chi x := by
  have h := binaryPair_char x 1
  simpa [binaryPair,bsign] using h

theorem bsign_prod {ι:Type*} (s:Finset ι) (f:ι→ZMod 2) :
    (∏ i∈s, bsign (f i))=bsign (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bsign]
  | insert a s ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,bsign_add]

theorem qsign_shift {d:ℕ} (x:V 4 d) (z:V 2 d) :
    qsign (x+double z)=qsign x*bsign (dot (1+low x) z) := by
  unfold qsign dot
  have h (i : Fin d) : qsign1 ((x+double z) i) =
      qsign1 (x i)*bsign ((1+low x) i*z i) := qsign1_shift (x i) (z i)
  simp_rw [h,Finset.prod_mul_distrib,bsign_prod]

theorem qsign_phase {d:ℕ} (x:V 4 d) : (qsign x:ℂ)=hammingPhase (-1) x := by
  unfold qsign hammingPhase
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases hz : x i=0 <;> simp [qsign1,rootPhase,hz]

theorem qsign_pm {d:ℕ} (x:V 4 d) : qsign x=1 ∨ qsign x= -1 := by
  unfold qsign
  have h (s:Finset (Fin d)) : (∏ i∈s, qsign1 (x i))=1 ∨
      (∏ i∈s,qsign1 (x i))= -1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      rcases ih with hp|hm
      · rw [hp,mul_one]
        unfold qsign1
        split <;> simp
      · rw [hm]
        unfold qsign1
        split <;> norm_num
  exact h Finset.univ

#print axioms double_low
#print axioms double_half
#print axioms double_inj
#print axioms qsign_shift
#print axioms qsign_phase
#print axioms qsign_pm
end NaturalClock
