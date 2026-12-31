import InvolutionMomentRankOne

/-! The 5D quadratic perturbation coefficient model.  All sums are symbolic;
the redundant high-degree coefficients are ignored, not enumerated. -/
noncomputable section
open Finset BentFourier BentCayleyBridge AddChar
open scoped BigOperators ComplexConjugate
namespace NaturalClock.Moment

abbrev Index := Finset (Fin 5)
abbrev Coeff := Index → ZMod 2

def coeffSet : Finset Index := univ.filter (fun s => s.card≤2)
def evalQ (c : Coeff) : Word 5 → ZMod 2 := poly coeffSet c
def coeffUnit (s : Index) : Coeff := fun t => if t=s then 1 else 0

theorem evalQ_add (c r : Coeff) : evalQ (c+r)=evalQ c+evalQ r := by
  funext x
  unfold evalQ poly
  simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem evalQ_zero : evalQ 0=0 := by
  funext x
  simp [evalQ,poly]

theorem evalQ_unit (s : Index) (hs : s.card≤2) :
    evalQ (coeffUnit s)=mono s := by
  classical
  funext x
  unfold evalQ poly coeffUnit
  simp [ite_mul, coeffSet,hs]

theorem evalQ_gram_zero (c : Coeff) (i j : Fin 5) :
    secondFun (evalQ c) i j=0 :=
  quadratic_binary_gram_zero (by decide) coeffSet c
    (fun s hs => (Finset.mem_filter.mp hs).2) i j

def highCorrection (f : Word 5 → ZMod 2) (c : Coeff) : Word 5 :=
  fun i => corr2 f (evalQ c) i

def polarB (a : Word 5) (c r : Coeff) : ZMod 2 :=
  ∑ x : Word 5, NaturalClock.dot a x * evalQ c x * evalQ r x

theorem polarB_addL (a : Word 5) (c r s : Coeff) :
    polarB a (c+r) s = polarB a c s + polarB a r s := by
  unfold polarB
  simp_rw [evalQ_add, Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

theorem polarB_addR (a : Word 5) (c r s : Coeff) :
    polarB a c (r+s) = polarB a c r + polarB a c s := by
  unfold polarB
  simp_rw [evalQ_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem polarB_zeroL (a : Word 5) (c : Coeff) : polarB a 0 c=0 := by
  simp [polarB,evalQ_zero]

theorem polarB_symm (a : Word 5) (c r : Coeff) : polarB a c r=polarB a r c := by
  unfold polarB
  exact Finset.sum_congr rfl (fun x _=>by ring)

theorem dotCorrection_polar (f : Word 5 → ZMod 2) (a : Word 5) (c r : Coeff) :
    NaturalClock.dot a (highCorrection f (c+r)) =
      NaturalClock.dot a (highCorrection f c)+NaturalClock.dot a (highCorrection f r)-
      polarB a c r := by
  classical
  have hp : (∑ i : Fin 5, a i * ∑ x : Word 5, x i * evalQ c x * evalQ r x) =
      polarB a c r := by
    unfold polarB NaturalClock.dot
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have H (i : Fin 5) : corr2 f (evalQ (c+r)) i =
      corr2 f (evalQ c) i+corr2 f (evalQ r) i-
      ∑ x : Word 5, x i*evalQ c x*evalQ r x := by
    rw [evalQ_add]
    exact corr2_polar _ _ _ _ (evalQ_gram_zero c i i) (evalQ_gram_zero r i i)
  unfold NaturalClock.dot highCorrection
  simp_rw [H,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,hp]

theorem ch_dot (a x : Word 5) : ch a x=chi (NaturalClock.dot a x) := by
  exact NaturalClock.char_mul_sum univ (fun i=>a i*x i)

theorem chi_one : chi (1:ZMod 2)=(-1:ℂ) := by
  have h := NaturalClock.binaryPair_char 1 1
  simpa [NaturalClock.binaryPair] using h.symm

theorem chi_unit2 (z : ZMod 2) : chi z * conj (chi z)=1 := by
  fin_cases z
  · change chi (0:ZMod 2)*conj (chi 0)=1; simp
  · change chi (1:ZMod 2)*conj (chi 1)=1; rw [chi_one]; simp

theorem neg_eq_self2 (z : ZMod 2) : -z=z := by
  fin_cases z
  · change -(0:ZMod 2)=0; decide
  · change -(1:ZMod 2)=1; decide

def polarChar (a : Word 5) (c r : Coeff) : ℂ :=
  chi (polarB a c r)

theorem polarChar_zeroL (a : Word 5) (r : Coeff) :
    polarChar a 0 r=1 := by simp [polarChar,polarB_zeroL]

theorem polarChar_addL (a : Word 5) (c r s : Coeff) :
    polarChar a (c+r) s=polarChar a c s*polarChar a r s := by
  simp [polarChar,polarB_addL,map_add_eq_mul]

theorem polarChar_addR (a : Word 5) (c r s : Coeff) :
    polarChar a c (r+s)=polarChar a c r*polarChar a c s := by
  simp [polarChar,polarB_addR,map_add_eq_mul]

theorem correctionChar_unit (f : Word 5 → ZMod 2) (a : Word 5) (c : Coeff) :
    ch a (highCorrection f c)*conj (ch a (highCorrection f c))=1 := by
  rw [ch_dot]
  exact chi_unit2 _

theorem correctionChar_polar (f : Word 5 → ZMod 2) (a : Word 5) (c r : Coeff) :
    ch a (highCorrection f (c+r)) =
      ch a (highCorrection f c)*ch a (highCorrection f r)*polarChar a c r := by
  simp_rw [ch_dot, dotCorrection_polar, polarChar, sub_eq_add_neg, neg_eq_self2, map_add_eq_mul]

/-- Every single-coordinate linear toggle has first moments zero mod four
(counts 8 or 16). This is only a fixed five-dimensional scalar check. -/
theorem lin_first_zero (i j : Fin 5) : firstFun (fun x => x i) j = 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem evalQ_lin (i : Fin 5) : evalQ (coeffUnit {i})=fun x => x i := by
  rw [evalQ_unit _ (by simp)]
  funext x
  simp [mono]

theorem linear_correction (f : Word 5 → ZMod 2) (i j : Fin 5) :
    highCorrection f (coeffUnit {i}) j = secondFun f j i := by
  unfold highCorrection corr2 corr4
  rw [evalQ_lin,firstFun_add,lin_first_zero,add_zero]
  have h : firstFun f j-doubleScalar (∑ x : Word 5, x j*f x*x i)-firstFun f j =
      -doubleScalar (secondFun f j i) := by
    unfold secondFun
    have hsum : (∑ x : Word 5,x j*f x*x i) = ∑ x : Word 5, x j*x i*f x :=
      Finset.sum_congr rfl (fun x _=>by ring)
    rw [hsum]; ring
  rw [h,← map_neg,neg_eq_self2]
  generalize secondFun f j i=z
  fin_cases z
  · change halfScalar (doubleScalar 0)=0; decide
  · change halfScalar (doubleScalar 1)=1; decide

theorem highCorrection_linear_shift (f : Word 5 → ZMod 2) (c : Coeff) (i : Fin 5) :
    highCorrection f (c+coeffUnit {i}) =
      highCorrection f c + fun j=>secondFun f j i := by
  funext j
  unfold highCorrection
  rw [evalQ_add,corr2_polar f (evalQ c) (evalQ (coeffUnit {i})) j
    (evalQ_gram_zero c j j) (evalQ_gram_zero _ j j)]
  have hz : (∑ x : Word 5,x j*evalQ c x*evalQ (coeffUnit {i}) x)=0 := by
    rw [evalQ_lin]
    have h : (∑ x : Word 5,x j*evalQ c x*x i) =
        ∑ x : Word 5,x j*x i*evalQ c x :=
      Finset.sum_congr rfl (fun x _=>by ring)
    rw [h]
    exact evalQ_gram_zero c j i
  rw [hz,sub_zero]
  change _ + highCorrection f (coeffUnit {i}) j =
      _ + secondFun f j i
  rw [linear_correction]

#print axioms dotCorrection_polar
#print axioms correctionChar_polar
#print axioms linear_correction
#print axioms highCorrection_linear_shift
end NaturalClock.Moment
