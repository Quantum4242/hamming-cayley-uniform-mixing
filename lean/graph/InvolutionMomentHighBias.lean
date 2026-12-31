import InvolutionMomentRankSix
import InvolutionMomentBias

/-! Bias control specialized to the actual Boolean correction map. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators
namespace NaturalClock.Moment

def gramCol (f : Word 5 → ZMod 2) (i : Fin 5) : Word 5 :=
  fun j=>secondFun f j i

theorem bias_vanish_column (f : Word 5 → ZMod 2) (a : Word 5) (i : Fin 5)
    (h : NaturalClock.dot a (gramCol f i)=1) :
    bias (highCorrection f) a=0 := by
  let t := coeffUnit ({i}:Index)
  have he := Fintype.sum_equiv (Equiv.addRight t)
    (fun q : Coeff => ch a (highCorrection f (q+t)))
    (fun q : Coeff => ch a (highCorrection f q)) (fun q=>rfl)
  change (∑ q : Coeff,ch a (highCorrection f (q+t))) = bias (highCorrection f) a at he
  have hh (q : Coeff) : ch a (highCorrection f (q+t)) =
      ch a (highCorrection f q)*(-1) := by
    change ch a (highCorrection f (q+coeffUnit {i}))=_
    rw [highCorrection_linear_shift,ch_add_right]
    change _*ch a (gramCol f i)=_
    rw [ch_dot _ (gramCol f i),h,chi_one]
  simp_rw [hh,← Finset.sum_mul] at he
  change bias (highCorrection f) a *(-1)=bias (highCorrection f) a at he
  linear_combination he/(-2)

theorem bias_high_bound (f : Word 5 → ZMod 2) (a : Word 5) (ha : a≠0) :
    ‖bias (highCorrection f) a‖ ≤ (Fintype.card Coeff : ℝ)/8 :=
  quadratic_bias_bound (polarChar a) (polarChar_zeroL a) (polarChar_addL a)
    (polarChar_addR a) (fun q=>ch a (highCorrection f q))
    (correctionChar_unit f a) (correctionChar_polar f a) (radical_rank_six_bound a ha)

def transposeRows {d : ℕ} (A : Fin d → Word d) : Fin d → Word d := fun i j=>A j i

theorem dot_transpose_row {d : ℕ} (A : Fin d → Word d) (a x : Word d) :
    NaturalClock.dot (rowMap (transposeRows A) a) x =
      NaturalClock.dot a (rowMap A x) := by
  classical
  unfold NaturalClock.dot rowMap transposeRows
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem dot_delta_right {d : ℕ} (x : Word d) (i : Fin d) :
    NaturalClock.dot x (delta i)=x i := by
  classical
  unfold NaturalClock.dot delta
  simp [mul_ite,Finset.sum_ite_eq']

theorem transpose_inj {d : ℕ} (A : Fin d → Word d)
    (hA : Function.Injective (rowMap A)) :
    Function.Injective (rowMap (transposeRows A)) := by
  have hs : Function.Surjective (rowMap A) := Finite.surjective_of_injective hA
  intro a b h
  funext i
  obtain ⟨x,hx⟩ := hs (delta i)
  have hh : NaturalClock.dot (rowMap (transposeRows A) a) x =
      NaturalClock.dot (rowMap (transposeRows A) b) x := congrArg (fun r=>NaturalClock.dot r x) h
  rw [dot_transpose_row,dot_transpose_row,hx,dot_delta_right,dot_delta_right] at hh
  exact hh

def annSet (u v : Word 5) : Finset (Word 5) :=
  univ.filter (fun a=>a≠0 ∧ NaturalClock.dot a u=0 ∧ NaturalClock.dot a v=0)

theorem annSet_coord_card : (annSet (delta 0) (delta 1)).card=7 := by decide

/-- Two different nonzero vectors over the binary field are independent.
The constructive row transforms reduce their annihilator size to the two
coordinate equations, counted by a 32-word arithmetic check only. -/
theorem annSet_card_le (u v : Word 5) (hu : u≠0) (hv : v≠0) (huv : u≠v) :
    (annSet u v).card≤7 := by
  classical
  obtain ⟨A,hA,hcol,hv'⟩ := move_two_columns u v hu hv
  have huA : rowMap A (delta 0)=u := by
    funext i; rw [rowMap_delta,hcol]
  have hvA : rowMap A (delta 1)=v := by
    rcases hv' with h | h
    · exact False.elim (huv (huA.symm.trans h))
    · exact h
  rw [← annSet_coord_card]
  apply Finset.card_le_card_of_injOn (rowMap (transposeRows A))
  · intro a ha
    have h : a≠0 ∧ NaturalClock.dot a u=0 ∧ NaturalClock.dot a v=0 :=
      (Finset.mem_filter.mp ha).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_,?_,?_⟩
    · intro hm
      apply h.1
      exact transpose_inj A hA (hm.trans (rowMap_zero _).symm)
    · rw [dot_transpose_row,huA,h.2.1]
    · rw [dot_transpose_row,hvA,h.2.2]
  · intro a ha b hb h
    exact transpose_inj A hA h

theorem highCorrection_surj (f : Word 5 → ZMod 2) (i j : Fin 5)
    (hi : gramCol f i≠0) (hj : gramCol f j≠0) (hij : gramCol f i≠gramCol f j) :
    Function.Surjective (highCorrection f) := by
  classical
  let S := annSet (gramCol f i) (gramCol f j)
  apply surjective_of_bias_bound _ S
  · simp [S,annSet]
  · exact annSet_card_le _ _ hi hj hij
  · intro a ha hna
    have h : ¬(NaturalClock.dot a (gramCol f i)=0 ∧ NaturalClock.dot a (gramCol f j)=0) := by
      intro he
      exact hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,he⟩)
    by_cases hi0 : NaturalClock.dot a (gramCol f i)=0
    · have hj1 : NaturalClock.dot a (gramCol f j)=1 := by
        have hj0 : NaturalClock.dot a (gramCol f j)≠0 := fun he=>h ⟨hi0,he⟩
        generalize NaturalClock.dot a (gramCol f j) = z at *
        fin_cases z
        · exact False.elim (hj0 rfl)
        · rfl
      exact bias_vanish_column f a j hj1
    · have hi1 : NaturalClock.dot a (gramCol f i)=1 := by
        generalize NaturalClock.dot a (gramCol f i)=z at *
        fin_cases z
        · exact False.elim (hi0 rfl)
        · rfl
      exact bias_vanish_column f a i hi1
  · intro a ha
    exact bias_high_bound f a ((Finset.mem_filter.mp ha).2.1)

#print axioms bias_vanish_column
#print axioms bias_high_bound
#print axioms annSet_card_le
#print axioms highCorrection_surj
end NaturalClock.Moment
