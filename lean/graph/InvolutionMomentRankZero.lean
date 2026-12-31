import InvolutionMomentTransport

/-! Explicit invertible binary coordinate transports for the low-rank base. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock.Moment

def delta {d : ℕ} (p : Fin d) : Word d :=
  fun j => if j=p then 1 else 0

theorem delta_self {d : ℕ} (p : Fin d) : delta p p=1 := by simp [delta]

theorem rowMap_delta {d : ℕ} (A : Fin d → Word d) (p i : Fin d) :
    rowMap A (delta p) i = A i p := by
  classical
  unfold rowMap delta
  simp [mul_ite, Finset.sum_ite_eq']

/-- Swap source coordinate s into p, then add its value times u+e_p.
For u_p=1 this is invertible and carries e_s to u. -/
def moveRow {d : ℕ} (u : Word d) (s p : Fin d) : Fin d → Word d :=
  fun i j => delta ((Equiv.swap s p) i) j + delta s j * (u i + delta p i)

theorem rowMap_move {d : ℕ} (u x : Word d) (s p i : Fin d) :
    rowMap (moveRow u s p) x i =
      x ((Equiv.swap s p) i) + x s * (u i + delta p i) := by
  classical
  unfold rowMap moveRow
  simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp [delta, ite_mul, Finset.sum_ite_eq']
  · have he : (∑ j, delta s j * (u i + delta p i) * x j) =
        (u i + delta p i) * ∑ j, delta s j * x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [he]
    simp [delta, ite_mul, Finset.sum_ite_eq', mul_comm]

theorem moveRow_injective {d : ℕ} (u : Word d) (s p : Fin d) (hu : u p=1) :
    Function.Injective (rowMap (moveRow u s p)) := by
  intro x y h
  have hp := congrFun h p
  rw [rowMap_move, rowMap_move, Equiv.swap_apply_right, hu, delta_self] at hp
  have h11 : (1:ZMod 2)+1=0 := by decide
  rw [h11, mul_zero, add_zero, mul_zero, add_zero] at hp
  funext i
  have he := congrFun h ((Equiv.swap s p) i)
  rw [rowMap_move, rowMap_move, Equiv.swap_apply_self, hp] at he
  exact add_right_cancel he

theorem moveRow_source {d : ℕ} (u : Word d) (s p i : Fin d) :
    moveRow u s p i s = u i := by
  unfold moveRow
  rw [delta_self, one_mul]
  have H : delta ((Equiv.swap s p) i) s=delta p i := by
    unfold delta
    have hh : s = (Equiv.swap s p) i ↔ i=p := by
      constructor
      · intro h
        apply (Equiv.swap s p).injective
        rw [Equiv.swap_apply_right, ← h]
      · rintro rfl
        rw [Equiv.swap_apply_right]
    simp [hh]
  rw [H]
  have h : delta p i + delta p i = 0 := by
    generalize delta p i = z
    fin_cases z <;> decide
  rw [add_left_comm, h, add_zero]

/-- All rank-zero binary Gram targets in dimension five, with arbitrary even
first moments, are realized by genuine ordinary subsets. -/
theorem rankZero_five (w : Word 5) :
    ∃ I : Finset (Word 5), 0 ∉ I ∧
      (∀ i, first I i=doubleScalar (w i)) ∧ (∀ i j, second I i j=0) := by
  by_cases h0 : w=0
  · refine ⟨∅, by simp, ?_, ?_⟩
    · intro i; subst w; simp [first]
    · simp [second]
  · obtain ⟨p,hp⟩ : ∃ p, w p=1 := by
      by_contra! h
      apply h0
      funext i
      have hh := h i
      generalize he : w i = z at *
      fin_cases z
      · rfl
      · exact False.elim (hh rfl)
    let A := moveRow w 0 p
    have hA := moveRow_injective w 0 p hp
    obtain ⟨I,hI0,hI1,hI2⟩ := star_transport A hA
    refine ⟨I,hI0,?_,hI2⟩
    intro i
    rw [hI1,show A i 0=w i from moveRow_source w 0 p i]

#print axioms moveRow_injective
#print axioms moveRow_source
#print axioms rankZero_five
end NaturalClock.Moment
