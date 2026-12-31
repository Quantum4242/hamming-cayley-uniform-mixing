import InvolutionMomentSupport

/-! Linear transport of ordinary subset moment syndromes. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock.Moment

def rowMap {d : ℕ} (A : Fin d → Word d) (x : Word d) : Word d :=
  fun i => ∑ j, A i j * x j

def rowEmbedding {d : ℕ} (A : Fin d → Word d) (hA : Function.Injective (rowMap A)) :
    Word d ↪ Word d := ⟨rowMap A,hA⟩

theorem rowMap_zero {d : ℕ} (A : Fin d → Word d) : rowMap A 0 = 0 := by
  funext i
  simp [rowMap]

theorem map_zero_free {d : ℕ} (A : Fin d → Word d) (hA : Function.Injective (rowMap A))
    {I : Finset (Word d)} (hI : 0 ∉ I) : 0 ∉ I.map (rowEmbedding A hA) := by
  intro h
  obtain ⟨x,hx,he⟩ := Finset.mem_map.mp h
  have hx0 : x=0 := hA (he.trans (rowMap_zero A).symm)
  exact hI (hx0 ▸ hx)

theorem first_row_map {d : ℕ} (A : Fin d → Word d) (hA : Function.Injective (rowMap A))
    (I : Finset (Word d)) (i : Fin d) :
    first (I.map (rowEmbedding A hA)) i = phaseMoment I (A i) := by
  unfold first phaseMoment
  rw [Finset.sum_map]
  rfl

theorem second_row_map {d : ℕ} (A : Fin d → Word d) (hA : Function.Injective (rowMap A))
    (I : Finset (Word d)) (i j : Fin d) :
    second (I.map (rowEmbedding A hA)) i j =
    ∑ a, ∑ b, A i a * A j b * second I a b := by
  classical
  unfold second
  rw [Finset.sum_map]
  change (∑ x ∈ I, (∑ a, A i a * x a) * (∑ b, A j b * x b)) = _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro x hx
  ring

theorem zero_gram_linear_moment {d : ℕ} (I : Finset (Word d))
    (hI : ∀ i j, second I i j = 0) (a : Word d) :
    phaseMoment I a = ∑ i, bitLift (a i) * first I i := by
  rw [phaseMoment_eq]
  simp [hI]

theorem zero_gram_transport {d : ℕ} (A : Fin d → Word d)
    (hA : Function.Injective (rowMap A))
    (I : Finset (Word d)) (hI : ∀ i j, second I i j = 0) :
    (∀ i j, second (I.map (rowEmbedding A hA)) i j=0) ∧
    (∀ i, first (I.map (rowEmbedding A hA)) i = ∑ j, bitLift (A i j) * first I j) := by
  constructor
  · intro i j
    rw [second_row_map]
    simp [hI]
  · intro i
    rw [first_row_map]
    exact zero_gram_linear_moment I hI (A i)

/-- Any injective coordinate transport of the concrete q* support realizes
the even first syndrome specified by its first column, with zero Gram. -/
theorem star_transport (A : Fin 5 → Word 5) (hA : Function.Injective (rowMap A)) :
    ∃ I : Finset (Word 5), 0 ∉ I ∧
      (∀ i, first I i=doubleScalar (A i 0)) ∧ (∀ i j, second I i j=0) := by
  have H := zero_gram_transport A hA (support0 star) star_second_zero
  refine ⟨(support0 star).map (rowEmbedding A hA),
    map_zero_free A hA (support0_zero_free star), ?_, ?_⟩
  · intro i
    rw [H.2]
    simp_rw [star_first]
    simp [mul_ite, mul_zero, Finset.sum_ite_eq', doubleScalar_bitLift, mul_comm]
  · exact H.1

#print axioms first_row_map
#print axioms second_row_map
#print axioms zero_gram_transport
#print axioms star_transport
end NaturalClock.Moment
