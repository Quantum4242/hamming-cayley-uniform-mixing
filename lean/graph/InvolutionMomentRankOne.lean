import InvolutionMomentRankZero

/-! Ordinarily weighted rank-one five-dimensional base via two elementary
invertible coordinate transforms. -/
noncomputable section
open Finset
open scoped BigOperators
namespace NaturalClock.Moment

theorem moveRow_fixed {d : ℕ} (u : Word d) {s p j : Fin d}
    (hjs : j ≠ s) (hjp : j ≠ p) :
    rowMap (moveRow u s p) (delta j) = delta j := by
  funext i
  rw [rowMap_move]
  have hz : delta j s=0 := by simp [delta, Ne.symm hjs]
  rw [hz, zero_mul, add_zero]
  unfold delta
  have H : (Equiv.swap s p) i=j ↔ i=j := by
    have hj : (Equiv.swap s p) j=j := Equiv.swap_apply_of_ne_of_ne hjs hjp
    calc
      _ ↔ (Equiv.swap s p) i=(Equiv.swap s p) j := by rw [hj]
      _ ↔ i=j := (Equiv.swap s p).injective.eq_iff
  simp [H]

theorem rowMap_move_source {d : ℕ} (u : Word d) (s p : Fin d) :
    rowMap (moveRow u s p) (delta s)=u := by
  funext i
  exact (rowMap_delta _ _ _).trans (moveRow_source _ _ _ _)

def compRow {d : ℕ} (A B : Fin d → Word d) : Fin d → Word d :=
  fun i j => ∑ k, A i k * B k j

theorem rowMap_comp {d : ℕ} (A B : Fin d → Word d) (x : Word d) :
    rowMap (compRow A B) x = rowMap A (rowMap B x) := by
  classical
  funext i
  unfold rowMap compRow
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem rowMap_comp_inj {d : ℕ} (A B : Fin d → Word d)
    (hA : Function.Injective (rowMap A)) (hB : Function.Injective (rowMap B)) :
    Function.Injective (rowMap (compRow A B)) := by
  intro x y h
  simp only [rowMap_comp] at h
  exact hB (hA h)

theorem exists_one {d : ℕ} {u : Word d} (hu : u ≠ 0) : ∃ p, u p=1 := by
  by_contra! h
  apply hu
  funext i
  have hh := h i
  generalize he : u i = z at *
  fin_cases z
  · rfl
  · exact False.elim (hh rfl)

theorem exists_one_ne_zero {u : Word 5} (hu : u≠0) (hu0 : u≠delta 0) :
    ∃ p : Fin 5, p≠0 ∧ u p=1 := by
  by_contra! h
  have hother (i : Fin 5) (hi : i≠0) : u i=0 := by
    have hh := h i hi
    generalize he : u i = z at *
    fin_cases z
    · rfl
    · exact False.elim (hh rfl)
  obtain ⟨p,hp⟩ := exists_one hu
  have hp0 : p=0 := by
    by_contra hn
    rw [hother p hn] at hp
    exact zero_ne_one hp
  apply hu0
  funext i
  by_cases hi : i=0
  · subst i; subst p
    simpa [delta] using hp
  · simp [delta, hi, hother i hi]

theorem star_excludes_delta (p : Fin 5) : delta p ∉ support0 star := by
  fin_cases p <;> decide

/-- Build an injective row map whose first column is w and whose image of
one of the first two canonical basis vectors is u. This ensures that
the transported rank-zero correction support avoids the singleton u. -/
theorem move_two_columns (w u : Word 5) (hw : w≠0) (hu : u≠0) :
    ∃ (A : Fin 5 → Word 5), Function.Injective (rowMap A) ∧
      (∀ i, A i 0=w i) ∧
      (rowMap A (delta 0)=u ∨ rowMap A (delta 1)=u) := by
  obtain ⟨p,hp⟩ := exists_one hw
  let A := moveRow w 0 p
  have hA := moveRow_injective w 0 p hp
  have hA0 : rowMap A (delta 0)=w := rowMap_move_source w 0 p
  by_cases he : u=w
  · refine ⟨A,hA,moveRow_source w 0 p,Or.inl ?_⟩
    exact hA0.trans he.symm
  · have hAs : Function.Surjective (rowMap A) :=
      Finite.surjective_of_injective hA
    obtain ⟨v,hv⟩ := hAs u
    have hvn : v≠0 := by
      intro h
      rw [h,rowMap_zero] at hv
      exact hu hv.symm
    have hv0 : v≠delta 0 := by
      intro hh
      rw [hh,hA0] at hv
      exact he hv.symm
    obtain ⟨q,hq0,hq⟩ := exists_one_ne_zero hvn hv0
    let B := moveRow v 1 q
    have hB := moveRow_injective v 1 q hq
    have hB0 : rowMap B (delta 0)=delta 0 :=
      moveRow_fixed v (by decide : (0:Fin 5)≠1) hq0.symm
    have hB1 : rowMap B (delta 1)=v := rowMap_move_source v 1 q
    refine ⟨compRow A B,rowMap_comp_inj A B hA hB, ?_,Or.inr ?_⟩
    · intro i
      have hh : rowMap (compRow A B) (delta 0)=w := by
        rw [rowMap_comp,hB0,hA0]
      simpa [rowMap_delta] using congrFun hh i
    · rw [rowMap_comp,hB1,hv]

/-- Rank-zero even first moment correction with a specified forbidden
nonzero vector u. -/
theorem zero_gram_avoid (w u : Word 5) (hu : u≠0) :
    ∃ I : Finset (Word 5), 0 ∉ I ∧ u ∉ I ∧
      (∀ i, first I i=doubleScalar (w i)) ∧ (∀ i j, second I i j=0) := by
  by_cases hw : w=0
  · refine ⟨∅,by simp,by simp,?_,?_⟩
    · intro i; subst w; simp [first]
    · simp [second]
  · obtain ⟨A,hA,hcol,hbasis⟩ := move_two_columns w u hw hu
    let S := support0 star
    let T := S.map (rowEmbedding A hA)
    have H := zero_gram_transport A hA S star_second_zero
    refine ⟨T,map_zero_free A hA (support0_zero_free star),?_,?_,H.1⟩
    · intro hm
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hm
      rcases hbasis with hb | hb
      · have hx0 := hA (he.trans hb.symm)
        exact star_excludes_delta 0 (hx0 ▸ hx)
      · have hx1 := hA (he.trans hb.symm)
        exact star_excludes_delta 1 (hx1 ▸ hx)
    · intro i
      rw [show first T i = ∑ j, bitLift (A i j)*first S j from H.2 i]
      simp_rw [show ∀ j, first S j = if j=0 then 2 else 0 from star_first]
      simp [hcol, Finset.sum_ite_eq',doubleScalar_bitLift,mul_comm]

/-- Every rank-one Gram target, with arbitrary residual even first moment,
has an ordinary zero-free five-dimensional realization. -/
theorem rankOne_five (u w : Word 5) (hu : u≠0) :
    ∃ I : Finset (Word 5), 0 ∉ I ∧
      (∀ i, first I i=bitLift (u i)+doubleScalar (w i)) ∧
      (∀ i j, second I i j=u i*u j) := by
  obtain ⟨I,hI0,huI,hI1,hI2⟩ := zero_gram_avoid w u hu
  refine ⟨insert u I,by simp [hu.symm,hI0],?_,?_⟩
  · intro i
    unfold first
    rw [Finset.sum_insert huI, show (∑ x ∈ I, bitLift (x i))=doubleScalar (w i) from hI1 i]
  · intro i j
    unfold second
    rw [Finset.sum_insert huI, show (∑ x ∈ I,x i*x j)=0 from hI2 i j,add_zero]

#print axioms move_two_columns
#print axioms zero_gram_avoid
#print axioms rankOne_five
end NaturalClock.Moment
