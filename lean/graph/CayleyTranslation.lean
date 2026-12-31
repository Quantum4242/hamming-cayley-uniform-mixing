import PhasePolarity
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Actual all-pairs mixing from the return-row criterion, and the
minimum distance three hypothesis implies ordinary quotient adjacency. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators Matrix Matrix.Norms.Operator
namespace NaturalClock

variable {W : Type*} [Fintype W] [DecidableEq W] [AddCommGroup W]

theorem cayley_exp_translation (S : Finset W) (c : ℂ) (x y : W) :
    NormedSpace.exp (c • CayleyPhysical.adj S) x y =
      NormedSpace.exp (c • CayleyPhysical.adj S) 0 (y-x) := by
  let A : Matrix W W ℂ := c • CayleyPhysical.adj S
  let e : W ≃ W := Equiv.addLeft x
  let R := Matrix.reindexAlgEquiv ℂ ℂ e
  have hc : Continuous R := by
    change Continuous (fun M : Matrix W W ℂ => M.submatrix e.symm e.symm)
    exact continuous_id.matrix_submatrix _ _
  have hA : R A=A := by
    ext i j
    change A (e.symm i) (e.symm j) = A i j
    unfold e
    rw [Equiv.addLeft_symm]
    change c • (if -x+j-(-x+i)∈S then (1:ℂ) else 0)=
      c • (if j-i∈S then (1:ℂ) else 0)
    have hh : -x+j-(-x+i)=j-i := by abel
    simp only [hh]
  have he := NormedSpace.map_exp R hc A
  rw [hA] at he
  have hh := congrArg (fun M : Matrix W W ℂ => M x y) he
  change NormedSpace.exp A (e.symm x) (e.symm y) = NormedSpace.exp A x y at hh
  unfold e at hh
  rw [Equiv.addLeft_symm] at hh
  change NormedSpace.exp A (-x+x) (-x+y)=NormedSpace.exp A x y at hh
  rw [neg_add_cancel, ← sub_eq_neg_add] at hh
  exact hh.symm

theorem ordinary_translation (S : Finset W) (h0 : 0∉S) (hs : ∀ z∈S,-z∈S)
    (t : ℝ) (x y : W) :
    CyclePilotMatrix.evolution ((SimpleGraph.addCayley (↑S:Set W)).adjMatrix ℂ) t x y =
      CyclePilotMatrix.evolution ((SimpleGraph.addCayley (↑S:Set W)).adjMatrix ℂ) t 0 (y-x) := by
  classical
  rw [ordinary_cayley_adj S h0 hs]
  exact cayley_exp_translation S _ x y

variable {q d:ℕ} [NeZero q]

def weight (x : V q d) : ℕ := (Finset.univ.filter fun i => x i≠0).card

def minDistanceThree (π : V q d →+ W) : Prop :=
  ∀ x : V q d, π x=0 → weight x≤2 → x=0

theorem along_one_weight (x : V q d) (hx : x∈hamDirections) : weight x≤1 := by
  obtain ⟨i,hi,hj⟩ := (hamDirections_iff x).mp hx
  unfold weight
  have hs : (Finset.univ.filter fun j => x j≠0) ⊆ {i} := by
    intro j hj'
    simp only [mem_filter, mem_univ, true_and] at hj'
    simp only [mem_singleton]
    by_contra hne
    exact hj' (hj j hne)
  simpa using Finset.card_le_card hs

theorem along_difference_weight (x y:V q d) (hx:x∈hamDirections) (hy:y∈hamDirections) :
    weight (x-y)≤2 := by
  obtain ⟨i,hi,hxi⟩ := (hamDirections_iff x).mp hx
  obtain ⟨j,hj,hyj⟩ := (hamDirections_iff y).mp hy
  unfold weight
  have hs : (Finset.univ.filter fun k => (x-y) k≠0) ⊆ {i,j} := by
    intro k hk
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton] at hk ⊢
    by_contra! hn
    exact hk (by simp [hxi k hn.1,hyj k hn.2])
  exact (Finset.card_le_card hs).trans (by
    exact (Finset.card_insert_le i {j}).trans_eq (by simp))

theorem ham_inj_of_distance (π : V q d →+ W) (h : minDistanceThree π) :
    Set.InjOn π ↑(hamDirections (q:=q) (d:=d)) := by
  intro x hx y hy he
  have hh : π (x-y)=0 := by rw [map_sub,he,sub_self]
  exact sub_eq_zero.mp (h (x-y) hh (along_difference_weight x y hx hy))

theorem ham_nonzero_image_of_distance (π : V q d →+ W) (h : minDistanceThree π) :
    0∉(hamDirections (q:=q) (d:=d)).image π := by
  intro hz
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hz
  have hzero := h x he ((along_one_weight x hx).trans (by decide))
  rw [hzero] at hx
  exact ham_zero hx

theorem quotient_symmetric (π : V q d →+ W) (x:W) (hx:x∈hamDirections.image π) :
    -x∈hamDirections.image π := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨-v,ham_symm v hv,map_neg π v⟩

theorem quotient_translation (π : V q d →+ W) (hm : minDistanceThree π)
    (t : ℝ) (x y:W) :
    CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) t x y =
      CyclePilotMatrix.evolution ((quotientGraph π).adjMatrix ℂ) t 0 (y-x) :=
  ordinary_translation _ (ham_nonzero_image_of_distance π hm) (quotient_symmetric π) t x y

#print axioms cayley_exp_translation
#print axioms ordinary_translation
#print axioms along_difference_weight
#print axioms ham_inj_of_distance
#print axioms ham_nonzero_image_of_distance
#print axioms quotient_translation
end NaturalClock
