import CayleyPhysical
import QuotientEvolution
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! Exact ordinary Cayley quotient matrix bridge;
    no graph phase theorem is assumed. -/
noncomputable section
open Finset
open scoped BigOperators Matrix
namespace NaturalClock
variable {V W : Type*} [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W] [AddCommGroup V] [AddCommGroup W]

theorem cayley_incidence (π : V →+ W) (S : Finset V)
    (hinj : Set.InjOn π ↑S) :
    CayleyPhysical.adj S * incidence π =
      incidence π * CayleyPhysical.adj (S.image π) := by
  classical
  ext x w
  simp only [Matrix.mul_apply,CayleyPhysical.adj,incidence,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single (π x) (fun b hb h => by simp [Ne.symm h]) (by simp)]
  have he := Fintype.sum_equiv (Equiv.addLeft x)
    (fun s : V => if s∈S then (if π s=w-π x then (1:ℂ) else 0) else 0)
    (fun y : V => if y-x∈S then (if π y=w then (1:ℂ) else 0) else 0)
    (fun s => by
      change (if s∈S then (if π s=w-π x then (1:ℂ) else 0) else 0) =
        if (x+s)-x∈S then (if π (x+s)=w then 1 else 0) else 0
      simp only [add_comm x s,add_sub_cancel_right,map_add]
      simp only [eq_sub_iff_add_eq])
  rw [← he, ← Finset.sum_filter]
  rw [show (Finset.univ.filter fun a : V => a ∈ S) = S by ext a; simp]
  simp only [ite_true]
  change (∑ s ∈ S, if π s=w-π x then (1:ℂ) else 0) =
    (if w-π x ∈ S.image π then 1 else 0)
  rw [← Finset.sum_image (f:=fun z : W => if z=w-π x then (1:ℂ) else 0) hinj]
  by_cases h : w-π x ∈ S.image π
  · rw [ite_eq_left h]
    rw [Finset.sum_eq_single_of_mem (w-π x) h (fun b hb hne => by simp [hne])]
    simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b ≠ w-π x := fun he => h (he ▸ hb)
    simp [hne]

theorem cayley_quotient_evolution (π : V →+ W) (S : Finset V)
    (hinj : Set.InjOn π ↑S) (c : ℂ) (x : V) (w : W) :
    NormedSpace.exp (c • CayleyPhysical.adj (S.image π)) (π x) w =
      ∑ y ∈ (Finset.univ.filter fun z => π z=w),
        NormedSpace.exp (c • CayleyPhysical.adj S) x y :=
  scaled_incidence_readout π _ _ (cayley_incidence π S hinj) c x w

/-- Ordinary simple graph readout, adapted from the frozen QWM-07 GraphReadout. -/
theorem ordinary_cayley_adj (S : Finset V) (h0 : 0 ∉ S)
    (hs : ∀ x ∈ S, -x ∈ S) :
    (SimpleGraph.addCayley (↑S : Set V)).adjMatrix ℂ = CayleyPhysical.adj S := by
  classical
  have h (i j:V) : (SimpleGraph.addCayley (↑S : Set V)).Adj i j ↔ j-i∈S := by
    rw [SimpleGraph.addCayley_adj]
    simp only [Finset.mem_coe, ← sub_eq_neg_add]
    constructor
    · rintro ⟨_,h|h⟩
      · exact h
      · simpa only [neg_sub] using hs _ h
    · intro hx
      refine ⟨?_,Or.inl hx⟩
      rintro rfl
      rw [sub_self] at hx
      exact h0 hx
  ext i j
  simp only [SimpleGraph.adjMatrix_apply,h,CayleyPhysical.adj]

theorem ordinary_quotient_readout (π : V →+ W) (S : Finset V)
    (hinj : Set.InjOn π ↑S) (h0 : 0 ∉ S) (h0' : 0 ∉ S.image π)
    (hs : ∀ x ∈ S, -x∈S)
    (c : ℂ) (x : V) (w : W) :
    NormedSpace.exp (c • (SimpleGraph.addCayley (↑(S.image π) : Set W)).adjMatrix ℂ) (π x) w =
      ∑ y ∈ (Finset.univ.filter fun z => π z=w),
        NormedSpace.exp (c • (SimpleGraph.addCayley (↑S : Set V)).adjMatrix ℂ) x y := by
  classical
  have hsym : ∀ z ∈ S.image π, -z∈S.image π := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨-u,hs u hu, map_neg π u⟩
  rw [ordinary_cayley_adj S h0 hs,ordinary_cayley_adj (S.image π) h0' hsym]
  exact cayley_quotient_evolution π S hinj c x w

#print axioms cayley_incidence
#print axioms cayley_quotient_evolution
#print axioms ordinary_cayley_adj
#print axioms ordinary_quotient_readout
end NaturalClock
