import ExponentFourGraph

/-! Explicit perfect pairing on Z4^d × Z2^k and a canonical decomposition
of every ordinary inverse-closed connection set. -/
noncomputable section
open Finset Classical BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock

abbrev M4 (d k:ℕ) := V 4 d × V 2 k
def mixedB {d k:ℕ} (a x:M4 d k) : ℂ := ch a.1 x.1*ch a.2 x.2

theorem mixed_add {d k:ℕ} (a x y:M4 d k) :
    mixedB (a+x) y=mixedB a y*mixedB x y := by
  simp only [mixedB,Prod.fst_add,Prod.snd_add,ch_add_left]
  ring

theorem mixed_symm {d k:ℕ} (a x:M4 d k) : mixedB a x=mixedB x a := by
  unfold mixedB
  rw [ch_symm a.1 x.1,ch_symm a.2 x.2]

theorem mixed_unit {d k:ℕ} (a x:M4 d k) : mixedB a x*conj (mixedB a x)=1 := by
  rw [Complex.mul_conj,← Complex.sq_norm]
  simp [mixedB,norm_mul,ch_norm]

theorem mixed_sum {d k:ℕ} (a:M4 d k) :
    ∑ x,mixedB a x=if a=0 then (Fintype.card (M4 d k):ℂ) else 0 := by
  classical
  unfold mixedB
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum,← sum_mul,vector_sum]
  by_cases h1:a.1=0 <;> by_cases h2:a.2=0 <;>
    simp [h1,h2,Prod.ext_iff,Fintype.card_prod,Fintype.card_fun,ZMod.card]

theorem mixed_exp4 {d k:ℕ} (a:M4 d k) : (a+a)+(a+a)=0 := by
  apply Prod.ext
  · funext i
    change a.1 i+a.1 i+(a.1 i+a.1 i)=0
    generalize a.1 i=z
    fin_cases z <;> decide
  · funext i
    change a.2 i+a.2 i+(a.2 i+a.2 i)=0
    generalize a.2 i=z
    fin_cases z <;> decide

variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

def pairReps (S:Finset G) : Finset G :=
  S.filter fun x => Fintype.equivFin G x < Fintype.equivFin G (-x)

def involReps (S:Finset G) : Finset (TT G) :=
  Finset.univ.filter fun r => r.val∈S

theorem torsion_neg_eq (r:TT G) : -r.val=r.val := by
  exact (eq_neg_of_add_eq_zero_left r.property).symm

theorem pair_disjoint (S:Finset G) :
    Disjoint (pairReps S) ((pairReps S).image Neg.neg) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp hy
  have h1 := (Finset.mem_filter.mp hx).2
  have h2 := (Finset.mem_filter.mp hy').2
  simp only [neg_neg] at h1
  exact (not_lt_of_ge h1.le) h2

theorem invol_disjoint (S:Finset G) :
    Disjoint ((pairReps S)∪(pairReps S).image Neg.neg)
      ((involReps S).image Subtype.val) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_union.mp hx with h|h
  · have hh := (Finset.mem_filter.mp h).2
    rw [torsion_neg_eq r] at hh
    exact (lt_irrefl _) hh
  · obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have h1 : y=r.val := by
      rw [← torsion_neg_eq r,← he,neg_neg]
    subst y
    have hh := (Finset.mem_filter.mp hy).2
    rw [torsion_neg_eq r] at hh
    exact (lt_irrefl _) hh

theorem connections_eq (S:Finset G) (hs:∀ x∈S,-x∈S) :
    connections (pairReps S) (involReps S)=S := by
  classical
  ext x
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_union.mp h with h|h
      · exact (Finset.mem_filter.mp h).1
      · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        exact hs y (Finset.mem_filter.mp hy).1
    · obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hr).2
  · intro hx
    rcases lt_trichotomy (Fintype.equivFin G x) (Fintype.equivFin G (-x)) with h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩))
    · have he : x= -x := (Fintype.equivFin G).injective h
      have ht:x+x=0 := by conv_rhs => rw [← add_neg_cancel x]; rw [← he]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨x,ht⟩,Finset.mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨-x,Finset.mem_filter.mpr ⟨hs x hx,by simpa using h⟩,neg_neg x⟩))

theorem mixed_graph_Q2 {d k:ℕ} (S:Finset (M4 d k)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) (Real.pi/4) i j‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
      Function.Injective (derivativeMap mixedB mixed_add mixed_unit mixed_exp4
        (pairReps S) (involReps S)) := by
  have he := connections_eq S hs
  have h := exponent_four_graph_criterion mixedB mixed_add mixed_symm mixed_unit
    (by intro a; by_cases hz:a=0 <;> simpa [hz] using mixed_sum a) mixed_exp4
    (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S)
    (by rw [he]; exact h0) (by rw [he]; exact hs)
  have hA : (SimpleGraph.addCayley (↑(connections (pairReps S) (involReps S)):Set (M4 d k))).adjMatrix ℂ =
      (SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ := by
    ext i j
    simp only [SimpleGraph.adjMatrix_apply]
    have hh : (SimpleGraph.addCayley (↑(connections (pairReps S) (involReps S)):Set (M4 d k))).Adj i j ↔
        (SimpleGraph.addCayley (↑S:Set (M4 d k))).Adj i j := by rw [he]
    by_cases h' : (SimpleGraph.addCayley (↑S:Set (M4 d k))).Adj i j
    · rw [ite_eq_left (hh.mpr h'),ite_eq_left h']
    · rw [ite_eq_right (fun h'' => h' (hh.mp h'')),ite_eq_right h']
  rw [← hA]
  exact h

#print axioms mixed_add
#print axioms mixed_sum
#print axioms mixed_exp4
#print axioms pair_disjoint
#print axioms invol_disjoint
#print axioms connections_eq
#print axioms mixed_graph_Q2
end NaturalClock
