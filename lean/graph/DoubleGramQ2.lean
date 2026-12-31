import TorsionCoordinates

/-! Dual-coordinate triangular block form of the intrinsic derivative.
    The two diagonal maps are precisely binary outer-product Gram sums. -/
noncomputable section
open Finset Classical BentFourier
open scoped BigOperators
namespace NaturalClock

variable {d k:ℕ}

def gramP (P:Finset (M4 d k)) (a:V 2 d) : V 2 d :=
  ∑ s∈P, dot a (low s.1) • low s.1

def gramQ (I:Finset (TT (M4 d k))) (c:V 2 k) : V 2 k :=
  ∑ r∈I, dot c r.val.2 • r.val.2

def crossMap (P:Finset (M4 d k)) (I:Finset (TT (M4 d k))) (c:V 2 k) : V 2 d :=
  (∑ s∈P, dot c s.2 • low s.1) +
    (∑ r∈I, dot c r.val.2 • (torsionCoords r).1)

theorem coord_pair_term (s:M4 d k) (a:V 2 d×V 2 k) :
    torsionCoords (pairTerm mixedB mixed_add mixed_unit mixed_exp4 s (mixedEmbed a)) =
       ((dot a.1 (low s.1)+dot a.2 s.2) • low s.1, 0) := by
  change torsionCoords (bitAction (twice mixed_exp4 s)
    (flipBit mixedB mixed_add mixed_unit s (mixedEmbed a)))=_
  rw [coords_bit,flip_mixedEmbed,coords_twice]
  simp

theorem coord_invol_term (r:TT (M4 d k)) (a:V 2 d×V 2 k) :
    torsionCoords (involTerm mixedB mixed_add mixed_unit r (mixedEmbed a)) =
       dot a.2 r.val.2 • torsionCoords r := by
  change torsionCoords (bitAction r (flipBit mixedB mixed_add mixed_unit r.val (mixedEmbed a)))=_
  rw [coords_bit,flip_mixedEmbed,torsion_low_zero,dot_zero_r,zero_add]

theorem coord_derivative (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (a:V 2 d×V 2 k) :
    torsionCoords (derivativeMap mixedB mixed_add mixed_unit mixed_exp4 P I (mixedEmbed a)) =
       (gramP P a.1+crossMap P I a.2,gramQ I a.2) := by
  change torsionCoords ((∑ s∈P,pairTerm mixedB mixed_add mixed_unit mixed_exp4 s (mixedEmbed a))+
    (∑ r∈I,involTerm mixedB mixed_add mixed_unit r (mixedEmbed a)))=_
  simp_rw [map_add,map_sum,coord_pair_term,coord_invol_term]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum,Prod.smul_fst,gramP,crossMap,add_smul,Finset.sum_add_distrib]
    abel
  · simp [Prod.snd_sum,gramQ,coords_snd]

theorem triangular_inj {A B:Type*} [AddCommGroup A] [Fintype A] [Zero B] (p:A→A) (q:B→B) (c:B→A) :
    Function.Injective (fun x:A×B => (p x.1+c x.2,q x.2)) ↔
      Function.Injective p ∧ Function.Injective q := by
  constructor
  · intro h
    have hp : Function.Injective p := by
      intro x y he
      have he' : (p x+c 0,q 0)=(p y+c 0,q 0) := by rw [he]
      exact congrArg Prod.fst (h (a₁:=(x,0)) (a₂:=(y,0)) he')
    refine ⟨hp,?_⟩
    intro x y he
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective hp (p 0+c y-c x)
    have hh : (p z+c x,q x)=(p 0+c y,q y) := by
      rw [hz,sub_add_cancel,he]
    exact congrArg Prod.snd (h (a₁:=(z,x)) (a₂:=(0,y)) hh)
  · rintro ⟨hp,hq⟩ x y hxy
    have hy : x.2=y.2 := hq (congrArg Prod.snd hxy)
    have hx : x.1=y.1 := hp (by
      have h := congrArg Prod.fst hxy
      change p x.1+c x.2=p y.1+c y.2 at h
      rw [hy] at h
      exact add_right_cancel h)
    exact Prod.ext hx hy

theorem derivative_iff_double_gram (P:Finset (M4 d k)) (I:Finset (TT (M4 d k))) :
    Function.Injective (derivativeMap mixedB mixed_add mixed_unit mixed_exp4 P I) ↔
      Function.Injective (gramP P) ∧ Function.Injective (gramQ I) := by
  have he : (fun a:V 2 d×V 2 k => torsionCoords
      (derivativeMap mixedB mixed_add mixed_unit mixed_exp4 P I (mixedEmbed a))) =
      (fun a => (gramP P a.1+crossMap P I a.2,gramQ I a.2)) := by
    funext a
    exact coord_derivative P I a
  have hcomp : Function.Injective
        (fun a:V 2 d×V 2 k => torsionCoords
          (derivativeMap mixedB mixed_add mixed_unit mixed_exp4 P I (mixedEmbed a))) ↔
        Function.Injective (derivativeMap mixedB mixed_add mixed_unit mixed_exp4 P I) := by
    constructor
    · intro h x y hxy
      obtain ⟨a,rfl⟩ := mixedEmbed_bij.2 x
      obtain ⟨b,rfl⟩ := mixedEmbed_bij.2 y
      exact congrArg mixedEmbed (h (congrArg torsionCoords hxy))
    · intro h x y hxy
      exact mixedEmbed_bij.1 (h (torsionCoords.injective hxy))
  exact hcomp.symm.trans (he ▸ triangular_inj (gramP P) (gramQ I) (crossMap P I))

/-- Arbitrary inverse-closed ordinary connection set, including non-linear,
on Z4^d × Z2^k at π/4. Both binary outer-product Gram maps must be injective. -/
theorem Q2_double_Gram (S:Finset (M4 d k)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) :
    (∀ i j,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) (Real.pi/4) i j‖^2=
      (Fintype.card (M4 d k):ℝ)⁻¹) ↔
      Function.Injective (gramP (pairReps S)) ∧
      Function.Injective (gramQ (involReps S)) :=
  (mixed_graph_Q2 S h0 hs).trans (derivative_iff_double_gram (pairReps S) (involReps S))

#print axioms coord_pair_term
#print axioms coord_invol_term
#print axioms coord_derivative
#print axioms triangular_inj
#print axioms derivative_iff_double_gram
#print axioms Q2_double_Gram
end NaturalClock
