import ThinQuotientGraphCut
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Degenerate span and size-two-circuit endpoints. Distinct inverse pairs
prevent the optional odd relations at a two-column circuit. -/
noncomputable section
open Classical Finset BentFourier Module MeasureTheory
open scoped BigOperators ComplexConjugate
namespace ThinQuotient
open NaturalClock SwitchCorrelation

variable {J:Type*} [Fintype J] [DecidableEq J] {d k:ℕ}
variable {W:Type*} [AddCommGroup W] [Module (ZMod 2) W]

theorem three_nsmul_mixed (g:M4 d k) : (3:ℕ) • g=-g := by
  have h4:(4:ℕ) • g=0 := by
    change (2+2:ℕ) • g=0
    rw [add_nsmul,two_nsmul]
    exact mixed_exp4 g
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (3:ℕ) • g+(1:ℕ) • g := by rw [one_nsmul]
    _ = (4:ℕ) • g := by rw [← add_nsmul]
    _ = 0 := h4

theorem two_distinct_no_odd (s:J→M4 d k) (hm:Fintype.card J=2)
    (hinj:Function.Injective s) (hneg:∀ i j,s i≠ -s j) :
    ¬hasOddRelation s := by
  intro h
  obtain ⟨u,hu,hz⟩:=h
  let e:Fin 2≃J := (Fintype.equivFinOfCardEq hm).symm
  have hsum: (u (e 0)).val • s (e 0)+(u (e 1)).val • s (e 1)=0 := by
    unfold relationValue at hz
    rw [← Fintype.sum_equiv e _ _ (fun i=>rfl)] at hz
    simpa [Fin.sum_univ_two] using hz
  have hne : s (e 0)≠s (e 1) := fun h=> (by decide:(0:Fin 2)≠1) (e.injective (hinj h))
  rcases hu (e 0) with h0|h0 <;> rcases hu (e 1) with h1|h1
  · rw [h0,h1] at hsum
    change (1:ℕ) • s (e 0)+(1:ℕ) • s (e 1)=0 at hsum
    simp only [one_nsmul] at hsum
    exact hneg _ _ (eq_neg_of_add_eq_zero_left hsum)
  · rw [h0,h1] at hsum
    change (1:ℕ) • s (e 0)+(3:ℕ) • s (e 1)=0 at hsum
    simp only [one_nsmul] at hsum
    rw [three_nsmul_mixed,← sub_eq_add_neg] at hsum
    exact hne (sub_eq_zero.mp hsum)
  · rw [h0,h1] at hsum
    change (3:ℕ) • s (e 0)+(1:ℕ) • s (e 1)=0 at hsum
    simp only [one_nsmul] at hsum
    rw [three_nsmul_mixed,add_comm,← sub_eq_add_neg] at hsum
    exact hne (sub_eq_zero.mp hsum).symm
  · rw [h0,h1] at hsum
    change (3:ℕ) • s (e 0)+(3:ℕ) • s (e 1)=0 at hsum
    rw [three_nsmul_mixed,three_nsmul_mixed,← neg_add,neg_eq_zero] at hsum
    exact hneg _ _ (eq_neg_of_add_eq_zero_left hsum)

theorem two_cut_no_odd (P:Finset (M4 d k)) (hp:Disjoint P (P.image Neg.neg))
    (e:TT (M4 d k)) (hm:(mixedCut P e).card=2) :
    ¬hasOddRelation (fun j:mixedCut P e=>j.val) := by
  apply two_distinct_no_odd _ (by simpa using hm) Subtype.val_injective
  intro i j h
  have hi : i.val∈P := (Finset.mem_filter.mp i.property).1
  have hj : j.val∈P := (Finset.mem_filter.mp j.property).1
  have hn : i.val∈P.image Neg.neg := Finset.mem_image.mpr ⟨j.val,hj,h.symm⟩
  exact Finset.disjoint_left.mp hp hi hn

theorem cutTorsion_nonzero_linear (l:V 2 d→ₗ[ZMod 2] ZMod 2) (hl:l≠0) :
    (cutTorsion (k:=k) l).val≠0 := by
  intro hz
  apply hl
  have hv:double (functionalVector l)=0:=congrArg Prod.fst hz
  have hv':functionalVector l=0 := double_inj (by rw [hv,map_zero])
  apply LinearMap.ext
  intro v
  rw [← functionalVector_dot l v,hv']
  simp [dot]

theorem nonspanning_annihilator (p:J→W) (h:Submodule.span (ZMod 2) (Set.range p)≠⊤) :
    ∃ l:W→ₗ[ZMod 2] ZMod 2,l≠0 ∧ ∀ j,l (p j)=0 := by
  let S := Submodule.span (ZMod 2) (Set.range p)
  have hn:S.dualAnnihilator≠⊥ := by
    intro hb
    have he:=Subspace.dualAnnihilator_dualCoannihilator_eq (W:=S)
    rw [hb,Submodule.dualCoannihilator_bot] at he
    exact h he.symm
  obtain ⟨l,hl,hl'⟩:=(Submodule.ne_bot_iff _).mp hn
  refine ⟨l,hl',?_⟩
  intro j
  exact (Submodule.mem_dualAnnihilator (W:=S) l).mp hl _ (Submodule.subset_span (Set.mem_range_self j))

theorem nonspanning_empty_cut (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W)
    (hρ:Function.Surjective ρ)
    (h:Submodule.span (ZMod 2) (Set.range (projFamily P ρ))≠⊤) :
    ∃ l:V 2 d→ₗ[ZMod 2] ZMod 2,l≠0 ∧ mixedCut P (cutTorsion l)=∅ := by
  obtain ⟨l,hl,hzero⟩:=nonspanning_annihilator (projFamily P ρ) h
  refine ⟨l.comp ρ,?_,?_⟩
  · intro hcomp
    apply hl; ext v; obtain ⟨x,rfl⟩:=hρ v
    exact congrArg (fun f:V 2 d→ₗ[ZMod 2] ZMod 2=>f x) hcomp
  · apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨s,hs⟩
    obtain ⟨hp,hval⟩:=(cut_mem P (l.comp ρ) s).mp hs
    have hcross := cross_p P ρ l s hs
    have hh:=hzero ⟨s,hcross⟩
    exact zero_ne_one (hh.symm.trans hval)

theorem empty_cut_no_borel
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (l:V 2 d→ₗ[ZMod 2] ZMod 2) (hl:l≠0) (hcut:mixedCut P (cutTorsion l)=∅)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ ∀ i j, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t i j‖^2 ∂μ)=
        1/(Fintype.card (M4 d k):ℝ) := by
  intro hu
  let e:TT (M4 d k):=cutTorsion l
  have he:∀ r∈I,mixedB e.val r.val=1 := fun r _=>cut_involutions l r
  have hne:e.val≠0 := cutTorsion_nonzero_linear l hl
  have hc:=real_corr_moment mixedB mixed_add mixed_symm mixed_unit mixed_sum
    (connections P I) h0 hs μ (hu 0) e.val hne
  have hr (t:ℝ) : (physicalCorr mixedB (connections P I) t e.val).re=Fintype.card (M4 d k) := by
    rw [physical_corr_cut mixedB mixed_add mixed_symm mixed_unit P I hp hi hs e he]
    rw [show cutPairs mixedB P e.val=∅ from hcut]
    simp only [Finset.prod_empty,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [← Complex.ofReal_natCast,Complex.ofReal_re]
  simp_rw [hr,integral_const] at hc
  simp at hc

#print axioms two_distinct_no_odd
#print axioms two_cut_no_odd
#print axioms nonspanning_annihilator
#print axioms nonspanning_empty_cut
#print axioms empty_cut_no_borel
end ThinQuotient
