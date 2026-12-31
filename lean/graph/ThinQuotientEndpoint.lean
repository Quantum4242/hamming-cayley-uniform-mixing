import ThinQuotientKernel
import ThinQuotientScalar

/-! An actual graph and common finite random-time law lock for an independent
parity cut. The proof is matrix-exponential readout → character filtering →
binary independence → a nonnegative cosine power → concentration on quarter
clocks; no fixed-time hypothesis is made. -/
noncomputable section
open Classical Finset BentFourier
open scoped BigOperators
namespace ThinQuotient
open NaturalClock SwitchCorrelation

variable {d k:ℕ}

theorem independent_filtered {J:Type*} [Fintype J] [DecidableEq J] (s:J→M4 d k)
    (h:independentParity s) (t:ℝ) :
    (∑ u:J→Fin 4, if relationValue s u=0 then relationCoeff t u else 0) =
      (independentObservable (Fintype.card J) t:ℂ) := by
  rw [Finset.sum_eq_single (0:J→Fin 4)]
  · rw [relation_zero_word,if_pos rfl]
    simp [relationCoeff,cutCoeff,independentObservable,Finset.prod_const]
  · intro u hu hne
    rw [if_neg (fun hrel=>hne (independent_relation_zero s h _ hrel))]
  · simp

def mixedCut (P:Finset (M4 d k)) (e:TT (M4 d k)) :=
  cutPairs mixedB P e.val

theorem independent_physical_corr (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT (M4 d k)) (he:∀ r∈I,mixedB e.val r.val=1)
    (h:independentParity (fun j:mixedCut P e=>j.val)) (t:ℝ) :
    physicalCorr mixedB (connections P I) t e.val =
      (Fintype.card (M4 d k):ℂ) *
        (independentObservable (mixedCut P e).card t:ℂ) := by
  rw [physical_relation_cut mixedB mixed_add mixed_symm mixed_unit mixed_sum
    mixed_exp4 P I hp hi hs e he]
  change _ * (∑ u : (mixedCut P e)→Fin 4, if relationValue (fun j : mixedCut P e=>j.val) u=0
    then relationCoeff t u else 0) = _
  rw [independent_filtered _ h]
  simp

theorem independent_random_law_lock {L:Type*} [Fintype L]
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT (M4 d k)) (hne:e.val≠0) (he:∀ r∈I,mixedB e.val r.val=1)
    (hm:(mixedCut P e).Nonempty)
    (h:independentParity (fun j:mixedCut P e=>j.val))
    (w t:L→ℝ) (hw:∀ l,0≤w l) (hmass:∑ l,w l=1)
    (hu:∀ i j, ∑ l,w l*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) (t l) i j‖^2 =
        (Fintype.card (M4 d k):ℝ)⁻¹) :
    ∀ l,w l>0→quarter (t l) := by
  have hc := (finite_mixture_iff_corr mixedB mixed_add mixed_symm mixed_unit mixed_sum
    (connections P I) h0 hs t w hmass).mp hu e.val hne
  simp_rw [independent_physical_corr P I hp hi hs e he h] at hc
  have hz: (Fintype.card (M4 d k):ℂ) *
      (∑ l,(w l:ℂ)*(independentObservable (mixedCut P e).card (t l):ℂ))=0 := by
    rwa [Finset.mul_sum,Finset.sum_congr rfl (fun l _ =>
      show (Fintype.card (M4 d k):ℂ) * ((w l:ℂ)*(independentObservable (mixedCut P e).card (t l):ℂ)) =
      (w l:ℂ)*((Fintype.card (M4 d k):ℂ)*(independentObservable (mixedCut P e).card (t l):ℂ)) by ring)]
  have hn:(Fintype.card (M4 d k):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hr:= (mul_eq_zero.mp hz).resolve_left hn
  have hr' : ∑ l,w l*independentObservable (mixedCut P e).card (t l)=0 := by
    exact_mod_cast hr
  exact independent_law_lock _ (Finset.card_pos.mpr hm) w t hw hr'

#print axioms independent_filtered
#print axioms independent_physical_corr
#print axioms independent_random_law_lock
end ThinQuotient
