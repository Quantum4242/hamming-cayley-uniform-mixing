import ThinQuotientCircuit
import ThinQuotientBorel

/-! Circuit readout at arbitrary real time. For an even circuit, the exact
positive or square polynomial forces impossibility or the eighth clock.
Includes the physical scalar readout, avoiding any graph enumeration. -/
noncomputable section
open Classical Finset BentFourier
open scoped BigOperators
namespace ThinQuotient
open NaturalClock SwitchCorrelation

variable {d k:ℕ} {J:Type*} [Fintype J] [DecidableEq J]

def circuitCross (s:J→M4 d k) : ℤ :=
  if hasOddRelation s then if Fintype.card J % 4=0 then 2 else -2 else 0

theorem negI_pow_even (m:ℕ) (h:Even m) :
    (-Complex.I)^m=if m%4=0 then 1 else -1 := by
  have hp:(-Complex.I)^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,even_two.neg_pow,Complex.I_sq]; norm_num
  have hmod:m%4=0 ∨ m%4=2 := by obtain ⟨n,hn⟩:=h; omega
  nth_rw 1 [show m=4*(m/4)+m%4 by omega]
  rw [pow_add,pow_mul,hp,one_pow,one_mul]
  rcases hmod with hm|hm <;> rw [hm] <;> simp [Complex.I_sq]

theorem circuit_filtered_real [Nonempty J] (s:J→M4 d k) (h:circuitParity s)
    (he:Even (Fintype.card J)) (t:ℝ) :
    (∑ u:J→Fin 4, if relationValue s u=0 then relationCoeff t u else 0) =
      (circuitObservable (Fintype.card J) (circuitCross s) t:ℂ) := by
  rw [circuit_filtered s h]
  rw [he.neg_pow]
  unfold circuitObservable circuitCross
  push_cast
  rw [pow_mul,pow_mul]
  by_cases ho:hasOddRelation s
  · rw [if_pos ho,if_pos ho,mul_pow,mul_pow,negI_pow_even _ he]
    by_cases hm:Fintype.card J%4=0 <;> simp [hm,mul_pow] <;> ring
  · simp [ho]

theorem circuit_physical_corr (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT (M4 d k)) (he:∀ r∈I,mixedB e.val r.val=1)
    (hm:(mixedCut P e).Nonempty)
    (h:circuitParity (fun j:mixedCut P e=>j.val)) (hEven:Even (mixedCut P e).card) (t:ℝ) :
    physicalCorr mixedB (connections P I) t e.val =
      (Fintype.card (M4 d k):ℂ) *
        (circuitObservable (mixedCut P e).card (circuitCross (fun j:mixedCut P e=>j.val)) t:ℂ) := by
  letI : Nonempty (mixedCut P e) := ⟨⟨hm.choose,hm.choose_spec⟩⟩
  rw [physical_relation_cut mixedB mixed_add mixed_symm mixed_unit mixed_sum
    mixed_exp4 P I hp hi hs e he]
  change _ * (∑ u : (mixedCut P e)→Fin 4, if relationValue (fun j : mixedCut P e=>j.val) u=0
    then relationCoeff t u else 0) = _
  rw [circuit_filtered_real _ h (by simpa using hEven)]
  simp

theorem circuit_cross_cases (s:J→M4 d k) :
    circuitCross s=0 ∨ circuitCross s=2 ∨ circuitCross s= -2 := by
  unfold circuitCross
  split_ifs <;> simp

theorem circuit_finite_law
    {L:Type*} [Fintype L]
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT (M4 d k)) (hne:e.val≠0) (he:∀ r∈I,mixedB e.val r.val=1)
    (hm:(mixedCut P e).Nonempty)
    (h:circuitParity (fun j:mixedCut P e=>j.val)) (hEven:Even (mixedCut P e).card)
    (w t:L→ℝ) (hw:∀ l,0≤w l) (hmass:∑ l,w l=1)
    (hu:∀ i j, ∑ l,w l*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) (t l) i j‖^2 =
        (Fintype.card (M4 d k):ℝ)⁻¹) :
    circuitCross (fun j:mixedCut P e=>j.val)= -2 ∧
      ∀ l,w l>0→SwitchClockLogic.locked (t l) := by
  have hc := (finite_mixture_iff_corr mixedB mixed_add mixed_symm mixed_unit mixed_sum
    (connections P I) h0 hs t w hmass).mp hu e.val hne
  simp_rw [circuit_physical_corr P I hp hi hs e he hm h hEven] at hc
  let z := circuitCross (fun j:mixedCut P e=>j.val)
  let m := (mixedCut P e).card
  change (∑ l,(w l:ℂ)*((Fintype.card (M4 d k):ℂ)*(circuitObservable m z (t l):ℂ)))=0 at hc
  have hz: (Fintype.card (M4 d k):ℂ) *
      (∑ l,(w l:ℂ)*(circuitObservable m z (t l):ℂ))=0 := by
    rwa [Finset.mul_sum,Finset.sum_congr rfl (fun l _ =>
      show (Fintype.card (M4 d k):ℂ) * ((w l:ℂ)*(circuitObservable m z (t l):ℂ)) =
      (w l:ℂ)*((Fintype.card (M4 d k):ℂ)*(circuitObservable m z (t l):ℂ)) by ring)]
  have hn:(Fintype.card (M4 d k):ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hr:= (mul_eq_zero.mp hz).resolve_left hn
  have hr' : ∑ l,w l*circuitObservable m z (t l)=0 := by exact_mod_cast hr
  rcases circuit_cross_cases (fun j:mixedCut P e=>j.val) with hz|hz|hz
  · have hzz : z=0 := hz
    rw [hzz] at hr'
    have hh := positive_observable_no_law (circuitObservable m 0) (circuit_no_odd_positive m) w t hw hmass
    rw [hr'] at hh; exact (lt_irrefl _ hh).elim
  · have hzz:z=2 := hz
    rw [hzz] at hr'
    have hh := positive_observable_no_law (circuitObservable m 2) (circuit_positive_sign m hEven) w t hw hmass
    rw [hr'] at hh; exact (lt_irrefl _ hh).elim
  · exact ⟨hz,negative_circuit_law_lock m (Finset.card_pos.mpr hm) hEven w t hw
      (by simpa [show z= -2 from hz] using hr')⟩

#print axioms negI_pow_even
#print axioms circuit_filtered_real
#print axioms circuit_physical_corr
#print axioms circuit_cross_cases
#print axioms circuit_finite_law
end ThinQuotient
