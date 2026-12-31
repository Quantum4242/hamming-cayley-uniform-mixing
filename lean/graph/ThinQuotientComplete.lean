import ThinQuotientObstruction

/-! All-time classification of an arbitrary ordinary exponent-four Cayley
graph with a positive-rank binary quotient crossed by at most twice its rank
many order-four inverse pairs. No enumeration and no imposed mixing clock. -/
noncomputable section
set_option maxHeartbeats 2000000
open Classical Finset BentFourier Module MeasureTheory
open scoped BigOperators
namespace ThinQuotient
open NaturalClock SwitchCorrelation

variable {d k:ℕ} {W:Type*} [AddCommGroup W] [Module (ZMod 2) W] [Module.Finite (ZMod 2) W]

def thinHyp (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W) : Prop :=
  Function.Surjective ρ ∧ 0<Module.finrank (ZMod 2) W ∧
    (crossing P ρ).card≤2*Module.finrank (ZMod 2) W

theorem thin_quotient_forces_quarter
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (ρ:V 2 d→ₗ[ZMod 2] W) (hthin:thinHyp P ρ)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hu:∀ i j, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t i j‖^2 ∂μ)=
        1/(Fintype.card (M4 d k):ℝ)) :
    ∀ᵐ t ∂μ,quarter t := by
  obtain ⟨hρ,hpos,hcap⟩:=hthin
  by_cases hspan:Submodule.span (ZMod 2) (Set.range (projFamily P ρ))=⊤
  · obtain ⟨l,hl,hcut⟩:=spanning_thin_cut (projFamily P ρ) hspan hpos (by simpa using hcap)
    let e : TT (M4 d k):=cutTorsion (l.comp ρ)
    have hm:(mixedCut P e).Nonempty:=cut_nonempty_projected P ρ l hl
    have hne:e.val≠0:=cut_nonzero P (l.comp ρ) hm
    have he:∀ r∈I,mixedB e.val r.val=1:=fun r _=>cut_involutions (l.comp ρ) r
    have hI (h:independentParity (fun j:mixedCut P e=>j.val)) :
        ∀ᵐ t ∂μ,quarter t :=
      independent_borel_law_lock P I hp hi h0 hs e hne he hm h μ hu
    rcases hcut with hInd|⟨hCirc,hWeight⟩
    · exact hI (projected_independent_actual P ρ l hInd)
    · rcases projected_circuit_actual P ρ l hCirc with hInd|hC
      · exact hI hInd
      · have heven : Even (mixedCut P e).card := cut_circuit_even P (l.comp ρ) hC
        have hh := (circuit_borel_law P I hp hi h0 hs e hne he hm hC heven μ hu).1
        rw [← cut_card_projected P ρ l] at hWeight
        change (mixedCut P e).card=2 ∨ (mixedCut P e).card%4=0 at hWeight
        rcases hWeight with htwo|hfour
        · have hNo:=two_cut_no_odd P hp e htwo
          simp [circuitCross,hNo] at hh
        · have hmod : Fintype.card (mixedCut P e)%4=0 := by simpa using hfour
          unfold circuitCross at hh
          split_ifs at hh <;> simp_all
  · obtain ⟨l,hl,hcut⟩:=nonspanning_empty_cut P ρ hρ hspan
    exact (empty_cut_no_borel P I hp hi h0 hs l hl hcut μ hu).elim

theorem thin_quotient_borel_iff
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (ρ:V 2 d→ₗ[ZMod 2] W) (hthin:thinHyp P ρ)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ i j, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t i j‖^2 ∂μ)=
        1/(Fintype.card (M4 d k):ℝ)) ↔
      (∀ᵐ t ∂μ,quarter t) ∧
      (outerGram P (fun s=>low s.1)).det≠0 ∧
      (outerGram I (fun r=>r.val.2)).det≠0 := by
  have hgram:= (derivative_iff_double_gram P I).trans
    (and_congr (gram_det_iff _ _) (gram_det_iff _ _))
  constructor
  · intro hu
    have hclock:=thin_quotient_forces_quarter P I hp hi h0 hs ρ hthin μ hu
    exact ⟨hclock,hgram.mp
      ((quarter_borel_iff_derivative mixedB mixed_add mixed_symm mixed_unit mixed_sum mixed_exp4
      P I hp hi h0 hs μ hclock).mp hu)⟩
  · rintro ⟨hclock,hgram'⟩
    exact (quarter_borel_iff_derivative mixedB mixed_add mixed_symm mixed_unit mixed_sum mixed_exp4
      P I hp hi h0 hs μ hclock).mpr (hgram.mpr hgram')

theorem thin_quotient_instant_iff
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (ρ:V 2 d→ₗ[ZMod 2] W) (hthin:thinHyp P ρ) (t:ℝ) :
    (∀ i j, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t i j‖^2 =
        1/(Fintype.card (M4 d k):ℝ)) ↔
      quarter t ∧
      (outerGram P (fun s=>low s.1)).det≠0 ∧
      (outerGram I (fun r=>r.val.2)).det≠0 := by
  have hh:=thin_quotient_borel_iff P I hp hi h0 hs ρ hthin (Measure.dirac t)
  simpa [integral_dirac,ae_dirac_eq,Filter.eventually_pure] using hh

theorem ordinary_thin_borel_iff
    (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (ρ:V 2 d→ₗ[ZMod 2] W) (hthin:thinHyp (pairReps S) ρ)
    (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    (∀ i j, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t i j‖^2 ∂μ)=
        1/(Fintype.card (M4 d k):ℝ)) ↔
      (∀ᵐ t ∂μ,quarter t) ∧
      (outerGram (pairReps S) (fun s=>low s.1)).det≠0 ∧
      (outerGram (involReps S) (fun r=>r.val.2)).det≠0 := by
  have hh:=thin_quotient_borel_iff (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S)
      (by rwa [connections_eq S hs]) (by rwa [connections_eq S hs]) ρ hthin μ
  rwa [connections_eq S hs] at hh

theorem ordinary_thin_instant_iff
    (S:Finset (M4 d k)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (ρ:V 2 d→ₗ[ZMod 2] W) (hthin:thinHyp (pairReps S) ρ) (t:ℝ) :
    (∀ i j, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (M4 d k))).adjMatrix ℂ) t i j‖^2 =
        1/(Fintype.card (M4 d k):ℝ)) ↔
      quarter t ∧
      (outerGram (pairReps S) (fun s=>low s.1)).det≠0 ∧
      (outerGram (involReps S) (fun r=>r.val.2)).det≠0 := by
  have hh:=ordinary_thin_borel_iff S h0 hs ρ hthin (Measure.dirac t)
  simpa [integral_dirac,ae_dirac_eq,Filter.eventually_pure] using hh

#print axioms thin_quotient_forces_quarter
#print axioms thin_quotient_borel_iff
#print axioms thin_quotient_instant_iff
#print axioms ordinary_thin_borel_iff
#print axioms ordinary_thin_instant_iff
end ThinQuotient
