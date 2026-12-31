import ThinQuotientCircuitClock

/-! Actual arbitrary Borel-law obstruction or eighth-clock concentration from
an even binary circuit cut. -/
noncomputable section
open Classical Finset BentFourier MeasureTheory
open scoped BigOperators
namespace ThinQuotient
open NaturalClock SwitchCorrelation RelationKernel

variable {G:Type} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem corr_real_integrable
    (b:G→G→ℂ)
    (badd:∀ x y z,b (x+y) z=b x z*b y z)
    (bsymm:∀ x y,b x y=b y x)
    (bunit:∀ x y,b x y*starRingEnd ℂ (b x y)=1)
    (bsum:∀ x,∑ y,b x y=if x=0 then (Fintype.card G:ℂ) else 0)
    (S:Finset G) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (e:G) (μ:Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun t=>(physicalCorr b S t e).re) μ := by
  have hread (t:ℝ):(physicalCorr b S t e).re =
      (Fintype.card G:ℝ)*∑ z:G,cayleyProb S t (-z)*(b (-e) z).re := by
    rw [physical_corr_readout b badd bsymm bunit bsum S h0 hs t e]
    simp [Complex.mul_re,Complex.re_sum]
  simp_rw [hread]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro z _
  exact (probability_integrable b badd bsymm bunit bsum S h0 hs μ (-z)).mul_const _

theorem positive_integrable_obstruction (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (f:ℝ→ℝ) (hf:∀ t,0<f t) (hi:Integrable f μ) :
    (∫ t,f t ∂μ)≠0 := by
  intro hz
  have hae := (integral_eq_zero_iff_of_nonneg (fun t=>(hf t).le) hi).mp hz
  have hfalse : ∀ᵐ t ∂μ,False := hae.mono (fun t ht=>(hf t).ne' ht)
  have hzero : μ=0 := by simpa using hfalse
  have hprob : μ Set.univ=1 := measure_univ
  rw [hzero] at hprob
  simp at hprob

variable {d k:ℕ}

theorem circuit_borel_law
    (P:Finset (M4 d k)) (I:Finset (TT (M4 d k)))
    (hp:Disjoint P (P.image Neg.neg))
    (hi:Disjoint (P∪P.image Neg.neg) (I.image Subtype.val))
    (h0:0∉connections P I)
    (hs:∀ x∈connections P I,-x∈connections P I)
    (e:TT (M4 d k)) (hne:e.val≠0) (he:∀ r∈I,mixedB e.val r.val=1)
    (hm:(mixedCut P e).Nonempty)
    (h:circuitParity (fun j:mixedCut P e=>j.val)) (hEven:Even (mixedCut P e).card)
    (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hu:∀ i j, (∫ t,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(connections P I):Set (M4 d k))).adjMatrix ℂ) t i j‖^2 ∂μ) =
        1/(Fintype.card (M4 d k):ℝ)) :
    circuitCross (fun j:mixedCut P e=>j.val)= -2 ∧
      ∀ᵐ t ∂μ,SwitchClockLogic.locked t := by
  let z := circuitCross (fun j:mixedCut P e=>j.val)
  let m := (mixedCut P e).card
  have hc:=real_corr_moment mixedB mixed_add mixed_symm mixed_unit mixed_sum
    (connections P I) h0 hs μ (hu 0) e.val hne
  have hr (t:ℝ) : (physicalCorr mixedB (connections P I) t e.val).re =
      (Fintype.card (M4 d k):ℝ)*circuitObservable m z t := by
    rw [circuit_physical_corr P I hp hi hs e he hm h hEven,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_re]
  simp_rw [hr,integral_const_mul] at hc
  have hN:(Fintype.card (M4 d k):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hz: (∫ t,circuitObservable m z t ∂μ)=0 :=
    (mul_eq_zero.mp hc).resolve_left hN
  have hI:=corr_real_integrable mixedB mixed_add mixed_symm mixed_unit mixed_sum (connections P I) h0 hs e.val μ
  simp_rw [hr] at hI
  have hInt:Integrable (circuitObservable m z) μ := by
    have hh := hI.const_mul ((Fintype.card (M4 d k):ℝ)⁻¹)
    apply hh.congr
    filter_upwards [] with t
    simp [← mul_assoc,hN]
  rcases circuit_cross_cases (fun j:mixedCut P e=>j.val) with hcross|hcross|hcross
  · have hzz:z=0:=hcross
    rw [hzz] at hz hInt
    exact (positive_integrable_obstruction μ _ (circuit_no_odd_positive m) hInt hz).elim
  · have hzz:z=2:=hcross
    rw [hzz] at hz hInt
    exact (positive_integrable_obstruction μ _ (circuit_positive_sign m hEven) hInt hz).elim
  · have hzz:z= -2:=hcross
    rw [hzz] at hz hInt
    refine ⟨hcross,?_⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg (negative_circuit_nonneg m) hInt).mp hz] with t ht
    exact (negative_circuit_zero m (Finset.card_pos.mpr hm) hEven t).mp ht

#print axioms corr_real_integrable
#print axioms positive_integrable_obstruction
#print axioms circuit_borel_law
end ThinQuotient
