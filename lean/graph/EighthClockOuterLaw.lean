import EighthClockSectorGraph

/-! Physical outer Walsh sector test for all ranks, including arbitrary
Borel laws on odd eighth clocks. The actual graph translation controls
exactly which row interference terms survive. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 1000000

def pureDisplacement (S:Finset (V 4 d)) : V 4 d :=
  displacement (pairReps S) (involReps S)

def pureShift (S:Finset (V 4 d)) : Bit d := half (pureDisplacement S)

theorem pureShift_double (S:Finset (V 4 d)) : double (pureShift S)=pureDisplacement S := by
  have hh := displacement_torsion (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit walsh_exp4
    (pairReps S) (involReps S)
  apply double_half
  apply double_inj
  rw [double_low,pureDisplacement,hh,map_zero]

theorem pure_odd_profile (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (e:V 4 d) :
    physicalCorr ch S (3*Real.pi/8) e =
      ch e (pureDisplacement S)*physicalCorr ch S (Real.pi/8) e := by
  have he:=connections_eq S hs
  have hh:=half_shift_corr (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit walsh_exp4
    (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S) (-(Real.pi/8)) e
  rw [he] at hh
  rw [corr_even (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit S hs (Real.pi/8) e] at hh
  rw [show (3*Real.pi/8:ℝ)= -(Real.pi/8)+Real.pi/2 by ring]
  exact hh

theorem pure_odd_probability_shift (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (z:V 4 d) :
    cayleyProb S (3*Real.pi/8) (-z) =
      cayleyProb S (Real.pi/8) (-(z+pureDisplacement S)) := by
  have hb (x:V 4 d): (∑ y:V 4 d,ch x y)=if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum];simp [ZMod.card]
  have h3:=physical_fourier_readout (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb S h0 hs (3*Real.pi/8) z
  have h1:=physical_fourier_readout (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb S h0 hs (Real.pi/8) (z+pureDisplacement S)
  have hh : fourierEnergy ch (physicalPhase ch S (3*Real.pi/8)) z =
      fourierEnergy ch (physicalPhase ch S (Real.pi/8)) (z+pureDisplacement S) := by
    rw [fourierEnergy_corr (G:=V 4 d) ch ch_add_left walsh_ch_unit,
      fourierEnergy_corr (G:=V 4 d) ch ch_add_left walsh_ch_unit]
    apply Finset.sum_congr rfl
    intro e _
    change physicalCorr ch S (3*Real.pi/8) e*ch e z=
      physicalCorr ch S (Real.pi/8) e*ch e (z+pureDisplacement S)
    rw [pure_odd_profile S hs,ch_add_right]; ring
  rw [←h1,←h3] at hh
  have hn:(Fintype.card (V 4 d):ℂ)^2≠0 := by
    apply pow_ne_zero
    exact_mod_cast Fintype.card_ne_zero
  exact_mod_cast mul_left_cancel₀ hn hh

theorem scaled_row_probability (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:ℝ) (v y:Bit d) :
    ‖∑ a:Bit d,lowRow (physicalPhase ch S t) v a*ch a y‖^2 =
      (Fintype.card (V 4 d):ℝ)*cayleyProb S t (-walshJoin v y) := by
  have hb (x:V 4 d): (∑ y:V 4 d,ch x y)=if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum];simp [ZMod.card]
  have hc : (Fintype.card (V 4 d):ℝ)=((2:ℝ)^d)^2 := by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    push_cast; rw [←pow_mul]; rw [show d*2=2*d by omega,pow_mul]; norm_num
  have hh := physical_fourier_readout (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb S h0 hs t (walshJoin v y)
  unfold fourierEnergy energy at hh
  rw [Complex.mul_conj,←Complex.sq_norm] at hh
  have h' : (Fintype.card (V 4 d):ℝ)^2*cayleyProb S t (-walshJoin v y)=
      ‖walshAmplitude (physicalPhase ch S t) (walshJoin v y)‖^2 := by exact_mod_cast hh
  unfold lowRow
  rw [←walsh_normalized_amplitude]
  rw [norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,mul_pow,←h',hc]
  have hn:(2:ℝ)^d≠0 := by positivity
  field_simp

theorem pure_two_clock_outer_iff (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) :
    (∀ z:V 4 d,(cayleyProb S (Real.pi/8) z+cayleyProb S (3*Real.pi/8) z)/2=
      (Fintype.card (V 4 d):ℝ)⁻¹) ↔
    (∀ v:Bit d,(∑ a:Bit d,‖lowRow (physicalPhase ch S (Real.pi/8)) v a‖^2=1) ∧
      ∀ e:Bit d,e≠0 → ch e (pureShift S)=1 →
        correlation (lowRow (physicalPhase ch S (Real.pi/8)) v) e=0) := by
  let f:=physicalPhase ch S (Real.pi/8)
  have hshift (v y:Bit d): walshJoin v y+pureDisplacement S=walshJoin v (y+pureShift S) := by
    rw [←pureShift_double S,walshJoin,walshJoin,map_add]
    abel
  have hp (v y:Bit d):
      ‖∑ a:Bit d,shiftedLow (lowRow f v) (pureShift S) a*ch a y‖^2 =
        (Fintype.card (V 4 d):ℝ)*cayleyProb S (3*Real.pi/8) (-walshJoin v y) := by
    unfold shiftedLow
    have hh (a:Bit d): lowRow f v a*ch a (pureShift S)*ch a y=
        lowRow f v a*ch a (y+pureShift S) := by rw [ch_add_right];ring
    simp_rw [hh]
    rw [scaled_row_probability S h0 hs, pure_odd_probability_shift S h0 hs,hshift]
  have hn:(Fintype.card (V 4 d):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h v
    apply (two_row_corr_criterion (lowRow f v) (pureShift S)).mp
    intro y
    rw [scaled_row_probability S h0 hs,hp,←mul_add,mul_div_assoc,h]
    exact mul_inv_cancel₀ hn
  · intro h z
    obtain ⟨⟨v,y⟩,hz⟩:= (walshJoinEquiv d).surjective (-z)
    change walshJoin v y= -z at hz
    have hh:= (two_row_corr_criterion (lowRow f v) (pureShift S)).mpr (h v) y
    rw [scaled_row_probability S h0 hs,hp,hz,neg_neg,←mul_add,mul_div_assoc] at hh
    apply mul_left_cancel₀ hn
    rw [hh,mul_inv_cancel₀ hn]

theorem pure_odd_borel_outer_iff (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) :
    (∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ,SwitchClockLogic.locked t) ∧
      (∀ x y:V 4 d,(∫ t,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t x y‖^2 ∂μ)=
        (Fintype.card (V 4 d):ℝ)⁻¹)) ↔
    (∀ v:Bit d,(∑ a:Bit d,‖lowRow (physicalPhase ch S (Real.pi/8)) v a‖^2=1) ∧
      ∀ e:Bit d,e≠0 → ch e (pureShift S)=1 →
        correlation (lowRow (physicalPhase ch S (Real.pi/8)) v) e=0) := by
  have he:=connections_eq S hs
  have hb (x:V 4 d): (∑ y:V 4 d,ch x y)=if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum];simp [ZMod.card]
  constructor
  · intro h
    have hh:=(odd_eighth_borel_iff (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb walsh_exp4
      (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S) (by rwa [he]) (by rwa [he])).mp
      (by rwa [he])
    have hm:= retained_sufficient (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb walsh_exp4
      (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S) (by rwa [he]) (by rwa [he]) hh
    rw [he] at hm
    exact (pure_two_clock_outer_iff S h0 hs).mp (fun z=>hm 0 z)
  · intro h
    have hc:=(pure_two_clock_outer_iff S h0 hs).mpr h
    refine ⟨twoClockLaw,twoClockProbability,twoClockSupport,?_⟩
    intro x y
    have ht (t:ℝ):‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t x y‖^2=
        cayleyProb S t (y-x) := by rw [ordinary_translation _ h0 hs];rfl
    simp_rw [ht]
    unfold twoClockLaw
    rw [integral_add_measure]
    · rw [integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac]
      have hh:=hc (y-x)
      norm_num [ENNReal.toReal_div,smul_eq_mul] at *
      linarith
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
    · exact (integrable_dirac (by simp)).smul_measure (by norm_num)

#print axioms pureShift_double
#print axioms pure_odd_probability_shift
#print axioms scaled_row_probability
#print axioms pure_two_clock_outer_iff
#print axioms pure_odd_borel_outer_iff
end EighthClock
