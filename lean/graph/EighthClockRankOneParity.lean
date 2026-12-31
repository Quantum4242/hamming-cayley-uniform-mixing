import EighthClockRankOneRoot

/-! The phase exponent parity is precisely the physical half-period
translation character. This explains why odd eighth-root interference
cancels in the equal two-clock law. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 800000

theorem eighth_fourth (j:ℤ) : eighthRoot j ^ 4 = (-1:ℂ)^j := by
  unfold eighthRoot
  rw [←Complex.exp_nat_mul]
  push_cast
  rw [show (4:ℂ)*(Complex.I*(Real.pi:ℂ)/4*(j:ℂ))=(j:ℂ)*((Real.pi:ℂ)*Complex.I) by ring,
    Complex.exp_int_mul,Complex.exp_pi_mul_I]

theorem phase_fourth (S:Finset (V 4 d)) (x:V 4 d) :
    physicalPhase ch S (Real.pi/8) x ^4=physicalPhase ch S (Real.pi/2) x := by
  unfold physicalPhase
  rw [←Complex.exp_nat_mul]
  congr 1;push_cast;ring

theorem low_phase_fourth_pair (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (a b:Bit d) :
    (physicalPhase ch S (Real.pi/8) (walshJoin b 0) *
      conj (physicalPhase ch S (Real.pi/8) (walshJoin a 0)))^4 =
      ch (a+b) (pureShift S) := by
  rw [mul_pow,←map_pow,phase_fourth,phase_fourth]
  have he:=connections_eq S hs
  have hhalf (x:V 4 d) : physicalPhase ch S (Real.pi/2) x=
      globalFactor (pairReps S) (involReps S)*ch x (pureDisplacement S) := by
    have hh:=half_phase (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit walsh_exp4
      (pairReps S) (involReps S) (pair_disjoint S) (invol_disjoint S) x
    rwa [he] at hh
  rw [hhalf,hhalf,map_mul,←pureShift_double S,walsh_ch_double,walshLow_join,walsh_ch_double,walshLow_join]
  have hh:conj (ch a (pureShift S))=ch a (pureShift S) := by
    rcases walsh_binary_pm a (pureShift S) with h|h <;> simp [h]
  rw [hh,ch_add_left]
  calc
    _ = (globalFactor (pairReps S) (involReps S)*conj (globalFactor (pairReps S) (involReps S)))*
      (ch a (pureShift S)*ch b (pureShift S)) := by ring
    _ = _ := by rw [globalFactor_unit,one_mul]

theorem rankOne_pair_fourth (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (v a b:Bit d) (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2)
    (hd:DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) a b):
    (2*(lowRow (physicalPhase ch S (Real.pi/8)) v b*
      conj (lowRow (physicalPhase ch S (Real.pi/8)) v a)))^4 =
      ch (a+b) (pureShift S) := by
  have hnon (x:Bit d) (h:‖lowRow (physicalPhase ch S (Real.pi/8)) v x‖^2=1/2):
      walshHigh (physicalPhase ch S (Real.pi/8)) x v≠0 := by
    intro hh;unfold lowRow at h;rw [hh,mul_zero,norm_zero] at h;norm_num at h
  obtain ⟨hra,hrb⟩:=double_row_rank_two_sizes S hs v a b hr hd
  obtain ⟨ca,hca,hea⟩:=rankOne_actual_amplitude S hs a v hra (hnon a hd.2.1)
  obtain ⟨cb,hcb,heb⟩:=rankOne_actual_amplitude S hs b v hrb (hnon b hd.2.2.1)
  have hgauss : (2*((1+cb)/2*conj ((1+ca)/2)))^4=1 := by
    rcases hca with h|h <;> rcases hcb with h'|h' <;> rw [h,h'] <;>
      apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,pow_succ]
  unfold lowRow
  rw [hea,heb]
  have hsplit (x c:ℂ):x*(1+c)/2=x*((1+c)/2):=by ring
  rw [hsplit,hsplit,map_mul,map_mul]
  have hh : 2*(ch (walshLift b) (walshLift v) *
      (physicalPhase ch S (Real.pi/8) (walshJoin b 0) * ((1+cb)/2)) *
      (conj (ch (walshLift a) (walshLift v)) *
       (conj (physicalPhase ch S (Real.pi/8) (walshJoin a 0))*conj ((1+ca)/2)))) =
    (ch (walshLift b) (walshLift v)*conj (ch (walshLift a) (walshLift v)))*
    (physicalPhase ch S (Real.pi/8) (walshJoin b 0)*conj (physicalPhase ch S (Real.pi/8) (walshJoin a 0)))*
    (2*((1+cb)/2*conj ((1+ca)/2))) := by ring
  rw [hh,mul_pow,mul_pow,hgauss,low_phase_fourth_pair S hs,mul_pow,walsh_ch_root4,←map_pow,walsh_ch_root4,map_one]
  simp

theorem rankOne_pair_phase_parity (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (v a b:Bit d) (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2)
    (hd:DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) a b) (j:ℤ)
    (hj:lowRow (physicalPhase ch S (Real.pi/8)) v b*conj (lowRow (physicalPhase ch S (Real.pi/8)) v a)=
      (1/2:ℂ)*eighthRoot j):
    ch (a+b) (pureShift S)=(-1:ℂ)^j := by
  have hh:=rankOne_pair_fourth S hs v a b hr hd
  rw [hj,←mul_assoc,show (2:ℂ)*(1/2)=1 by norm_num,one_mul,eighth_fourth] at hh
  exact hh.symm

theorem pair_mod_four_uam (g:ℂ) (j:ℤ) (h:g=(1/2:ℂ)*eighthRoot j):
    ((-1:ℂ) ^ j = 1 → g.re = 0) ↔ (j:ZMod 4) ≠ 0 := by
  have hreal : g.re=0 ↔ (j:ZMod 4)=2 := by
    rw [h,show ((1/2:ℂ)*eighthRoot j).re=1/2*(eighthRoot j).re by simp [Complex.mul_re],
      mul_eq_zero];norm_num [eighthRoot_real_zero_iff]
  rw [hreal,walsh_neg_one_int]
  have hp:(bsign (j:ZMod 2):ℂ)=1 ↔ (j:ZMod 2)=0 := by
    by_cases h:(j:ZMod 2)=0 <;> simp [bsign,h] <;> norm_num
  rw [hp]
  let k:ZMod 4:=j
  have hk:lowScalar k=(j:ZMod 2) := by
    unfold k lowScalar
    simp
  rw [←hk]
  have hfin : ∀ w:ZMod 4,(lowScalar w=0 → w=2) ↔ w≠0 := by decide
  exact hfin k

#print axioms rankOne_pair_fourth
#print axioms rankOne_pair_phase_parity
#print axioms pair_mod_four_uam
end EighthClock
