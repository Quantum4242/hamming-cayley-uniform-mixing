import EighthClockRankOneAmplitude

/-! Quantization of the actual pair ratio: integer adjacency levels have
common parity, external low characters are fourth roots, and each rank-one
Gauss coefficient is (1±i)/2. No phase data are supplied. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 800000

theorem eighth_zero : eighthRoot 0=1 := by simp [eighthRoot]
theorem eighth_two : eighthRoot 2=Complex.I := by
  unfold eighthRoot
  rw [show Complex.I*(Real.pi:ℂ)/4*((2:ℤ):ℂ)=(Real.pi:ℂ)/2*Complex.I by push_cast;ring]
  exact Complex.exp_pi_div_two_mul_I
theorem eighth_neg_two : eighthRoot (-2)= -Complex.I := by
  unfold eighthRoot
  rw [show Complex.I*(Real.pi:ℂ)/4*((-2:ℤ):ℂ)= -(Real.pi:ℂ)/2*Complex.I by push_cast;ring]
  exact Complex.exp_neg_pi_div_two_mul_I
theorem eighth_four : eighthRoot 4= -1 := by
  rw [show (4:ℤ)=2+2 by decide,eighthRoot_add,eighth_two,←pow_two,Complex.I_sq]

theorem fourth_root_eighth (z:ℂ) (h:z^4=1) : ∃ j:ℤ,z=eighthRoot j := by
  rcases roots_four z h with h|h|h|h
  · exact ⟨0,h.trans eighth_zero.symm⟩
  · exact ⟨4,h.trans eighth_four.symm⟩
  · exact ⟨2,h.trans eighth_two.symm⟩
  · exact ⟨-2,h.trans eighth_neg_two.symm⟩

theorem outer_fourth_pair (a b v:Bit d):
    ∃ j:ℤ,ch (walshLift b) (walshLift v)*conj (ch (walshLift a) (walshLift v))=eighthRoot j := by
  apply fourth_root_eighth
  rw [mul_pow,walsh_ch_root4,←map_pow,walsh_ch_root4,map_one,one_mul]

def lowLevel (S:Finset (V 4 d)) (a:Bit d) : ℤ :=
  (∑ p:Bit d,walshCoeff S a p)-(∑ r∈involReps S,bitInt (dot a (half r.val)))

theorem low_lam_int (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (a:Bit d):
    CayleyPhysical.lam ch S (walshJoin a 0)=
      ((involReps S).card:ℂ)+2*(lowLevel S a:ℂ) := by
  rw [walsh_lam S hs]
  have hzero (p:Bit d):ch p 0=1 := by simp [ch]
  simp_rw [hzero,mul_one]
  have hh (r:TT (V 4 d)):ch (walshLift a) r.val=1-2*(bitInt (dot a (half r.val)):ℂ) := by
    conv_lhs => rw [←double_half r.val (walsh_torsion_low r),walsh_ch_double]
    have hl:low (walshLift a)=a:=by simpa [walshJoin] using walshLow_join a 0
    rw [hl,walshBinary_cast]
    by_cases h:dot a (half r.val)=0 <;> simp [bitInt,bsign,h] <;> ring
  simp_rw [hh,Finset.sum_sub_distrib,←Finset.mul_sum]
  unfold lowLevel;push_cast
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  ring

theorem low_phase_pair (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (a b:Bit d):
    physicalPhase ch S (Real.pi/8) (walshJoin b 0)*conj (physicalPhase ch S (Real.pi/8) (walshJoin a 0))=
      eighthRoot (lowLevel S b-lowLevel S a) := by
  unfold physicalPhase eighthRoot
  rw [low_lam_int S hs,low_lam_int S hs,←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp only [map_mul,map_add,Complex.conj_I,Complex.conj_ofReal,Complex.conj_natCast,map_intCast,map_ofNat]
  push_cast;ring

theorem gauss_pair_root (a b:ℂ) (ha:a=Complex.I ∨ a= -Complex.I) (hb:b=Complex.I ∨ b= -Complex.I) :
    ∃ j:ℤ, (1+b)/2*conj ((1+a)/2)=(1/2:ℂ)*eighthRoot j := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b
  · exact ⟨0,by rw [eighth_zero];norm_num [Complex.div_re,Complex.div_im] <;> apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]⟩
  · exact ⟨-2,by rw [eighth_neg_two];apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]⟩
  · exact ⟨2,by rw [eighth_two];apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]⟩
  · exact ⟨0,by rw [eighth_zero];apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im]⟩

theorem double_row_rank_two_sizes (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (v a b:Bit d) (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2)
    (hd:DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) a b):
    rowRankSize (walshCoeff S a)=2 ∧ rowRankSize (walshCoeff S b)=2 := by
  have h (x:Bit d) (hx:‖lowRow (physicalPhase ch S (Real.pi/8)) v x‖^2=1/2):
      rowRankSize (walshCoeff S x)=2 := by
    unfold lowRow at hx
    rw [norm_mul,ch_norm,one_mul,actual_high_row_norm S hs] at hx
    split_ifs at hx
    · have hp:=rank_size_pos (walshCoeff S x)
      have hh:=hr x
      by_contra h';have hc:rowRankSize (walshCoeff S x)=1:=by omega
      norm_num [hc] at hx
    · norm_num at hx
  exact ⟨h a hd.2.1,h b hd.2.2.1⟩

theorem rankOne_pair_quantized (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (v a b:Bit d) (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2)
    (hd:DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) a b):
    ∃ j:ℤ,lowRow (physicalPhase ch S (Real.pi/8)) v b*conj (lowRow (physicalPhase ch S (Real.pi/8)) v a)=
      (1/2:ℂ)*eighthRoot j := by
  have hnon (x:Bit d) (h:‖lowRow (physicalPhase ch S (Real.pi/8)) v x‖^2=1/2):
      walshHigh (physicalPhase ch S (Real.pi/8)) x v≠0 := by
    intro hh;unfold lowRow at h;rw [hh,mul_zero,norm_zero] at h;norm_num at h
  obtain ⟨hra,hrb⟩:=double_row_rank_two_sizes S hs v a b hr hd
  obtain ⟨ca,hca,hea⟩:=rankOne_actual_amplitude S hs a v hra (hnon a hd.2.1)
  obtain ⟨cb,hcb,heb⟩:=rankOne_actual_amplitude S hs b v hrb (hnon b hd.2.2.1)
  obtain ⟨j,hj⟩:=outer_fourth_pair a b v
  obtain ⟨k,hk⟩:=gauss_pair_root ca cb hca hcb
  refine ⟨j+(lowLevel S b-lowLevel S a)+k,?_⟩
  unfold lowRow
  rw [hea,heb]
  have hsplit (x c:ℂ):x*(1+c)/2=x*((1+c)/2):=by ring
  rw [hsplit,hsplit,map_mul,map_mul]
  calc
    _ = (ch (walshLift b) (walshLift v)*conj (ch (walshLift a) (walshLift v)))*
      (physicalPhase ch S (Real.pi/8) (walshJoin b 0)*conj (physicalPhase ch S (Real.pi/8) (walshJoin a 0)))*
      (((1+cb)/2)*conj ((1+ca)/2)) := by ring
    _ = _ := by rw [hj,low_phase_pair S hs,hk,eighthRoot_add,eighthRoot_add];ring

#print axioms low_lam_int
#print axioms rankOne_pair_quantized
end EighthClock
