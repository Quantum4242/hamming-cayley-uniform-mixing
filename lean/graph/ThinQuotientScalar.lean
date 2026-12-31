import SwitchClockLogic

/-! Nonnegative cut polynomials and their clock-zero sets, uniform in length. -/
noncomputable section
open Classical Finset
open scoped BigOperators
namespace ThinQuotient

def quarter (t:ℝ) : Prop := Real.cos (2*t)=0

def independentObservable (m:ℕ) (t:ℝ) : ℝ := (Real.cos (2*t)^2)^m

def circuitObservable (m:ℕ) (cross:ℤ) (t:ℝ) : ℝ :=
  Real.cos (2*t)^(2*m)+Real.sin (2*t)^(2*m)+
    (cross:ℝ)*(Real.cos (2*t)*Real.sin (2*t))^m

theorem quarter_iff_clock (t:ℝ) : quarter t ↔ ∃ k:ℤ,t=(2*(k:ℝ)+1)*Real.pi/4 := by
  unfold quarter
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by linarith⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [h]; ring⟩

theorem independent_nonneg (m:ℕ) (t:ℝ) : 0 ≤ independentObservable m t := by
  exact pow_nonneg (sq_nonneg _) _

theorem independent_zero (m:ℕ) (hm:0<m) (t:ℝ) :
    independentObservable m t=0 ↔ quarter t := by
  unfold independentObservable quarter
  rw [pow_eq_zero_iff (Nat.ne_of_gt hm),pow_eq_zero_iff (by decide : (2:ℕ)≠0)]

theorem circuit_base_positive (m:ℕ) (t:ℝ) :
    0 < Real.cos (2*t)^(2*m)+Real.sin (2*t)^(2*m) := by
  have h := Real.sin_sq_add_cos_sq (2*t)
  rw [pow_mul,pow_mul]
  have hc : (0:ℝ) ≤ Real.cos (2*t)^2 := sq_nonneg _
  have hs : (0:ℝ) ≤ Real.sin (2*t)^2 := sq_nonneg _
  by_cases h0 : Real.cos (2*t)^2=0
  · have hs' : 0<Real.sin (2*t)^2 := by linarith
    exact add_pos_of_nonneg_of_pos (pow_nonneg hc _) (pow_pos hs' _)
  · have hc' : 0<Real.cos (2*t)^2 := lt_of_le_of_ne hc (Ne.symm h0)
    exact add_pos_of_pos_of_nonneg (pow_pos hc' _) (pow_nonneg hs _)

theorem circuit_no_odd_positive (m:ℕ) (t:ℝ) :
    0<circuitObservable m 0 t := by
  simpa [circuitObservable] using circuit_base_positive m t

theorem circuit_positive_sign (m:ℕ) (hm:Even m) (t:ℝ) :
    0<circuitObservable m 2 t := by
  have hcs : 0≤(Real.cos (2*t)*Real.sin (2*t))^m := hm.pow_nonneg _
  unfold circuitObservable
  norm_num
  nlinarith [circuit_base_positive m t]

theorem circuit_negative_sign (m:ℕ) (t:ℝ) :
    circuitObservable m (-2) t=(Real.cos (2*t)^m-Real.sin (2*t)^m)^2 := by
  unfold circuitObservable
  rw [show 2*m=m*2 by omega,pow_mul,pow_mul,mul_pow]
  norm_num
  ring

theorem negative_circuit_nonneg (m:ℕ) (t:ℝ) : 0≤circuitObservable m (-2) t := by
  rw [circuit_negative_sign]
  positivity

theorem negative_circuit_zero (m:ℕ) (hm:0<m) (he:Even m) (t:ℝ) :
    circuitObservable m (-2) t=0 ↔ SwitchClockLogic.locked t := by
  obtain ⟨k,hk⟩:=he
  have hm' : 0<k := by omega
  rw [circuit_negative_sign, pow_eq_zero_iff (by decide : (2:ℕ)≠0),sub_eq_zero]
  rw [show m=2*k by omega,pow_mul,pow_mul]
  have hpow : (Real.cos (2*t)^2)^k=(Real.sin (2*t)^2)^k ↔
      Real.cos (2*t)^2=Real.sin (2*t)^2 :=
    ⟨fun hh => (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) (Nat.ne_of_gt hm')).mp hh,
      fun hh=>congrArg (fun x:ℝ=>x^k) hh⟩
  rw [hpow]
  constructor
  · intro hh
    unfold SwitchClockLogic.locked
    rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul,
      show 4*t=2*(2*t) by ring,Real.cos_two_mul]
    have heq : Real.cos (2*t)^2=1/2 := by nlinarith [Real.sin_sq_add_cos_sq (2*t)]
    norm_num [heq]
  · intro hh
    rw [SwitchClockLogic.locked_cos_sq hh,SwitchClockLogic.locked_sin_sq hh]

variable {J:Type*} [Fintype J]
theorem independent_law_lock (m:ℕ) (hm:0<m) (w t:J→ℝ)
    (hw:∀ j,0≤w j) (hz:∑ j,w j*independentObservable m (t j)=0) :
    ∀ j,w j>0→quarter (t j) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw j) (independent_nonneg _ _))] at hz
  intro j hj
  exact (independent_zero m hm _).mp ((mul_eq_zero.mp (hz j (mem_univ j))).resolve_left hj.ne')

theorem positive_observable_no_law (f:ℝ→ℝ) (hf:∀ t,0<f t) (w t:J→ℝ)
    (hw:∀ j,0≤w j) (hmass:∑ j,w j=1) : 0<∑ j,w j*f (t j) := by
  by_contra! hn
  have hnonneg : 0≤∑ j,w j*f (t j) := Finset.sum_nonneg (fun j _=>mul_nonneg (hw j) (hf _).le)
  have hz : ∑ j,w j*f (t j)=0 := le_antisymm hn hnonneg
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw j) (hf _).le)] at hz
  have hwz (j:J):w j=0 := (mul_eq_zero.mp (hz j (mem_univ j))).resolve_right (hf _).ne'
  simp [hwz] at hmass

theorem negative_circuit_law_lock (m:ℕ) (hm:0<m) (he:Even m) (w t:J→ℝ)
    (hw:∀ j,0≤w j) (hz:∑ j,w j*circuitObservable m (-2) (t j)=0) :
    ∀ j,w j>0→SwitchClockLogic.locked (t j) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw j) (negative_circuit_nonneg _ _))] at hz
  intro j hj
  exact (negative_circuit_zero m hm he _).mp ((mul_eq_zero.mp (hz j (mem_univ j))).resolve_left hj.ne')

#print axioms quarter_iff_clock
#print axioms independent_zero
#print axioms circuit_base_positive
#print axioms circuit_no_odd_positive
#print axioms circuit_positive_sign
#print axioms circuit_negative_sign
#print axioms negative_circuit_zero
#print axioms independent_law_lock
#print axioms positive_observable_no_law
#print axioms negative_circuit_law_lock
end ThinQuotient
