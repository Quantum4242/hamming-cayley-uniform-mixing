import SwitchBlockReadout

/-! End-to-end all-real-time and Borel uniform mixing for every involution
subset of the literal connected exponent-four switch graph. -/
noncomputable section
open Finset Classical
open scoped BigOperators
namespace SwitchIntegerData
open SwitchCorrelation SwitchClockLogic
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def UniformAt (I:Finset R) (t:ℝ) : Prop :=
  ∀ x y:G, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(conn I):Set G)).adjMatrix ℂ) t x y‖^2 =
      1/(Fintype.card G:ℝ)

def UniformLaw {J:Type*} [Fintype J] (I:Finset R) (t:J→ℝ) (w:J→ℝ) : Prop :=
  ∀ x y:G, ∑ j,w j*‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(conn I):Set G)).adjMatrix ℂ) (t j) x y‖^2 =
      1/(Fintype.card G:ℝ)

theorem bsum_for (a:G):∑ s:G,b a s=if a=0 then (Fintype.card G:ℂ) else 0 := by
  by_cases h:a=0 <;> simpa [h] using b_sum a
theorem cls_range (e:G) : cls e=0 ∨ cls e=1 ∨ cls e=2 := by
  unfold cls; split_ifs <;> simp
theorem EE_odd : evenD EE=false := by decide
theorem HH_odd : evenD HH=false := by decide
theorem EE_cls : cls EE=1 := by decide
theorem HH_cls : cls HH=2 := by decide

variable {J:Type*} [Fintype J]
theorem law_forces_lock (I:Finset R) (t:J→ℝ) (w:J→ℝ) (hw:∀ j,0≤w j)
    (h:∀ e:G,e≠0 → ∑ j,(w j:ℂ)*physicalCorr b (conn I) (t j) e=0) :
    ∀ j,w j>0 → locked (t j) := by
  have hc:=congrArg Complex.re (h lock (by decide))
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.zero_re,lock_corr] at hc
  apply lock_law w t hw
  have he : 64*(∑ j,w j*forcing (t j))=0 := by
    rw [Finset.mul_sum]
    simpa only [mul_left_comm] using hc
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem weighted_corr_iff (I:Finset R) (t:J→ℝ) (w:J→ℝ) (hw:∀ j,0≤w j)
    (ht:∀ j,w j>0→locked (t j)) :
    (∀ e:G,e≠0 → ∑ j,(w j:ℂ)*physicalCorr b (conn I) (t j) e=0) ↔
    (∑ j,w j*P (mc I) (nc I) (t j))=0 ∧
      (∑ j,w j*Q (mc I) (nc I) (t j))=0 := by
  have hp (e:G) (he:evenD e=false) (hc:cls e=1) :
      (∑ j,(w j:ℂ)*physicalCorr b (conn I) (t j) e)=
      32*(↑(∑ j,w j*P (mc I) (nc I) (t j)):ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hz:w j=0
    · simp [hz]
    · rw [first_corr_locked I e _ (ht j (lt_of_le_of_ne (hw j) (Ne.symm hz))) he hc]; ring
  have hq (e:G) (he:evenD e=false) (hc:cls e=2) :
      (∑ j,(w j:ℂ)*physicalCorr b (conn I) (t j) e)=
      32*(↑(∑ j,w j*Q (mc I) (nc I) (t j)):ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hz:w j=0
    · simp [hz]
    · rw [second_corr_locked I e _ (ht j (lt_of_le_of_ne (hw j) (Ne.symm hz))) he hc]; ring
  constructor
  · intro h
    have h1:=h EE (by decide)
    have h2:=h HH (by decide)
    rw [hp EE EE_odd EE_cls] at h1
    rw [hq HH HH_odd HH_cls] at h2
    exact ⟨Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num)),
      Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))⟩
  · rintro ⟨h1,h2⟩ e hne
    cases he:evenD e
    · rcases cls_range e with hc|hc|hc
      · apply Finset.sum_eq_zero
        intro j hj
        by_cases hz:w j=0
        · simp [hz]
        · rw [zero_corr_locked I e _ (ht j (lt_of_le_of_ne (hw j) (Ne.symm hz))) he hc,mul_zero]
      · rw [hp e he hc,h1]; simp
      · rw [hq e he hc,h2]; simp
    · apply Finset.sum_eq_zero
      intro j hj
      by_cases hz:w j=0
      · simp [hz]
      · rw [even_corr_locked I e _ (ht j (lt_of_le_of_ne (hw j) (Ne.symm hz))) he hne,mul_zero]

/-- The unrestricted finite-law classification, including its exact support
clock and the signed cancellation condition. -/
theorem switch_finite_law_iff (I:Finset R) (t:J→ℝ) (w:J→ℝ)
    (hw:∀ j,0≤w j) (hm:∑ j,w j=1) :
    UniformLaw I t w ↔ (∀ j,w j>0→locked (t j)) ∧
      (Instant (mc I) (nc I) ∨
        (RandomOnly (mc I) (nc I) ∧ ∑ j,w j*Real.cos (2*t j)=0)) := by
  have hb := finite_mixture_iff_corr b b_add b_symm b_unit bsum_for
    (conn I) (conn_nonzero I) (conn_symm I) t w hm
  have hb' : UniformLaw I t w ↔ ∀ e:G,e≠0→∑ j,(w j:ℂ)*physicalCorr b (conn I) (t j) e=0 := by
    simpa only [UniformLaw,one_div] using hb
  rw [hb']
  constructor
  · intro h
    have ht:=law_forces_lock I t w hw h
    exact ⟨ht,(law_classification (mc I) (nc I) w t hw hm ht).mp
      ((weighted_corr_iff I t w hw ht).mp h)⟩
  · rintro ⟨ht,h⟩
    exact (weighted_corr_iff I t w hw ht).mpr
      ((law_classification (mc I) (nc I) w t hw hm ht).mpr h)

/-- Main instantaneous classification at every real physical time. -/
theorem switch_instantaneous_iff (I:Finset R) (t:ℝ) :
    UniformAt I t ↔ locked t ∧ Instant (mc I) (nc I) := by
  have h:=switch_finite_law_iff (J:=Unit) I (fun _=>t) (fun _=>1)
    (by intro; norm_num) (by simp)
  simp only [UniformLaw,Fintype.sum_unique,one_mul,UniformAt,forall_const,zero_lt_one,
    true_implies] at h
  have h' : UniformAt I t ↔ locked t ∧ (Instant (mc I) (nc I) ∨ RandomOnly (mc I) (nc I) ∧ Real.cos (2*t)=0) := by
    simpa only [UniformAt,one_div] using h
  rw [h']
  constructor
  · rintro ⟨ht,hi|⟨_,hz⟩⟩
    · exact ⟨ht,hi⟩
    · exact False.elim ((locked_cos_nonzero ht) hz)
  · rintro ⟨ht,hi⟩
    exact ⟨ht,Or.inl hi⟩

theorem switch_two_clock (I:Finset R) (h:Instant (mc I) (nc I) ∨ RandomOnly (mc I) (nc I)) :
    UniformLaw I (fun j:Fin 2=>if j=0 then Real.pi/8 else 3*Real.pi/8) (fun _=>1/2) := by
  apply (switch_finite_law_iff I _ _ (by intro; norm_num) (by rw [Fin.sum_univ_two];norm_num)).mpr
  have ht (j:Fin 2):locked (if j=0 then Real.pi/8 else 3*Real.pi/8) := by
    split_ifs <;> first | exact t1_locked | exact t2_locked
  refine ⟨fun j _=>ht j,?_⟩
  rcases h with hi|hr
  · exact Or.inl hi
  · refine Or.inr ⟨hr,?_⟩
    rw [Fin.sum_univ_two]
    norm_num
    linarith [t1_t2_cancel]

#print axioms switch_finite_law_iff
#print axioms switch_instantaneous_iff
#print axioms switch_two_clock
end SwitchIntegerData
