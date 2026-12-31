import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Symbolic nine-cell classification, valid for every positive finite law
on a common clock. The graph-specific certificate supplies the locking
observable and the two exceptional autocorrelations. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset
open scoped BigOperators
namespace SwitchClockLogic

def locked (t:ℝ) : Prop := Real.cos (8*t)= -1
def forcing (t:ℝ) : ℝ :=
  (Real.cos (8*t)+1)*(Real.cos (8*t)^2-Real.cos (8*t)+4)/8
theorem forcing_nonneg (t:ℝ) : 0≤forcing t := by
  have h1:=Real.neg_one_le_cos (8*t)
  have h2 : 0 < Real.cos (8*t)^2-Real.cos (8*t)+4 := by
    nlinarith [sq_nonneg (Real.cos (8*t)-1/2)]
  exact div_nonneg (mul_nonneg (by linarith) h2.le) (by norm_num)
theorem forcing_zero (t:ℝ) : forcing t=0 ↔ locked t := by
  have h2 : 0 < Real.cos (8*t)^2-Real.cos (8*t)+4 := by
    nlinarith [sq_nonneg (Real.cos (8*t)-1/2)]
  unfold forcing locked
  constructor
  · intro h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))).resolve_right h2.ne')
  · intro h; simp [h]
theorem locked_iff_eighth (t:ℝ) : locked t ↔ ∃ k:ℤ,t=(2*(k:ℝ)+1)*Real.pi/8 := by
  unfold locked
  rw [Real.cos_eq_neg_one_iff]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by linarith⟩
  · rintro ⟨k,h⟩
    exact ⟨k,by rw [h]; ring⟩
theorem locked_cos4 {t:ℝ} (h:locked t) : Real.cos (4*t)=0 := by
  unfold locked at h
  rw [show 8*t=2*(4*t) by ring,Real.cos_two_mul] at h
  nlinarith
theorem locked_cos_sq {t:ℝ} (h:locked t) : Real.cos (2*t)^2=1/2 := by
  have h4:=locked_cos4 h
  rw [show 4*t=2*(2*t) by ring,Real.cos_two_mul] at h4
  linarith
theorem locked_sin_sq {t:ℝ} (h:locked t) : Real.sin (2*t)^2=1/2 := by
  nlinarith [locked_cos_sq h,Real.sin_sq_add_cos_sq (2*t)]
theorem locked_sin4_sq {t:ℝ} (h:locked t) : Real.sin (4*t)^2=1 := by
  nlinarith [locked_cos4 h,Real.sin_sq_add_cos_sq (4*t)]
theorem locked_sin_product {t:ℝ} (h:locked t) :
    Real.sin (4*t)*Real.sin (2*t)=Real.cos (2*t) := by
  rw [show 4*t=2*(2*t) by ring,Real.sin_two_mul]
  nlinarith [congrArg (fun x:ℝ=>2*x*Real.cos (2*t)) (locked_sin_sq h)]
theorem locked_cos_nonzero {t:ℝ} (h:locked t) : Real.cos (2*t)≠0 := by
  intro hz
  have hsq:=locked_cos_sq h
  norm_num [hz] at hsq

def P (m n:Fin 3) (t:ℝ) : ℝ := Real.cos ((m.val:ℝ)*(2*t))*Real.cos ((n.val:ℝ)*(2*t))
def Q (m n:Fin 3) (t:ℝ) : ℝ := Real.sin ((m.val:ℝ)*(2*t))*Real.sin ((n.val:ℝ)*(2*t))
def Instant (m n:Fin 3) : Prop := (m=2 ∧ n=0) ∨ (m=0 ∧ n=2)
def RandomOnly (m n:Fin 3) : Prop := Odd (m.val+n.val)

-- The single symbolic reduction is the nine parameter cells, never 128 graphs.
theorem cell_table (m n:Fin 3) {t:ℝ} (h:locked t) :
    (P m n t,Q m n t)=
      if m=0 ∧ n=0 then (1,0)
      else if m=1 ∧ n=1 then (1/2,1/2)
      else if m=2 ∧ n=2 then (0,1)
      else if m=0 ∧ n=1 ∨ m=1 ∧ n=0 then (Real.cos (2*t),0)
      else if m=1 ∧ n=2 ∨ m=2 ∧ n=1 then (0,Real.cos (2*t))
      else (0,0) := by
  have hc:=locked_cos4 h
  have hs:=locked_sin_product h
  have hsq:=locked_cos_sq h
  have hss:=locked_sin_sq h
  have h44:=locked_sin4_sq h
  have h2 : (2:ℝ)*(2*t)=4*t := by ring
  have hc2 : Real.cos (2*t)*Real.cos (2*t)=1/2 := by simpa [pow_two] using hsq
  have hs2 : Real.sin (2*t)*Real.sin (2*t)=1/2 := by simpa [pow_two] using hss
  have hs44 : Real.sin (4*t)*Real.sin (4*t)=1 := by simpa [pow_two] using h44
  have hf : ∀ k:Fin 3,k=0 ∨ k=1 ∨ k=2 := by decide
  rcases hf m with rfl|rfl|rfl <;> rcases hf n with rfl|rfl|rfl <;>
    norm_num [P,Q,h2,hc,hs,mul_comm (Real.sin (2*t)) (Real.sin (4*t)),hc2,hs2,hs44]

theorem point_classification (m n:Fin 3) {t:ℝ} (h:locked t) :
    (P m n t=0 ∧ Q m n t=0) ↔ Instant m n := by
  have ht:=cell_table m n h
  have h1:=congrArg Prod.fst ht
  have h2:=congrArg Prod.snd ht
  simp only [Prod.fst,Prod.snd] at h1 h2
  rw [h1,h2]
  have hf : ∀ k:Fin 3,k=0 ∨ k=1 ∨ k=2 := by decide
  rcases hf m with rfl|rfl|rfl <;> rcases hf n with rfl|rfl|rfl <;> norm_num [Instant,locked_cos_nonzero h]

variable {J:Type*} [Fintype J]
theorem lock_law (w:J→ℝ) (t:J→ℝ) (hw:∀ j,0≤w j)
    (hf:∑ j,w j*forcing (t j)=0) :
    ∀ j,w j>0 → locked (t j) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hw j) (forcing_nonneg _))] at hf
  intro j hj
  exact (forcing_zero _).mp ((mul_eq_zero.mp (hf j (mem_univ j))).resolve_left hj.ne')

theorem law_classification (m n:Fin 3) (w:J→ℝ) (t:J→ℝ)
    (hw:∀ j,0≤w j) (hmass:∑ j,w j=1)
    (ht:∀ j,w j>0→locked (t j)) :
    ((∑ j,w j*P m n (t j))=0 ∧ (∑ j,w j*Q m n (t j))=0) ↔
      Instant m n ∨ (RandomOnly m n ∧ ∑ j,w j*Real.cos (2*t j)=0) := by
  have he (j:J) : (w j*P m n (t j),w j*Q m n (t j)) =
      if m=0 ∧ n=0 then (w j,0)
      else if m=1 ∧ n=1 then (w j/2,w j/2)
      else if m=2 ∧ n=2 then (0,w j)
      else if m=0 ∧ n=1 ∨ m=1 ∧ n=0 then (w j*Real.cos (2*t j),0)
      else if m=1 ∧ n=2 ∨ m=2 ∧ n=1 then (0,w j*Real.cos (2*t j))
      else (0,0) := by
    by_cases hj:w j=0
    · simp [hj] <;> split_ifs <;> simp
    · have h:=cell_table m n (ht j (lt_of_le_of_ne (hw j) (Ne.symm hj)))
      have he:=congrArg (fun z:ℝ×ℝ=>(w j*z.1,w j*z.2)) h
      convert he using 1
      split_ifs <;> simp <;> ring
  have hP (j:J): w j*P m n (t j)=(if m=0 ∧ n=0 then (w j,0)
      else if m=1 ∧ n=1 then (w j/2,w j/2)
      else if m=2 ∧ n=2 then (0,w j)
      else if m=0 ∧ n=1 ∨ m=1 ∧ n=0 then (w j*Real.cos (2*t j),0)
      else if m=1 ∧ n=2 ∨ m=2 ∧ n=1 then (0,w j*Real.cos (2*t j))
      else (0,0)).1 := congrArg Prod.fst (he j)
  have hQ (j:J): w j*Q m n (t j)=(if m=0 ∧ n=0 then (w j,0)
      else if m=1 ∧ n=1 then (w j/2,w j/2)
      else if m=2 ∧ n=2 then (0,w j)
      else if m=0 ∧ n=1 ∨ m=1 ∧ n=0 then (w j*Real.cos (2*t j),0)
      else if m=1 ∧ n=2 ∨ m=2 ∧ n=1 then (0,w j*Real.cos (2*t j))
      else (0,0)).2 := congrArg Prod.snd (he j)
  simp_rw [hP,hQ]
  have hhalf : ∑ j,w j/2=1/2 := by rw [← Finset.sum_div,hmass]
  have hf : ∀ k:Fin 3,k=0 ∨ k=1 ∨ k=2 := by decide
  rcases hf m with rfl|rfl|rfl <;> rcases hf n with rfl|rfl|rfl <;>
    norm_num [Instant,RandomOnly,hmass,hhalf] <;> try decide

theorem t1_locked : locked (Real.pi/8) := by
  rw [locked_iff_eighth]; exact ⟨0,by norm_num⟩
theorem t2_locked : locked (3*Real.pi/8) := by
  rw [locked_iff_eighth]; exact ⟨1,by push_cast; ring⟩
theorem t1_t2_cancel : Real.cos (2*(Real.pi/8))+Real.cos (2*(3*Real.pi/8))=0 := by
  rw [show 2*(Real.pi/8)=Real.pi/4 by ring,
      show 2*(3*Real.pi/8)=Real.pi-Real.pi/4 by ring,Real.cos_pi_sub]
  ring
theorem common_sign_obstruction {t:ℝ} (h:locked t) :
    (Real.cos (2*t)/2)*(Real.cos (2*t)/2)=1/8 := by
  nlinarith [locked_cos_sq h]

#print axioms forcing_zero
#print axioms locked_iff_eighth
#print axioms cell_table
#print axioms point_classification
#print axioms law_classification
#print axioms t1_t2_cancel
#print axioms common_sign_obstruction
end SwitchClockLogic
