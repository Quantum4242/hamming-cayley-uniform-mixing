import EighthClockOuterLaw
import EighthClockRowRank

/-! Exact interference for rank-zero/rank-one spectral rows: weighted cover
leaves a singleton or a pair, and the pair has just one possible nonzero
displacement autocorrelation. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 1000000

def SingletonRow (g:Bit d→ℂ) (a:Bit d) : Prop :=
  ‖g a‖^2=1 ∧ ∀ x,x ≠ a → g x=0

def DoubleRow (g:Bit d→ℂ) (a b:Bit d) : Prop :=
  a≠b ∧ ‖g a‖^2=1/2 ∧ ‖g b‖^2=1/2 ∧ ∀ x,x ≠ a → x ≠ b → g x=0

theorem squared_zero (z:ℂ) (h:‖z‖^2=0) : z=0 :=
  norm_eq_zero.mp (by nlinarith)

theorem cover_one_or_two (g:Bit d→ℂ)
    (hdiscrete:∀ a,‖g a‖^2=0 ∨ ‖g a‖^2=1/2 ∨ ‖g a‖^2=1)
    (hcover:∑ a:Bit d,‖g a‖^2=1) :
    (∃ a,SingletonRow g a) ∨ ∃ a b,DoubleRow g a b := by
  classical
  by_cases hone:∃ a,‖g a‖^2=1
  · obtain ⟨a,ha⟩:=hone
    left
    refine ⟨a,ha,?_⟩
    intro x hx
    have hle:‖g a‖^2+‖g x‖^2≤ ∑ y:Bit d,‖g y‖^2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (show ({a,x}:Finset (Bit d))⊆univ from subset_univ _) (fun y _ _=>sq_nonneg ‖g y‖)
      simpa [Finset.sum_insert,Ne.symm hx] using this
    exact squared_zero _ (by rw [ha,hcover] at hle; nlinarith [sq_nonneg ‖g x‖])
  · have hd (a:Bit d):‖g a‖^2=0 ∨ ‖g a‖^2=1/2 := by
      rcases hdiscrete a with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hone ⟨a,h⟩)
    let A:Finset (Bit d):=univ.filter (fun a=>‖g a‖^2=1/2)
    have he (a:Bit d):‖g a‖^2=if a∈A then 1/2 else 0 := by
      by_cases h:a∈A
      · have ha:‖g a‖^2=1/2:=(mem_filter.mp h).2
        simp [h,ha]
      · simp only [h,if_false]
        rcases hd a with hh|hh
        · exact hh
        · exact False.elim (h (mem_filter.mpr ⟨mem_univ _,hh⟩))
    have hsum : ∑ x∈A,‖g x‖^2=1 := by
      rw [←hcover]
      unfold A
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs with h
      · rfl
      · rcases hd x with h0|h1
        · rw [h0]
        · exact False.elim (h h1)
    have hA (x:Bit d) (hx:x∈A):‖g x‖^2=1/2 := (mem_filter.mp hx).2
    rw [Finset.sum_congr rfl hA,Finset.sum_const,nsmul_eq_mul] at hsum
    have hh:(A.card:ℝ)*(1/2)=1:=hsum
    have hc:A.card=2 := by exact_mod_cast (show (A.card:ℝ)=2 by linarith)
    obtain ⟨a,b,hab,hA⟩:=Finset.card_eq_two.mp hc
    right
    refine ⟨a,b,hab,?_,?_,?_⟩
    · exact (mem_filter.mp (show a∈A by rw [hA];simp)).2
    · exact (mem_filter.mp (show b∈A by rw [hA];simp)).2
    · intro x hxa hxb
      apply squared_zero
      rw [he,if_neg]
      rw [hA];simp [hxa,hxb]

theorem bit_add_self (a:Bit d):a+a=0 := by
  funext i
  change a i+a i=0
  generalize a i=x;fin_cases x <;> decide

theorem singleton_corr (g:Bit d→ℂ) (a:Bit d) (h:SingletonRow g a)
    (e:Bit d) (he:e≠0):correlation g e=0 := by
  unfold correlation
  rw [Finset.sum_eq_single a]
  · have hne:a+e≠a := by
      intro hh;apply he;exact add_left_cancel (hh.trans (add_zero a).symm)
    rw [h.2 _ hne,zero_mul]
  · intro x _ hx; rw [h.2 x hx,map_zero,mul_zero]
  · simp

theorem double_corr (g:Bit d→ℂ) (a b:Bit d) (h:DoubleRow g a b)
    (e:Bit d) (he:e≠0):
    correlation g e=if e=a+b then g b*conj (g a)+g a*conj (g b) else 0 := by
  classical
  have hh (x:Bit d):x ≠ a → x ≠ b → g (x+e)*conj (g x)=0 := by
    intro ha hb;rw [h.2.2.2 x ha hb,map_zero,mul_zero]
  have hsum : correlation g e =
      g (a+e)*conj (g a)+g (b+e)*conj (g b) := by
    unfold correlation
    rw [←Finset.sum_subset (show ({a,b}:Finset (Bit d))⊆univ from subset_univ _)]
    · simp [Finset.sum_insert,h.1]
    · intro x hx hx'
      exact hh x (by intro h;apply hx';simp [h]) (by intro h;apply hx';simp [h])
  rw [hsum]
  by_cases hab:e=a+b
  · rw [if_pos hab,hab,show a+(a+b)=b by rw [←add_assoc,bit_add_self,zero_add],
      show b+(a+b)=a by rw [add_comm a b,←add_assoc,bit_add_self,zero_add]]
  · rw [if_neg hab]
    have h1:a+e≠a := by intro hh;apply he;exact add_left_cancel (hh.trans (add_zero a).symm)
    have h2:b+e≠b := by intro hh;apply he;exact add_left_cancel (hh.trans (add_zero b).symm)
    have h3:a+e≠b := by intro hh;apply hab;calc
          e=a+(a+e):=by rw [←add_assoc,bit_add_self,zero_add]
          _=a+b:=by rw [hh]
    have h4:b+e≠a := by intro hh;apply hab;calc
          e=b+(b+e):=by rw [←add_assoc,bit_add_self,zero_add]
          _=a+b:=by rw [hh,add_comm]
    rw [h.2.2.2 _ h1 h3,h.2.2.2 _ h4 h2,zero_mul,zero_mul,add_zero]

theorem double_corr_iff (g:Bit d→ℂ) (a b:Bit d) (h:DoubleRow g a b) :
    (∀ e:Bit d,e ≠ 0 → correlation g e=0) ↔ (g b*conj (g a)).re=0 := by
  have hn:a+b≠0 := by
    intro hz;apply h.1
    calc
      a=a+(b+b):=by rw [bit_add_self,add_zero]
      _=b:=by rw [←add_assoc,hz,zero_add]
  have hsum : g b*conj (g a)+g a*conj (g b)=(2*(g b*conj (g a)).re:ℝ) := by
    apply Complex.ext
    · simp [Complex.mul_re] <;> ring
    · simp [Complex.mul_im] <;> ring
  constructor
  · intro hc
    have he:=hc (a+b) hn
    rw [double_corr g a b h _ hn,if_pos rfl,hsum] at he
    have hreal:=congrArg Complex.re he
    simp only [Complex.ofReal_re,Complex.zero_re] at hreal
    linarith
  · intro hr e he
    rw [double_corr g a b h e he]
    split_ifs
    · simp [hsum,hr]
    · rfl

theorem double_retained_iff (g:Bit d→ℂ) (a b r:Bit d) (h:DoubleRow g a b) :
    (∀ e:Bit d,e ≠ 0 → ch e r = 1 → correlation g e=0) ↔
      (ch (a+b) r = 1 → (g b*conj (g a)).re=0) := by
  constructor
  · intro hc hs
    apply (double_corr_iff g a b h).mp
    intro e he
    by_cases hE:e=a+b
    · exact hc e he (hE.symm ▸ hs)
    · rw [double_corr g a b h e he,if_neg hE]
  · intro hC e he hs
    by_cases hE:e=a+b
    · subst e
      exact (double_corr_iff g a b h).mpr (hC hs) _ he
    · rw [double_corr g a b h e he,if_neg hE]

#print axioms cover_one_or_two
#print axioms singleton_corr
#print axioms double_corr
#print axioms double_corr_iff
#print axioms double_retained_iff
end EighthClock
