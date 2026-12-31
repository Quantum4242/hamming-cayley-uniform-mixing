import EighthClockRankOneCover

/-! The complete rank-at-most-one structural test on actual ordinary graphs.
No rank assumption on the outer rows is supplied: it is extracted from
the genuine signed inverse-pair coefficient maps. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation RelationKernel MeasureTheory
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 1000000

theorem lowRow_discrete (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S)
    (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2) (v a:Bit d):
    ‖lowRow (physicalPhase ch S (Real.pi/8)) v a‖^2=0 ∨
    ‖lowRow (physicalPhase ch S (Real.pi/8)) v a‖^2=1/2 ∨
    ‖lowRow (physicalPhase ch S (Real.pi/8)) v a‖^2=1 := by
  unfold lowRow
  rw [norm_mul,ch_norm,one_mul,actual_high_row_norm S hs a v]
  split_ifs
  · have hp:=rank_size_pos (walshCoeff S a)
    have hcases:rowRankSize (walshCoeff S a)=1 ∨ rowRankSize (walshCoeff S a)=2 := by have hh:=hr a;omega
    rcases hcases with h|h
    · right; right; rw [h];norm_num
    · right; left; rw [h];norm_num
  · exact Or.inl rfl

def oneOrDoubleIUM (g:Bit d→ℂ) : Prop :=
  (∃ a,SingletonRow g a) ∨ ∃ a b,DoubleRow g a b ∧ (g b*conj (g a)).re=0

def oneOrDoubleUAM (g:Bit d→ℂ) (r:Bit d) : Prop :=
  (∃ a,SingletonRow g a) ∨ ∃ a b,DoubleRow g a b ∧
    (ch (a+b) r=1 → (g b*conj (g a)).re=0)

theorem singleton_cover (g:Bit d→ℂ) (a:Bit d) (h:SingletonRow g a):
    ∑ x:Bit d,‖g x‖^2=1 := by
  rw [Finset.sum_eq_single a]
  · exact h.1
  · intro x _ hx;rw [h.2 x hx];simp
  · simp

theorem double_cover (g:Bit d→ℂ) (a b:Bit d) (h:DoubleRow g a b):
    ∑ x:Bit d,‖g x‖^2=1 := by
  rw [←Finset.sum_subset (show ({a,b}:Finset (Bit d))⊆univ from subset_univ _)]
  · simp [Finset.sum_insert,h.1,h.2.1,h.2.2.1]
    norm_num
  · intro x _ hx
    have hxa:x≠a:=by intro hh;apply hx;simp [hh]
    have hxb:x≠b:=by intro hh;apply hx;simp [hh]
    rw [h.2.2.2 x hxa hxb];simp

theorem row_rankOne_ium (g:Bit d→ℂ)
    (hd:∀ a,‖g a‖^2=0 ∨ ‖g a‖^2=1/2 ∨ ‖g a‖^2=1) :
    ((∑ a:Bit d,‖g a‖^2=1) ∧ (∀ e:Bit d,e≠0 →correlation g e=0)) ↔ oneOrDoubleIUM g := by
  constructor
  · rintro ⟨hc,h⟩
    rcases cover_one_or_two g hd hc with ⟨a,ha⟩|⟨a,b,hab⟩
    · exact Or.inl ⟨a,ha⟩
    · exact Or.inr ⟨a,b,hab,(double_corr_iff g a b hab).mp h⟩
  · rintro (⟨a,ha⟩|⟨a,b,hab,hh⟩)
    · exact ⟨singleton_cover g a ha,singleton_corr g a ha⟩
    · exact ⟨double_cover g a b hab,(double_corr_iff g a b hab).mpr hh⟩

theorem row_rankOne_uam (g:Bit d→ℂ) (r:Bit d)
    (hd:∀ a,‖g a‖^2=0 ∨ ‖g a‖^2=1/2 ∨ ‖g a‖^2=1) :
    ((∑ a:Bit d,‖g a‖^2=1) ∧ (∀ e:Bit d,e≠0 →ch e r=1→correlation g e=0)) ↔ oneOrDoubleUAM g r := by
  constructor
  · rintro ⟨hc,h⟩
    rcases cover_one_or_two g hd hc with ⟨a,ha⟩|⟨a,b,hab⟩
    · exact Or.inl ⟨a,ha⟩
    · exact Or.inr ⟨a,b,hab,(double_retained_iff g a b r hab).mp h⟩
  · rintro (⟨a,ha⟩|⟨a,b,hab,hh⟩)
    · exact ⟨singleton_cover g a ha,fun e he _=>singleton_corr g a ha e he⟩
    · exact ⟨double_cover g a b hab,(double_retained_iff g a b r hab).mpr hh⟩

theorem rankOne_graph_ium (S:Finset (V 4 d)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2) :
    (∀ x y:V 4 d,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) (Real.pi/8) x y‖^2 =
        (Fintype.card (V 4 d):ℝ)⁻¹) ↔
    (∀ v:Bit d,oneOrDoubleIUM (lowRow (physicalPhase ch S (Real.pi/8)) v)) := by
  rw [physical_sector_ium_iff S h0 hs]
  exact forall_congr' fun v=>row_rankOne_ium _ (lowRow_discrete S hs hr v)

theorem rankOne_graph_borel (S:Finset (V 4 d)) (h0:0∉S) (hs:∀ x∈S,-x∈S)
    (hr:∀ a:Bit d,rowRankSize (walshCoeff S a)≤2) :
    (∃ μ:Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ᵐ t ∂μ,SwitchClockLogic.locked t) ∧
      (∀ x y:V 4 d,(∫ t,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t x y‖^2 ∂μ)=
        (Fintype.card (V 4 d):ℝ)⁻¹)) ↔
    (∀ v:Bit d,oneOrDoubleUAM (lowRow (physicalPhase ch S (Real.pi/8)) v) (pureShift S)) := by
  rw [pure_odd_borel_outer_iff S h0 hs]
  exact forall_congr' fun v=>row_rankOne_uam _ _ (lowRow_discrete S hs hr v)

#print axioms lowRow_discrete
#print axioms rankOne_graph_ium
#print axioms rankOne_graph_borel
end EighthClock
