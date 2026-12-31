import ThinQuotientLift

/-! Linear functionals on the binary low-coordinate space produce actual
two-torsion characters of a mixed exponent-four Cayley graph. The quotient
crossing-column cuts are transferred without identifying distinct pairs. -/
noncomputable section
set_option maxHeartbeats 2000000
open Classical Finset BentFourier Module
open scoped BigOperators
namespace ThinQuotient
open NaturalClock

variable {d k:ℕ} {W:Type*} [AddCommGroup W] [Module (ZMod 2) W]

def functionalVector (l:V 2 d→ₗ[ZMod 2] ZMod 2) : V 2 d := fun i=>l (Pi.single i 1)

theorem functionalVector_dot (l:V 2 d→ₗ[ZMod 2] ZMod 2) (v:V 2 d) :
    dot (functionalVector l) v=l v := by
  unfold dot functionalVector
  have hv : ∑ i:Fin d,v i • (Pi.single i 1 : V 2 d)=v := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,eq_comm]
  calc
    _ = ∑ i:Fin d,v i*l (Pi.single i 1) := by
      apply Finset.sum_congr rfl
      intro i _; ring
    _ = l (∑ i:Fin d,v i • Pi.single i 1) := by
      simp [map_sum,map_smul,smul_eq_mul]
    _ = _ := by rw [hv]

def cutTorsion (l:V 2 d→ₗ[ZMod 2] ZMod 2) : TT (M4 d k) :=
  mixedEmbed (functionalVector l,0)

theorem cut_character (l:V 2 d→ₗ[ZMod 2] ZMod 2) (s:M4 d k) :
    mixedB (cutTorsion l).val s=chi (l (low s.1)) := by
  rw [cutTorsion,mixedEmbed_character,functionalVector_dot]
  simp [dot]

theorem chi_one_neg : chi (1:ZMod 2)=(-1:ℂ) := by
  have h:=binaryPair_char (1:ZMod 2) 1
  change (-1:ℂ)=chi (1:ZMod 2) at h
  exact h.symm

theorem chi_neg_iff (z:ZMod 2) : chi z=(-1:ℂ) ↔ z=1 := by
  rcases zmod2_cases z with h|h <;> rw [h] <;> norm_num [chi_one_neg]

theorem cut_mem (P:Finset (M4 d k)) (l:V 2 d→ₗ[ZMod 2] ZMod 2) (s:M4 d k) :
    s∈mixedCut P (cutTorsion l) ↔ s∈P ∧ l (low s.1)=1 := by
  exact (Finset.mem_filter.trans (and_congr Iff.rfl (by rw [cut_character,chi_neg_iff])))

theorem cut_involutions (l:V 2 d→ₗ[ZMod 2] ZMod 2) (r:TT (M4 d k)) :
    mixedB (cutTorsion l).val r.val=1 := by
  rw [cut_character,torsion_low_zero,map_zero]
  simp

theorem cut_nonzero (P:Finset (M4 d k)) (l:V 2 d→ₗ[ZMod 2] ZMod 2)
    (h:(mixedCut P (cutTorsion l)).Nonempty) : (cutTorsion (k:=k) l).val≠0 := by
  obtain ⟨s,hs⟩:=h
  have he := (Finset.mem_filter.mp hs).2
  intro hz
  change mixedB (cutTorsion l).val s=(-1:ℂ) at he
  rw [hz,layer_bzero mixedB mixed_add mixed_unit] at he
  norm_num at he

def crossing (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W) : Finset (M4 d k) :=
  P.filter (fun s=>ρ (low s.1)≠0)

def projFamily (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W) : crossing P ρ→W :=
  fun j=>ρ (low j.val.1)

theorem cross_p (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2) (s:M4 d k)
    (hs:s∈mixedCut P (cutTorsion (l.comp ρ))) : s∈crossing P ρ := by
  obtain ⟨hP,hcut⟩:=(cut_mem P (l.comp ρ) s).mp hs
  apply Finset.mem_filter.mpr
  refine ⟨hP,?_⟩
  intro hz
  change l (ρ (low s.1))=1 at hcut
  rw [hz,map_zero] at hcut
  exact zero_ne_one hcut

def cutEquiv (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2) :
    (mixedCut P (cutTorsion (l.comp ρ))) ≃
      (maskSupport (familyCut (projFamily P ρ) l)) where
  toFun j := ⟨⟨j.val,cross_p P ρ l j.val j.property⟩,by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (cut_mem P (l.comp ρ) j.val).mp j.property |>.2⟩⟩
  invFun i := ⟨i.val.val,by
    apply (cut_mem P (l.comp ρ) _).mpr
    exact ⟨(Finset.mem_filter.mp i.val.property).1,(Finset.mem_filter.mp i.property).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cut_card_projected (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2) :
    (mixedCut P (cutTorsion (l.comp ρ))).card=(maskSupport (familyCut (projFamily P ρ) l)).card := by
  simpa using Fintype.card_congr (cutEquiv P ρ l)

theorem cut_nonempty_projected (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2) (h:familyCut (projFamily P ρ) l≠0) :
    (mixedCut P (cutTorsion (l.comp ρ))).Nonempty := by
  apply Finset.card_pos.mp
  rw [cut_card_projected]
  exact Finset.card_pos.mpr ((mask_nonempty_iff _).mpr h)

theorem projected_independent_actual (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2) (h:familyIndependent (projFamily P ρ) l) :
    independentParity (fun j:mixedCut P (cutTorsion (l.comp ρ))=>j.val) := by
  have h' := independent_lift (fun j:crossing P ρ=>j.val) ρ l h
  exact independent_equiv (cutEquiv P ρ l) _ h'

theorem projected_circuit_actual (P:Finset (M4 d k)) (ρ:V 2 d→ₗ[ZMod 2] W)
    (l:W→ₗ[ZMod 2] ZMod 2) (h:familyCircuit (projFamily P ρ) l) :
    independentParity (fun j:mixedCut P (cutTorsion (l.comp ρ))=>j.val) ∨
    circuitParity (fun j:mixedCut P (cutTorsion (l.comp ρ))=>j.val) := by
  rcases circuit_lift (fun j:crossing P ρ=>j.val) ρ l h with h'|h'
  · exact Or.inl (independent_equiv (cutEquiv P ρ l) _ h')
  · exact Or.inr (circuit_equiv (cutEquiv P ρ l) _ h')

theorem cut_circuit_even (P:Finset (M4 d k)) (l:V 2 d→ₗ[ZMod 2] ZMod 2)
    (h:circuitParity (fun j:mixedCut P (cutTorsion l)=>j.val)) :
    Even (mixedCut P (cutTorsion l)).card := by
  have hh:= congrArg l h.2
  unfold binaryRelation at hh
  simp only [Pi.one_apply,one_smul,map_sum,map_zero] at hh
  have hS (j:mixedCut P (cutTorsion l)) : l (low j.val.1)=1 :=
    ((cut_mem P l j.val).mp j.property).2
  simp_rw [hS] at hh
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_coe] at hh
  have hmod: ((mixedCut P (cutTorsion l)).card)%2=0 := (zmod2_cast_iff_zero _).mp hh
  exact ⟨(mixedCut P (cutTorsion l)).card/2,by omega⟩

#print axioms functionalVector_dot
#print axioms cutEquiv
#print axioms projected_independent_actual
#print axioms projected_circuit_actual
#print axioms cut_circuit_even
end ThinQuotient
