import ThinQuotientTransport
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
Every spanning projected binary column family of length at most twice its
rank has a functional selecting an independent cut or a circuit of size
two or divisible by four. The proof selects a basis, not a list of graphs.
-/
noncomputable section
open Classical Finset Module
open scoped BigOperators
namespace ThinQuotient

variable {J X Y W:Type*} [Fintype J] [DecidableEq J]
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable [AddCommGroup W] [Module (ZMod 2) W]

def familyRel (p:J→W) (u:J→ZMod 2) : Prop := ∑ j,u j • p j=0

def familyCut (p:J→W) (l:W→ₗ[ZMod 2] ZMod 2) : J→ZMod 2 :=
  fun j=>l (p j)

def familyIndependent (p:J→W) (l:W→ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ u,familyRel p u→supportedOn u (familyCut p l)→u=0

def familyCircuit (p:J→W) (l:W→ₗ[ZMod 2] ZMod 2) : Prop :=
  familyRel p (familyCut p l) ∧
    ∀ u,familyRel p u→supportedOn u (familyCut p l)→u=0 ∨ u=familyCut p l

def systMatrix (B:Basis X (ZMod 2) W) (p:J→W) (e:X⊕Y≃J) : X→Y→ZMod 2 :=
  fun i j=>B.equivFun (p (e (.inr j))) i

def basisFunctional (B:Basis X (ZMod 2) W) (x:X→ZMod 2) : W→ₗ[ZMod 2] ZMod 2 :=
  ∑ i,x i • B.coord i

theorem basisFunctional_apply (B:Basis X (ZMod 2) W) (x:X→ZMod 2) (v:W) :
    basisFunctional B x v=∑ i,x i*B.equivFun v i := by
  simp [basisFunctional,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Basis.coord_apply,Basis.equivFun_apply]

theorem basisFunctional_unit (B:Basis X (ZMod 2) W) (x:X→ZMod 2) (i:X) :
    basisFunctional B x (B i)=x i := by
  rw [basisFunctional_apply]
  simp [Basis.equivFun_self,eq_comm]

theorem basis_cut_eq (B:Basis X (ZMod 2) W) (p:J→W) (e:X⊕Y≃J)
    (hp:∀ i,p (e (.inl i))=B i) (x:X→ZMod 2) :
    (familyCut p (basisFunctional B x)) ∘ e=systCut (systMatrix B p e) x := by
  funext i
  cases i with
  | inl i=>simp [familyCut,systCut,hp,basisFunctional_unit]
  | inr j=>simp [familyCut,systCut,basisFunctional_apply,systMatrix,systRight]

theorem comp_mask_card {A B:Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (e:A≃B) (u:B→ZMod 2) : (maskSupport (u∘e)).card=(maskSupport u).card := by
  have hset:(maskSupport (u∘e)).map e.toEmbedding=maskSupport u := by
    ext j
    obtain ⟨i,rfl⟩:=e.surjective j
    simp [maskSupport]
  rw [← hset,Finset.card_map]

theorem support_sum_card (x:X→ZMod 2) (y:Y→ZMod 2) :
    (maskSupport (Sum.elim x y)).card=(maskSupport x).card+(maskSupport y).card := by
  classical
  have hset : maskSupport (Sum.elim x y) =
      (maskSupport x).disjSum (maskSupport y) := by
    ext z; cases z <;> simp [maskSupport]
  rw [hset,Finset.card_disjSum]

theorem zmod2_add_zero_iff (a b:ZMod 2) : a+b=0 ↔ a=b := by
  rcases zmod2_cases a with h|h <;> rcases zmod2_cases b with h'|h' <;> rw [h,h'] <;> decide

theorem basis_relation_eq (B:Basis X (ZMod 2) W) (p:J→W) (e:X⊕Y≃J)
    (hp:∀ i,p (e (.inl i))=B i) (u:J→ZMod 2) :
    familyRel p u ↔ systRel (systMatrix B p e) (u∘e) := by
  unfold familyRel systRel
  have he : (∑ j,u j • p j)=0 ↔ B.equivFun (∑ j,u j • p j)=0 :=
    ⟨fun h=>by rw [h,map_zero],fun h=>B.equivFun.injective (by rw [h,map_zero])⟩
  rw [he]
  constructor
  · intro h i
    have hh := congrFun h i
    have hterm := show B.equivFun (∑ j,u j • p j) i =
        u (e (.inl i))+systLeft (systMatrix B p e) (fun j=>u (e (.inr j))) i by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [← Fintype.sum_equiv e _ _ (fun j=>rfl),Fintype.sum_sum_type]
      simp_rw [hp,Basis.equivFun_self]
      simp [systLeft,systMatrix,mul_comm,eq_comm]
    rw [hterm] at hh
    exact (zmod2_add_zero_iff _ _).mp hh
  · intro h
    funext i
    have hterm := show B.equivFun (∑ j,u j • p j) i =
        u (e (.inl i))+systLeft (systMatrix B p e) (fun j=>u (e (.inr j))) i by
      simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      rw [← Fintype.sum_equiv e _ _ (fun j=>rfl),Fintype.sum_sum_type]
      simp_rw [hp,Basis.equivFun_self]
      simp [systLeft,systMatrix,mul_comm,eq_comm]
    rw [hterm]
    exact (zmod2_add_zero_iff _ _).mpr (h i)

theorem support_equiv {A B:Type*} (e:A≃B) (u v:B→ZMod 2) :
    supportedOn (u∘e) (v∘e) ↔ supportedOn u v := by
  constructor
  · intro h j hj; obtain ⟨i,rfl⟩:=e.surjective j; exact h i hj
  · intro h j hj; exact h (e j) hj

theorem comp_equiv_inj {A B:Type*} (e:A≃B) :
    Function.Injective (fun u:B→ZMod 2=>u∘e) := by
  intro u v h; funext j; obtain ⟨i,rfl⟩:=e.surjective j
  exact congrFun h i

theorem basis_thin_cut (B:Basis X (ZMod 2) W) [Nonempty X] (p:J→W) (e:X⊕Y≃J)
    (hp:∀ i,p (e (.inl i))=B i) (hcard:Fintype.card Y≤Fintype.card X) :
    ∃ l:W→ₗ[ZMod 2] ZMod 2, familyCut p l≠0 ∧
      (familyIndependent p l ∨ (familyCircuit p l ∧
        ((maskSupport (familyCut p l)).card=2 ∨ (maskSupport (familyCut p l)).card%4=0))) := by
  obtain ⟨x,hx,hcut⟩:=syst_dichotomy (systMatrix B p e) hcard
  let l:=basisFunctional B x
  have hEq : familyCut p l ∘ e=systCut (systMatrix B p e) x:=basis_cut_eq B p e hp x
  have hN : familyCut p l≠0 := by
    intro hz
    apply hx; funext i
    have h:=congrFun hEq (.inl i)
    rw [hz] at h
    exact h.symm
  refine ⟨l,hN,?_⟩
  rcases hcut with hI|⟨hC,hW⟩
  · left
    intro u hu hs
    have hr: systRel (systMatrix B p e) (u∘e):=(basis_relation_eq B p e hp u).mp hu
    have hs':supportedOn (u∘e) (systCut (systMatrix B p e) x) := by
      rw [← hEq]; exact (support_equiv e _ _).mpr hs
    exact comp_equiv_inj e (hI _ hr hs')
  · right
    have hrel : familyRel p (familyCut p l) := by
      apply (basis_relation_eq B p e hp _).mpr; rw [hEq]; exact hC.1
    refine ⟨⟨hrel,?_⟩,?_⟩
    · intro u hu hs
      have hr: systRel (systMatrix B p e) (u∘e):=(basis_relation_eq B p e hp u).mp hu
      have hs':supportedOn (u∘e) (systCut (systMatrix B p e) x) := by
        rw [← hEq]; exact (support_equiv e _ _).mpr hs
      rcases hC.2 _ hr hs' with hz|hc
      · exact Or.inl (comp_equiv_inj e hz)
      · exact Or.inr (comp_equiv_inj e (hc.trans hEq.symm))
    · have hN' : (maskSupport (familyCut p l)).card =
          (maskSupport x).card+(maskSupport (systRight (systMatrix B p e) x)).card := by
        rw [← comp_mask_card e (familyCut p l),hEq,systCut,support_sum_card]
      rwa [hN']

theorem spanning_thin_cut [Module.Finite (ZMod 2) W] (p:J→W)
    (hspan:Submodule.span (ZMod 2) (Set.range p)=⊤)
    (hpos:0<Module.finrank (ZMod 2) W) (hcard:Fintype.card J≤2*Module.finrank (ZMod 2) W) :
    ∃ l:W→ₗ[ZMod 2] ZMod 2, familyCut p l≠0 ∧
      (familyIndependent p l ∨ (familyCircuit p l ∧
        ((maskSupport (familyCut p l)).card=2 ∨ (maskSupport (familyCut p l)).card%4=0))) := by
  obtain ⟨s,_,_,hs,hli⟩:=
    exists_linearIndepOn_extension (linearIndepOn_empty (ZMod 2) p) (Set.empty_subset (Set.univ:Set J))
  have hspan' : Submodule.span (ZMod 2) (Set.range (fun i:s=>p i.val))=⊤ := by
    have hh : Set.range (fun i:s=>p i.val) = p '' s := by ext v; simp
    rw [hh]
    have hle : Submodule.span (ZMod 2) (Set.range p) ≤ Submodule.span (ZMod 2) (p '' s) := by
      apply Submodule.span_le.mpr
      simpa using hs
    rw [hspan] at hle
    exact top_le_iff.mp hle
  let B:=Basis.mk hli (by rw [hspan'])
  letI : Fintype s := Fintype.ofFinite s
  letI : Fintype {i:J // i∉s} := Fintype.ofFinite _
  let e : s ⊕ {i:J // i∉s}≃J := Equiv.sumCompl (fun i=>i∈s)
  have hX : Fintype.card s=Module.finrank (ZMod 2) W := (Module.finrank_eq_card_basis B).symm
  letI : Nonempty s := Fintype.card_pos_iff.mp (by rwa [hX])
  have hsum : Fintype.card s+Fintype.card {i:J // i∉s}=Fintype.card J := by
    rw [← Fintype.card_sum]; exact Fintype.card_congr e
  have hY : Fintype.card {i:J // i∉s}≤Fintype.card s := by omega
  exact basis_thin_cut B p e (fun i=>by change p i.val=B i; exact (Basis.mk_apply hli _ i).symm) hY

#print axioms basisFunctional_unit
#print axioms basis_relation_eq
#print axioms basis_thin_cut
#print axioms spanning_thin_cut
end ThinQuotient
