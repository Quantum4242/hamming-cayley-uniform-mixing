import EighthClockRankOneRoot
import InvolutionMomentComplete

/-! The full graph inverse-design theorem. An ordinary order-four base
with rank-one cover and actual double sectors is extendible by a zero-free
ordinary involution set exactly when a mod-four linear system is solvable. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators ComplexConjugate
namespace EighthClock
variable {d:ℕ}
set_option maxHeartbeats 800000

theorem invPhase_norm (I:Finset (Bit d)) (a:Bit d) : ‖invPhase I a‖=1 := by
  have h:=invPhase_unit I a
  rw [Complex.mul_conj,←Complex.sq_norm] at h
  have hh:‖invPhase I a‖^2=1:=by exact_mod_cast h
  nlinarith [norm_nonneg (invPhase I a)]

theorem inv_preserves_row_norm (S:Finset (V 4 d)) (I:Finset (Bit d))
    (hd:Disjoint S (I.image double)) (v a:Bit d):
    ‖lowRow (physicalPhase ch (addInvolution S I) (Real.pi/8)) v a‖^2=
      ‖lowRow (physicalPhase ch S (Real.pi/8)) v a‖^2 := by
  rw [lowRow_inv_scaling S I hd,norm_mul,invPhase_norm,mul_one]

theorem inv_preserves_singleton (S:Finset (V 4 d)) (I:Finset (Bit d))
    (hd:Disjoint S (I.image double)) (v a:Bit d)
    (h:SingletonRow (lowRow (physicalPhase ch S (Real.pi/8)) v) a):
    SingletonRow (lowRow (physicalPhase ch (addInvolution S I) (Real.pi/8)) v) a := by
  refine ⟨(inv_preserves_row_norm S I hd v a).trans h.1,?_⟩
  intro x hx;rw [lowRow_inv_scaling S I hd,h.2 x hx,zero_mul]

theorem inv_preserves_double (S:Finset (V 4 d)) (I:Finset (Bit d))
    (hd:Disjoint S (I.image double)) (v a b:Bit d)
    (h:DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) a b):
    DoubleRow (lowRow (physicalPhase ch (addInvolution S I) (Real.pi/8)) v) a b := by
  refine ⟨h.1,(inv_preserves_row_norm S I hd v a).trans h.2.1,
    (inv_preserves_row_norm S I hd v b).trans h.2.2.1,?_⟩
  intro x hx hy;rw [lowRow_inv_scaling S I hd,h.2.2.2 x hx hy,zero_mul]

theorem inv_conn_wellformed (S:Finset (V 4 d)) (I:Finset (Bit d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) (hI:0∉I) :
    0∉addInvolution S I ∧ (∀ x∈addInvolution S I,-x∈addInvolution S I) := by
  unfold addInvolution
  constructor
  · intro hh
    rcases mem_union.mp hh with h|h
    · exact h0 h
    · obtain ⟨r,hr,he⟩:=mem_image.mp h
      have hz:double r=double (0:Bit d):=by rw [he,map_zero]
      exact hI (double_inj hz ▸ hr)
  · intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_union_left _ (hs x h)
    · obtain ⟨r,hr,rfl⟩:=mem_image.mp h
      apply mem_union_right S
      have hh: -(double r)=double r := by rw [←map_neg];congr 1; exact eq_neg_of_add_eq_zero_left (bit_add_self r) |>.symm
      rw [hh];exact mem_image.mpr ⟨r,hr,rfl⟩

theorem inverse_graph_condition (S:Finset (V 4 d)) (I:Finset (Bit d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) (hI:0∉I)
    (hd:Disjoint S (I.image double)) (D:Finset (Bit d))
    (a b:Bit d→Bit d) (j:Bit d→ℤ)
    (hD:∀ v∈D,DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) (a v) (b v))
    (hS:∀ v∉D,∃ c,SingletonRow (lowRow (physicalPhase ch S (Real.pi/8)) v) c)
    (hj:∀ v∈D,lowRow (physicalPhase ch S (Real.pi/8)) v (b v)*
       conj (lowRow (physicalPhase ch S (Real.pi/8)) v (a v))=(1/2:ℂ)*eighthRoot (j v)):
    (∀ x y:V 4 d,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑(addInvolution S I):Set (V 4 d))).adjMatrix ℂ) (Real.pi/8) x y‖^2 =
        (Fintype.card (V 4 d):ℝ)⁻¹) ↔
    (∀ v∈D,(j v:ZMod 4)-(Moment.phaseMoment I (b v)-Moment.phaseMoment I (a v))=2) := by
  let T:=addInvolution S I
  have hT:=inv_conn_wellformed S I h0 hs hI
  rw [physical_sector_ium_iff _ hT.1 hT.2]
  constructor
  · intro h v hv
    have hab:=inv_preserves_double S I hd v (a v) (b v) (hD v hv)
    have he:=(double_corr_iff _ _ _ hab).mp (h v).2
    exact (pair_phase_update S I hd (a v) (b v) v (j v) (hj v hv)).mp he
  · intro h v
    by_cases hv:v∈D
    · have hab:=inv_preserves_double S I hd v (a v) (b v) (hD v hv)
      have he:=(pair_phase_update S I hd (a v) (b v) v (j v) (hj v hv)).mpr (h v hv)
      exact ⟨double_cover _ _ _ hab,(double_corr_iff _ _ _ hab).mpr he⟩
    · obtain ⟨c,hc⟩:=hS v hv
      have hcc:=inv_preserves_singleton S I hd v c hc
      exact ⟨singleton_cover _ _ hcc,singleton_corr _ _ hcc⟩

theorem graph_inverse_design_ge_five (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (hd:5≤d)
    (hfree:∀ r:Bit d,double r∉S)
    (D:Finset (Bit d)) (a b:Bit d→Bit d) (j:Bit d→ℤ)
    (hD:∀ v∈D,DoubleRow (lowRow (physicalPhase ch S (Real.pi/8)) v) (a v) (b v))
    (hS:∀ v∉D,∃ c,SingletonRow (lowRow (physicalPhase ch S (Real.pi/8)) v) c)
    (hj:∀ v∈D,lowRow (physicalPhase ch S (Real.pi/8)) v (b v)*
       conj (lowRow (physicalPhase ch S (Real.pi/8)) v (a v))=(1/2:ℂ)*eighthRoot (j v)):
    (∃ I:Finset (Bit d),0∉I ∧
      (∀ x y:V 4 d,‖CyclePilotMatrix.evolution
        ((SimpleGraph.addCayley (↑(addInvolution S I):Set (V 4 d))).adjMatrix ℂ) (Real.pi/8) x y‖^2 =
          (Fintype.card (V 4 d):ℝ)⁻¹)) ↔
    (∃ (L : Fin d → ZMod 4) (B : Fin d → Fin d → ZMod 2),
      ∀ v∈D,(j v:ZMod 4)-Moment.phaseLinear L B (a v) (b v)=2) := by
  have hdis (I:Finset (Bit d)):Disjoint S (I.image double):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨r,_,rfl⟩:=mem_image.mp hy
    exact hfree r hx
  have hm:=Moment.inverse_design_ge_five hd (K:=↥D) (fun v=>a v.val) (fun v=>b v.val) (fun v=>(j v.val:ZMod 4))
  constructor
  · rintro ⟨I,hI,h⟩
    have ht:=(inverse_graph_condition S I h0 hs hI (hdis I) D a b j hD hS hj).mp h
    obtain ⟨L,B,hB⟩:=hm.mp ⟨I,hI,fun v=>ht v.val v.property⟩
    exact ⟨L,B,fun v hv=>hB ⟨v,hv⟩⟩
  · rintro ⟨L,B,hL⟩
    obtain ⟨I,hI,h⟩:=hm.mpr ⟨L,B,fun v=>hL v.val v.property⟩
    exact ⟨I,hI,(inverse_graph_condition S I h0 hs hI (hdis I) D a b j hD hS hj).mpr (fun v hv=>h ⟨v,hv⟩)⟩

#print axioms inverse_graph_condition
#print axioms graph_inverse_design_ge_five
end EighthClock
