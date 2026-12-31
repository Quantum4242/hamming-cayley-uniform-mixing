import WalshPermutationReadout
import MixedCayley

/-! Integer spectral coefficients of inverse-pair parity classes and their
odd dyadic clock phases on ordinary exponent-four Cayley graphs. -/
noncomputable section
open Finset BentFourier BentCayleyBridge
open scoped BigOperators ComplexConjugate
namespace NaturalClock
set_option maxHeartbeats 600000

theorem walsh_ch_unit {q d:ℕ} [NeZero q] (a x:V q d) :
    ch a x * conj (ch a x)=1 := by
  rw [Complex.mul_conj,← Complex.sq_norm,ch_norm]
  norm_num

theorem walsh_exp4 {d:ℕ} (a:V 4 d) : (a+a)+(a+a)=0 := by
  funext i
  change (a i+a i)+(a i+a i)=0
  generalize a i=z
  fin_cases z <;> decide

theorem walsh_ch_root4 {d:ℕ} (a x:V 4 d) : ch a x ^4=1 :=
  layer_root4 (G:=V 4 d) ch ch_add_left walsh_ch_unit walsh_exp4 a x

theorem walsh_ch_neg_right {d:ℕ} (a x:V 4 d) : ch a (-x)=conj (ch a x) := by
  rw [ch_symm a (-x),layer_bneg (G:=V 4 d) ch ch_add_left walsh_ch_unit,ch_symm x a]

def walshSign (z:ℂ) : ℤ := if z=1 then 1 else if z= -1 then -1 else 0

theorem walshSign_pair (z:ℂ) (hz:z^4=1) :
    z+conj z=(2:ℂ)*(walshSign z:ℂ) := by
  have hi : Complex.I≠1 := by intro h; have hh:=congrArg Complex.im h; norm_num at hh
  have hj : Complex.I≠ -1 := by intro h; have hh:=congrArg Complex.im h; norm_num at hh
  have hk : -Complex.I≠1 := by intro h; have hh:=congrArg Complex.im h; norm_num at hh
  rcases roots_four z hz with h|h|h|h <;> subst z <;> norm_num [walshSign,hi,hj,hk]

theorem walsh_binary_pm {d:ℕ} (a h:Bit d) :
    ch a h=(1:ℂ) ∨ ch a h= -1 := by
  have he : a+a=0 := by
    funext i; change a i+a i=0; generalize a i=z; fin_cases z <;> decide
  apply roots_two
  rw [pow_two,←ch_add_left,he]
  simp [ch]

theorem walshBinary_cast {d:ℕ} (a h:Bit d) :
    ch a h=(bsign (dot a h):ℂ) := by
  rw [bsign_char]; exact char_mul_sum _ _ |>.symm |>.symm -- definitional sum

theorem walsh_torsion_low {d:ℕ} (r:TT (V 4 d)) : low r.val=0 := by
  apply double_inj
  rw [double_low,r.property,map_zero]

def walshCoeff {d:ℕ} (S:Finset (V 4 d)) (a p:Bit d) : ℤ :=
  ∑ x∈(pairReps S).filter (fun x=>low x=p),walshSign (ch (walshLift a) x)

theorem walsh_lam {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (a h:Bit d) :
    CayleyPhysical.lam ch S (walshJoin a h) =
      (∑ r∈involReps S,ch (walshLift a) r.val) +
        2*∑ p:Bit d,(walshCoeff S a p:ℂ)*ch p h := by
  classical
  rw [←connections_eq S hs,lam_connections ch (pairReps S) (involReps S)
    (pair_disjoint S) (invol_disjoint S),connections_eq S hs]
  have hr (r:TT (V 4 d)) : ch (walshJoin a h) r.val=ch (walshLift a) r.val := by
    rw [walshJoin,ch_add_left,ch_symm (double h),walsh_ch_double,walsh_torsion_low]
    simp [ch]
  simp_rw [hr]
  have hp (x:V 4 d) : ch (walshJoin a h) x+ch (walshJoin a h) (-x)=
      2*(walshSign (ch (walshLift a) x):ℂ)*ch (low x) h := by
    rw [walsh_ch_neg_right,walshJoin,ch_add_left,ch_symm (double h),walsh_ch_double,map_mul]
    rcases walsh_binary_pm (low x) h with he|he
    · simp [he,walshSign_pair _ (walsh_ch_root4 (walshLift a) x)]
    · simp only [he, map_neg, map_one]
      rw [show ch (walshLift a) x * -1 + conj (ch (walshLift a) x) * -1 =
        -(ch (walshLift a) x+conj (ch (walshLift a) x)) by ring,
        walshSign_pair _ (walsh_ch_root4 (walshLift a) x)]
      ring
  simp_rw [hp]
  simp_rw [mul_assoc (2:ℂ)]
  rw [add_comm,←Finset.mul_sum]
  congr 1
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (fun x (_hx:x ∈ pairReps S)=>Finset.mem_univ (low x))
    (fun x=> (walshSign (ch (walshLift a) x):ℂ)*ch (low x) h)]
  apply Finset.sum_congr rfl
  intro p hp'
  unfold walshCoeff
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(Finset.mem_filter.mp hx).2]

theorem walsh_lam_real {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (a:V 4 d) :
    (CayleyPhysical.lam ch S a).im=0 := by
  classical
  have h : conj (CayleyPhysical.lam ch S a)=CayleyPhysical.lam ch S a := by
    unfold CayleyPhysical.lam
    rw [map_sum]
    simp_rw [←walsh_ch_neg_right]
    rw [← Finset.sum_image neg_injective.injOn (f:=fun z=>ch a z)]
    congr 1
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩; exact hs _ hy
    · intro hx; exact ⟨-x,hs _ hx,neg_neg _⟩
  have hh := congrArg Complex.im h
  simp at hh
  linarith

theorem walsh_phase_unit {d:ℕ} (S:Finset (V 4 d)) (hs:∀ x∈S,-x∈S) (t:ℝ) (a:V 4 d) :
    ‖SwitchCorrelation.physicalPhase ch S t a‖=1 := by
  unfold SwitchCorrelation.physicalPhase
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,walsh_lam_real S hs]

theorem walsh_ordinary_permutation {d:ℕ} (S:Finset (V 4 d))
    (h0:0∉S) (hs:∀ x∈S,-x∈S) (t:ℝ) (F:Bit d→Bit d)
    (hphase:∀ a h,SwitchCorrelation.physicalPhase ch S t (walshJoin a h)=
      SwitchCorrelation.physicalPhase ch S t (walshJoin a 0)*ch (F a) h) :
    (∀ i j:V 4 d, ‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t i j‖^2
       =(Fintype.card (V 4 d):ℝ)⁻¹) ↔ Function.Bijective F := by
  classical
  rw [ordinary_uniform_iff_fourier (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit
    (by intro x; rw [vector_sum]; simp [Fintype.card_fun,ZMod.card])
    S t (SwitchCorrelation.physicalPhase ch S t) (fun _=>rfl) h0 hs]
  rw [← walsh_permutation_iff _ F (fun _=>walsh_phase_unit S hs t _) hphase]
  have hc : (Fintype.card (V 4 d):ℝ)=((2:ℝ)^d)^2 := by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    push_cast; rw [←pow_mul]; rw [show d*2=2*d by omega,pow_mul]; norm_num
  constructor <;> intro hf z
  · have h:=hf z
    unfold fourierEnergy energy at h
    rw [Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_natCast,Complex.ofReal_inj,hc] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp h
  · unfold fourierEnergy energy
    rw [Complex.mul_conj,← Complex.sq_norm]
    change ((‖walshAmplitude (SwitchCorrelation.physicalPhase ch S t) z‖^2:ℝ):ℂ)=_
    rw [hf z,←hc,Complex.ofReal_natCast]

#print axioms walsh_ch_root4
#print axioms walshSign_pair
#print axioms walshCoeff
#print axioms walsh_lam
#print axioms walsh_lam_real
#print axioms walsh_ordinary_permutation
end NaturalClock
