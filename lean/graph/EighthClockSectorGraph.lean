import EighthClockSector

/-! Physical outer-row readout at every real time: weighted high-row cover
and all ordinary Walsh correlations give instantaneous uniform mixing. -/
noncomputable section
open Finset Classical NaturalClock BentFourier BentCayleyBridge SwitchCorrelation
open scoped BigOperators
namespace EighthClock
variable {d:ℕ}

theorem physical_sector_ium_iff (S:Finset (V 4 d)) (h0:0∉S)
    (hs:∀ x∈S,-x∈S) (t:ℝ) :
    (∀ x y:V 4 d,‖CyclePilotMatrix.evolution
      ((SimpleGraph.addCayley (↑S:Set (V 4 d))).adjMatrix ℂ) t x y‖^2 =
        (Fintype.card (V 4 d):ℝ)⁻¹) ↔
    (∀ v:Bit d,(∑ a:Bit d,‖lowRow (physicalPhase ch S t) v a‖^2=1) ∧
      ∀ e:Bit d,e≠0→correlation (lowRow (physicalPhase ch S t) v) e=0) := by
  classical
  let f:=physicalPhase ch S t
  have hb (x:V 4 d): (∑ y:V 4 d,ch x y)=if x=0 then (Fintype.card (V 4 d):ℂ) else 0 := by
    rw [vector_sum];simp [ZMod.card]
  rw [ordinary_uniform_iff_fourier (G:=V 4 d) ch ch_add_left ch_symm walsh_ch_unit hb S t f (fun _=>rfl) h0 hs]
  have hc : (Fintype.card (V 4 d):ℝ)=((2:ℝ)^d)^2 := by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    push_cast; rw [←pow_mul]; rw [show d*2=2*d by omega,pow_mul]; norm_num
  have hE (v y:Bit d):
      fourierEnergy ch f (walshJoin v y)=(Fintype.card (V 4 d):ℂ) ↔
        ‖∑ a:Bit d,lowRow f v a*ch a y‖^2=1 := by
    have h := walsh_normalized_amplitude f v y
    change ((2:ℂ)^d)⁻¹ * walshAmplitude f (walshJoin v y)=_ at h
    unfold lowRow
    rw [←h]
    unfold fourierEnergy energy
    rw [Complex.mul_conj,←Complex.sq_norm,←Complex.ofReal_natCast,Complex.ofReal_inj,hc]
    change ‖walshAmplitude f (walshJoin v y)‖^2=((2:ℝ)^d)^2 ↔ _
    rw [norm_mul,norm_inv,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,mul_pow]
    have hn:(2:ℝ)^d≠0:=by positivity
    constructor <;> intro h <;> field_simp at h ⊢ <;> nlinarith
  constructor
  · intro h v
    apply (arbitrary_row_flat_iff (lowRow f v)).mp
    intro y
    exact (hE v y).mp (h (walshJoin v y))
  · intro h z
    obtain ⟨⟨v,y⟩,rfl⟩:= (walshJoinEquiv d).surjective z
    exact (hE v y).mpr ((arbitrary_row_flat_iff (lowRow f v)).mpr (h v) y)

#print axioms physical_sector_ium_iff
end EighthClock
