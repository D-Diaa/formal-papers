module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.SurfaceMappingClass.AnnularCut
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.JordanCurve.Basic
import PaperLib.Topology.Homeomorph.Gluing
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# The 2D Annulus Theorem and Piecewise-Linear Radial Isotopies

Proves the 2D Annulus Theorem in `ℂ` for arbitrary radii `0 < r₁ < r₂`, together with the
piecewise-linear radial homeomorphisms and radial ambient isotopies used to build supported
annular ambient isotopies in `AnnulusTheorem.lean`:

1. `exists_homeomorph_annulus_one_two_of_jordanStrictlyEncloses`: normalized 2D Annulus Theorem
   for radii `1 < 2`, obtained by gluing the two half-annuli from `AnnularCut.lean` and extending
   inward and outward via Schoenflies radial cones.
2. `radialBumpIsotopy`: piecewise-linear radial ambient isotopy of `ℂ` supported in
   `openAnnulus r₁ r₂` carrying `sphere 0 a` onto `sphere 0 b`.
3. `exists_homeomorph_annulus_of_jordanStrictlyEncloses`: general 2D Annulus Theorem for
   arbitrary radii `0 < r₁ < r₂`.
-/

public section

noncomputable section

open Bornology Complex Function Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Basic homeomorphism and radial-cone helpers -/

section Helpers

private lemma homeomorph_trans_image {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] (f : α ≃ₜ β) (g : β ≃ₜ γ) (s : Set α) :
    (f.trans g) '' s = g '' (f '' s) := by
  ext z; simp

private def subtypePreimageHomeo {X : Type*} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) :
    (Subtype.val ⁻¹' B : Set A) ≃ₜ B where
  toFun z := ⟨z.1.1, z.2⟩
  invFun z := ⟨⟨z.1, hBA z.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Any radial cone extension `τ.sphereCone` preserves every circle `sphere 0 r`. -/
@[simp] theorem sphereCone_image_sphere (τ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1) (r : ℝ) :
    τ.sphereCone '' sphere 0 r = sphere 0 r := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; simpa [mem_sphere_zero_iff_norm, τ.norm_sphereCone_apply] using hz
  · intro hw; refine ⟨τ.sphereCone.symm w, ?_, τ.sphereCone.apply_symm_apply w⟩
    simpa [mem_sphere_zero_iff_norm, τ.sphereCone_symm, τ.symm.norm_sphereCone_apply] using hw

/-- Any radial cone extension `τ.sphereCone` preserves `closedAnnulus r₁ r₂`. -/
@[simp] theorem sphereCone_image_closedAnnulus (τ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1)
    (r₁ r₂ : ℝ) : τ.sphereCone '' closedAnnulus r₁ r₂ = closedAnnulus r₁ r₂ := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; simpa [mem_closedAnnulus, τ.norm_sphereCone_apply] using hz
  · intro hw; refine ⟨τ.sphereCone.symm w, ?_, τ.sphereCone.apply_symm_apply w⟩
    simpa [mem_closedAnnulus, τ.sphereCone_symm, τ.symm.norm_sphereCone_apply] using hw

/-- Positive scaling maps the unit circle `sphere 0 1` onto `sphere 0 r`. -/
theorem smulOfNeZero_image_sphere_one {r : ℝ} (hr : 0 < r) :
    Homeomorph.smulOfNeZero r hr.ne' '' sphere (0 : ℂ) 1 = sphere (0 : ℂ) r := by
  ext w; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_sphere_zero_iff_norm, Homeomorph.smulOfNeZero_apply, norm_smul,
      Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hu, mul_one]
  · intro hw; refine ⟨r⁻¹ • w, ?_, by simp [Homeomorph.smulOfNeZero_apply, hr.ne']⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      mem_sphere_zero_iff_norm.mp hw, inv_mul_cancel₀ hr.ne']

end Helpers

/-! ### Section 2: Normalized 2D Annulus Theorem (`r₁ = 1`, `r₂ = 2`) -/

section NormalizedAnnulus

/-- Normalized 2D Annulus Theorem for radii `r₁ = 1` and `r₂ = 2`. -/
theorem exists_homeomorph_annulus_one_two_of_jordanStrictlyEncloses {C₁ C₂ : Set ℂ}
    (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂) (hEnc : JordanStrictlyEncloses C₁ C₂) :
    ∃ Φ : ℂ ≃ₜ ℂ,
      Φ '' sphere 0 1 = C₁ ∧
      Φ '' sphere 0 2 = C₂ ∧
      Φ '' openAnnulus 1 2 = jordanAnnulus C₁ C₂ ∧
      Φ '' closedAnnulus 1 2 = closure (jordanAnnulus C₁ C₂) := by
  classical
  obtain ⟨a₁, b₁, a₂, b₂, α, β, c₁p, c₁m, c₂p, c₂m,
    hα_inj, hβ_inj, hc₁p_inj, hc₁m_inj, hc₂p_inj, hc₂m_inj,
    hc₁_u, hc₁_i, hc₂_u, hc₂_i, hαβ_disj, hαC₁, hαC₂, hβC₁, hβC₂,
    hJp_J, hJm_J, hAnn_cl, hInter⟩ := exists_annular_quad_decomposition hC₁ hC₂ hEnc
  have hc₁p_sub : range c₁p ⊆ C₁ := hc₁_u ▸ subset_union_left
  have hc₁m_sub : range c₁m ⊆ C₁ := hc₁_u ▸ subset_union_right
  have hc₂p_sub : range c₂p ⊆ C₂ := hc₂_u ▸ subset_union_left
  have hc₂m_sub : range c₂m ⊆ C₂ := hc₂_u ▸ subset_union_right
  have hmk {x y u v : ℂ} {p : Path x y} {q : Path u v} {S : Set ℂ} {w : ℂ}
      (hp : range p ⊆ S) (hq : range q ∩ S = {w}) (hwp : w ∈ range p) (hwq : w ∈ range q) :
      range p ∩ range q = {w} := by
    ext z; exact ⟨fun ⟨hzp, hzq⟩ ↦ hq ▸ ⟨hzq, hp hzp⟩, fun h ↦ h ▸ ⟨hwp, hwq⟩⟩
  set Jp := range c₁p ∪ range c₂p ∪ range α ∪ range β
  set Jm := range c₁m ∪ range c₂m ∪ range α ∪ range β
  obtain ⟨Gp, hGp_bot, hGp_top, hGp_lft, hGp_rgt⟩ :=
    exists_homeomorph_prodI_filledHull_fourSides hc₁p_inj hc₂p_inj hα_inj hβ_inj
      (hmk hc₁p_sub hαC₁ c₁p.source_mem_range α.source_mem_range)
      (hmk hc₁p_sub hβC₁ c₁p.target_mem_range β.source_mem_range)
      (hmk hc₂p_sub hαC₂ c₂p.source_mem_range α.target_mem_range)
      (hmk hc₂p_sub hβC₂ c₂p.target_mem_range β.target_mem_range)
      (hEnc.disjoint.mono hc₁p_sub hc₂p_sub) hαβ_disj hJp_J
  obtain ⟨Gm, hGm_bot, hGm_top, hGm_lft, hGm_rgt⟩ :=
    exists_homeomorph_prodI_filledHull_fourSides hc₁m_inj hc₂m_inj hα_inj hβ_inj
      (hmk hc₁m_sub hαC₁ c₁m.source_mem_range α.source_mem_range)
      (hmk hc₁m_sub hβC₁ c₁m.target_mem_range β.source_mem_range)
      (hmk hc₂m_sub hαC₂ c₂m.source_mem_range α.target_mem_range)
      (hmk hc₂m_sub hβC₂ c₂m.target_mem_range β.target_mem_range)
      (hEnc.disjoint.mono hc₁m_sub hc₂m_sub) hαβ_disj hJm_J
  let A : Set ℂ := closedAnnulus 1 2
  let B : Set ℂ := closure (jordanAnnulus C₁ C₂)
  let U₁ : Set A := Subtype.val ⁻¹' upperHalfAnnulus
  let U₂ : Set A := Subtype.val ⁻¹' lowerHalfAnnulus
  let V₁ : Set B := Subtype.val ⁻¹' filledHull Jp
  let V₂ : Set B := Subtype.val ⁻¹' filledHull Jm
  have hU₁_cl : IsClosed U₁ := by
    have : U₁ = {z : A | 0 ≤ (z : ℂ).im} := by
      ext z; simp [U₁, (mem_closedAnnulus.mp z.2).1, (mem_closedAnnulus.mp z.2).2]
    exact this ▸ isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  have hU₂_cl : IsClosed U₂ := by
    have : U₂ = {z : A | (z : ℂ).im ≤ 0} := by
      ext z; simp [U₂, (mem_closedAnnulus.mp z.2).1, (mem_closedAnnulus.mp z.2).2]
    exact this ▸ isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const
  have hU_cov : U₁ ∪ U₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, U₁, U₂,
      mem_upperHalfAnnulus, mem_lowerHalfAnnulus]
    rcases le_total 0 (z : ℂ).im with h | h
    · exact Or.inl ⟨(mem_closedAnnulus.mp z.2).1, (mem_closedAnnulus.mp z.2).2, h⟩
    · exact Or.inr ⟨(mem_closedAnnulus.mp z.2).1, (mem_closedAnnulus.mp z.2).2, h⟩
  have hV₁_cl : IsClosed V₁ := hJp_J.isClosed.isClosed_filledHull.preimage continuous_subtype_val
  have hV₂_cl : IsClosed V₂ := hJm_J.isClosed.isClosed_filledHull.preimage continuous_subtype_val
  have hV_cov : V₁ ∪ V₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, V₁, V₂]
    exact show (z : ℂ) ∈ filledHull Jp ∪ filledHull Jm from hAnn_cl ▸ z.2
  have hJp_subB : filledHull Jp ⊆ B := fun _ h ↦ by dsimp [B]; rw [hAnn_cl]; exact Or.inl h
  have hJm_subB : filledHull Jm ⊆ B := fun _ h ↦ by dsimp [B]; rw [hAnn_cl]; exact Or.inr h
  let eU₁ := subtypePreimageHomeo (A := A) (B := upperHalfAnnulus) fun _ h ↦
    mem_closedAnnulus.mpr ⟨(mem_upperHalfAnnulus.mp h).1, (mem_upperHalfAnnulus.mp h).2.1⟩
  let eU₂ := subtypePreimageHomeo (A := A) (B := lowerHalfAnnulus) fun _ h ↦
    mem_closedAnnulus.mpr ⟨(mem_lowerHalfAnnulus.mp h).1, (mem_lowerHalfAnnulus.mp h).2.1⟩
  let eV₁ := (subtypePreimageHomeo (A := B) (B := filledHull Jp) hJp_subB).symm
  let eV₂ := (subtypePreimageHomeo (A := B) (B := filledHull Jm) hJm_subB).symm
  let E₁ : U₁ ≃ₜ V₁ := (eU₁.trans (upperHalfAnnulusHomeomorph.symm.trans Gp)).trans eV₁
  let E₂ : U₂ ≃ₜ V₂ := (eU₂.trans (lowerHalfAnnulusHomeomorph.symm.trans Gm)).trans eV₂
  have hseam_pos (t : I) :
      (upperHalfAnnulusHomeomorph (0, t) : ℂ) = ((1 + (t : ℝ) : ℝ) : ℂ) ∧
      (lowerHalfAnnulusHomeomorph (0, t) : ℂ) = ((1 + (t : ℝ) : ℝ) : ℂ) := by
    rw [coe_upperHalfAnnulusHomeomorph, coe_lowerHalfAnnulusHomeomorph]; simp
  have hseam_neg (t : I) :
      (upperHalfAnnulusHomeomorph (1, t) : ℂ) = -((1 + (t : ℝ) : ℝ) : ℂ) ∧
      (lowerHalfAnnulusHomeomorph (1, t) : ℂ) = -((1 + (t : ℝ) : ℝ) : ℂ) := by
    rw [coe_upperHalfAnnulusHomeomorph, coe_lowerHalfAnnulusHomeomorph]
    simp [Complex.exp_pi_mul_I, Complex.exp_neg]
  have hfwd : ∀ (x : A) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂), (E₁ ⟨x, hx₁⟩ : B) = (E₂ ⟨x, hx₂⟩ : B) := by
    intro x hx₁ hx₂
    have hx₁' := mem_upperHalfAnnulus.mp hx₁
    have hx₂' := mem_lowerHalfAnnulus.mp hx₂
    have him0 : (x : ℂ).im = 0 := le_antisymm hx₂'.2.2 hx₁'.2.2
    have hre_abs : |(x : ℂ).re| = ‖(x : ℂ)‖ := by
      rw [← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply, him0]; simp [sq]
    let t : I := ⟨‖(x : ℂ)‖ - 1, ⟨by linarith [hx₁'.1], by linarith [hx₁'.2.1]⟩⟩
    apply Subtype.ext
    change (Gp (upperHalfAnnulusHomeomorph.symm (eU₁ ⟨x, hx₁⟩)) : ℂ) =
      (Gm (lowerHalfAnnulusHomeomorph.symm (eU₂ ⟨x, hx₂⟩)) : ℂ)
    rcases le_total 0 (x : ℂ).re with hre | hre
    · have hx_eq : (x : ℂ) = ((1 + (t : ℝ) : ℝ) : ℂ) := Complex.ext
        (by simp only [Complex.ofReal_re, t]; linarith [abs_of_nonneg hre]) (by simp [him0])
      rw [← show upperHalfAnnulusHomeomorph (0, t) = eU₁ ⟨x, hx₁⟩ from
          Subtype.ext ((hseam_pos t).1.trans hx_eq.symm),
        ← show lowerHalfAnnulusHomeomorph (0, t) = eU₂ ⟨x, hx₂⟩ from
          Subtype.ext ((hseam_pos t).2.trans hx_eq.symm),
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hGp_lft, hGm_lft]
    · have hx_eq : (x : ℂ) = -((1 + (t : ℝ) : ℝ) : ℂ) := Complex.ext
        (by simp only [Complex.neg_re, Complex.ofReal_re, t]; linarith [abs_of_nonpos hre])
        (by simp [him0])
      rw [← show upperHalfAnnulusHomeomorph (1, t) = eU₁ ⟨x, hx₁⟩ from
          Subtype.ext ((hseam_neg t).1.trans hx_eq.symm),
        ← show lowerHalfAnnulusHomeomorph (1, t) = eU₂ ⟨x, hx₂⟩ from
          Subtype.ext ((hseam_neg t).2.trans hx_eq.symm),
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, hGp_rgt, hGm_rgt]
  have hbwd : ∀ (y : B) (hy₁ : y ∈ V₁) (hy₂ : y ∈ V₂),
      (E₁.symm ⟨y, hy₁⟩ : A) = (E₂.symm ⟨y, hy₂⟩ : A) := by
    intro y hy₁ hy₂; apply Subtype.ext
    change (upperHalfAnnulusHomeomorph (Gp.symm ⟨y.1, hy₁⟩) : ℂ) =
      (lowerHalfAnnulusHomeomorph (Gm.symm ⟨y.1, hy₂⟩) : ℂ)
    have hy_seam : (y : ℂ) ∈ range α ∪ range β := hInter ▸ ⟨hy₁, hy₂⟩
    rcases hy_seam with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [← show Gp (0, t) = ⟨y.1, hy₁⟩ from Subtype.ext ((hGp_lft t).trans ht),
        ← show Gm (0, t) = ⟨y.1, hy₂⟩ from Subtype.ext ((hGm_lft t).trans ht),
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
        (hseam_pos t).1, (hseam_pos t).2]
    · rw [← show Gp (1, t) = ⟨y.1, hy₁⟩ from Subtype.ext ((hGp_rgt t).trans ht),
        ← show Gm (1, t) = ⟨y.1, hy₂⟩ from Subtype.ext ((hGm_rgt t).trans ht),
        Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply,
        (hseam_neg t).1, (hseam_neg t).2]
  let Ψ : A ≃ₜ B := Homeomorph.glueClosedUnion hU₁_cl hU₂_cl hU_cov hV₁_cl hV₂_cl hV_cov
    E₁ E₂ hfwd hbwd
  have hΨ_L : ∀ (z : A) (hz : z ∈ U₁), (Ψ z : ℂ) =
      (Gp (upperHalfAnnulusHomeomorph.symm (eU₁ ⟨z, hz⟩)) : ℂ) := fun z hz ↦
    congrArg (Subtype.val : B → ℂ)
      (Homeomorph.glueClosedUnion_apply_left hU₁_cl hU₂_cl hU_cov hV₁_cl hV₂_cl hV_cov
        E₁ E₂ hfwd hbwd hz)
  have hΨ_R : ∀ (z : A) (hz : z ∈ U₂), (Ψ z : ℂ) =
      (Gm (lowerHalfAnnulusHomeomorph.symm (eU₂ ⟨z, hz⟩)) : ℂ) := fun z hz ↦
    congrArg (Subtype.val : B → ℂ)
      (Homeomorph.glueClosedUnion_apply_right hU₁_cl hU₂_cl hU_cov hV₁_cl hV₂_cl hV_cov
        E₁ E₂ hfwd hbwd hz)
  have hΨ_bd (t₀ : I) (r₀ : ℝ) (hr₀ : r₀ = 1 + (t₀ : ℝ)) :
      (fun z : A ↦ (Ψ z : ℂ)) '' {z : A | ‖(z : ℂ)‖ = r₀} =
        range (fun s : I ↦ (Gp (s, t₀) : ℂ)) ∪ range (fun s : I ↦ (Gm (s, t₀) : ℂ)) := by
    ext w; constructor
    · rintro ⟨z, hzr, rfl⟩; dsimp only
      have hzr' : ‖(z : ℂ)‖ = r₀ := hzr
      rcases le_total 0 (z : ℂ).im with him | him
      · have hzU : z ∈ U₁ :=
          mem_upperHalfAnnulus.mpr ⟨(mem_closedAnnulus.mp z.2).1, (mem_closedAnnulus.mp z.2).2, him⟩
        rw [hΨ_L z hzU]
        set p := upperHalfAnnulusHomeomorph.symm (eU₁ ⟨z, hzU⟩)
        have hp2 : p.2 = t₀ := Subtype.ext <| by
          have h := congrArg (norm ∘ Subtype.val)
            (upperHalfAnnulusHomeomorph.apply_symm_apply (eU₁ ⟨z, hzU⟩))
          change ‖(upperHalfAnnulusHomeomorph p : ℂ)‖ = ‖(z : ℂ)‖ at h
          rw [coe_upperHalfAnnulusHomeomorph, norm_mul,
            Complex.norm_of_nonneg (by linarith [p.2.2.1]), Complex.norm_exp_ofReal_mul_I,
            mul_one] at h; linarith
        exact Or.inl ⟨p.1, by change (Gp (p.1, t₀) : ℂ) = (Gp p : ℂ); rw [← hp2]⟩
      · have hzU : z ∈ U₂ :=
          mem_lowerHalfAnnulus.mpr ⟨(mem_closedAnnulus.mp z.2).1, (mem_closedAnnulus.mp z.2).2, him⟩
        rw [hΨ_R z hzU]
        set p := lowerHalfAnnulusHomeomorph.symm (eU₂ ⟨z, hzU⟩)
        have hp2 : p.2 = t₀ := Subtype.ext <| by
          have h := congrArg (norm ∘ Subtype.val)
            (lowerHalfAnnulusHomeomorph.apply_symm_apply (eU₂ ⟨z, hzU⟩))
          change ‖(lowerHalfAnnulusHomeomorph p : ℂ)‖ = ‖(z : ℂ)‖ at h
          rw [coe_lowerHalfAnnulusHomeomorph, norm_mul,
            Complex.norm_of_nonneg (by linarith [p.2.2.1]), Complex.norm_exp_ofReal_mul_I,
            mul_one] at h; linarith
        exact Or.inr ⟨p.1, by change (Gm (p.1, t₀) : ℂ) = (Gm p : ℂ); rw [← hp2]⟩
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · have hm := mem_upperHalfAnnulus.mp (upperHalfAnnulusHomeomorph (s, t₀)).2
        let z : A := ⟨(upperHalfAnnulusHomeomorph (s, t₀) : ℂ),
          mem_closedAnnulus.mpr ⟨hm.1, hm.2.1⟩⟩
        have hzU : z ∈ U₁ := (upperHalfAnnulusHomeomorph (s, t₀)).2
        refine ⟨z, ?_, ?_⟩
        · change ‖(upperHalfAnnulusHomeomorph (s, t₀) : ℂ)‖ = r₀
          rw [coe_upperHalfAnnulusHomeomorph, norm_mul,
            Complex.norm_of_nonneg (by linarith [t₀.2.1]), Complex.norm_exp_ofReal_mul_I,
            mul_one, hr₀]
        · dsimp only; rw [hΨ_L z hzU]
          change (Gp (upperHalfAnnulusHomeomorph.symm (upperHalfAnnulusHomeomorph (s, t₀))) : ℂ) = _
          rw [Homeomorph.symm_apply_apply]
      · have hm := mem_lowerHalfAnnulus.mp (lowerHalfAnnulusHomeomorph (s, t₀)).2
        let z : A := ⟨(lowerHalfAnnulusHomeomorph (s, t₀) : ℂ),
          mem_closedAnnulus.mpr ⟨hm.1, hm.2.1⟩⟩
        have hzU : z ∈ U₂ := (lowerHalfAnnulusHomeomorph (s, t₀)).2
        refine ⟨z, ?_, ?_⟩
        · change ‖(lowerHalfAnnulusHomeomorph (s, t₀) : ℂ)‖ = r₀
          rw [coe_lowerHalfAnnulusHomeomorph, norm_mul,
            Complex.norm_of_nonneg (by linarith [t₀.2.1]), Complex.norm_exp_ofReal_mul_I,
            mul_one, hr₀]
        · dsimp only; rw [hΨ_R z hzU]
          change (Gm (lowerHalfAnnulusHomeomorph.symm (lowerHalfAnnulusHomeomorph (s, t₀))) : ℂ) = _
          rw [Homeomorph.symm_apply_apply]
  have hΨ_S1 : (fun z : A ↦ (Ψ z : ℂ)) '' {z : A | ‖(z : ℂ)‖ = 1} = C₁ := by
    rw [hΨ_bd 0 1 (by simp), ← hc₁_u,
      show (fun s : I ↦ (Gp (s, 0) : ℂ)) = c₁p from funext hGp_bot,
      show (fun s : I ↦ (Gm (s, 0) : ℂ)) = c₁m from funext hGm_bot]
  have hΨ_S2 : (fun z : A ↦ (Ψ z : ℂ)) '' {z : A | ‖(z : ℂ)‖ = 2} = C₂ := by
    rw [hΨ_bd 1 2 (by norm_num), ← hc₂_u,
      show (fun s : I ↦ (Gp (s, 1) : ℂ)) = c₂p from funext hGp_top,
      show (fun s : I ↦ (Gm (s, 1) : ℂ)) = c₂m from funext hGm_top]
  -- Extend `Ψ` inward to `closedBall 0 2 ≃ₜ filledHull C₂`
  obtain ⟨e₁, he₁S, -, he₁D⟩ := hC₁.exists_homeomorph_image_sphere
  let ΨS₁ : sphere (0 : ℂ) 1 ≃ₜ C₁ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun u : sphere (0 : ℂ) 1 ↦
        have huA : u.1 ∈ A := mem_closedAnnulus.mpr
          ⟨(mem_sphere_zero_iff_norm.mp u.2).ge, by linarith [mem_sphere_zero_iff_norm.mp u.2]⟩
        ⟨(Ψ ⟨u.1, huA⟩ : ℂ), hΨ_S1 ▸ ⟨⟨u.1, huA⟩, mem_sphere_zero_iff_norm.mp u.2, rfl⟩⟩)
      ⟨fun u v h ↦ Subtype.ext <| by
          have hval : (Ψ ⟨u.1, mem_closedAnnulus.mpr ⟨(mem_sphere_zero_iff_norm.mp u.2).ge,
              by linarith [mem_sphere_zero_iff_norm.mp u.2]⟩⟩ : ℂ) =
              (Ψ ⟨v.1, mem_closedAnnulus.mpr ⟨(mem_sphere_zero_iff_norm.mp v.2).ge,
              by linarith [mem_sphere_zero_iff_norm.mp v.2]⟩⟩ : ℂ) :=
            congrArg (Subtype.val : C₁ → ℂ) h
          exact congrArg (Subtype.val : A → ℂ) (Ψ.injective (Subtype.ext hval)),
       fun w ↦ by
        obtain ⟨z, hz1, hzw⟩ : w.1 ∈ (fun z : A ↦ (Ψ z : ℂ)) '' {z : A | ‖(z : ℂ)‖ = 1} :=
          hΨ_S1.symm ▸ w.2
        exact ⟨⟨z.1, mem_sphere_zero_iff_norm.mpr hz1⟩, Subtype.ext hzw⟩⟩)
    ((continuous_subtype_val.comp (Ψ.continuous.comp
      (continuous_subtype_val.subtype_mk fun u : sphere (0 : ℂ) 1 ↦ mem_closedAnnulus.mpr
        ⟨(mem_sphere_zero_iff_norm.mp u.2).ge,
          by linarith [mem_sphere_zero_iff_norm.mp u.2]⟩))).subtype_mk _)
  let e₁S : sphere (0 : ℂ) 1 ≃ₜ C₁ := (e₁.image (sphere 0 1)).trans (Homeomorph.setCongr he₁S)
  let τ₁ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := ΨS₁.trans e₁S.symm
  let e₁' : ℂ ≃ₜ ℂ := τ₁.sphereCone.trans e₁
  have he₁'_D : e₁' '' closedBall 0 1 = filledHull C₁ := by
    rw [homeomorph_trans_image, (τ₁.bijOn_sphereCone_closedBall 1).image_eq, he₁D]
  have he₁'_agree : ∀ u : sphere (0 : ℂ) 1, e₁' u.1 =
      (Ψ ⟨u.1, mem_closedAnnulus.mpr
        ⟨(mem_sphere_zero_iff_norm.mp u.2).ge, by linarith [mem_sphere_zero_iff_norm.mp u.2]⟩⟩ :
        ℂ) := fun u ↦ by
    change e₁ (τ₁.sphereCone u.1) = (ΨS₁ u : ℂ)
    rw [τ₁.sphereCone_apply_coe u]; exact congrArg Subtype.val (e₁S.apply_symm_apply (ΨS₁ u))
  let D₂ : Set ℂ := closedBall 0 2
  let H₂ : Set ℂ := filledHull C₂
  let P₁ : Set D₂ := Subtype.val ⁻¹' closedBall 0 1
  let P₂ : Set D₂ := Subtype.val ⁻¹' A
  let Q₁ : Set H₂ := Subtype.val ⁻¹' filledHull C₁
  let Q₂ : Set H₂ := Subtype.val ⁻¹' B
  have hP₁_cl : IsClosed P₁ := isClosed_closedBall.preimage continuous_subtype_val
  have hP₂_cl : IsClosed P₂ := (isClosed_closedAnnulus 1 2).preimage continuous_subtype_val
  have hP_cov : P₁ ∪ P₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, P₁, P₂, A,
      mem_closedBall_zero_iff, mem_closedAnnulus]
    rcases le_total ‖(z : ℂ)‖ 1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, mem_closedBall_zero_iff.mp z.2⟩
  have hQ₁_cl : IsClosed Q₁ := hC₁.isClosed.isClosed_filledHull.preimage continuous_subtype_val
  have hQ₂_cl : IsClosed Q₂ := isClosed_closure.preimage continuous_subtype_val
  have hQ_cov : Q₁ ∪ Q₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, Q₁, Q₂, B,
      hEnc.closure_jordanAnnulus hC₁ hC₂]
    by_cases h : (z : ℂ) ∈ filledHull C₁
    · exact Or.inl h
    · exact Or.inr ⟨z.2, fun hI ↦ h (mem_jordanInside_iff.mp hI).1⟩
  have hB_sub_H₂ : B ⊆ H₂ := fun z hz ↦
    (show z ∈ filledHull C₂ \ jordanInside C₁ from hEnc.closure_jordanAnnulus hC₁ hC₂ ▸ hz).1
  let fP₁ : P₁ ≃ₜ Q₁ :=
    ((subtypePreimageHomeo (closedBall_subset_closedBall (by norm_num))).trans
      ((e₁'.image (closedBall 0 1)).trans (Homeomorph.setCongr he₁'_D))).trans
      (subtypePreimageHomeo fun _ h ↦
        (mem_jordanInside_iff.mp (hEnc.filledHull_subset_jordanInside hC₁ hC₂ h)).1).symm
  let fP₂ : P₂ ≃ₜ Q₂ :=
    ((subtypePreimageHomeo fun _ h ↦ mem_closedBall_zero_iff.mpr (mem_closedAnnulus.mp h).2).trans
      Ψ).trans (subtypePreimageHomeo hB_sub_H₂).symm
  have hPQ_fwd : ∀ (x : D₂) (hx₁ : x ∈ P₁) (hx₂ : x ∈ P₂),
      (fP₁ ⟨x, hx₁⟩ : H₂) = (fP₂ ⟨x, hx₂⟩ : H₂) := fun x hx₁ hx₂ ↦
    Subtype.ext (he₁'_agree ⟨x.1, mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp hx₁) (mem_closedAnnulus.mp hx₂).1)⟩)
  have hPQ_bwd : ∀ (y : H₂) (hy₁ : y ∈ Q₁) (hy₂ : y ∈ Q₂),
      (fP₁.symm ⟨y, hy₁⟩ : D₂) = (fP₂.symm ⟨y, hy₂⟩ : D₂) := by
    intro y hy₁ hy₂
    have hyC₁ : (y : ℂ) ∈ C₁ := by
      have h2 : (y : ℂ) ∈ filledHull C₂ \ jordanInside C₁ :=
        hEnc.closure_jordanAnnulus hC₁ hC₂ ▸ hy₂
      exact by_contra fun h ↦ h2.2 (mem_jordanInside_iff.mpr ⟨hy₁, h⟩)
    obtain ⟨u, hu⟩ := ΨS₁.surjective ⟨y.1, hyC₁⟩
    have hu' : (ΨS₁ u : ℂ) = y.1 := congrArg Subtype.val hu
    have huA : u.1 ∈ A := mem_closedAnnulus.mpr
      ⟨(mem_sphere_zero_iff_norm.mp u.2).ge, by linarith [mem_sphere_zero_iff_norm.mp u.2]⟩
    have h1 : fP₁ ⟨⟨u.1, closedBall_subset_closedBall (by norm_num) (sphere_subset_closedBall u.2)⟩,
        sphere_subset_closedBall u.2⟩ = ⟨y, hy₁⟩ :=
      Subtype.ext (Subtype.ext ((he₁'_agree u).trans hu'))
    have h2 : fP₂ ⟨⟨u.1, mem_closedBall_zero_iff.mpr (mem_closedAnnulus.mp huA).2⟩, huA⟩ =
        ⟨y, hy₂⟩ := Subtype.ext (Subtype.ext hu')
    have hL := congrArg (fun z : P₁ ↦ (z.1 : ℂ)) (fP₁.symm_apply_eq.mpr h1.symm)
    have hR := congrArg (fun z : P₂ ↦ (z.1 : ℂ)) (fP₂.symm_apply_eq.mpr h2.symm)
    exact Subtype.ext (hL.trans hR.symm)
  let ΨD : D₂ ≃ₜ H₂ := Homeomorph.glueClosedUnion hP₁_cl hP₂_cl hP_cov hQ₁_cl hQ₂_cl hQ_cov
    fP₁ fP₂ hPQ_fwd hPQ_bwd
  -- Extend `ΨD` outward to `ℂ ≃ₜ ℂ`
  obtain ⟨e₂, he₂S, -, he₂D⟩ := hC₂.exists_homeomorph_image_sphere
  let ΨS₂ : sphere (0 : ℂ) 1 ≃ₜ C₂ := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun u : sphere (0 : ℂ) 1 ↦
        have huA : (2 : ℝ) • u.1 ∈ A := by
          rw [mem_closedAnnulus, norm_smul, Real.norm_of_nonneg (by norm_num),
            mem_sphere_zero_iff_norm.mp u.2, mul_one]; norm_num
        ⟨(Ψ ⟨(2 : ℝ) • u.1, huA⟩ : ℂ), hΨ_S2 ▸ ⟨⟨(2 : ℝ) • u.1, huA⟩, by
          change ‖(2 : ℝ) • u.1‖ = 2
          rw [norm_smul, Real.norm_of_nonneg (by norm_num),
            mem_sphere_zero_iff_norm.mp u.2, mul_one], rfl⟩⟩)
      ⟨fun u v h ↦ Subtype.ext (smul_right_injective ℂ (by norm_num : (2 : ℝ) ≠ 0) <| by
          have hval : (Ψ ⟨(2 : ℝ) • u.1, by
              rw [mem_closedAnnulus, norm_smul, Real.norm_of_nonneg (by norm_num),
                mem_sphere_zero_iff_norm.mp u.2, mul_one]; norm_num⟩ : ℂ) =
              (Ψ ⟨(2 : ℝ) • v.1, by
              rw [mem_closedAnnulus, norm_smul, Real.norm_of_nonneg (by norm_num),
                mem_sphere_zero_iff_norm.mp v.2, mul_one]; norm_num⟩ : ℂ) :=
            congrArg (Subtype.val : C₂ → ℂ) h
          exact congrArg (Subtype.val : A → ℂ) (Ψ.injective (Subtype.ext hval))),
       fun w ↦ by
        obtain ⟨z, hz2, hzw⟩ : w.1 ∈ (fun z : A ↦ (Ψ z : ℂ)) '' {z : A | ‖(z : ℂ)‖ = 2} :=
          hΨ_S2.symm ▸ w.2
        refine ⟨⟨((2 : ℝ)⁻¹ : ℝ) • z.1, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num), hz2]
          norm_num⟩, Subtype.ext ?_⟩
        have hsm : (2 : ℝ) • (((2 : ℝ)⁻¹ : ℝ) • z.1) = z.1 := by rw [smul_smul]; norm_num
        simpa [hsm] using hzw⟩)
    ((continuous_subtype_val.comp (Ψ.continuous.comp
      ((continuous_subtype_val.const_smul (2 : ℝ)).subtype_mk fun u : sphere (0 : ℂ) 1 ↦ by
        rw [mem_closedAnnulus]
        change 1 ≤ ‖(2 : ℝ) • u.1‖ ∧ ‖(2 : ℝ) • u.1‖ ≤ 2
        rw [norm_smul, Real.norm_of_nonneg (by norm_num),
          mem_sphere_zero_iff_norm.mp u.2, mul_one]; norm_num))).subtype_mk _)
  let e₂S : sphere (0 : ℂ) 1 ≃ₜ C₂ := (e₂.image (sphere 0 1)).trans (Homeomorph.setCongr he₂S)
  let τ₂ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := ΨS₂.trans e₂S.symm
  let scaleHalf : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero ((2 : ℝ)⁻¹ : ℝ) (by norm_num)
  let hExt : ℂ ≃ₜ ℂ := (scaleHalf.trans τ₂.sphereCone).trans e₂
  have hhExt_D : hExt '' D₂ = H₂ := by
    rw [homeomorph_trans_image, homeomorph_trans_image]
    have hs : scaleHalf '' D₂ = closedBall 0 1 := by
      ext z; simp only [mem_image, scaleHalf, Homeomorph.smulOfNeZero_apply, D₂,
        mem_closedBall_zero_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      · intro hz; refine ⟨(2 : ℝ) • z, ?_, by rw [smul_smul]; norm_num⟩
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    rw [hs, (τ₂.bijOn_sphereCone_closedBall 1).image_eq, he₂D]
  let gFun : ℂ → ℂ := fun z ↦ if hz : z ∈ D₂ then (ΨD ⟨z, hz⟩ : ℂ) else 0
  have hg_cont : ContinuousOn gFun D₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp ΨD.continuous).congr fun z ↦ by
      simp [gFun, z.2]
  have hg_bij : BijOn gFun D₂ H₂ :=
    ⟨fun z hz ↦ by simp [gFun, hz, (ΨD ⟨z, hz⟩).2],
     fun z₁ hz₁ z₂ hz₂ h ↦ by
      simp only [gFun, hz₁, hz₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (ΨD.injective (Subtype.ext h)),
     fun w hw ↦ ⟨(ΨD.symm ⟨w, hw⟩ : ℂ), (ΨD.symm ⟨w, hw⟩).2, by
      simp [gFun, (ΨD.symm ⟨w, hw⟩).2]⟩⟩
  have hcl_compl : D₂ ∩ closure D₂ᶜ = sphere 0 2 := by
    have : closure D₂ᶜ = (ball 0 2)ᶜ := by
      rw [closure_compl]; exact congrArg compl (interior_closedBall 0 (by norm_num))
    rw [this]; ext z; simp [D₂, le_antisymm_iff]
  have hagree : EqOn gFun hExt (D₂ ∩ closure D₂ᶜ) := by
    rw [hcl_compl]; intro z hz
    have hzD : z ∈ D₂ := sphere_subset_closedBall hz
    have hzP₂ : (⟨z, hzD⟩ : D₂) ∈ P₂ := by
      simp [P₂, A, mem_sphere_zero_iff_norm.mp hz]
    simp only [gFun, hzD, ↓reduceDIte]
    have hΨD_r : (ΨD ⟨z, hzD⟩ : ℂ) = (fP₂ ⟨⟨z, hzD⟩, hzP₂⟩ : ℂ) :=
      congrArg (Subtype.val : H₂ → ℂ)
        (Homeomorph.glueClosedUnion_apply_right hP₁_cl hP₂_cl hP_cov hQ₁_cl hQ₂_cl hQ_cov
          fP₁ fP₂ hPQ_fwd hPQ_bwd hzP₂)
    rw [hΨD_r]
    let u : sphere (0 : ℂ) 1 := ⟨((2 : ℝ)⁻¹ : ℝ) • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by norm_num),
        mem_sphere_zero_iff_norm.mp hz]; norm_num⟩
    have h2u : (2 : ℝ) • u.1 = z := by simp [u]
    have hEq1 : (fP₂ ⟨⟨z, hzD⟩, hzP₂⟩ : ℂ) = (ΨS₂ u : ℂ) := by
      change (Ψ ⟨z, hzP₂⟩ : ℂ) = (Ψ ⟨(2 : ℝ) • u.1, _⟩ : ℂ)
      exact congrArg (Subtype.val : B → ℂ) (congrArg Ψ (Subtype.ext h2u.symm))
    have hEq2 : hExt z = (ΨS₂ u : ℂ) := by
      change e₂ (τ₂.sphereCone (scaleHalf z)) = (ΨS₂ u : ℂ)
      rw [show scaleHalf z = u.1 from rfl, τ₂.sphereCone_apply_coe u]
      exact congrArg Subtype.val (e₂S.apply_symm_apply (ΨS₂ u))
    exact hEq1.trans hEq2.symm
  have hh_bij : BijOn hExt D₂ᶜ H₂ᶜ :=
    ⟨fun z hz hH ↦ hz (by
        rw [← hhExt_D] at hH; obtain ⟨w, hw, hwEq⟩ := hH; exact hExt.injective hwEq ▸ hw),
     hExt.injective.injOn,
     fun w hw ↦ ⟨hExt.symm w, fun hD ↦ hw (hhExt_D ▸ ⟨hExt.symm w, hD, hExt.apply_symm_apply w⟩),
       hExt.apply_symm_apply w⟩⟩
  have hh_tendsto : Filter.Tendsto hExt (Filter.cocompact ℂ) (Filter.cocompact ℂ) :=
    Filter.tendsto_def.mpr fun s hs ↦ by
      obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
      exact Filter.mem_cocompact.mpr ⟨hExt.symm '' K, hK.image hExt.symm.continuous,
        fun z hz ↦ hKs fun hmem ↦ hz ⟨hExt z, hmem, hExt.symm_apply_apply z⟩⟩
  let Φ : ℂ ≃ₜ ℂ := Homeomorph.ofBijOnCompactCompl (isCompact_closedBall 0 2) isClosed_closedBall
    hg_cont hg_bij hExt.continuous.continuousOn hh_bij hagree hh_tendsto
  have hΦ_A : ∀ z : A, Φ z.1 = (Ψ z : ℂ) := fun z ↦ by
    have hzD : z.1 ∈ D₂ := mem_closedBall_zero_iff.mpr (mem_closedAnnulus.mp z.2).2
    rw [Homeomorph.ofBijOnCompactCompl_apply_of_mem _ _ _ _ _ _ _ _ hzD]
    simp only [gFun, hzD, ↓reduceDIte]
    exact congrArg (Subtype.val : H₂ → ℂ)
      (Homeomorph.glueClosedUnion_apply_right hP₁_cl hP₂_cl hP_cov hQ₁_cl hQ₂_cl hQ_cov
        fP₁ fP₂ hPQ_fwd hPQ_bwd (show (⟨z.1, hzD⟩ : D₂) ∈ P₂ from z.2))
  have hΦ_S1 : Φ '' sphere 0 1 = C₁ := by
    rw [← hΨ_S1]; ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzA : z ∈ A := mem_closedAnnulus.mpr
        ⟨(mem_sphere_zero_iff_norm.mp hz).ge, by linarith [mem_sphere_zero_iff_norm.mp hz]⟩
      exact ⟨⟨z, hzA⟩, mem_sphere_zero_iff_norm.mp hz, (hΦ_A ⟨z, hzA⟩).symm⟩
    · rintro ⟨z, hz1, rfl⟩; exact ⟨z.1, mem_sphere_zero_iff_norm.mpr hz1, hΦ_A z⟩
  have hΦ_S2 : Φ '' sphere 0 2 = C₂ := by
    rw [← hΨ_S2]; ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hzA : z ∈ A := mem_closedAnnulus.mpr
        ⟨by linarith [mem_sphere_zero_iff_norm.mp hz], (mem_sphere_zero_iff_norm.mp hz).le⟩
      exact ⟨⟨z, hzA⟩, mem_sphere_zero_iff_norm.mp hz, (hΦ_A ⟨z, hzA⟩).symm⟩
    · rintro ⟨z, hz2, rfl⟩; exact ⟨z.1, mem_sphere_zero_iff_norm.mpr hz2, hΦ_A z⟩
  have hΦ_ann : Φ '' openAnnulus 1 2 = jordanAnnulus C₁ C₂ := by
    have h1 : openAnnulus 1 2 = jordanAnnulus (sphere 0 1) (sphere 0 2) := by
      rw [jordanAnnulus_sphere 0 zero_le_one (by norm_num)]
      ext z; simp; tauto
    rw [h1, image_jordanAnnulus_homeomorph, hΦ_S1, hΦ_S2]
  have hΦ_cl : Φ '' closedAnnulus 1 2 = closure (jordanAnnulus C₁ C₂) := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; rw [hΦ_A ⟨z, hz⟩]; exact (Ψ ⟨z, hz⟩).2
    · intro hw; exact ⟨(Ψ.symm ⟨w, hw⟩ : ℂ), (Ψ.symm ⟨w, hw⟩).2, by
        rw [hΦ_A (Ψ.symm ⟨w, hw⟩)]; exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨w, hw⟩)⟩
  exact ⟨Φ, hΦ_S1, hΦ_S2, hΦ_ann, hΦ_cl⟩

end NormalizedAnnulus

/-! ### Section 3: Piecewise-linear radial homeomorphisms and radial ambient isotopies -/

section RadialPiecewiseLinear

private def plScale (a₁ b₁ a₂ b₂ r : ℝ) : ℝ :=
  if r ≤ a₁ then (a₂ / a₁) * r
  else if r ≤ b₁ then a₂ + ((b₂ - a₂) / (b₁ - a₁)) * (r - a₁)
  else b₂ + (r - b₁)

private lemma plScale_continuous (a₁ b₁ a₂ b₂ : ℝ) (ha₁ : 0 < a₁) (h₁ : a₁ < b₁) :
    Continuous (plScale a₁ b₁ a₂ b₂) := by
  have h1 : ContinuousOn (plScale a₁ b₁ a₂ b₂) (Iic a₁) :=
    ((continuous_const (y := a₂ / a₁)).mul continuous_id).continuousOn.congr fun r hr ↦ by
      simp [plScale, mem_Iic.mp hr]
  have h2 : ContinuousOn (plScale a₁ b₁ a₂ b₂) (Icc a₁ b₁) :=
    ((continuous_const (y := a₂)).add ((continuous_const (y := (b₂ - a₂) / (b₁ - a₁))).mul
      (continuous_id.sub (continuous_const (y := a₁))))).continuousOn.congr fun r hr ↦ by
      dsimp only [plScale]; split_ifs with h ha
      · have hreq : r = a₁ := le_antisymm h hr.1; subst hreq
        change a₂ / r * r = a₂ + (b₂ - a₂) / (b₁ - r) * (r - r)
        field_simp [ha₁.ne']; ring
      · rfl
      · exact absurd hr.2 ha
  have h3 : ContinuousOn (plScale a₁ b₁ a₂ b₂) (Ici b₁) :=
    ((continuous_const (y := b₂)).add (continuous_id.sub (continuous_const (y := b₁)))).continuousOn
      |>.congr fun r hr ↦ by
      dsimp only [plScale]; split_ifs with h ha
      · linarith [mem_Ici.mp hr]
      · have hreq : r = b₁ := le_antisymm ha hr; subst hreq
        change a₂ + (b₂ - a₂) / (r - a₁) * (r - a₁) = b₂ + (r - r)
        field_simp [(sub_pos.mpr h₁).ne']; ring
      · rfl
  have hcov : (Iic a₁ ∪ Icc a₁ b₁) ∪ Ici b₁ = univ := by
    ext r; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total r a₁ with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total r b₁ with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  rw [← continuousOn_univ, ← hcov]
  exact (h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc).union_of_isClosed h3
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici

private lemma plScale_pos {a₁ b₁ a₂ b₂ r : ℝ} (ha₁ : 0 < a₁) (h₁ : a₁ < b₁)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (hr : 0 < r) : 0 < plScale a₁ b₁ a₂ b₂ r := by
  dsimp only [plScale]; split_ifs with h ha
  · positivity
  · have : 0 ≤ (b₂ - a₂) / (b₁ - a₁) * (r - a₁) :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr h₂.le) (sub_nonneg.mpr h₁.le)) (by linarith)
    linarith
  · linarith

private lemma plScale_left_inv {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (h₁ : a₁ < b₁)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (r : ℝ) :
    plScale a₂ b₂ a₁ b₁ (plScale a₁ b₁ a₂ b₂ r) = r := by
  have hd₁ : b₁ - a₁ ≠ 0 := (sub_pos.mpr h₁).ne'
  have hd₂ : b₂ - a₂ ≠ 0 := (sub_pos.mpr h₂).ne'
  dsimp only [plScale]; split_ifs with h ha h1 h2 h3 h4 h5 h6
  · field_simp [ha₁.ne', ha₂.ne']
  · exfalso; have : a₂ / a₁ * r ≤ a₂ / a₁ * a₁ :=
      mul_le_mul_of_nonneg_left h (div_nonneg ha₂.le ha₁.le)
    rw [div_mul_cancel₀ _ ha₁.ne'] at this; linarith
  · exfalso; have : a₂ / a₁ * r ≤ a₂ / a₁ * a₁ :=
      mul_le_mul_of_nonneg_left h (div_nonneg ha₂.le ha₁.le)
    rw [div_mul_cancel₀ _ ha₁.ne'] at this; linarith
  · exfalso
    have : 0 < (b₂ - a₂) / (b₁ - a₁) * (r - a₁) :=
      mul_pos (div_pos (sub_pos.mpr h₂) (sub_pos.mpr h₁)) (by linarith)
    linarith
  · field_simp [hd₁, hd₂]; ring
  · exfalso
    have : (b₂ - a₂) / (b₁ - a₁) * (r - a₁) ≤ (b₂ - a₂) / (b₁ - a₁) * (b₁ - a₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_pos.mpr h₂).le (sub_pos.mpr h₁).le)
    rw [div_mul_cancel₀ _ hd₁] at this; linarith
  · linarith
  · linarith
  · ring

private def radialScaleFun (a₁ b₁ a₂ b₂ : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (plScale a₁ b₁ a₂ b₂ ‖z‖ / ‖z‖) • z

private lemma norm_radialScaleFun {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (h₁ : a₁ < b₁)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (z : ℂ) :
    ‖radialScaleFun a₁ b₁ a₂ b₂ z‖ = plScale a₁ b₁ a₂ b₂ ‖z‖ := by
  dsimp only [radialScaleFun]; split_ifs with h
  · rw [h, norm_zero]; simp [plScale, ha₁.le]
  · have hp := plScale_pos ha₁ h₁ ha₂ h₂ (norm_pos_iff.mpr h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hp.le (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

private lemma continuous_radialScaleFun {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (h₁ : a₁ < b₁) :
    Continuous (radialScaleFun a₁ b₁ a₂ b₂) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · have hEq : radialScaleFun a₁ b₁ a₂ b₂ =ᶠ[𝓝 z] fun w : ℂ ↦ (a₂ / a₁) • w := by
      filter_upwards [isOpen_ball.mem_nhds (by rw [hz]; exact mem_ball_self ha₁)] with w hw
      have hwn : ‖w‖ ≤ a₁ := (mem_ball_zero_iff.mp hw).le
      dsimp only [radialScaleFun]; split_ifs with h0
      · simp [h0]
      · simp only [plScale, hwn, ↓reduceIte, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)]
    exact (continuous_id.const_smul (a₂ / a₁)).continuousAt.congr hEq.symm
  · have hEq : radialScaleFun a₁ b₁ a₂ b₂ =ᶠ[𝓝 z]
        fun w : ℂ ↦ (plScale a₁ b₁ a₂ b₂ ‖w‖ / ‖w‖) • w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      dsimp only [radialScaleFun]; simp [hw]
    exact ((((plScale_continuous a₁ b₁ a₂ b₂ ha₁ h₁).comp continuous_norm).continuousAt.div
      continuous_norm.continuousAt (norm_ne_zero_iff.mpr hz)).smul continuous_id.continuousAt).congr
      hEq.symm

private lemma radialScaleFun_left_inv {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (h₁ : a₁ < b₁)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) (z : ℂ) :
    radialScaleFun a₂ b₂ a₁ b₁ (radialScaleFun a₁ b₁ a₂ b₂ z) = z := by
  by_cases hz : z = 0
  · simp [radialScaleFun, hz]
  · have hp := plScale_pos ha₁ h₁ ha₂ h₂ (norm_pos_iff.mpr hz)
    have hne : radialScaleFun a₁ b₁ a₂ b₂ z ≠ 0 :=
      norm_pos_iff.mp (by rw [norm_radialScaleFun ha₁ h₁ ha₂ h₂]; exact hp)
    have hval : radialScaleFun a₁ b₁ a₂ b₂ z = (plScale a₁ b₁ a₂ b₂ ‖z‖ / ‖z‖) • z := by
      dsimp only [radialScaleFun]; simp [hz]
    have hn : ‖radialScaleFun a₁ b₁ a₂ b₂ z‖ = plScale a₁ b₁ a₂ b₂ ‖z‖ :=
      norm_radialScaleFun ha₁ h₁ ha₂ h₂ z
    change (if radialScaleFun a₁ b₁ a₂ b₂ z = 0 then 0 else
      (plScale a₂ b₂ a₁ b₁ ‖radialScaleFun a₁ b₁ a₂ b₂ z‖ / ‖radialScaleFun a₁ b₁ a₂ b₂ z‖) •
        radialScaleFun a₁ b₁ a₂ b₂ z) = z
    split_ifs with h0
    · exact absurd h0 hne
    · rw [hn, plScale_left_inv ha₁ h₁ ha₂ h₂, hval, smul_smul,
        show ‖z‖ / plScale a₁ b₁ a₂ b₂ ‖z‖ * (plScale a₁ b₁ a₂ b₂ ‖z‖ / ‖z‖) = 1 by
          field_simp [hp.ne', (norm_pos_iff.mpr hz).ne'], one_smul]

private def radialStretch {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (h₁ : a₁ < b₁)
    (ha₂ : 0 < a₂) (h₂ : a₂ < b₂) : ℂ ≃ₜ ℂ where
  toFun := radialScaleFun a₁ b₁ a₂ b₂
  invFun := radialScaleFun a₂ b₂ a₁ b₁
  left_inv := radialScaleFun_left_inv ha₁ h₁ ha₂ h₂
  right_inv := radialScaleFun_left_inv ha₂ h₂ ha₁ h₁
  continuous_toFun := continuous_radialScaleFun ha₁ h₁
  continuous_invFun := continuous_radialScaleFun ha₂ h₂

private def plBump (r₁ a b r₂ r : ℝ) : ℝ :=
  if r ≤ r₁ then r
  else if r ≤ a then r₁ + ((b - r₁) / (a - r₁)) * (r - r₁)
  else if r ≤ r₂ then b + ((r₂ - b) / (r₂ - a)) * (r - a)
  else r

private lemma plBump_self {r₁ a r₂ : ℝ} (h1 : r₁ < a) (h2 : a < r₂) (r : ℝ) :
    plBump r₁ a a r₂ r = r := by
  dsimp only [plBump]; split_ifs
  · rfl
  · rw [div_self (sub_pos.mpr h1).ne', one_mul]; ring
  · rw [div_self (sub_pos.mpr h2).ne', one_mul]; ring
  · rfl

private lemma plBump_pos {r₁ a b r₂ r : ℝ} (hr₁ : 0 < r₁) (h1a : r₁ < a) (ha2 : a < r₂)
    (h1b : r₁ < b) (hb2 : b < r₂) (hr : 0 < r) : 0 < plBump r₁ a b r₂ r := by
  dsimp only [plBump]; split_ifs
  · exact hr
  · have : 0 ≤ (b - r₁) / (a - r₁) * (r - r₁) :=
      mul_nonneg (div_nonneg (sub_pos.mpr h1b).le (sub_pos.mpr h1a).le) (by linarith)
    linarith
  · have : 0 ≤ (r₂ - b) / (r₂ - a) * (r - a) :=
      mul_nonneg (div_nonneg (sub_pos.mpr hb2).le (sub_pos.mpr ha2).le) (by linarith)
    linarith
  · exact hr

private lemma plBump_left_inv {r₁ a b r₂ : ℝ} (h1a : r₁ < a) (ha2 : a < r₂)
    (h1b : r₁ < b) (hb2 : b < r₂) (r : ℝ) :
    plBump r₁ b a r₂ (plBump r₁ a b r₂ r) = r := by
  have hd1a : a - r₁ ≠ 0 := (sub_pos.mpr h1a).ne'
  have hda2 : r₂ - a ≠ 0 := (sub_pos.mpr ha2).ne'
  have hd1b : b - r₁ ≠ 0 := (sub_pos.mpr h1b).ne'
  have hdb2 : r₂ - b ≠ 0 := (sub_pos.mpr hb2).ne'
  dsimp only [plBump]; split_ifs with h ha h2 <;> try (exfalso; linarith)
  · rfl
  · exfalso
    have : 0 < (b - r₁) / (a - r₁) * (r - r₁) :=
      mul_pos (div_pos (sub_pos.mpr h1b) (sub_pos.mpr h1a)) (by linarith)
    linarith
  · field_simp [hd1a, hd1b]; ring
  · exfalso
    have : (b - r₁) / (a - r₁) * (r - r₁) ≤ (b - r₁) / (a - r₁) * (a - r₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_pos.mpr h1b).le (sub_pos.mpr h1a).le)
    rw [div_mul_cancel₀ _ hd1a] at this; linarith
  · exfalso
    have : (b - r₁) / (a - r₁) * (r - r₁) ≤ (b - r₁) / (a - r₁) * (a - r₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_pos.mpr h1b).le (sub_pos.mpr h1a).le)
    rw [div_mul_cancel₀ _ hd1a] at this; linarith
  · exfalso
    have : 0 < (r₂ - b) / (r₂ - a) * (r - a) :=
      mul_pos (div_pos (sub_pos.mpr hb2) (sub_pos.mpr ha2)) (by linarith)
    linarith
  · exfalso
    have : 0 < (r₂ - b) / (r₂ - a) * (r - a) :=
      mul_pos (div_pos (sub_pos.mpr hb2) (sub_pos.mpr ha2)) (by linarith)
    linarith
  · field_simp [hda2, hdb2]; ring
  · exfalso
    have : (r₂ - b) / (r₂ - a) * (r - a) ≤ (r₂ - b) / (r₂ - a) * (r₂ - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_pos.mpr hb2).le (sub_pos.mpr ha2).le)
    rw [div_mul_cancel₀ _ hda2] at this; linarith
  · rfl

private lemma plBump_continuous_joint {r₁ r₂ : ℝ} {α β : I → ℝ}
    (hα : Continuous α) (hβ : Continuous β) (hα1 : ∀ t, r₁ < α t) (hα2 : ∀ t, α t < r₂) :
    Continuous fun p : I × ℝ ↦ plBump r₁ (α p.1) (β p.1) r₂ p.2 := by
  let S₁ : Set (I × ℝ) := {p | p.2 ≤ r₁}
  let S₂ : Set (I × ℝ) := {p | r₁ ≤ p.2 ∧ p.2 ≤ α p.1}
  let S₃ : Set (I × ℝ) := {p | α p.1 ≤ p.2 ∧ p.2 ≤ r₂}
  let S₄ : Set (I × ℝ) := {p | r₂ ≤ p.2}
  have hcl1 : IsClosed S₁ := isClosed_le continuous_snd continuous_const
  have hcl2 : IsClosed S₂ :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hα.comp continuous_fst))
  have hcl3 : IsClosed S₃ :=
    (isClosed_le (hα.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hcl4 : IsClosed S₄ := isClosed_le continuous_const continuous_snd
  have hc1 : ContinuousOn (fun p : I × ℝ ↦ plBump r₁ (α p.1) (β p.1) r₂ p.2) S₁ :=
    continuous_snd.continuousOn.congr fun p hp ↦ by simp [plBump, mem_ofPred_eq.mp hp]
  have hc2 : ContinuousOn (fun p : I × ℝ ↦ plBump r₁ (α p.1) (β p.1) r₂ p.2) S₂ := by
    have hcont : Continuous fun p : I × ℝ ↦
        r₁ + ((β p.1 - r₁) / (α p.1 - r₁)) * (p.2 - r₁) :=
      continuous_const.add ((((hβ.comp continuous_fst).sub continuous_const).div
        ((hα.comp continuous_fst).sub continuous_const)
        (fun p ↦ (sub_pos.mpr (hα1 p.1)).ne')).mul (continuous_snd.sub continuous_const))
    exact hcont.continuousOn.congr fun p hp ↦ by
      dsimp only [plBump]; split_ifs with h1 h2 h3
      · have heq : p.2 = r₁ := le_antisymm h1 hp.1; simp [heq]
      · rfl
      · exact absurd hp.2 h2
      · exact absurd hp.2 h2
  have hc3 : ContinuousOn (fun p : I × ℝ ↦ plBump r₁ (α p.1) (β p.1) r₂ p.2) S₃ := by
    have hcont : Continuous fun p : I × ℝ ↦
        β p.1 + ((r₂ - β p.1) / (r₂ - α p.1)) * (p.2 - α p.1) :=
      (hβ.comp continuous_fst).add (((continuous_const.sub (hβ.comp continuous_fst)).div
        (continuous_const.sub (hα.comp continuous_fst))
        (fun p ↦ (sub_pos.mpr (hα2 p.1)).ne')).mul
        (continuous_snd.sub (hα.comp continuous_fst)))
    exact hcont.continuousOn.congr fun p hp ↦ by
      dsimp only [plBump]; split_ifs with h1 h2 h3
      · linarith [hα1 p.1, hp.1]
      · have heq : p.2 = α p.1 := le_antisymm h2 hp.1; rw [heq]
        field_simp [(sub_pos.mpr (hα1 p.1)).ne']; ring
      · rfl
      · exact absurd hp.2 h3
  have hc4 : ContinuousOn (fun p : I × ℝ ↦ plBump r₁ (α p.1) (β p.1) r₂ p.2) S₄ :=
    continuous_snd.continuousOn.congr fun p hp ↦ by
      dsimp only [plBump]; split_ifs with h1 h2 h3
      · linarith [hα1 p.1, hα2 p.1, mem_ofPred_eq.mp hp]
      · linarith [hα2 p.1, mem_ofPred_eq.mp hp]
      · have heq : p.2 = r₂ := le_antisymm h3 hp; rw [heq]
        field_simp [(sub_pos.mpr (hα2 p.1)).ne']; ring
      · rfl
  have hcov : (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) = univ := by
    ext ⟨t, r⟩; simp only [mem_union, mem_univ, iff_true, S₁, S₂, S₃, S₄, mem_ofPred_eq]
    rcases le_total r r₁ with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_total r (α t) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · rcases le_total r r₂ with h3 | h3
        · exact Or.inr (Or.inl ⟨h2, h3⟩)
        · exact Or.inr (Or.inr h3)
  rw [← continuousOn_univ, ← hcov]
  exact (hc1.union_of_isClosed hc2 hcl1 hcl2).union_of_isClosed
    (hc3.union_of_isClosed hc4 hcl3 hcl4) (hcl1.union hcl2) (hcl3.union hcl4)

private def radialBumpFun (r₁ r₂ : ℝ) (α β : I → ℝ) (p : I × ℂ) : ℂ :=
  if p.2 = 0 then 0 else (plBump r₁ (α p.1) (β p.1) r₂ ‖p.2‖ / ‖p.2‖) • p.2

private lemma continuous_radialBumpFun {r₁ r₂ : ℝ} {α β : I → ℝ} (hr₁ : 0 < r₁)
    (hα : Continuous α) (hβ : Continuous β) (hα1 : ∀ t, r₁ < α t) (hα2 : ∀ t, α t < r₂) :
    Continuous (radialBumpFun r₁ r₂ α β) := by
  rw [continuous_iff_continuousAt]; intro ⟨t, z⟩
  by_cases hz : z = 0
  · have hEq : radialBumpFun r₁ r₂ α β =ᶠ[𝓝 (t, z)] Prod.snd := by
      filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
        ⟨mem_univ t, by rw [hz]; exact mem_ball_self hr₁⟩] with q hq
      have hqn : ‖q.2‖ ≤ r₁ := (mem_ball_zero_iff.mp hq.2).le
      dsimp only [radialBumpFun]; split_ifs with h0
      · exact h0.symm
      · simp [plBump, hqn, div_self (norm_ne_zero_iff.mpr h0)]
    exact continuous_snd.continuousAt.congr hEq.symm
  · have hEq : radialBumpFun r₁ r₂ α β =ᶠ[𝓝 (t, z)]
        fun q : I × ℂ ↦ (plBump r₁ (α q.1) (β q.1) r₂ ‖q.2‖ / ‖q.2‖) • q.2 := by
      filter_upwards [((isOpen_univ : IsOpen (univ : Set I)).prod
        (isOpen_ne (x := (0 : ℂ)))).mem_nhds ⟨mem_univ t, hz⟩] with q hq
      dsimp only [radialBumpFun]; split_ifs with h0
      · exact absurd h0 hq.2
      · rfl
    have hpl : Continuous (fun q : I × ℂ ↦ plBump r₁ (α q.1) (β q.1) r₂ ‖q.2‖) :=
      (plBump_continuous_joint hα hβ hα1 hα2).comp
        (continuous_fst.prodMk (continuous_norm.comp continuous_snd))
    exact ((hpl.continuousAt.div (continuous_norm.comp continuous_snd).continuousAt
      (norm_ne_zero_iff.mpr hz)).smul continuous_snd.continuousAt).congr hEq.symm

private lemma radialBumpFun_left_inv {r₁ r₂ : ℝ} {α β : I → ℝ} (hr₁ : 0 < r₁)
    (hα1 : ∀ t, r₁ < α t) (hα2 : ∀ t, α t < r₂) (hβ1 : ∀ t, r₁ < β t) (hβ2 : ∀ t, β t < r₂)
    (t : I) (z : ℂ) :
    radialBumpFun r₁ r₂ β α (t, radialBumpFun r₁ r₂ α β (t, z)) = z := by
  by_cases hz : z = 0
  · simp [radialBumpFun, hz]
  · have hp := plBump_pos hr₁ (hα1 t) (hα2 t) (hβ1 t) (hβ2 t) (norm_pos_iff.mpr hz)
    have hval : radialBumpFun r₁ r₂ α β (t, z) =
        (plBump r₁ (α t) (β t) r₂ ‖z‖ / ‖z‖) • z := by dsimp only [radialBumpFun]; simp [hz]
    have hne : radialBumpFun r₁ r₂ α β (t, z) ≠ 0 := by
      rw [hval]; exact smul_ne_zero (div_pos hp (norm_pos_iff.mpr hz)).ne' hz
    have hn : ‖radialBumpFun r₁ r₂ α β (t, z)‖ = plBump r₁ (α t) (β t) r₂ ‖z‖ := by
      rw [hval, norm_smul, Real.norm_of_nonneg (div_nonneg hp.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    change (if radialBumpFun r₁ r₂ α β (t, z) = 0 then 0 else
      (plBump r₁ (β t) (α t) r₂ ‖radialBumpFun r₁ r₂ α β (t, z)‖ /
        ‖radialBumpFun r₁ r₂ α β (t, z)‖) • radialBumpFun r₁ r₂ α β (t, z)) = z
    split_ifs with h0
    · exact absurd h0 hne
    · rw [hn, plBump_left_inv (hα1 t) (hα2 t) (hβ1 t) (hβ2 t), hval, smul_smul,
        show ‖z‖ / plBump r₁ (α t) (β t) r₂ ‖z‖ * (plBump r₁ (α t) (β t) r₂ ‖z‖ / ‖z‖) = 1 by
          field_simp [hp.ne', (norm_pos_iff.mpr hz).ne'], one_smul]

/-- Piecewise-linear radial ambient isotopy of `ℂ` supported in `openAnnulus r₁ r₂` that moves
`sphere 0 a` onto `sphere 0 b`. -/
def radialBumpIsotopy {r₁ a b r₂ : ℝ} (hr₁ : 0 < r₁)
    (h1a : r₁ < a) (ha2 : a < r₂) (h1b : r₁ < b) (hb2 : b < r₂) : AmbientIsotopy ℂ := by
  let bt : I → ℝ := fun t ↦ (1 - (t : ℝ)) * a + (t : ℝ) * b
  have hbt_cont : Continuous bt :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have hbt1 : ∀ t : I, r₁ < bt t := fun t ↦ by
    dsimp [bt]
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0]; linarith
    · rcases eq_or_lt_of_le t.2.2 with h1 | h1
      · rw [h1]; linarith
      · have hp1 := mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1a)
        have hp2 := mul_pos h0 (sub_pos.mpr h1b)
        linarith
  have hbt2 : ∀ t : I, bt t < r₂ := fun t ↦ by
    dsimp [bt]
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0]; linarith
    · rcases eq_or_lt_of_le t.2.2 with h1 | h1
      · rw [h1]; linarith
      · have hp1 := mul_pos (sub_pos.mpr h1) (sub_pos.mpr ha2)
        have hp2 := mul_pos h0 (sub_pos.mpr hb2)
        linarith
  let F := radialBumpFun r₁ r₂ (fun _ ↦ a) bt
  let G := radialBumpFun r₁ r₂ bt (fun _ ↦ a)
  have hF_cont : Continuous F :=
    continuous_radialBumpFun hr₁ continuous_const hbt_cont (fun _ ↦ h1a) (fun _ ↦ ha2)
  have hG_cont : Continuous G :=
    continuous_radialBumpFun hr₁ hbt_cont continuous_const hbt1 hbt2
  let tot : (I × ℂ) ≃ₜ (I × ℂ) :=
    { toFun := fun p ↦ (p.1, F p)
      invFun := fun p ↦ (p.1, G p)
      left_inv := fun ⟨t, z⟩ ↦ Prod.ext rfl
        (radialBumpFun_left_inv hr₁ (fun _ ↦ h1a) (fun _ ↦ ha2) hbt1 hbt2 t z)
      right_inv := fun ⟨t, z⟩ ↦ Prod.ext rfl
        (radialBumpFun_left_inv hr₁ hbt1 hbt2 (fun _ ↦ h1a) (fun _ ↦ ha2) t z)
      continuous_toFun := continuous_fst.prodMk hF_cont
      continuous_invFun := continuous_fst.prodMk hG_cont }
  exact
    { toContinuousMap := ⟨F, hF_cont⟩
      isHomeomorph_total' := tot.isHomeomorph
      map_zero_left' := fun z ↦ by
        dsimp only [F, radialBumpFun]; split_ifs with hz
        · exact hz.symm
        · have h0 : bt 0 = a := by simp [bt]
          rw [h0, plBump_self h1a ha2, div_self (norm_ne_zero_iff.mpr hz), one_smul] }

/-- `radialBumpIsotopy` fixes every point outside `openAnnulus r₁ r₂` at every time `t`. -/
theorem radialBumpIsotopy_fix {r₁ a b r₂ : ℝ} (hr₁ : 0 < r₁)
    (h1a : r₁ < a) (ha2 : a < r₂) (h1b : r₁ < b) (hb2 : b < r₂)
    (t : I) {z : ℂ} (hz : ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖) :
    (radialBumpIsotopy hr₁ h1a ha2 h1b hb2).toContinuousMap (t, z) = z := by
  change radialBumpFun r₁ r₂ (fun _ ↦ a) (fun s ↦ (1 - (s : ℝ)) * a + (s : ℝ) * b) (t, z) = z
  dsimp only [radialBumpFun]; split_ifs with hz0
  · exact hz0.symm
  · have hpl : plBump r₁ a ((1 - (t : ℝ)) * a + (t : ℝ) * b) r₂ ‖z‖ = ‖z‖ := by
      rcases hz with hle | hge
      · simp [plBump, hle]
      · dsimp only [plBump]; split_ifs with h1 h2 h3
        · rfl
        · linarith
        · have heq : ‖z‖ = r₂ := le_antisymm h3 hge
          rw [heq]; field_simp [(sub_pos.mpr ha2).ne']; ring
        · rfl
    rw [hpl, div_self (norm_ne_zero_iff.mpr hz0), one_smul]

/-- The final homeomorphism of `radialBumpIsotopy` maps `sphere 0 a` onto `sphere 0 b`. -/
theorem radialBumpIsotopy_final_sphere {r₁ a b r₂ : ℝ} (hr₁ : 0 < r₁)
    (h1a : r₁ < a) (ha2 : a < r₂) (h1b : r₁ < b) (hb2 : b < r₂) :
    (radialBumpIsotopy hr₁ h1a ha2 h1b hb2).finalHomeomorph '' sphere 0 a = sphere 0 b := by
  have hfa : ∀ z : ℂ, ‖z‖ = a →
      (radialBumpIsotopy hr₁ h1a ha2 h1b hb2).finalHomeomorph z = (b / a) • z := fun z hzn ↦ by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
    change radialBumpFun r₁ r₂ (fun _ ↦ a) (fun s ↦ (1 - (s : ℝ)) * a + (s : ℝ) * b) (1, z) = _
    dsimp only [radialBumpFun]; simp only [hz0, ↓reduceIte, hzn]
    have hbt1 : (1 - ((1 : I) : ℝ)) * a + ((1 : I) : ℝ) * b = b := by norm_num
    rw [hbt1]
    have hpl : plBump r₁ a b r₂ a = b := by
      dsimp only [plBump]; split_ifs with h1' h2'
      · linarith
      · field_simp [(sub_pos.mpr h1a).ne']; ring
      · exact absurd le_rfl h2'
      · exact absurd le_rfl h2'
    rw [hpl]
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩
    have hzn := mem_sphere_zero_iff_norm.mp hz
    rw [hfa z hzn, mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (div_nonneg (hr₁.trans h1b).le (hr₁.trans h1a).le), hzn,
      div_mul_cancel₀ _ (hr₁.trans h1a).ne']
  · intro hw
    have hwn := mem_sphere_zero_iff_norm.mp hw
    have hnorm : ‖(a / b) • w‖ = a := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hr₁.trans h1a).le (hr₁.trans h1b).le), hwn,
        div_mul_cancel₀ _ (hr₁.trans h1b).ne']
    refine ⟨(a / b) • w, mem_sphere_zero_iff_norm.mpr hnorm, ?_⟩
    rw [hfa _ hnorm, smul_smul, show b / a * (a / b) = 1 by
      field_simp [(hr₁.trans h1a).ne', (hr₁.trans h1b).ne'], one_smul]

end RadialPiecewiseLinear

/-! ### Section 4: General 2D Annulus Theorem (`0 < r₁ < r₂`) -/

section GeneralAnnulus

/-- **2D Annulus Theorem**: If two Jordan curves `C₁, C₂ ⊆ ℂ` satisfy
`JordanStrictlyEncloses C₁ C₂`, then for any radii `0 < r₁ < r₂`, there is a homeomorphism
`Φ : ℂ ≃ₜ ℂ` sending `sphere 0 r₁` to `C₁`, `sphere 0 r₂` to `C₂`, `openAnnulus r₁ r₂` to
`jordanAnnulus C₁ C₂`, and `closedAnnulus r₁ r₂` to `closure (jordanAnnulus C₁ C₂)`. -/
theorem exists_homeomorph_annulus_of_jordanStrictlyEncloses {C₁ C₂ : Set ℂ}
    (hC₁ : IsJordanCurve C₁) (hC₂ : IsJordanCurve C₂) (hEnc : JordanStrictlyEncloses C₁ C₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ∃ Φ : ℂ ≃ₜ ℂ,
      Φ '' sphere 0 r₁ = C₁ ∧
      Φ '' sphere 0 r₂ = C₂ ∧
      Φ '' {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} = jordanAnnulus C₁ C₂ ∧
      Φ '' {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} = closure (jordanAnnulus C₁ C₂) := by
  obtain ⟨Φ₁₂, hS1, hS2, -, hCl⟩ :=
    exists_homeomorph_annulus_one_two_of_jordanStrictlyEncloses hC₁ hC₂ hEnc
  let R : ℂ ≃ₜ ℂ := radialStretch hr₁ hr zero_lt_one one_lt_two
  have hR_S1 : R '' sphere 0 r₁ = sphere 0 1 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖radialScaleFun r₁ r₂ 1 2 z‖ = 1
      rw [norm_radialScaleFun hr₁ hr zero_lt_one one_lt_two, mem_sphere_zero_iff_norm.mp hz]
      simp [plScale, inv_mul_cancel₀ hr₁.ne']
    · intro hw; refine ⟨R.symm w, ?_, R.apply_symm_apply w⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖radialScaleFun 1 2 r₁ r₂ w‖ = r₁
      rw [norm_radialScaleFun zero_lt_one one_lt_two hr₁ hr, mem_sphere_zero_iff_norm.mp hw]
      simp [plScale]
  have hR_S2 : R '' sphere 0 r₂ = sphere 0 2 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖radialScaleFun r₁ r₂ 1 2 z‖ = 2
      rw [norm_radialScaleFun hr₁ hr zero_lt_one one_lt_two, mem_sphere_zero_iff_norm.mp hz]
      dsimp only [plScale]; split_ifs with h1 h2
      · linarith
      · field_simp [(sub_pos.mpr hr).ne']; ring
      · ring
    · intro hw; refine ⟨R.symm w, ?_, R.apply_symm_apply w⟩
      rw [mem_sphere_zero_iff_norm]
      change ‖radialScaleFun 1 2 r₁ r₂ w‖ = r₂
      rw [norm_radialScaleFun zero_lt_one one_lt_two hr₁ hr, mem_sphere_zero_iff_norm.mp hw]
      dsimp only [plScale]; split_ifs with h1 h2
      · norm_num at h1
      · ring
      · ring
  have hR_cl : R '' closedAnnulus r₁ r₂ = closedAnnulus 1 2 := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_closedAnnulus]
      change 1 ≤ ‖radialScaleFun r₁ r₂ 1 2 z‖ ∧ ‖radialScaleFun r₁ r₂ 1 2 z‖ ≤ 2
      rw [norm_radialScaleFun hr₁ hr zero_lt_one one_lt_two]
      have hz1 := (mem_closedAnnulus.mp hz).1; have hz2 := (mem_closedAnnulus.mp hz).2
      dsimp only [plScale]; split_ifs with h1
      · have heq : ‖z‖ = r₁ := le_antisymm h1 hz1
        rw [heq, div_mul_cancel₀ _ hr₁.ne']; norm_num
      · have hnn : 0 ≤ (2 - 1) / (r₂ - r₁) * (‖z‖ - r₁) :=
          mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hr).le) (by linarith)
        have hle : (2 - 1) / (r₂ - r₁) * (‖z‖ - r₁) ≤ (2 - 1) / (r₂ - r₁) * (r₂ - r₁) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) (sub_pos.mpr hr).le)
        rw [div_mul_cancel₀ _ (sub_pos.mpr hr).ne'] at hle; exact ⟨by linarith, by linarith⟩
    · intro hw; refine ⟨R.symm w, ?_, R.apply_symm_apply w⟩
      rw [mem_closedAnnulus]
      change r₁ ≤ ‖radialScaleFun 1 2 r₁ r₂ w‖ ∧ ‖radialScaleFun 1 2 r₁ r₂ w‖ ≤ r₂
      rw [norm_radialScaleFun zero_lt_one one_lt_two hr₁ hr]
      have hw1 := (mem_closedAnnulus.mp hw).1; have hw2 := (mem_closedAnnulus.mp hw).2
      dsimp only [plScale]; split_ifs with h1
      · have heq : ‖w‖ = 1 := le_antisymm h1 hw1; rw [heq]; simp [hr.le]
      · have hnn : 0 ≤ (r₂ - r₁) / (2 - 1) * (‖w‖ - 1) :=
          mul_nonneg (div_nonneg (sub_pos.mpr hr).le (by norm_num)) (by linarith)
        have hle : (r₂ - r₁) / (2 - 1) * (‖w‖ - 1) ≤ (r₂ - r₁) / (2 - 1) * (2 - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_pos.mpr hr).le (by norm_num))
        rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) - 1 ≠ 0)] at hle
        exact ⟨by linarith, by linarith⟩
  let Φ : ℂ ≃ₜ ℂ := R.trans Φ₁₂
  have hΦ_S1 : Φ '' sphere 0 r₁ = C₁ := by rw [homeomorph_trans_image, hR_S1, hS1]
  have hΦ_S2 : Φ '' sphere 0 r₂ = C₂ := by rw [homeomorph_trans_image, hR_S2, hS2]
  have hΦ_ann : Φ '' {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} = jordanAnnulus C₁ C₂ := by
    have h1 : {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂} = jordanAnnulus (sphere 0 r₁) (sphere 0 r₂) := by
      rw [jordanAnnulus_sphere 0 hr₁.le (hr₁.trans hr).le]
      ext z; simp; tauto
    rw [h1, image_jordanAnnulus_homeomorph, hΦ_S1, hΦ_S2]
  have hΦ_cl : Φ '' {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} = closure (jordanAnnulus C₁ C₂) := by
    have h1 : {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} = closedAnnulus r₁ r₂ := by
      ext z; exact mem_closedAnnulus.symm
    rw [h1, homeomorph_trans_image, hR_cl, hCl]
  exact ⟨Φ, hΦ_S1, hΦ_S2, hΦ_ann, hΦ_cl⟩

end GeneralAnnulus

end TopologicalSpace
