module

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.SurfaceMappingClass.AnnulusHomeomorph
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.JordanCurve.Basic
import PaperLib.Topology.Homeomorph.Gluing
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Analysis.Normed.Module.Ball.Radial.Cone

/-!
# Supported Annular Ambient Isotopies in `ℂ` and on the Cylinder `Circle × ℝ`

Builds on `AnnulusHomeomorph.lean` (and transitively `AnnularCut.lean`) to prove supported
ambient isotopy theorems carrying round circles to arbitrary nested Jordan curves:

1. `exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus`: given `0 < r₁ < r₀ < r₂`
   and a Jordan curve `C ⊆ openAnnulus r₁ r₂` enclosing `0`, constructs `H : AmbientIsotopy ℂ`
   fixing `{z | ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖}` pointwise for all `t ∈ I` with
   `H.finalHomeomorph '' sphere 0 r₀ = C`.
2. `cylinderMap` and `circleProdRealHomeomorphComplZero`: explicit homeomorphism
   `Circle × ℝ ≃ₜ {z : ℂ | z ≠ 0}` sending `(u, s) ↦ Real.exp s • (u : ℂ)`.
3. `exists_ambientIsotopy_circleProdReal_eq_of_subset_Ioo` and
   `exists_ambientIsotopy_circleProdReal_eq_of_separates`: supported ambient isotopies on
   `Circle × ℝ` fixing `Circle × ((-∞, a] ∪ [b, ∞))` pointwise and sending `Circle × {s₀}` to `C`.
-/

public section

noncomputable section

open Bornology Complex Function Metric Real Set TauCeti Topology
open scoped unitInterval

namespace TopologicalSpace

/-! ### Section 1: Supported Annular Ambient Isotopy in `ℂ` -/

section AnnularIsotopy

private lemma homeomorph_trans_image' {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] (f : α ≃ₜ β) (g : β ≃ₜ γ) (s : Set α) :
    (f.trans g) '' s = g '' (f '' s) := by
  ext z; simp

private lemma homeomorph_symm_image_image {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (f : α ≃ₜ β) (s : Set α) : f.symm '' (f '' s) = s := by
  ext z; simp

private def subtypePreimageHomeo' {X : Type*} [TopologicalSpace X] {A B : Set X} (hBA : B ⊆ A) :
    (Subtype.val ⁻¹' B : Set A) ≃ₜ B where
  toFun z := ⟨z.1.1, z.2⟩
  invFun z := ⟨⟨z.1, hBA z.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private lemma exists_homeomorph_closedAnnulus_sphere_eq {r₁ r₂ a b : ℝ}
    (hr₁ : 0 < r₁) (h1a : r₁ < a) (hab : a < b) (hb2 : b < r₂)
    {C : Set ℂ} (hC : IsJordanCurve C)
    (hEnc₁ : JordanStrictlyEncloses (sphere 0 a) C)
    (hEnc₂ : JordanStrictlyEncloses C (sphere 0 r₂)) :
    ∃ Ψ : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂,
      (∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₁ → (Ψ z : ℂ) = z.1) ∧
      (∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = a → (Ψ z : ℂ) = z.1) ∧
      (∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₂ → ‖(Ψ.symm z : ℂ)‖ = r₂) ∧
      (fun z : closedAnnulus r₁ r₂ ↦ (Ψ z : ℂ)) '' {z | ‖(z : ℂ)‖ = b} = C := by
  have ha : 0 < a := hr₁.trans h1a
  have hb : 0 < b := ha.trans hab
  obtain ⟨Φ₂, hΦ₂_a, hΦ₂_b, -, hΦ₂_cl⟩ := exists_homeomorph_annulus_of_jordanStrictlyEncloses
    (isJordanCurve_sphere 0 ha) hC hEnc₁ ha hab
  obtain ⟨Φ₃, hΦ₃_b, hΦ₃_2, -, hΦ₃_cl⟩ := exists_homeomorph_annulus_of_jordanStrictlyEncloses
    hC (isJordanCurve_sphere 0 (hb.trans hb2)) hEnc₂ hb hb2
  -- Adjust `Φ₂` on `sphere 0 a` so it fixes `sphere 0 a` pointwise
  let scA : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero a ha.ne'
  have hscA_S : scA '' sphere 0 1 = sphere 0 a := smulOfNeZero_image_sphere_one ha
  have hΦ₂_S1 : ((scA.trans Φ₂).trans scA.symm) '' sphere 0 1 = sphere 0 1 := by
    rw [homeomorph_trans_image', homeomorph_trans_image', hscA_S, hΦ₂_a,
      ← hscA_S, homeomorph_symm_image_image]
  let τ₂ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    (((scA.trans Φ₂).trans scA.symm).image (sphere 0 1)).trans (Homeomorph.setCongr hΦ₂_S1)
  let Φ₂' : ℂ ≃ₜ ℂ := τ₂.symm.sphereCone.trans Φ₂
  have hΦ₂'_fix : ∀ z ∈ sphere (0 : ℂ) a, Φ₂' z = z := fun z hz ↦ by
    let u : sphere (0 : ℂ) 1 := ⟨a⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
        mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ ha.ne']⟩
    have hzu : z = a • u.1 := by simp [u, ha.ne']
    have hcone : τ₂.symm.sphereCone z = a • (τ₂.symm u).1 := by
      rw [hzu, τ₂.symm.coe_sphereCone, TauCeti.sphereCone_smul_coe ha.le u]; rfl
    have hact : scA.symm (Φ₂ (scA (τ₂.symm u).1)) = u.1 :=
      congrArg Subtype.val (τ₂.apply_symm_apply u)
    change Φ₂ (τ₂.symm.sphereCone z) = z
    rw [hcone]
    have h1 := congrArg scA hact
    rw [scA.apply_symm_apply] at h1
    exact h1.trans hzu.symm
  have hΦ₂'_b : Φ₂' '' sphere 0 b = C := by
    rw [homeomorph_trans_image', sphereCone_image_sphere, hΦ₂_b]
  have hΦ₂'_cl : Φ₂' '' closedAnnulus a b = closure (jordanAnnulus (sphere 0 a) C) := by
    rw [homeomorph_trans_image', sphereCone_image_closedAnnulus]
    have h1 : closedAnnulus a b = {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} := by
      ext z; exact mem_closedAnnulus
    rw [h1]; exact hΦ₂_cl
  -- Adjust `Φ₃` on `sphere 0 b` so it agrees pointwise with `Φ₂'` on `sphere 0 b`
  let scB : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero b hb.ne'
  have hscB_S : scB '' sphere 0 1 = sphere 0 b := smulOfNeZero_image_sphere_one hb
  let gB : ℂ ≃ₜ ℂ := ((scB.trans Φ₂').trans Φ₃.symm).trans scB.symm
  have hgB_S1 : gB '' sphere 0 1 = sphere 0 1 := by
    rw [homeomorph_trans_image', homeomorph_trans_image', homeomorph_trans_image', hscB_S,
      hΦ₂'_b, ← hΦ₃_b, homeomorph_symm_image_image, ← hscB_S, homeomorph_symm_image_image]
  let τ₃ : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    (gB.image (sphere 0 1)).trans (Homeomorph.setCongr hgB_S1)
  let Φ₃' : ℂ ≃ₜ ℂ := τ₃.sphereCone.trans Φ₃
  have hΦ₃'_agree : ∀ z ∈ sphere (0 : ℂ) b, Φ₃' z = Φ₂' z := fun z hz ↦ by
    let u : sphere (0 : ℂ) 1 := ⟨b⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le),
        mem_sphere_zero_iff_norm.mp hz, inv_mul_cancel₀ hb.ne']⟩
    have hzu : z = b • u.1 := by simp [u, hb.ne']
    have hcone : τ₃.sphereCone z = b • (τ₃ u).1 := by
      rw [hzu, τ₃.coe_sphereCone, TauCeti.sphereCone_smul_coe hb.le u]; rfl
    have htau : (τ₃ u).1 = scB.symm (Φ₃.symm (Φ₂' (scB u.1))) := rfl
    change Φ₃ (τ₃.sphereCone z) = Φ₂' z
    rw [hcone, htau]
    have hsc : b • scB.symm (Φ₃.symm (Φ₂' (scB u.1))) = Φ₃.symm (Φ₂' z) := by
      have h1 : scB (scB.symm (Φ₃.symm (Φ₂' (scB u.1)))) = Φ₃.symm (Φ₂' (scB u.1)) :=
        scB.apply_symm_apply _
      simpa [scB, hzu] using h1
    rw [hsc, Φ₃.apply_symm_apply]
  have hΦ₃'_2 : Φ₃' '' sphere 0 r₂ = sphere 0 r₂ := by
    rw [homeomorph_trans_image', sphereCone_image_sphere, hΦ₃_2]
  have hΦ₃'_cl : Φ₃' '' closedAnnulus b r₂ = closure (jordanAnnulus C (sphere 0 r₂)) := by
    rw [homeomorph_trans_image', sphereCone_image_closedAnnulus]
    have h1 : closedAnnulus b r₂ = {z : ℂ | b ≤ ‖z‖ ∧ ‖z‖ ≤ r₂} := by
      ext z; exact mem_closedAnnulus
    rw [h1]; exact hΦ₃_cl
  -- Glue `Φ₂'` on `closedAnnulus a b` and `Φ₃'` on `closedAnnulus b r₂`
  let A₂ : Set ℂ := closedAnnulus a r₂
  let L₁ : Set A₂ := Subtype.val ⁻¹' closedAnnulus a b
  let L₂ : Set A₂ := Subtype.val ⁻¹' closedAnnulus b r₂
  let R₁ : Set A₂ := Subtype.val ⁻¹' closure (jordanAnnulus (sphere 0 a) C)
  let R₂ : Set A₂ := Subtype.val ⁻¹' closure (jordanAnnulus C (sphere 0 r₂))
  have hR1_eq : closure (jordanAnnulus (sphere 0 a) C) = filledHull C \ ball 0 a := by
    rw [hEnc₁.closure_jordanAnnulus (isJordanCurve_sphere 0 ha) hC, jordanInside_sphere 0 ha.le]
  have hR2_eq : closure (jordanAnnulus C (sphere 0 r₂)) = closedBall 0 r₂ \ jordanInside C := by
    rw [hEnc₂.closure_jordanAnnulus hC (isJordanCurve_sphere 0 (hb.trans hb2)),
      filledHull_sphere 0 (hb.trans hb2).le]
  have hH_sub_D2 : filledHull C ⊆ closedBall 0 r₂ := by
    have h1 := hEnc₂.filledHull_subset_jordanInside hC (isJordanCurve_sphere 0 (hb.trans hb2))
    rw [jordanInside_sphere 0 (hb.trans hb2).le] at h1
    exact h1.trans ball_subset_closedBall
  have hB_sub_I : ball (0 : ℂ) a ⊆ jordanInside C := by
    have h1 := hEnc₁.filledHull_subset_jordanInside (isJordanCurve_sphere 0 ha) hC
    rw [filledHull_sphere 0 ha.le] at h1
    exact ball_subset_closedBall.trans h1
  have hR1_sub : closure (jordanAnnulus (sphere 0 a) C) ⊆ A₂ := by
    rw [hR1_eq]; intro z ⟨hzH, hzB⟩
    exact mem_closedAnnulus.mpr
      ⟨not_lt.mp (by simpa [mem_ball_zero_iff] using hzB),
        mem_closedBall_zero_iff.mp (hH_sub_D2 hzH)⟩
  have hR2_sub : closure (jordanAnnulus C (sphere 0 r₂)) ⊆ A₂ := by
    rw [hR2_eq]; intro z ⟨hzD, hzI⟩
    exact mem_closedAnnulus.mpr
      ⟨not_lt.mp fun hlt ↦ hzI (hB_sub_I (mem_ball_zero_iff.mpr hlt)),
        mem_closedBall_zero_iff.mp hzD⟩
  have hL_cov : L₁ ∪ L₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, L₁, L₂, mem_closedAnnulus]
    rcases le_total ‖(z : ℂ)‖ b with h | h
    · exact Or.inl ⟨(mem_closedAnnulus.mp z.2).1, h⟩
    · exact Or.inr ⟨h, (mem_closedAnnulus.mp z.2).2⟩
  have hR_cov : R₁ ∪ R₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, R₁, R₂, hR1_eq, hR2_eq]
    by_cases hI : (z : ℂ) ∈ jordanInside C
    · exact Or.inl ⟨(mem_jordanInside_iff.mp hI).1,
        by rw [mem_ball_zero_iff]; linarith [(mem_closedAnnulus.mp z.2).1]⟩
    · exact Or.inr ⟨mem_closedBall_zero_iff.mpr (mem_closedAnnulus.mp z.2).2, hI⟩
  let eL₁ : L₁ ≃ₜ R₁ :=
    ((subtypePreimageHomeo' fun _ h ↦ mem_closedAnnulus.mpr
      ⟨(mem_closedAnnulus.mp h).1, (mem_closedAnnulus.mp h).2.trans hb2.le⟩).trans
      ((Φ₂'.image (closedAnnulus a b)).trans (Homeomorph.setCongr hΦ₂'_cl))).trans
      (subtypePreimageHomeo' hR1_sub).symm
  let eL₂ : L₂ ≃ₜ R₂ :=
    ((subtypePreimageHomeo' fun _ h ↦ mem_closedAnnulus.mpr
      ⟨hab.le.trans (mem_closedAnnulus.mp h).1, (mem_closedAnnulus.mp h).2⟩).trans
      ((Φ₃'.image (closedAnnulus b r₂)).trans (Homeomorph.setCongr hΦ₃'_cl))).trans
      (subtypePreimageHomeo' hR2_sub).symm
  have hLR_fwd : ∀ (x : A₂) (hx₁ : x ∈ L₁) (hx₂ : x ∈ L₂),
      (eL₁ ⟨x, hx₁⟩ : A₂) = (eL₂ ⟨x, hx₂⟩ : A₂) :=
    fun x hx₁ hx₂ ↦ Subtype.ext (hΦ₃'_agree x.1 (mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedAnnulus.mp hx₁).2 (mem_closedAnnulus.mp hx₂).1))).symm
  have hLR_bwd : ∀ (y : A₂) (hy₁ : y ∈ R₁) (hy₂ : y ∈ R₂),
      (eL₁.symm ⟨y, hy₁⟩ : A₂) = (eL₂.symm ⟨y, hy₂⟩ : A₂) := by
    intro y hy₁ hy₂
    have hyC : (y : ℂ) ∈ C := by
      have h1 : (y : ℂ) ∈ filledHull C \ ball 0 a := hR1_eq ▸ hy₁
      have h2 : (y : ℂ) ∈ closedBall 0 r₂ \ jordanInside C := hR2_eq ▸ hy₂
      exact by_contra fun h ↦ h2.2 (mem_jordanInside_iff.mpr ⟨h1.1, h⟩)
    obtain ⟨u, huS, huEq⟩ : y.1 ∈ Φ₂' '' sphere 0 b := hΦ₂'_b.symm ▸ hyC
    have huL₁ : u ∈ closedAnnulus a b := mem_closedAnnulus.mpr
      ⟨hab.le.trans (mem_sphere_zero_iff_norm.mp huS).ge, (mem_sphere_zero_iff_norm.mp huS).le⟩
    have huL₂ : u ∈ closedAnnulus b r₂ := mem_closedAnnulus.mpr
      ⟨(mem_sphere_zero_iff_norm.mp huS).ge, (mem_sphere_zero_iff_norm.mp huS).le.trans hb2.le⟩
    have huA₂ : u ∈ A₂ := mem_closedAnnulus.mpr
      ⟨hab.le.trans (mem_sphere_zero_iff_norm.mp huS).ge,
        (mem_sphere_zero_iff_norm.mp huS).le.trans hb2.le⟩
    have h1 : eL₁ ⟨⟨u, huA₂⟩, huL₁⟩ = ⟨y, hy₁⟩ := Subtype.ext (Subtype.ext huEq)
    have h2 : eL₂ ⟨⟨u, huA₂⟩, huL₂⟩ = ⟨y, hy₂⟩ :=
      Subtype.ext (Subtype.ext ((hΦ₃'_agree u huS).trans huEq))
    have hL := congrArg (fun z : L₁ ↦ (z.1 : ℂ)) (eL₁.symm_apply_eq.mpr h1.symm)
    have hR := congrArg (fun z : L₂ ↦ (z.1 : ℂ)) (eL₂.symm_apply_eq.mpr h2.symm)
    exact Subtype.ext (hL.trans hR.symm)
  let Ψ₂ : A₂ ≃ₜ A₂ := Homeomorph.glueClosedUnion
    ((isClosed_closedAnnulus a b).preimage continuous_subtype_val)
    ((isClosed_closedAnnulus b r₂).preimage continuous_subtype_val) hL_cov
    (isClosed_closure.preimage continuous_subtype_val)
    (isClosed_closure.preimage continuous_subtype_val) hR_cov eL₁ eL₂ hLR_fwd hLR_bwd
  have hΨ₂_L : ∀ (z : A₂) (hz : z ∈ L₁), (Ψ₂ z : ℂ) = Φ₂' z.1 := fun z hz ↦
    congrArg (Subtype.val : A₂ → ℂ)
      (Homeomorph.glueClosedUnion_apply_left _ _ hL_cov _ _ hR_cov eL₁ eL₂ hLR_fwd hLR_bwd hz)
  have hΨ₂_R : ∀ (z : A₂) (hz : z ∈ L₂), (Ψ₂ z : ℂ) = Φ₃' z.1 := fun z hz ↦
    congrArg (Subtype.val : A₂ → ℂ)
      (Homeomorph.glueClosedUnion_apply_right _ _ hL_cov _ _ hR_cov eL₁ eL₂ hLR_fwd hLR_bwd hz)
  -- Glue `id` on `closedAnnulus r₁ a` with `Ψ₂` on `closedAnnulus a r₂`
  let A : Set ℂ := closedAnnulus r₁ r₂
  let M₁ : Set A := Subtype.val ⁻¹' closedAnnulus r₁ a
  let M₂ : Set A := Subtype.val ⁻¹' A₂
  have hM₁_cl : IsClosed M₁ := (isClosed_closedAnnulus r₁ a).preimage continuous_subtype_val
  have hM₂_cl : IsClosed M₂ := (isClosed_closedAnnulus a r₂).preimage continuous_subtype_val
  have hM_cov : M₁ ∪ M₂ = univ := by
    ext z; simp only [mem_union, mem_preimage, mem_univ, iff_true, M₁, M₂, A₂, mem_closedAnnulus]
    rcases le_total ‖(z : ℂ)‖ a with h | h
    · exact Or.inl ⟨(mem_closedAnnulus.mp z.2).1, h⟩
    · exact Or.inr ⟨h, (mem_closedAnnulus.mp z.2).2⟩
  let gM₂ : M₂ ≃ₜ M₂ :=
    ((subtypePreimageHomeo' fun _ h ↦ mem_closedAnnulus.mpr
      ⟨h1a.le.trans (mem_closedAnnulus.mp h).1, (mem_closedAnnulus.mp h).2⟩).trans Ψ₂).trans
      (subtypePreimageHomeo' fun _ h ↦ mem_closedAnnulus.mpr
        ⟨h1a.le.trans (mem_closedAnnulus.mp h).1, (mem_closedAnnulus.mp h).2⟩).symm
  have hΨ₂_fix_a : ∀ z : A₂, ‖(z : ℂ)‖ = a → (Ψ₂ z : ℂ) = z.1 := fun z hza ↦
    (hΨ₂_L z (mem_closedAnnulus.mpr ⟨hza.ge, hza.le.trans hab.le⟩)).trans
      (hΦ₂'_fix z.1 (mem_sphere_zero_iff_norm.mpr hza))
  have hM_fwd : ∀ (x : A) (hx₁ : x ∈ M₁) (hx₂ : x ∈ M₂),
      (Homeomorph.refl M₁ ⟨x, hx₁⟩ : A) = (gM₂ ⟨x, hx₂⟩ : A) := fun x hx₁ hx₂ ↦
    Subtype.ext (hΨ₂_fix_a ⟨x.1, hx₂⟩
      (le_antisymm (mem_closedAnnulus.mp hx₁).2 (mem_closedAnnulus.mp hx₂).1)).symm
  have hM_bwd : ∀ (y : A) (hy₁ : y ∈ M₁) (hy₂ : y ∈ M₂),
      ((Homeomorph.refl M₁).symm ⟨y, hy₁⟩ : A) = (gM₂.symm ⟨y, hy₂⟩ : A) := fun y hy₁ hy₂ ↦ by
    have hya : ‖(y : ℂ)‖ = a :=
      le_antisymm (mem_closedAnnulus.mp hy₁).2 (mem_closedAnnulus.mp hy₂).1
    have h1 : gM₂ ⟨y, hy₂⟩ = ⟨y, hy₂⟩ := Subtype.ext (Subtype.ext (hΨ₂_fix_a ⟨y.1, hy₂⟩ hya))
    exact congrArg (Subtype.val : M₂ → A) (gM₂.symm_apply_eq.mpr h1.symm).symm
  let Ψ : A ≃ₜ A := Homeomorph.glueClosedUnion hM₁_cl hM₂_cl hM_cov hM₁_cl hM₂_cl hM_cov
    (Homeomorph.refl M₁) gM₂ hM_fwd hM_bwd
  have hΨ_M1 : ∀ (z : A) (hz : z ∈ M₁), (Ψ z : ℂ) = z.1 := fun z hz ↦
    congrArg (Subtype.val : A → ℂ)
      (Homeomorph.glueClosedUnion_apply_left hM₁_cl hM₂_cl hM_cov hM₁_cl hM₂_cl hM_cov
        (Homeomorph.refl M₁) gM₂ hM_fwd hM_bwd hz)
  have hΨ_M2 : ∀ (z : A) (hz : z ∈ M₂), (Ψ z : ℂ) = (Ψ₂ ⟨z.1, hz⟩ : ℂ) := fun z hz ↦
    congrArg (Subtype.val : A → ℂ)
      (Homeomorph.glueClosedUnion_apply_right hM₁_cl hM₂_cl hM_cov hM₁_cl hM₂_cl hM_cov
        (Homeomorph.refl M₁) gM₂ hM_fwd hM_bwd hz)
  refine ⟨Ψ,
    fun z hz1 ↦ hΨ_M1 z (mem_closedAnnulus.mpr ⟨hz1.ge, hz1.le.trans h1a.le⟩),
    fun z hza ↦ hΨ_M1 z (mem_closedAnnulus.mpr ⟨h1a.le.trans hza.ge, hza.le⟩),
    fun z hz2 ↦ ?_, ?_⟩
  · obtain ⟨u, huS, huEq⟩ : z.1 ∈ Φ₃' '' sphere 0 r₂ :=
      hΦ₃'_2.symm ▸ mem_sphere_zero_iff_norm.mpr hz2
    have hun := mem_sphere_zero_iff_norm.mp huS
    have huA : u ∈ A := mem_closedAnnulus.mpr ⟨(h1a.trans (hab.trans hb2)).le.trans hun.ge, hun.le⟩
    have huM₂ : (⟨u, huA⟩ : A) ∈ M₂ := mem_closedAnnulus.mpr
      ⟨(hab.trans hb2).le.trans hun.ge, hun.le⟩
    have huL₂ : (⟨u, huM₂⟩ : A₂) ∈ L₂ := mem_closedAnnulus.mpr ⟨hb2.le.trans hun.ge, hun.le⟩
    have hΨu : Ψ ⟨u, huA⟩ = z := Subtype.ext <|
      (hΨ_M2 ⟨u, huA⟩ huM₂).trans ((hΨ₂_R ⟨u, huM₂⟩ huL₂).trans huEq)
    have hinv : Ψ.symm z = ⟨u, huA⟩ := Ψ.symm_apply_eq.mpr hΨu.symm
    rw [hinv]; exact hun
  · ext w; constructor
    · rintro ⟨z, hzb, rfl⟩; dsimp only
      have hzM₂ : z ∈ M₂ := mem_closedAnnulus.mpr ⟨hab.le.trans hzb.ge, hzb.le.trans hb2.le⟩
      have hzL₁ : (⟨z.1, hzM₂⟩ : A₂) ∈ L₁ := mem_closedAnnulus.mpr ⟨hab.le.trans hzb.ge, hzb.le⟩
      rw [hΨ_M2 z hzM₂, hΨ₂_L ⟨z.1, hzM₂⟩ hzL₁]
      exact hΦ₂'_b ▸ mem_image_of_mem Φ₂' (mem_sphere_zero_iff_norm.mpr hzb)
    · intro hw
      obtain ⟨u, huS, huEq⟩ : w ∈ Φ₂' '' sphere 0 b := hΦ₂'_b.symm ▸ hw
      have hun := mem_sphere_zero_iff_norm.mp huS
      have huA : u ∈ A := mem_closedAnnulus.mpr
        ⟨(h1a.trans hab).le.trans hun.ge, hun.le.trans hb2.le⟩
      have huM₂ : (⟨u, huA⟩ : A) ∈ M₂ := mem_closedAnnulus.mpr
        ⟨hab.le.trans hun.ge, hun.le.trans hb2.le⟩
      have huL₁ : (⟨u, huM₂⟩ : A₂) ∈ L₁ := mem_closedAnnulus.mpr ⟨hab.le.trans hun.ge, hun.le⟩
      exact ⟨⟨u, huA⟩, hun, (hΨ_M2 ⟨u, huA⟩ huM₂).trans ((hΨ₂_L ⟨u, huM₂⟩ huL₁).trans huEq)⟩

private lemma ambientIsotopy_preserves_closedAnnulus {r₁ r₂ : ℝ} (R : AmbientIsotopy ℂ)
    (hR_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R.toContinuousMap (t, z) = z)
    (t : I) {z : ℂ} (hz : z ∈ closedAnnulus r₁ r₂) :
    R.toContinuousMap (t, z) ∈ closedAnnulus r₁ r₂ := by
  have hRsymm_fix : ∀ w : ℂ, ‖w‖ ≤ r₁ ∨ r₂ ≤ ‖w‖ → R.symm.toContinuousMap (t, w) = w :=
    fun w hw ↦ by
      have h := hR_fix t w hw
      have h1 := congrArg (fun u ↦ R.symm.toContinuousMap (t, u)) h
      rw [R.symm_apply_apply_slice] at h1; exact h1.symm
  by_cases hbd : ‖z‖ = r₁ ∨ ‖z‖ = r₂
  · rw [hR_fix t z (hbd.imp le_of_eq ge_of_eq)]; exact hz
  · by_contra hnot
    have hout : ‖R.toContinuousMap (t, z)‖ < r₁ ∨ r₂ < ‖R.toContinuousMap (t, z)‖ := by
      rw [mem_closedAnnulus] at hnot; push Not at hnot
      rcases lt_or_ge ‖R.toContinuousMap (t, z)‖ r₁ with h | h
      · exact Or.inl h
      · exact Or.inr (hnot h)
    have h1 := hRsymm_fix (R.toContinuousMap (t, z)) (hout.imp le_of_lt le_of_lt)
    rw [R.symm_apply_apply_slice] at h1; rw [← h1] at hout
    rcases hout with h | h <;> linarith [(mem_closedAnnulus.mp hz).1, (mem_closedAnnulus.mp hz).2]

private def conjAnnulusFun {r₁ r₂ : ℝ} (Ψ : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂)
    (R : AmbientIsotopy ℂ)
    (hR_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R.toContinuousMap (t, z) = z)
    (p : I × ℂ) : ℂ :=
  @dite _ (p.2 ∈ closedAnnulus r₁ r₂) (Classical.propDecidable _)
    (fun hz ↦ (Ψ ⟨R.toContinuousMap (p.1, (Ψ.symm ⟨p.2, hz⟩ : ℂ)),
      ambientIsotopy_preserves_closedAnnulus R hR_fix p.1 (Ψ.symm ⟨p.2, hz⟩).2⟩ : ℂ))
    (fun _ ↦ p.2)

private lemma conjAnnulusFun_of_mem {r₁ r₂ : ℝ} (Ψ : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂)
    (R : AmbientIsotopy ℂ)
    (hR_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R.toContinuousMap (t, z) = z)
    (t : I) {z : ℂ} (hz : z ∈ closedAnnulus r₁ r₂) :
    conjAnnulusFun Ψ R hR_fix (t, z) =
      (Ψ ⟨R.toContinuousMap (t, (Ψ.symm ⟨z, hz⟩ : ℂ)),
        ambientIsotopy_preserves_closedAnnulus R hR_fix t (Ψ.symm ⟨z, hz⟩).2⟩ : ℂ) := by
  dsimp only [conjAnnulusFun]; simp [hz]

private lemma conjAnnulusFun_of_not_mem {r₁ r₂ : ℝ} (Ψ : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂)
    (R : AmbientIsotopy ℂ)
    (hR_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R.toContinuousMap (t, z) = z)
    (t : I) {z : ℂ} (hz : z ∉ closedAnnulus r₁ r₂) :
    conjAnnulusFun Ψ R hR_fix (t, z) = z := by
  dsimp only [conjAnnulusFun]; simp [hz]

private lemma conjAnnulusFun_fix {r₁ r₂ : ℝ} (Ψ : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂)
    (hΨsymm_bd : ∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₁ ∨ ‖(z : ℂ)‖ = r₂ →
      ‖(Ψ.symm z : ℂ)‖ = r₁ ∨ ‖(Ψ.symm z : ℂ)‖ = r₂)
    (R : AmbientIsotopy ℂ)
    (hR_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R.toContinuousMap (t, z) = z)
    (t : I) {z : ℂ} (hzout : ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖) :
    conjAnnulusFun Ψ R hR_fix (t, z) = z := by
  by_cases hzA : z ∈ closedAnnulus r₁ r₂
  · rw [conjAnnulusFun_of_mem Ψ R hR_fix t hzA]
    have hbd : ‖z‖ = r₁ ∨ ‖z‖ = r₂ := by
      rcases hzout with h1 | h2
      · exact Or.inl (le_antisymm h1 (mem_closedAnnulus.mp hzA).1)
      · exact Or.inr (le_antisymm (mem_closedAnnulus.mp hzA).2 h2)
    have hfix := hR_fix t (Ψ.symm ⟨z, hzA⟩ : ℂ) ((hΨsymm_bd ⟨z, hzA⟩ hbd).imp le_of_eq ge_of_eq)
    have heq : (⟨R.toContinuousMap (t, (Ψ.symm ⟨z, hzA⟩ : ℂ)),
        ambientIsotopy_preserves_closedAnnulus R hR_fix t (Ψ.symm ⟨z, hzA⟩).2⟩ :
        closedAnnulus r₁ r₂) = Ψ.symm ⟨z, hzA⟩ := Subtype.ext hfix
    rw [heq]; exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨z, hzA⟩)
  · exact conjAnnulusFun_of_not_mem Ψ R hR_fix t hzA

private lemma continuous_conjAnnulusFun {r₁ r₂ : ℝ} (Ψ : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂)
    (hΨsymm_bd : ∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₁ ∨ ‖(z : ℂ)‖ = r₂ →
      ‖(Ψ.symm z : ℂ)‖ = r₁ ∨ ‖(Ψ.symm z : ℂ)‖ = r₂)
    (R : AmbientIsotopy ℂ)
    (hR_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R.toContinuousMap (t, z) = z) :
    Continuous (conjAnnulusFun Ψ R hR_fix) := by
  let S₁ : Set (I × ℂ) := univ ×ˢ closedAnnulus r₁ r₂
  let S₂ : Set (I × ℂ) := univ ×ˢ {z : ℂ | ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖}
  have hS₁_cl : IsClosed S₁ := isClosed_univ.prod (isClosed_closedAnnulus r₁ r₂)
  have hS₂_cl : IsClosed S₂ := isClosed_univ.prod
    ((isClosed_le continuous_norm continuous_const).union
      (isClosed_le continuous_const continuous_norm))
  have hcov : S₁ ∪ S₂ = univ := by
    ext ⟨t, z⟩; simp only [mem_union, mem_prod, mem_univ, true_and, mem_closedAnnulus,
      mem_ofPred_eq, iff_true, S₁, S₂]
    rcases le_total ‖z‖ r₁ with h1 | h1
    · exact Or.inr (Or.inl h1)
    · rcases le_total ‖z‖ r₂ with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr h2)
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_
    (continuous_snd.continuousOn.congr fun p hp ↦ conjAnnulusFun_fix Ψ hΨsymm_bd R hR_fix p.1 hp.2)
    hS₁_cl hS₂_cl
  rw [continuousOn_iff_continuous_domRestrict]
  have hsub : Continuous (fun q : S₁ ↦
      (Ψ ⟨R.toContinuousMap (q.1.1, (Ψ.symm ⟨q.1.2, q.2.2⟩ : ℂ)),
        ambientIsotopy_preserves_closedAnnulus R hR_fix q.1.1
          (Ψ.symm ⟨q.1.2, q.2.2⟩).2⟩ : ℂ)) :=
    continuous_subtype_val.comp (Ψ.continuous.comp ((R.toContinuousMap.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (Ψ.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q : S₁ ↦ q.2.2)))))
      |>.subtype_mk fun q : S₁ ↦
        ambientIsotopy_preserves_closedAnnulus R hR_fix q.1.1 (Ψ.symm ⟨q.1.2, q.2.2⟩).2))
  exact hsub.congr fun q ↦ (conjAnnulusFun_of_mem Ψ R hR_fix q.1.1 q.2.2).symm

private def conjugateAnnulusIsotopy {r₁ r₂ : ℝ} (Ψ : closedAnnulus r₁ r₂ ≃ₜ closedAnnulus r₁ r₂)
    (hΨsymm_bd : ∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₁ ∨ ‖(z : ℂ)‖ = r₂ →
      ‖(Ψ.symm z : ℂ)‖ = r₁ ∨ ‖(Ψ.symm z : ℂ)‖ = r₂)
    (R : AmbientIsotopy ℂ)
    (hR_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R.toContinuousMap (t, z) = z) :
    AmbientIsotopy ℂ := by
  have hRsymm_fix : ∀ (t : I) (w : ℂ), ‖w‖ ≤ r₁ ∨ r₂ ≤ ‖w‖ → R.symm.toContinuousMap (t, w) = w :=
    fun t w hw ↦ by
      have h := hR_fix t w hw
      have h1 := congrArg (fun u ↦ R.symm.toContinuousMap (t, u)) h
      rw [R.symm_apply_apply_slice] at h1; exact h1.symm
  let F := conjAnnulusFun Ψ R hR_fix
  let G := conjAnnulusFun Ψ R.symm hRsymm_fix
  have hF_cont : Continuous F := continuous_conjAnnulusFun Ψ hΨsymm_bd R hR_fix
  have hG_cont : Continuous G := continuous_conjAnnulusFun Ψ hΨsymm_bd R.symm hRsymm_fix
  let tot : (I × ℂ) ≃ₜ (I × ℂ) :=
    { toFun := fun p ↦ (p.1, F p)
      invFun := fun p ↦ (p.1, G p)
      left_inv := fun ⟨t, z⟩ ↦ Prod.ext rfl <| by
        change conjAnnulusFun Ψ R.symm hRsymm_fix (t, conjAnnulusFun Ψ R hR_fix (t, z)) = z
        by_cases hz : z ∈ closedAnnulus r₁ r₂
        · have hFz_eq := conjAnnulusFun_of_mem Ψ R hR_fix t hz
          have hFz : conjAnnulusFun Ψ R hR_fix (t, z) ∈ closedAnnulus r₁ r₂ := hFz_eq ▸ (Ψ _).2
          rw [conjAnnulusFun_of_mem Ψ R.symm hRsymm_fix t hFz]
          have h1 : (⟨conjAnnulusFun Ψ R hR_fix (t, z), hFz⟩ : closedAnnulus r₁ r₂) =
              Ψ ⟨R.toContinuousMap (t, (Ψ.symm ⟨z, hz⟩ : ℂ)),
                ambientIsotopy_preserves_closedAnnulus R hR_fix t (Ψ.symm ⟨z, hz⟩).2⟩ :=
            Subtype.ext hFz_eq
          rw [h1, Ψ.symm_apply_apply]
          exact (congrArg (Subtype.val : closedAnnulus r₁ r₂ → ℂ)
            (congrArg Ψ (Subtype.ext (R.symm_apply_apply_slice t (Ψ.symm ⟨z, hz⟩ : ℂ))))).trans
            (congrArg Subtype.val (Ψ.apply_symm_apply ⟨z, hz⟩))
        · rw [conjAnnulusFun_of_not_mem Ψ R hR_fix t hz]
          exact conjAnnulusFun_of_not_mem Ψ R.symm hRsymm_fix t hz
      right_inv := fun ⟨t, z⟩ ↦ Prod.ext rfl <| by
        change conjAnnulusFun Ψ R hR_fix (t, conjAnnulusFun Ψ R.symm hRsymm_fix (t, z)) = z
        by_cases hz : z ∈ closedAnnulus r₁ r₂
        · have hGz_eq := conjAnnulusFun_of_mem Ψ R.symm hRsymm_fix t hz
          have hGz : conjAnnulusFun Ψ R.symm hRsymm_fix (t, z) ∈ closedAnnulus r₁ r₂ :=
            hGz_eq ▸ (Ψ _).2
          rw [conjAnnulusFun_of_mem Ψ R hR_fix t hGz]
          have h1 : (⟨conjAnnulusFun Ψ R.symm hRsymm_fix (t, z), hGz⟩ : closedAnnulus r₁ r₂) =
              Ψ ⟨R.symm.toContinuousMap (t, (Ψ.symm ⟨z, hz⟩ : ℂ)),
                ambientIsotopy_preserves_closedAnnulus R.symm hRsymm_fix t (Ψ.symm ⟨z, hz⟩).2⟩ :=
            Subtype.ext hGz_eq
          rw [h1, Ψ.symm_apply_apply]
          exact (congrArg (Subtype.val : closedAnnulus r₁ r₂ → ℂ)
            (congrArg Ψ (Subtype.ext (R.apply_symm_apply_slice t (Ψ.symm ⟨z, hz⟩ : ℂ))))).trans
            (congrArg Subtype.val (Ψ.apply_symm_apply ⟨z, hz⟩))
        · rw [conjAnnulusFun_of_not_mem Ψ R.symm hRsymm_fix t hz]
          exact conjAnnulusFun_of_not_mem Ψ R hR_fix t hz
      continuous_toFun := continuous_fst.prodMk hF_cont
      continuous_invFun := continuous_fst.prodMk hG_cont }
  exact
    { toContinuousMap := ⟨F, hF_cont⟩
      isHomeomorph_total' := tot.isHomeomorph
      map_zero_left' := fun z ↦ by
        change conjAnnulusFun Ψ R hR_fix (0, z) = z
        by_cases hz : z ∈ closedAnnulus r₁ r₂
        · rw [conjAnnulusFun_of_mem Ψ R hR_fix 0 hz]
          have h2 : (⟨R.toContinuousMap (0, (Ψ.symm ⟨z, hz⟩ : ℂ)),
              ambientIsotopy_preserves_closedAnnulus R hR_fix 0 (Ψ.symm ⟨z, hz⟩).2⟩ :
              closedAnnulus r₁ r₂) = Ψ.symm ⟨z, hz⟩ := Subtype.ext (R.map_zero_left _)
          rw [h2]; exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨z, hz⟩)
        · exact conjAnnulusFun_of_not_mem Ψ R hR_fix 0 hz }

/-- **Supported Annular Ambient Isotopy Theorem (`ℂ`)**: Given `0 < r₁ < r₀ < r₂` and any Jordan
curve `C ⊆ openAnnulus r₁ r₂` enclosing `0` (`0 ∈ jordanInside C`), there is an ambient isotopy
`H : AmbientIsotopy ℂ` fixing `{z | ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖}` pointwise at every time `t ∈ I` such
that `H.finalHomeomorph '' sphere 0 r₀ = C`. -/
theorem exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus
    {r₁ r₂ r₀ : ℝ} (hr₁ : 0 < r₁) (h10 : r₁ < r₀) (h02 : r₀ < r₂)
    {C : Set ℂ} (hC : IsJordanCurve C)
    (hC_sub : C ⊆ {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂})
    (h0_in : (0 : ℂ) ∈ jordanInside C) :
    ∃ H : AmbientIsotopy ℂ,
      (∀ t : I, ∀ z : ℂ, ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → H.toContinuousMap (t, z) = z) ∧
      H.finalHomeomorph '' sphere 0 r₀ = C := by
  obtain ⟨z₀, hz₀C, hz₀_min⟩ := hC.isCompact.exists_isMinOn hC.nonempty continuous_norm.continuousOn
  have hr₁_lt : r₁ < ‖z₀‖ := (hC_sub hz₀C).1
  set r_star := (r₁ + min r₀ ‖z₀‖) / 2
  have h1s : r₁ < r_star := by
    have : r₁ < min r₀ ‖z₀‖ := lt_min h10 hr₁_lt; dsimp [r_star]; linarith
  have hs0 : r_star < r₀ := by
    have : min r₀ ‖z₀‖ ≤ r₀ := min_le_left _ _; dsimp [r_star]; linarith
  have hs_lt_C : ∀ z ∈ C, r_star < ‖z‖ := fun z hz ↦ by
    have h1 : min r₀ ‖z₀‖ ≤ ‖z₀‖ := min_le_right _ _
    have h2 : ‖z₀‖ ≤ ‖z‖ := hz₀_min hz; dsimp [r_star]; linarith
  have hs2 : r_star < r₂ := hs0.trans h02
  set b := (r_star + r₂) / 2
  have hsb : r_star < b := by dsimp [b]; linarith
  have hb2 : b < r₂ := by dsimp [b]; linarith
  have hEnc₁ : JordanStrictlyEncloses (sphere 0 r_star) C := by
    rw [jordanStrictlyEncloses_iff]
    have hdisj : closedBall (0 : ℂ) r_star ⊆ Cᶜ := fun z hz hzC ↦ by
      have := mem_closedBall_zero_iff.mp hz; linarith [hs_lt_C z hzC]
    have hD_sub : closedBall (0 : ℂ) r_star ⊆ jordanInside C := by
      rw [← hC.connectedComponentIn_compl_eq_jordanInside h0_in]
      exact (convex_closedBall (0 : ℂ) r_star).isPreconnected.subset_connectedComponentIn
        (mem_closedBall_self (hr₁.trans h1s).le) hdisj
    exact sphere_subset_closedBall.trans hD_sub
  have hEnc₂ : JordanStrictlyEncloses C (sphere 0 r₂) := by
    rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (hr₁.trans (h10.trans h02)).le]
    intro z hz; exact mem_ball_zero_iff.mpr (hC_sub hz).2
  obtain ⟨Ψ, hΨ_r1, hΨ_s, hΨ_r2, hΨ_b⟩ :=
    exists_homeomorph_closedAnnulus_sphere_eq hr₁ h1s hsb hb2 hC hEnc₁ hEnc₂
  have hΨsymm_bd : ∀ z : closedAnnulus r₁ r₂, ‖(z : ℂ)‖ = r₁ ∨ ‖(z : ℂ)‖ = r₂ →
      ‖(Ψ.symm z : ℂ)‖ = r₁ ∨ ‖(Ψ.symm z : ℂ)‖ = r₂ := fun z hz ↦ by
    rcases hz with h1 | h2
    · left
      have hinv : Ψ.symm z = z := Ψ.symm_apply_eq.mpr (Subtype.ext (hΨ_r1 z h1)).symm
      rw [hinv, h1]
    · exact Or.inr (hΨ_r2 z h2)
  let H₁ : AmbientIsotopy ℂ := radialBumpIsotopy hr₁ h10 h02 h1s hs2
  let R₂ : AmbientIsotopy ℂ := radialBumpIsotopy hr₁ h1s hs2 (h1s.trans hsb) hb2
  have hR₂_fix : ∀ (t : I) (z : ℂ), ‖z‖ ≤ r₁ ∨ r₂ ≤ ‖z‖ → R₂.toContinuousMap (t, z) = z :=
    fun t z hz ↦ radialBumpIsotopy_fix hr₁ h1s hs2 (h1s.trans hsb) hb2 t hz
  let H₂ : AmbientIsotopy ℂ := conjugateAnnulusIsotopy Ψ hΨsymm_bd R₂ hR₂_fix
  refine ⟨H₁.trans H₂, fun t z hz ↦ ?_, ?_⟩
  · rw [AmbientIsotopy.trans_apply, radialBumpIsotopy_fix hr₁ h10 h02 h1s hs2 t hz]
    exact conjAnnulusFun_fix Ψ hΨsymm_bd R₂ hR₂_fix t hz
  · rw [AmbientIsotopy.finalHomeomorph_trans, homeomorph_trans_image',
      radialBumpIsotopy_final_sphere hr₁ h10 h02 h1s hs2, ← hΨ_b]
    ext w; constructor
    · rintro ⟨z, hzS, rfl⟩
      have hzA : z ∈ closedAnnulus r₁ r₂ := mem_closedAnnulus.mpr
        ⟨h1s.le.trans (mem_sphere_zero_iff_norm.mp hzS).ge,
          (mem_sphere_zero_iff_norm.mp hzS).le.trans hs2.le⟩
      have hzfix : Ψ.symm ⟨z, hzA⟩ = ⟨z, hzA⟩ :=
        Ψ.symm_apply_eq.mpr (Subtype.ext (hΨ_s ⟨z, hzA⟩ (mem_sphere_zero_iff_norm.mp hzS)).symm)
      have hR₂_eq : R₂.finalHomeomorph z = R₂.toContinuousMap (1, z) := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      have hH₂ : H₂.finalHomeomorph z =
          (Ψ ⟨R₂.toContinuousMap (1, z),
            ambientIsotopy_preserves_closedAnnulus R₂ hR₂_fix 1 hzA⟩ : ℂ) := by
        rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
        change conjAnnulusFun Ψ R₂ hR₂_fix (1, z) = _
        rw [conjAnnulusFun_of_mem Ψ R₂ hR₂_fix 1 hzA]
        congr 1; apply Subtype.ext; rw [hzfix]
      rw [hH₂]
      have hR₂z : R₂.toContinuousMap (1, z) ∈ sphere 0 b := by
        rw [← hR₂_eq, ← radialBumpIsotopy_final_sphere hr₁ h1s hs2 (h1s.trans hsb) hb2]
        exact mem_image_of_mem _ hzS
      exact ⟨⟨R₂.toContinuousMap (1, z), mem_closedAnnulus.mpr
        ⟨(h1s.trans hsb).le.trans (mem_sphere_zero_iff_norm.mp hR₂z).ge,
          (mem_sphere_zero_iff_norm.mp hR₂z).le.trans hb2.le⟩⟩,
        mem_sphere_zero_iff_norm.mp hR₂z, rfl⟩
    · rintro ⟨u, hub, rfl⟩
      obtain ⟨z, hzS, hzEq⟩ : (u : ℂ) ∈ R₂.finalHomeomorph '' sphere 0 r_star := by
        rw [radialBumpIsotopy_final_sphere hr₁ h1s hs2 (h1s.trans hsb) hb2]
        exact mem_sphere_zero_iff_norm.mpr hub
      have hzA : z ∈ closedAnnulus r₁ r₂ := mem_closedAnnulus.mpr
        ⟨h1s.le.trans (mem_sphere_zero_iff_norm.mp hzS).ge,
          (mem_sphere_zero_iff_norm.mp hzS).le.trans hs2.le⟩
      have hzfix : Ψ.symm ⟨z, hzA⟩ = ⟨z, hzA⟩ :=
        Ψ.symm_apply_eq.mpr (Subtype.ext (hΨ_s ⟨z, hzA⟩ (mem_sphere_zero_iff_norm.mp hzS)).symm)
      have hzEq' : R₂.toContinuousMap (1, z) = (u : ℂ) := by
        rwa [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] at hzEq
      refine ⟨z, hzS, ?_⟩
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      change conjAnnulusFun Ψ R₂ hR₂_fix (1, z) = (Ψ u : ℂ)
      rw [conjAnnulusFun_of_mem Ψ R₂ hR₂_fix 1 hzA]
      exact congrArg (Subtype.val : closedAnnulus r₁ r₂ → ℂ)
        (congrArg Ψ (Subtype.ext (by rw [hzfix]; exact hzEq')))

end AnnularIsotopy

/-! ### Section 2: Cylinder version on `Circle × ℝ` -/

section CylinderVersion

/-- The exponential-polar cylinder map `(u, s) ↦ Real.exp s • (u : ℂ)` from `Circle × ℝ`
into `ℂ`. -/
def cylinderMap (p : Circle × ℝ) : ℂ := Real.exp p.2 • (p.1 : ℂ)

@[simp] theorem norm_cylinderMap (p : Circle × ℝ) : ‖cylinderMap p‖ = Real.exp p.2 := by
  simp [cylinderMap]

@[simp] theorem cylinderMap_ne_zero (p : Circle × ℝ) : cylinderMap p ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_cylinderMap]; exact Real.exp_pos p.2)

/-- Explicit homeomorphism `Circle × ℝ ≃ₜ {z : ℂ | z ≠ 0}` sending
`(u, s) ↦ Real.exp s • (u : ℂ)`. -/
def circleProdRealHomeomorphComplZero : Circle × ℝ ≃ₜ ({z : ℂ | z ≠ 0} : Set ℂ) where
  toFun p := ⟨cylinderMap p, cylinderMap_ne_zero p⟩
  invFun z :=
    (⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), by
      simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
        mem_sphere_zero_iff_norm]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)]⟩,
     Real.log ‖(z : ℂ)‖)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change ‖cylinderMap p‖⁻¹ • cylinderMap p = (p.1 : ℂ)
      rw [norm_cylinderMap, cylinderMap, smul_smul, inv_mul_cancel₀ (Real.exp_pos p.2).ne',
        one_smul]
    · change Real.log ‖cylinderMap p‖ = p.2
      rw [norm_cylinderMap, Real.log_exp]
  right_inv z := Subtype.ext <| by
    change Real.exp (Real.log ‖(z : ℂ)‖) • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = (z : ℂ)
    rw [Real.exp_log (norm_pos_iff.mpr z.2), smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.2), one_smul]
  continuous_toFun :=
    (show Continuous cylinderMap from
      (Real.continuous_exp.comp continuous_snd).smul
        (continuous_subtype_val.comp continuous_fst)).subtype_mk cylinderMap_ne_zero
  continuous_invFun :=
    (((continuous_norm.comp continuous_subtype_val).inv₀
      (fun z ↦ norm_ne_zero_iff.mpr z.2)).smul continuous_subtype_val).subtype_mk (fun z ↦ by
        simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
          mem_sphere_zero_iff_norm]
        change ‖‖(z : ℂ)‖⁻¹ • (z : ℂ)‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)])
      |>.prodMk ((continuous_norm.comp continuous_subtype_val).log
        fun z ↦ norm_ne_zero_iff.mpr z.2)

@[simp] theorem coe_circleProdRealHomeomorphComplZero (p : Circle × ℝ) :
    (circleProdRealHomeomorphComplZero p : ℂ) = cylinderMap p := by
  rfl

private lemma isJordanCurve_image_cylinderMap {C : Set (Circle × ℝ)} (hC : IsJordanCurve C) :
    IsJordanCurve (cylinderMap '' C) := by
  let e := circleProdRealHomeomorphComplZero
  obtain ⟨f⟩ := isJordanCurve_iff.mp hC
  rw [isJordanCurve_iff]
  have hne : ∀ z : cylinderMap '' C, (z : ℂ) ≠ 0 := fun z ↦ by
    obtain ⟨p, -, hp⟩ := z.2; rw [← hp]; exact cylinderMap_ne_zero p
  let g : C ≃ₜ (cylinderMap '' C) :=
    { toFun := fun p ↦ ⟨cylinderMap p.1, mem_image_of_mem _ p.2⟩
      invFun := fun z ↦ ⟨e.symm ⟨z.1, hne z⟩, by
        obtain ⟨p, hp, hpeq⟩ := z.2
        have h1 : (⟨z.1, hne z⟩ : {w : ℂ | w ≠ 0}) = e p := Subtype.ext hpeq.symm
        rw [h1, e.symm_apply_apply]; exact hp⟩
      left_inv := fun p ↦ Subtype.ext <| by
        have h1 : (⟨cylinderMap p.1, hne ⟨cylinderMap p.1, mem_image_of_mem _ p.2⟩⟩ :
            {w : ℂ | w ≠ 0}) = e p.1 := Subtype.ext rfl
        change e.symm ⟨cylinderMap p.1, _⟩ = p.1
        rw [h1, e.symm_apply_apply]
      right_inv := fun z ↦ Subtype.ext <| by
        change cylinderMap (e.symm ⟨z.1, hne z⟩) = z.1
        rw [← coe_circleProdRealHomeomorphComplZero]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨z.1, hne z⟩)
      continuous_toFun :=
        (show Continuous fun p : C ↦ cylinderMap p.1 from
          continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk
          fun p ↦ mem_image_of_mem _ p.2
      continuous_invFun := (e.symm.continuous.comp
        (continuous_subtype_val.subtype_mk hne)).subtype_mk fun z ↦ by
          obtain ⟨p, hp, hpeq⟩ := z.2
          have h1 : (⟨z.1, hne z⟩ : {w : ℂ | w ≠ 0}) = e p := Subtype.ext hpeq.symm
          change e.symm ⟨z.1, hne z⟩ ∈ C; rw [h1, e.symm_apply_apply]; exact hp }
  exact ⟨g.symm.trans f⟩

/-- **Supported Annular Ambient Isotopy Theorem (`Circle × ℝ`)**: Given `a < s₀ < b` and a Jordan
curve `C ⊆ Circle × (a, b)` whose image `cylinderMap '' C` encloses `0`, there is an ambient
isotopy `H : AmbientIsotopy (Circle × ℝ)` fixing `Circle × ((-∞, a] ∪ [b, ∞))` pointwise at every
time `t ∈ I` such that `H.finalHomeomorph '' (univ ×ˢ {s₀}) = C`. -/
theorem exists_ambientIsotopy_circleProdReal_eq_of_subset_Ioo
    {a b s₀ : ℝ} (ha0 : a < s₀) (h0b : s₀ < b)
    {C : Set (Circle × ℝ)} (hC : IsJordanCurve C)
    (hC_sub : C ⊆ univ ×ˢ Ioo a b)
    (h0_in : (0 : ℂ) ∈ jordanInside (cylinderMap '' C)) :
    ∃ H : AmbientIsotopy (Circle × ℝ),
      (∀ t : I, ∀ p : Circle × ℝ, p.2 ≤ a ∨ b ≤ p.2 → H.toContinuousMap (t, p) = p) ∧
      H.finalHomeomorph '' (univ ×ˢ {s₀}) = C := by
  let e := circleProdRealHomeomorphComplZero
  have hC'_J : IsJordanCurve (cylinderMap '' C) := isJordanCurve_image_cylinderMap hC
  have hC'_sub : cylinderMap '' C ⊆ {z : ℂ | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨by rw [norm_cylinderMap]; exact Real.exp_lt_exp.mpr (hC_sub hp).2.1,
      by rw [norm_cylinderMap]; exact Real.exp_lt_exp.mpr (hC_sub hp).2.2⟩
  obtain ⟨Hℂ, hHℂ_fix, hHℂ_fin⟩ := exists_ambientIsotopy_complex_sphere_eq_of_subset_openAnnulus
    (Real.exp_pos a) (Real.exp_lt_exp.mpr ha0) (Real.exp_lt_exp.mpr h0b) hC'_J hC'_sub h0_in
  have hHℂ_zero : ∀ t : I, Hℂ.toContinuousMap (t, 0) = 0 := fun t ↦
    hHℂ_fix t 0 (Or.inl (by rw [norm_zero]; exact (Real.exp_pos a).le))
  have hHℂ_ne : ∀ (t : I) (z : ℂ), z ≠ 0 → Hℂ.toContinuousMap (t, z) ≠ 0 := fun t z hz h0 ↦
    hz ((Hℂ.isHomeomorph_apply t).injective (h0.trans (hHℂ_zero t).symm))
  have hHℂ_symm_ne : ∀ (t : I) (z : ℂ), z ≠ 0 → Hℂ.symm.toContinuousMap (t, z) ≠ 0 :=
    fun t z hz h0 ↦ by
      have h1 := congrArg (fun u ↦ Hℂ.toContinuousMap (t, u)) h0
      rw [Hℂ.apply_symm_apply_slice, hHℂ_zero] at h1; exact hz h1
  let F : I × (Circle × ℝ) → Circle × ℝ := fun q ↦
    e.symm ⟨Hℂ.toContinuousMap (q.1, cylinderMap q.2), hHℂ_ne q.1 _ (cylinderMap_ne_zero q.2)⟩
  let G : I × (Circle × ℝ) → Circle × ℝ := fun q ↦
    e.symm ⟨Hℂ.symm.toContinuousMap (q.1, cylinderMap q.2),
      hHℂ_symm_ne q.1 _ (cylinderMap_ne_zero q.2)⟩
  have hF_cont : Continuous F :=
    e.symm.continuous.comp ((Hℂ.toContinuousMap.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (e.continuous.comp continuous_snd))))
      |>.subtype_mk fun q ↦ hHℂ_ne q.1 _ (cylinderMap_ne_zero q.2))
  have hG_cont : Continuous G :=
    e.symm.continuous.comp ((Hℂ.symm.toContinuousMap.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (e.continuous.comp continuous_snd))))
      |>.subtype_mk fun q ↦ hHℂ_symm_ne q.1 _ (cylinderMap_ne_zero q.2))
  let tot : (I × (Circle × ℝ)) ≃ₜ (I × (Circle × ℝ)) :=
    { toFun := fun q ↦ (q.1, F q)
      invFun := fun q ↦ (q.1, G q)
      left_inv := fun ⟨t, p⟩ ↦ Prod.ext rfl <| by
        dsimp only [G, F]
        have h1 : cylinderMap (e.symm ⟨Hℂ.toContinuousMap (t, cylinderMap p),
            hHℂ_ne t _ (cylinderMap_ne_zero p)⟩) = Hℂ.toContinuousMap (t, cylinderMap p) := by
          rw [← coe_circleProdRealHomeomorphComplZero]
          exact congrArg Subtype.val (e.apply_symm_apply _)
        have h2 : (⟨Hℂ.symm.toContinuousMap (t, cylinderMap (e.symm ⟨Hℂ.toContinuousMap
            (t, cylinderMap p), hHℂ_ne t _ (cylinderMap_ne_zero p)⟩)),
            hHℂ_symm_ne t _ (cylinderMap_ne_zero _)⟩ : {z : ℂ | z ≠ 0}) = e p :=
          Subtype.ext (show Hℂ.symm.toContinuousMap (t, cylinderMap (e.symm _)) = cylinderMap p by
            rw [h1, Hℂ.symm_apply_apply_slice])
        rw [h2, e.symm_apply_apply]
      right_inv := fun ⟨t, p⟩ ↦ Prod.ext rfl <| by
        dsimp only [F, G]
        have h1 : cylinderMap (e.symm ⟨Hℂ.symm.toContinuousMap (t, cylinderMap p),
            hHℂ_symm_ne t _ (cylinderMap_ne_zero p)⟩) =
            Hℂ.symm.toContinuousMap (t, cylinderMap p) := by
          rw [← coe_circleProdRealHomeomorphComplZero]
          exact congrArg Subtype.val (e.apply_symm_apply _)
        have h2 : (⟨Hℂ.toContinuousMap (t, cylinderMap (e.symm ⟨Hℂ.symm.toContinuousMap
            (t, cylinderMap p), hHℂ_symm_ne t _ (cylinderMap_ne_zero p)⟩)),
            hHℂ_ne t _ (cylinderMap_ne_zero _)⟩ : {z : ℂ | z ≠ 0}) = e p :=
          Subtype.ext (show Hℂ.toContinuousMap (t, cylinderMap (e.symm _)) = cylinderMap p by
            rw [h1, Hℂ.apply_symm_apply_slice])
        rw [h2, e.symm_apply_apply]
      continuous_toFun := continuous_fst.prodMk hF_cont
      continuous_invFun := continuous_fst.prodMk hG_cont }
  let H : AmbientIsotopy (Circle × ℝ) :=
    { toContinuousMap := ⟨F, hF_cont⟩
      isHomeomorph_total' := tot.isHomeomorph
      map_zero_left' := fun p ↦ by
        dsimp only [F]
        have h1 : (⟨Hℂ.toContinuousMap (0, cylinderMap p),
            hHℂ_ne 0 _ (cylinderMap_ne_zero p)⟩ : {z : ℂ | z ≠ 0}) = e p :=
          Subtype.ext (Hℂ.map_zero_left _)
        rw [h1, e.symm_apply_apply] }
  refine ⟨H, fun t p hp ↦ ?_, ?_⟩
  · change F (t, p) = p; dsimp only [F]
    have hnorm : ‖cylinderMap p‖ ≤ Real.exp a ∨ Real.exp b ≤ ‖cylinderMap p‖ := by
      rw [norm_cylinderMap]
      exact hp.imp Real.exp_le_exp.mpr Real.exp_le_exp.mpr
    have h1 : (⟨Hℂ.toContinuousMap (t, cylinderMap p),
        hHℂ_ne t _ (cylinderMap_ne_zero p)⟩ : {z : ℂ | z ≠ 0}) = e p :=
      Subtype.ext (hHℂ_fix t _ hnorm)
    rw [h1, e.symm_apply_apply]
  · have hcyl_eq : cylinderMap '' (univ ×ˢ ({s₀} : Set ℝ)) = sphere 0 (Real.exp s₀) := by
      ext z; constructor
      · rintro ⟨p, ⟨-, rfl⟩, rfl⟩; rw [mem_sphere_zero_iff_norm, norm_cylinderMap]
      · intro hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp
          (by rw [mem_sphere_zero_iff_norm.mp hz]; exact Real.exp_pos s₀)
        refine ⟨e.symm ⟨z, hz0⟩, ⟨mem_univ _, ?_⟩, ?_⟩
        · change Real.log ‖z‖ = s₀
          rw [mem_sphere_zero_iff_norm.mp hz, Real.log_exp]
        · rw [← coe_circleProdRealHomeomorphComplZero]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz0⟩)
    have hF1 : ∀ p : Circle × ℝ, cylinderMap (H.finalHomeomorph p) =
        Hℂ.finalHomeomorph (cylinderMap p) := fun p ↦ by
      rw [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply]
      change cylinderMap (F (1, p)) = Hℂ.toContinuousMap (1, cylinderMap p)
      dsimp only [F]; rw [← coe_circleProdRealHomeomorphComplZero]
      exact congrArg Subtype.val (e.apply_symm_apply _)
    have hcyl_inj : Injective cylinderMap := fun p q h ↦ e.injective (Subtype.ext h)
    apply hcyl_inj.image_injective
    rw [← image_comp, show cylinderMap ∘ H.finalHomeomorph = Hℂ.finalHomeomorph ∘ cylinderMap from
      funext hF1, image_comp, hcyl_eq, hHℂ_fin]

private lemma isPathConnected_compl_closedBall_sdiff_singleton (p : ℂ) :
    IsPathConnected ((closedBall (0 : ℂ) 1)ᶜ \ {p}) := by
  set R := ‖p‖ + 2
  have hR1 : 1 < R := by dsimp [R]; linarith [norm_nonneg p]
  have hRp : ‖p‖ < R := by dsimp [R]; linarith
  have hbase_mem : ((R : ℝ) : ℂ) ∈ (closedBall (0 : ℂ) 1)ᶜ \ {p} :=
    ⟨by rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_of_nonneg (by positivity)]
        linarith,
      fun h ↦ by
        have := congrArg norm h
        rw [Complex.norm_of_nonneg (by positivity)] at this; linarith⟩
  have hS_sub : sphere (0 : ℂ) R ⊆ (closedBall (0 : ℂ) 1)ᶜ \ {p} := fun w hw ↦ by
    have hwn := mem_sphere_zero_iff_norm.mp hw
    exact ⟨by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith,
      fun h ↦ by rw [h] at hwn; linarith⟩
  have hjoin_S : ∀ w ∈ sphere (0 : ℂ) R,
      JoinedIn ((closedBall (0 : ℂ) 1)ᶜ \ {p}) ((R : ℝ) : ℂ) w := fun w hw ↦ by
    have hwn := mem_sphere_zero_iff_norm.mp hw
    let θ : ℝ := Complex.arg w
    refine ⟨{
      toFun := fun t ↦ ((R : ℝ) : ℂ) * Complex.exp ((θ * (t : ℝ) : ℝ) * Complex.I)
      continuous_toFun := continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul
          continuous_const))
      source' := by simp
      target' := by
        change ((R : ℝ) : ℂ) * Complex.exp ((θ * (1 : ℝ) : ℝ) * Complex.I) = w
        rw [mul_one, ← hwn]; exact Complex.norm_mul_exp_arg_mul_I w }, fun t ↦ hS_sub <| by
          rw [mem_sphere_zero_iff_norm]
          change ‖((R : ℝ) : ℂ) * Complex.exp ((θ * (t : ℝ) : ℝ) * Complex.I)‖ = R
          rw [norm_mul, Complex.norm_of_nonneg (by positivity),
            Complex.norm_exp_ofReal_mul_I, mul_one]⟩
  refine ⟨((R : ℝ) : ℂ), hbase_mem, fun z hz ↦ ?_⟩
  have hz1 : 1 < ‖z‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hz.1)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hzp : z ≠ p := hz.2
  have hray : ∃ z' : ℂ, ‖z'‖ = ‖z‖ ∧ (∀ s : ℝ, 0 < s → s • z' ≠ p) ∧
      JoinedIn ((closedBall (0 : ℂ) 1)ᶜ \ {p}) z z' := by
    by_cases hhit : ∃ s : ℝ, 0 < s ∧ s • z = p
    · let z' := z * Complex.exp ((π / 2 : ℝ) * Complex.I)
      have hz'n : ‖z'‖ = ‖z‖ := by simp [z']
      refine ⟨z', hz'n, fun s hs hsp ↦ ?_, ⟨{
        toFun := fun t ↦ z * Complex.exp (((π / 2) * (t : ℝ) : ℝ) * Complex.I)
        continuous_toFun := continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).mul
            continuous_const))
        source' := by simp
        target' := by simp [z'] }, fun t ↦ ?_⟩⟩
      · obtain ⟨s₀, hs₀, rfl⟩ := hhit
        have heq : (s : ℂ) * Complex.exp ((π / 2 : ℝ) * Complex.I) = (s₀ : ℂ) := by
          have h1 : ((s : ℂ) * Complex.exp ((π / 2 : ℝ) * Complex.I)) * z = (s₀ : ℂ) * z := by
            have : s • z' = s₀ • z := hsp
            simpa [z', Complex.real_smul, mul_assoc, mul_left_comm, mul_comm] using this
          exact mul_right_cancel₀ hz0 h1
        have him := congrArg Complex.im heq
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two] at him
        simp at him; linarith
      · refine ⟨by
          change z * Complex.exp (((π / 2) * (t : ℝ) : ℝ) * Complex.I) ∉ closedBall 0 1
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; linarith,
          fun heq ↦ ?_⟩
        change z * Complex.exp (((π / 2) * (t : ℝ) : ℝ) * Complex.I) = p at heq
        obtain ⟨s₀, hs₀, rfl⟩ := hhit
        have h1 : Complex.exp (((π / 2) * (t : ℝ) : ℝ) * Complex.I) = (s₀ : ℂ) := by
          have h2 : Complex.exp (((π / 2) * (t : ℝ) : ℝ) * Complex.I) * z = (s₀ : ℂ) * z := by
            simpa [Complex.real_smul, mul_comm] using heq
          exact mul_right_cancel₀ hz0 h2
        have him := congrArg Complex.im h1
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at him
        have ht0 : (t : ℝ) = 0 := by
          by_contra hne
          have hpos : 0 < (π / 2) * (t : ℝ) :=
            mul_pos (by positivity) (lt_of_le_of_ne t.2.1 (Ne.symm hne))
          have hlt : (π / 2) * (t : ℝ) < π := by
            have ht1 : (t : ℝ) ≤ 1 := t.2.2; nlinarith [Real.pi_pos]
          exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' him
        rw [ht0, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at heq
        exact hzp heq
    · push Not at hhit; exact ⟨z, rfl, hhit, JoinedIn.refl hz⟩
  obtain ⟨z', hz'n, hz'_ray, hzz'⟩ := hray
  have hz'1 : 1 < ‖z'‖ := hz'n.symm ▸ hz1
  let w := (R / ‖z'‖) • z'
  have hwS : w ∈ sphere (0 : ℂ) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul,
      Real.norm_of_nonneg (div_nonneg (by positivity) (by linarith)),
      div_mul_cancel₀ _ (by linarith)]
  have hz'w : JoinedIn ((closedBall (0 : ℂ) 1)ᶜ \ {p}) z' w := by
    refine ⟨{
      toFun := fun t ↦ ((1 - (t : ℝ)) + (t : ℝ) * (R / ‖z'‖)) • z'
      continuous_toFun :=
        (((continuous_const.sub continuous_subtype_val).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const)
      source' := by simp
      target' := by simp [w] }, fun t ↦ ?_⟩
    have hcoeff : 0 < (1 - (t : ℝ)) + (t : ℝ) * (R / ‖z'‖) := by
      have hpos : 0 < R / ‖z'‖ := div_pos (by positivity) (by linarith)
      have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · rw [← h0]; norm_num
      · linarith [mul_pos h0 hpos]
    refine ⟨?_, hz'_ray _ hcoeff⟩
    change ((1 - (t : ℝ)) + (t : ℝ) * (R / ‖z'‖)) • z' ∉ closedBall 0 1
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hcoeff.le]
    have hmul : ((1 - (t : ℝ)) + (t : ℝ) * (R / ‖z'‖)) * ‖z'‖ =
        (1 - (t : ℝ)) * ‖z'‖ + (t : ℝ) * R := by
      field_simp [(show ‖z'‖ ≠ 0 by linarith)]
    rw [hmul]
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · rw [← h0]; linarith
    · rcases eq_or_lt_of_le t.2.2 with h1 | h1
      · rw [h1]; linarith
      · have hp1 := mul_pos (sub_pos.mpr h1) (sub_pos.mpr hz'1)
        have hp2 := mul_pos h0 (sub_pos.mpr hR1)
        linarith
  exact (hjoin_S w hwS).trans (hz'w.symm.trans hzz'.symm)

/-- Intrinsic cylinder version: if `C ⊆ Circle × (a, b)` is a Jordan curve separating `(1, a)` from
`(1, b)` (i.e., `(1, b) ∉ connectedComponentIn Cᶜ (1, a)`), then there is an ambient isotopy of
`Circle × ℝ` supported in `Circle × (a, b)` taking `Circle × {s₀}` to `C`. -/
theorem exists_ambientIsotopy_circleProdReal_eq_of_separates
    {a b s₀ : ℝ} (ha0 : a < s₀) (h0b : s₀ < b)
    {C : Set (Circle × ℝ)} (hC : IsJordanCurve C)
    (hC_sub : C ⊆ univ ×ˢ Ioo a b)
    (hsep : ((1 : Circle), b) ∉ connectedComponentIn Cᶜ ((1 : Circle), a)) :
    ∃ H : AmbientIsotopy (Circle × ℝ),
      (∀ t : I, ∀ p : Circle × ℝ, p.2 ≤ a ∨ b ≤ p.2 → H.toContinuousMap (t, p) = p) ∧
      H.finalHomeomorph '' (univ ×ˢ {s₀}) = C := by
  let e := circleProdRealHomeomorphComplZero
  set C' := cylinderMap '' C
  have hC'_sub : C' ⊆ {z : ℂ | Real.exp a < ‖z‖ ∧ ‖z‖ < Real.exp b} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨by rw [norm_cylinderMap]; exact Real.exp_lt_exp.mpr (hC_sub hp).2.1,
      by rw [norm_cylinderMap]; exact Real.exp_lt_exp.mpr (hC_sub hp).2.2⟩
  have hC'_J : IsJordanCurve C' := isJordanCurve_image_cylinderMap hC
  have h0_in : (0 : ℂ) ∈ jordanInside C' := by
    by_contra hnot
    have h0_notC' : (0 : ℂ) ∉ C' := fun h ↦ by
      have := (hC'_sub h).1; rw [norm_zero] at this; linarith [Real.exp_pos a]
    have h0_out : (0 : ℂ) ∈ jordanOutside C' :=
      mem_jordanOutside_iff.mpr fun hH ↦ hnot (mem_jordanInside_iff.mpr ⟨hH, h0_notC'⟩)
    have ha_out : cylinderMap ((1 : Circle), a) ∈ jordanOutside C' := by
      have hdisj : closedBall (0 : ℂ) (Real.exp a) ⊆ C'ᶜ := fun z hz hzC' ↦ by
        linarith [mem_closedBall_zero_iff.mp hz, (hC'_sub hzC').1]
      have hsub : closedBall (0 : ℂ) (Real.exp a) ⊆ jordanOutside C' := by
        rw [← hC'_J.connectedComponentIn_compl_eq_jordanOutside h0_out]
        exact (convex_closedBall (0 : ℂ) (Real.exp a)).isPreconnected.subset_connectedComponentIn
          (mem_closedBall_self (Real.exp_pos a).le) hdisj
      exact hsub (by rw [mem_closedBall_zero_iff, norm_cylinderMap])
    have hb_out : cylinderMap ((1 : Circle), b) ∈ jordanOutside C' := by
      have hEnc : JordanStrictlyEncloses C' (sphere 0 (Real.exp b)) := by
        rw [jordanStrictlyEncloses_iff, jordanInside_sphere 0 (Real.exp_pos b).le]
        intro z hz; exact mem_ball_zero_iff.mpr (hC'_sub hz).2
      have hFH : filledHull C' ⊆ ball (0 : ℂ) (Real.exp b) := by
        rw [← jordanInside_sphere 0 (Real.exp_pos b).le]
        exact hEnc.filledHull_subset_jordanInside hC'_J (isJordanCurve_sphere 0 (Real.exp_pos b))
      rw [mem_jordanOutside_iff]; intro hH
      have h1 := mem_ball_zero_iff.mp (hFH hH)
      rw [norm_cylinderMap] at h1; linarith
    obtain ⟨φ, -, -, hφD⟩ := hC'_J.exists_homeomorph_image_sphere
    have hφ_out : φ '' (closedBall (0 : ℂ) 1)ᶜ = jordanOutside C' := by
      rw [jordanOutside_def, ← hφD, ← φ.image_compl]
    have hconn_out0 : IsConnected (jordanOutside C' \ {0}) := by
      have himg : φ '' ((closedBall (0 : ℂ) 1)ᶜ \ {φ.symm 0}) = jordanOutside C' \ {0} := by
        rw [image_sdiff φ.injective, hφ_out, image_singleton, φ.apply_symm_apply]
      rw [← himg]
      exact (isPathConnected_compl_closedBall_sdiff_singleton (φ.symm 0)).isConnected.image φ
        φ.continuous.continuousOn
    let S : Set ({z : ℂ | z ≠ 0} : Set ℂ) := Subtype.val ⁻¹' (jordanOutside C' \ {0})
    let U : Set (Circle × ℝ) := e.symm '' S
    have hU_sub : U ⊆ Cᶜ := by
      rintro p ⟨z, hz, rfl⟩ hp
      have hzeq : cylinderMap (e.symm z) = z.1 := by
        rw [← coe_circleProdRealHomeomorphComplZero]
        exact congrArg Subtype.val (e.apply_symm_apply z)
      have hzC' : z.1 ∈ C' := hzeq ▸ mem_image_of_mem cylinderMap hp
      exact (mem_jordanOutside_iff.mp hz.1) (subset_filledHull hzC')
    have hU_conn : IsPreconnected U := by
      have hbij : (Subtype.val : {z : ℂ | z ≠ 0} → ℂ) '' S = jordanOutside C' \ {0} := by
        ext z; simp only [mem_image, mem_preimage, S, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.2, h⟩⟩
      have hS_conn : IsPreconnected S :=
        (Topology.IsInducing.subtypeVal.isPreconnected_image (s := S)).mp
          (hbij ▸ hconn_out0.isPreconnected)
      exact hS_conn.image e.symm e.symm.continuous.continuousOn
    have haU : ((1 : Circle), a) ∈ U := ⟨e ((1 : Circle), a), ⟨ha_out, cylinderMap_ne_zero _⟩,
      e.symm_apply_apply _⟩
    have hbU : ((1 : Circle), b) ∈ U := ⟨e ((1 : Circle), b), ⟨hb_out, cylinderMap_ne_zero _⟩,
      e.symm_apply_apply _⟩
    exact hsep (hU_conn.subset_connectedComponentIn haU hU_sub hbU)
  exact exists_ambientIsotopy_circleProdReal_eq_of_subset_Ioo ha0 h0b hC hC_sub h0_in

end CylinderVersion

end TopologicalSpace
