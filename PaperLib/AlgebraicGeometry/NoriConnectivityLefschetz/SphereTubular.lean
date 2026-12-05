/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.ThomIsomorphism
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.SlicePushforward
import TauCeti.AlgebraicTopology.Singular.Reduced

/-!
# Sphere Compactification Tubular Embedding and Alexander Duality Compatibility

Constructs the open tubular embedding `sphereTubeEmbed : UnitBall F × SphereComp H ⟶
SphereComp (F × H)` (and its product with `K`), proving compatibility with `slicePushforward`,
`compactSupportNbhdIso`, `alexanderDualityIso`, and singular homology of open slices.

## Main declarations

* `AlgebraicGeometry.sphereTubeEmbed`, `isOpenEmbedding_sphereTubeEmbed`, `range_sphereTubeEmbed`,
  `sphereTubeEmbedProd`, `isOpenEmbedding_sphereTubeEmbedProd`,
  `thomGysin_sphereTubeEmbedProd_naturality`: sphere-compactification tubular embeddings and
  projection naturality.
* `AlgebraicGeometry.slicePushforward_comp_compactSupportNbhdIso`,
  `AlgebraicGeometry.thomGysin_comp_alexanderDualityIso`: compatibility of `thomGysin` with
  `slicePushforward`, `compactSupportNbhdIso`, and `alexanderDualityIso`.
* `AlgebraicGeometry.epi_sliceIncl_homology_of_epi_thomGysin`,
  `mono_sliceIncl_homology_of_mono_thomGysin`, `isIso_sliceIncl_homology_of_isIso_thomGysin`,
  `isIso_sliceIncl_homology_zero_of_pathConnected`: homology connectivity transfer from `thomGysin`
  to `(sliceIncl S)_*`.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology
open TopologicalSpace Topology

namespace AlgebraicGeometry

/-! ### 1. Sphere Tubular Embedding -/

section SphereTubeEmbed

variable (F H : Type 0) [NormedAddCommGroup F] [NormedAddCommGroup H]

/-- Auxiliary radial normalization factor `R(w, (u, t)) = √(‖(w, u)‖² + t²)` for `sphereTubeEmbed`.
Under Mathlib's product sup-norm `‖(w, u)‖ = max ‖w‖ ‖u‖`, we always have `R ≥ 1`. -/
private def sphereTubeRadius (w : UnitBall F) (p : SphereComp H) : ℝ :=
  Real.sqrt (‖((w : F), (p.1).1)‖ ^ 2 + (p.1).2 ^ 2)

private lemma one_le_sphereTubeRadius_sq (w : UnitBall F) (p : SphereComp H) :
    1 ≤ ‖((w : F), (p.1).1)‖ ^ 2 + (p.1).2 ^ 2 := by
  have hle : ‖(p.1).1‖ ≤ ‖((w : F), (p.1).1)‖ := le_max_right _ _
  have hsq : ‖(p.1).1‖ ^ 2 ≤ ‖((w : F), (p.1).1)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith [p.2]

private lemma one_le_sphereTubeRadius (w : UnitBall F) (p : SphereComp H) :
    1 ≤ sphereTubeRadius F H w p := by
  rw [sphereTubeRadius, Real.le_sqrt (by norm_num) (by positivity)]
  simpa using one_le_sphereTubeRadius_sq F H w p

private lemma sphereTubeRadius_pos (w : UnitBall F) (p : SphereComp H) :
    0 < sphereTubeRadius F H w p :=
  lt_of_lt_of_le zero_lt_one (one_le_sphereTubeRadius F H w p)

private lemma sphereTubeRadius_sq (w : UnitBall F) (p : SphereComp H) :
    (sphereTubeRadius F H w p) ^ 2 = ‖((w : F), (p.1).1)‖ ^ 2 + (p.1).2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma continuous_sphereTubeRadius :
    Continuous (fun x : UnitBall F × SphereComp H ↦ sphereTubeRadius F H x.1 x.2) := by
  have h1 : Continuous (fun x : UnitBall F × SphereComp H ↦ ((x.1 : F), (x.2.1).1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have h2 : Continuous (fun x : UnitBall F × SphereComp H ↦ (x.2.1).2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  exact ((h1.norm.pow 2).add (h2.pow 2)).sqrt

variable [NormedSpace ℝ F] [NormedSpace ℝ H]

private lemma sphereTubeEmbed_norm_eq_one (w : UnitBall F) (p : SphereComp H) :
    let R := sphereTubeRadius F H w p
    ‖R⁻¹ • ((w : F), (p.1).1)‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2 = 1 := by
  intro R
  have hRpos : 0 < R := sphereTubeRadius_pos F H w p
  have hRsq : R ^ 2 = ‖((w : F), (p.1).1)‖ ^ 2 + (p.1).2 ^ 2 := sphereTubeRadius_sq F H w p
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos), mul_pow, mul_pow, ← mul_add,
    ← hRsq, inv_pow, inv_mul_cancel₀ (pow_pos hRpos 2).ne']

/-- The open tubular embedding `UnitBall F × SphereComp H ⟶ SphereComp (F × H)` sending
`(w, (u, t))` to `((R⁻¹ • w, R⁻¹ • u), R⁻¹ * t)` with `R = √(‖(w, u)‖² + t²)`. -/
def sphereTubeEmbed :
    TopCat.of (UnitBall F × TopCat.of (SphereComp H)) ⟶ TopCat.of (SphereComp (F × H)) :=
  TopCat.ofHom
    ⟨fun x ↦
      let R := sphereTubeRadius F H x.1 x.2
      ⟨(R⁻¹ • ((x.1 : F), (x.2.1).1), R⁻¹ * (x.2.1).2), sphereTubeEmbed_norm_eq_one F H x.1 x.2⟩,
      by
        have hRinv : Continuous (fun x : UnitBall F × SphereComp H ↦
            (sphereTubeRadius F H x.1 x.2)⁻¹) :=
          (continuous_sphereTubeRadius F H).inv₀ fun x ↦ (sphereTubeRadius_pos F H x.1 x.2).ne'
        exact ((hRinv.smul ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          (hRinv.mul (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk
            _⟩

/-- First coordinate of `sphereTubeEmbed F H (w, p)` in `(F × H) × ℝ`. -/
@[simp]
lemma sphereTubeEmbed_val_fst (w : UnitBall F) (p : SphereComp H) :
    ((sphereTubeEmbed F H (w, p) : (F × H) × ℝ)).1 =
      (Real.sqrt (‖((w : F), (p.1).1)‖ ^ 2 + (p.1).2 ^ 2))⁻¹ • ((w : F), (p.1).1) := by rfl

/-- Second coordinate of `sphereTubeEmbed F H (w, p)` in `(F × H) × ℝ`. -/
@[simp]
lemma sphereTubeEmbed_val_snd (w : UnitBall F) (p : SphereComp H) :
    ((sphereTubeEmbed F H (w, p) : (F × H) × ℝ)).2 =
      (Real.sqrt (‖((w : F), (p.1).1)‖ ^ 2 + (p.1).2 ^ 2))⁻¹ * (p.1).2 := by rfl

omit [NormedSpace ℝ F] [NormedSpace ℝ H] in
private lemma sphereTubeRadius_zero (p : SphereComp H) :
    sphereTubeRadius F H (unitBallZero F) p = 1 := by
  have hnorm : ‖((0 : F), (p.1).1)‖ = ‖(p.1).1‖ := by simp [Prod.norm_def]
  rw [sphereTubeRadius, unitBallZero_val, hnorm, p.2, Real.sqrt_one]

/-- Underlying coordinates of the zero-section of `sphereTubeEmbed F H`. -/
lemma zeroSection_sphereTubeEmbed_val (p : SphereComp H) :
    ((zeroSection (sphereTubeEmbed F H) p : (F × H) × ℝ)) = (((0 : F), (p.1).1), (p.1).2) := by
  have hR : Real.sqrt (‖((0 : F), (p.1).1)‖ ^ 2 + (p.1).2 ^ 2) = 1 := by
    simpa [sphereTubeRadius, unitBallZero_val] using sphereTubeRadius_zero F H p
  rw [zeroSection_apply]
  exact Prod.ext
    (by rw [sphereTubeEmbed_val_fst, unitBallZero_val, hR, inv_one, one_smul])
    (by rw [sphereTubeEmbed_val_snd, unitBallZero_val, hR, inv_one, one_mul])

/-- Compatibility of the zero-section of `sphereTubeEmbed F H` with `stereoIncl`. -/
lemma zeroSection_sphereTubeEmbed_stereoIncl (x : H) :
    zeroSection (sphereTubeEmbed F H) (stereoIncl H x) = stereoIncl (F × H) ((0 : F), x) := by
  apply Subtype.ext
  rw [zeroSection_sphereTubeEmbed_val]
  have hnorm : ‖((0 : F), x)‖ = ‖x‖ := by simp [Prod.norm_def]
  exact Prod.ext (by rw [stereoIncl_val_fst, stereoIncl_val_fst, hnorm, Prod.smul_mk, smul_zero])
    (by rw [stereoIncl_val_snd, stereoIncl_val_snd, hnorm])

/-- The zero-section of `sphereTubeEmbed F H` sends `sphereInfty H` to `sphereInfty (F × H)`. -/
lemma zeroSection_sphereTubeEmbed_infty :
    zeroSection (sphereTubeEmbed F H) (sphereInfty H) = sphereInfty (F × H) := by
  apply Subtype.ext; rw [zeroSection_sphereTubeEmbed_val, sphereInfty_val, sphereInfty_val]; rfl

/-- Preimage of `{sphereInfty (F × H)}` under the zero-section of `sphereTubeEmbed F H`. -/
lemma zeroSection_sphereTubeEmbed_preimage_infty :
    zeroSection (sphereTubeEmbed F H) ⁻¹' {sphereInfty (F × H)} = {sphereInfty H} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ zeroSection_sphereTubeEmbed_infty F H⟩
  have hval := congrArg Subtype.val hp
  rw [zeroSection_sphereTubeEmbed_val, sphereInfty_val] at hval
  apply Subtype.ext; rw [sphereInfty_val]
  exact Prod.ext (congrArg (fun z : (F × H) × ℝ ↦ z.1.2) hval)
    (congrArg (fun z : (F × H) × ℝ ↦ z.2) hval)

/-- Preimage of `closedCompactify (F × H) Sᶜ` under the zero-section of `sphereTubeEmbed F H`. -/
lemma zeroSection_sphereTubeEmbed_preimage_closedCompactify (S : Set (F × H)) :
    zeroSection (sphereTubeEmbed F H) ⁻¹' closedCompactify (F × H) Sᶜ =
      closedCompactify H (sliceSet S)ᶜ := by
  ext p
  by_cases hp : p = sphereInfty H
  · subst hp
    rw [Set.mem_preimage, zeroSection_sphereTubeEmbed_infty F H]
    simp only [sphereInfty_mem_closedCompactify]
  · obtain ⟨x, rfl⟩ : p ∈ Set.range (stereoIncl H) := by rw [range_stereoIncl]; exact hp
    rw [Set.mem_preimage, zeroSection_sphereTubeEmbed_stereoIncl F H x,
      mem_closedCompactify, mem_closedCompactify]
    exact ⟨fun h ↦ h.elim (fun ⟨y, hy, heq⟩ ↦ Or.inl ⟨x,
        ((isOpenEmbedding_stereoIncl (F × H)).injective heq ▸ hy : (0, x) ∈ Sᶜ), rfl⟩)
      (fun hinf ↦ (stereoIncl_ne_infty (F × H) (0, x) hinf).elim),
      fun h ↦ h.elim (fun ⟨y, hy, heq⟩ ↦ Or.inl ⟨(0, x),
        ((isOpenEmbedding_stereoIncl H).injective heq ▸ hy : (0, x) ∈ Sᶜ), rfl⟩)
      (fun hinf ↦ (stereoIncl_ne_infty H x hinf).elim)⟩

/-- The open image of `sphereTubeEmbed F H` inside `SphereComp (F × H)`. -/
private abbrev sphereTubeRange : Set (SphereComp (F × H)) :=
  {q | ‖(q.1.1).1‖ ^ 2 < ‖(q.1.1).2‖ ^ 2 + q.1.2 ^ 2}

omit [NormedSpace ℝ F] [NormedSpace ℝ H] in
private lemma isOpen_sphereTubeRange : IsOpen (sphereTubeRange F H) :=
  isOpen_lt (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).norm).pow 2)
    ((((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).norm).pow 2).add
      ((continuous_snd.comp continuous_subtype_val).pow 2))

private lemma sphereTubeEmbed_mem_range (x : UnitBall F × SphereComp H) :
    sphereTubeEmbed F H x ∈ sphereTubeRange F H := by
  let R := sphereTubeRadius F H x.1 x.2
  have hRpos : 0 < R := sphereTubeRadius_pos F H x.1 x.2
  have hw : ‖(x.1 : F)‖ < 1 := mem_ball_zero_iff.1 x.1.2
  change ‖R⁻¹ • (x.1 : F)‖ ^ 2 < ‖R⁻¹ • (x.2.1).1‖ ^ 2 + (R⁻¹ * (x.2.1).2) ^ 2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos), mul_pow, mul_pow,
    mul_pow, ← mul_add, x.2.2, mul_one]
  exact mul_lt_of_lt_one_right (pow_pos (inv_pos.2 hRpos) 2) (by nlinarith [norm_nonneg (x.1 : F)])

/-- Homeomorphism between `UnitBall F × SphereComp H` and the open subset `sphereTubeRange F H`
of `SphereComp (F × H)`. -/
private def sphereTubeHomeo :
    UnitBall F × SphereComp H ≃ₜ ↥(sphereTubeRange F H) where
  toFun x := ⟨sphereTubeEmbed F H x, sphereTubeEmbed_mem_range F H x⟩
  invFun q :=
    let s := Real.sqrt (‖(q.1.1.1).2‖ ^ 2 + q.1.1.2 ^ 2)
    have hs2_pos : 0 < ‖(q.1.1.1).2‖ ^ 2 + q.1.1.2 ^ 2 := lt_of_le_of_lt (sq_nonneg _) q.2
    have hs_pos : 0 < s := Real.sqrt_pos.2 hs2_pos
    have hs_sq : s ^ 2 = ‖(q.1.1.1).2‖ ^ 2 + q.1.1.2 ^ 2 := Real.sq_sqrt hs2_pos.le
    (⟨s⁻¹ • (q.1.1.1).1, by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hs_pos), inv_mul_lt_iff₀ hs_pos, mul_one,
          ← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) q.2⟩,
      ⟨(s⁻¹ • (q.1.1.1).2, s⁻¹ * q.1.1.2), by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), mul_pow, mul_pow,
          ← mul_add, ← hs_sq, inv_pow, inv_mul_cancel₀ (pow_pos hs_pos 2).ne']⟩)
  left_inv := by
    rintro ⟨w, p⟩
    let R := sphereTubeRadius F H w p
    have hRpos : 0 < R := sphereTubeRadius_pos F H w p
    have hs : Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2) = R⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRpos), mul_pow, mul_pow, ← mul_add,
        p.2, mul_one, Real.sqrt_sq (inv_pos.2 hRpos).le]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (Prod.ext ?_ ?_))
    · change (Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2))⁻¹ • (R⁻¹ • (w : F)) = (w : F)
      rw [hs, inv_inv, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    · change (Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2))⁻¹ • (R⁻¹ • (p.1).1) = _
      rw [hs, inv_inv, smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    · change (Real.sqrt (‖R⁻¹ • (p.1).1‖ ^ 2 + (R⁻¹ * (p.1).2) ^ 2))⁻¹ * (R⁻¹ * (p.1).2) = _
      rw [hs, inv_inv, ← mul_assoc, mul_inv_cancel₀ hRpos.ne', one_mul]
  right_inv := by
    rintro ⟨q, hq⟩
    let s := Real.sqrt (‖(q.1.1).2‖ ^ 2 + q.1.2 ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (lt_of_le_of_lt (sq_nonneg _) hq)
    have hR : Real.sqrt (‖(s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2)‖ ^ 2 + (s⁻¹ * q.1.2) ^ 2) = s⁻¹ := by
      rw [show (s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2) = s⁻¹ • q.1.1 from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos), mul_pow, mul_pow, ← mul_add, q.2,
        mul_one, Real.sqrt_sq (inv_pos.2 hs_pos).le]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · change (Real.sqrt _)⁻¹ • (s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2) = q.1.1
      rw [hR, inv_inv, show (s⁻¹ • (q.1.1).1, s⁻¹ • (q.1.1).2) = s⁻¹ • q.1.1 from rfl,
        smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    · change (Real.sqrt _)⁻¹ * (s⁻¹ * q.1.2) = q.1.2
      rw [hR, inv_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
  continuous_toFun := (sphereTubeEmbed F H).hom.continuous.subtype_mk _
  continuous_invFun := by
    have ha : Continuous (fun q : ↥(sphereTubeRange F H) ↦ (q.1.1.1).1) :=
      continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hb : Continuous (fun q : ↥(sphereTubeRange F H) ↦ (q.1.1.1).2) :=
      continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hc : Continuous (fun q : ↥(sphereTubeRange F H) ↦ q.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hsinv : Continuous (fun q : ↥(sphereTubeRange F H) ↦
        (Real.sqrt (‖(q.1.1.1).2‖ ^ 2 + q.1.1.2 ^ 2))⁻¹) :=
      ((hb.norm.pow 2).add (hc.pow 2)).sqrt.inv₀
        (fun q ↦ (Real.sqrt_pos.2 (lt_of_le_of_lt (sq_nonneg _) q.2)).ne')
    exact ((hsinv.smul ha).subtype_mk _).prodMk
      (((hsinv.smul hb).prodMk (hsinv.mul hc)).subtype_mk _)

/-- `sphereTubeEmbed F H` is an open embedding. -/
theorem isOpenEmbedding_sphereTubeEmbed : IsOpenEmbedding (sphereTubeEmbed F H) :=
  (isOpen_sphereTubeRange F H).isOpenEmbedding_subtypeVal.comp
    (sphereTubeHomeo F H).isOpenEmbedding

/-- Explicit characterization of the open image of `sphereTubeEmbed F H`. -/
lemma range_sphereTubeEmbed :
    Set.range (sphereTubeEmbed F H) = {q : SphereComp (F × H) |
      ‖(q.1.1).1‖ ^ 2 < ‖(q.1.1).2‖ ^ 2 + q.1.2 ^ 2} := by
  change Set.range (Subtype.val ∘ sphereTubeHomeo F H) = _
  rw [Set.range_comp, (sphereTubeHomeo F H).surjective.range_eq, Set.image_univ, Subtype.range_coe]

/-- Product tubular embedding `UnitBall F × (SphereComp H × K) ⟶ SphereComp (F × H) × K` acting as
`sphereTubeEmbed F H` on the first factor and identity on `K`. -/
def sphereTubeEmbedProd (K : TopCat.{0}) :
    TopCat.of (UnitBall F × TopCat.of (SphereComp H × K)) ⟶
      TopCat.of (SphereComp (F × H) × K) :=
  TopCat.ofHom
    ⟨fun x ↦ (sphereTubeEmbed F H (x.1, x.2.1), x.2.2),
      ((sphereTubeEmbed F H).hom.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)⟩

/-- Pointwise formula for the product tubular embedding `sphereTubeEmbedProd F H K`. -/
@[simp]
lemma sphereTubeEmbedProd_apply (K : TopCat.{0}) (w : UnitBall F) (p : SphereComp H) (k : K) :
    sphereTubeEmbedProd F H K (w, (p, k)) = (sphereTubeEmbed F H (w, p), k) := by rfl

/-- Pointwise formula for the zero-section of `sphereTubeEmbedProd F H K`. -/
lemma zeroSection_sphereTubeEmbedProd_apply (K : TopCat.{0}) (p : SphereComp H) (k : K) :
    zeroSection (sphereTubeEmbedProd F H K) (p, k) =
      (zeroSection (sphereTubeEmbed F H) p, k) := by
  rw [zeroSection_apply, zeroSection_apply, sphereTubeEmbedProd_apply]

/-- `sphereTubeEmbedProd F H K` is an open embedding. -/
theorem isOpenEmbedding_sphereTubeEmbedProd (K : TopCat.{0}) :
    IsOpenEmbedding (sphereTubeEmbedProd F H K) := by
  let e : UnitBall F × (SphereComp H × K) ≃ₜ (UnitBall F × SphereComp H) × K :=
    (Homeomorph.prodAssoc (UnitBall F) (SphereComp H) K).symm
  have hcomp : (sphereTubeEmbedProd F H K :
      UnitBall F × (SphereComp H × K) → SphereComp (F × H) × K) =
      Prod.map (sphereTubeEmbed F H) id ∘ e := rfl
  rw [hcomp]
  exact ((isOpenEmbedding_sphereTubeEmbed F H).prodMap IsOpenEmbedding.id).comp e.isOpenEmbedding

/-- **Projection naturality of `thomGysin`**: the tubular Gysin morphisms for `sphereTubeEmbed`
and `sphereTubeEmbedProd` commute with pullback along first projection `Prod.fst`. -/
theorem thomGysin_sphereTubeEmbedProd_naturality [FiniteDimensional ℝ F] [FiniteDimensional ℝ H]
    (K : TopCat.{0}) [CompactSpace K] [T2Space K]
    {A B : Set (TopCat.of (SphereComp (F × H)))} (hA : IsClosed A) (hB : IsClosed B)
    {A₀ B₀ : Set (TopCat.of (SphereComp H))}
    (hA₀ : zeroSection (sphereTubeEmbed F H) ⁻¹' A ⊆ A₀)
    (hB₀ : zeroSection (sphereTubeEmbed F H) ⁻¹' B ⊆ B₀)
    {A' B' : Set (TopCat.of (SphereComp (F × H) × K))} (hA' : IsClosed A') (hB' : IsClosed B')
    {A₀' B₀' : Set (TopCat.of (SphereComp H × K))}
    (hA₀' : zeroSection (sphereTubeEmbedProd F H K) ⁻¹' A' ⊆ A₀')
    (hB₀' : zeroSection (sphereTubeEmbedProd F H K) ⁻¹' B' ⊆ B₀')
    (hfA : Set.MapsTo (Prod.fst : SphereComp H × K → SphereComp H) A₀' A₀)
    (hfB : Set.MapsTo (Prod.fst : SphereComp H × K → SphereComp H) B₀' B₀)
    (hgA : Set.MapsTo (Prod.fst : SphereComp (F × H) × K → SphereComp (F × H)) A' A)
    (hgB : Set.MapsTo (Prod.fst : SphereComp (F × H) × K → SphereComp (F × H)) B' B) (m : ℕ) :
    nbhdCohomologyMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) hfA hfB m ≫
        thomGysin (isOpenEmbedding_sphereTubeEmbedProd F H K) hA' hB' hA₀' hB₀' m =
      thomGysin (isOpenEmbedding_sphereTubeEmbed F H) hA hB hA₀ hB₀ m ≫
        nbhdCohomologyMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) hgA hgB
          (Module.finrank ℝ F + m) :=
  thomGysin_naturality (isOpenEmbedding_sphereTubeEmbed F H)
    (isOpenEmbedding_sphereTubeEmbedProd F H K)
    (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
    (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
    (fun _ _ ↦ rfl)
    (fun ⟨_, k⟩ _ p hq ↦ ⟨(p, k), rfl, Prod.ext hq rfl⟩)
    hA hB hA' hB' hgA hgB hA₀ hB₀ hA₀' hB₀' hfA hfB m

end SphereTubeEmbed

/-! ### 2. Compatibility of `slicePushforward` and `thomGysin` -/

section SliceCompatibility

variable {F H : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Explicit stereographic coordinate formula `g₁(w, x) = stereoHomeo⁻¹ (Φ (w, stereoIncl H x))`.
For all `(w, x) ∈ UnitBall F × H`, `Φ (w, stereoIncl H x) ≠ ∞`, and `g₁(w, x)` has the scaling
form `(α(w, x) • w, β(w, x) • x)`. -/
private def tubeStereoAlpha (w : UnitBall F) (x : H) : ℝ :=
  let p := stereoIncl H x
  1 / (sphereTubeRadius F H w p - (p.1).2)

private def tubeStereoBeta (w : UnitBall F) (x : H) : ℝ :=
  let p := stereoIncl H x
  2 / ((sphereTubeRadius F H w p - (p.1).2) * (1 + ‖x‖ ^ 2))

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma tubeStereo_denom_pos (w : UnitBall F) (x : H) :
    0 < sphereTubeRadius F H w (stereoIncl H x) - ((stereoIncl H x).1).2 := by
  have hR : 1 ≤ sphereTubeRadius F H w (stereoIncl H x) := one_le_sphereTubeRadius F H w _
  have ht : ((stereoIncl H x).1).2 < 1 := by
    rw [stereoIncl_val_snd, div_lt_one (by positivity)]; linarith
  linarith

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma tubeStereo_denom_lt_three (w : UnitBall F) (x : H) :
    sphereTubeRadius F H w (stereoIncl H x) - ((stereoIncl H x).1).2 < 3 := by
  have hw : ‖(w : F)‖ < 1 := mem_ball_zero_iff.1 w.2
  have hu : ‖((stereoIncl H x).1).1‖ ≤ 1 := by
    nlinarith [(stereoIncl H x).2, sq_nonneg ((stereoIncl H x).1).2,
      norm_nonneg ((stereoIncl H x).1).1]
  have hwu : ‖((w : F), ((stereoIncl H x).1).1)‖ ≤ 1 := max_le hw.le hu
  have ht2 : ((stereoIncl H x).1).2 ^ 2 ≤ 1 := by
    linarith [(stereoIncl H x).2, sq_nonneg ‖((stereoIncl H x).1).1‖]
  have hRlt : sphereTubeRadius F H w (stereoIncl H x) < 2 := by
    rw [sphereTubeRadius, Real.sqrt_lt' (by norm_num)]
    nlinarith [norm_nonneg ((w : F), ((stereoIncl H x).1).1)]
  nlinarith

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma one_third_lt_tubeStereoAlpha (w : UnitBall F) (x : H) :
    (1 / 3 : ℝ) < tubeStereoAlpha w x := by
  rw [tubeStereoAlpha, one_div, one_div]
  exact inv_strictAnti₀ (tubeStereo_denom_pos w x) (tubeStereo_denom_lt_three w x)

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma tubeStereoBeta_pos (w : UnitBall F) (x : H) : 0 < tubeStereoBeta w x := by
  rw [tubeStereoBeta]; have := tubeStereo_denom_pos w x; positivity

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma tubeStereoBeta_le_one (w : UnitBall F) (x : H) : tubeStereoBeta w x ≤ 1 := by
  rw [tubeStereoBeta]
  have h2 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  rw [div_le_one (mul_pos (tubeStereo_denom_pos w x) h2)]
  have hR : 1 ≤ sphereTubeRadius F H w (stereoIncl H x) := one_le_sphereTubeRadius F H w _
  have hsub : 1 - ((stereoIncl H x).1).2 = 2 / (1 + ‖x‖ ^ 2) := by
    rw [stereoIncl_val_snd]; field_simp; ring
  have hge : 2 / (1 + ‖x‖ ^ 2) ≤
      sphereTubeRadius F H w (stereoIncl H x) - ((stereoIncl H x).1).2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hge h2.le
  rwa [div_mul_cancel₀ _ h2.ne'] at hmul

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma continuous_tubeStereoAlpha :
    Continuous (fun p : UnitBall F × H ↦ tubeStereoAlpha p.1 p.2) := by
  have hR : Continuous (fun p : UnitBall F × H ↦ sphereTubeRadius F H p.1 (stereoIncl H p.2)) :=
    (continuous_sphereTubeRadius F H).comp
      (continuous_fst.prodMk ((stereoIncl H).hom.continuous.comp continuous_snd))
  have ht : Continuous (fun p : UnitBall F × H ↦ ((stereoIncl H p.2).1).2) :=
    continuous_snd.comp
      (continuous_subtype_val.comp ((stereoIncl H).hom.continuous.comp continuous_snd))
  exact continuous_const.div (hR.sub ht) (fun p ↦ (tubeStereo_denom_pos p.1 p.2).ne')

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma continuous_tubeStereoBeta :
    Continuous (fun p : UnitBall F × H ↦ tubeStereoBeta p.1 p.2) := by
  have heq : (fun p : UnitBall F × H ↦ tubeStereoBeta p.1 p.2) =
      fun p ↦ (2 / (1 + ‖p.2‖ ^ 2)) * tubeStereoAlpha p.1 p.2 := by
    ext ⟨w, x⟩; simp only [tubeStereoBeta, tubeStereoAlpha]
    have := (tubeStereo_denom_pos w x).ne'; have : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [heq]
  exact (continuous_const.div (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2))
    (fun p ↦ (by positivity : (0 : ℝ) < 1 + ‖p.2‖ ^ 2).ne')).mul continuous_tubeStereoAlpha

/-- Stereographic pullback `g₁ : UnitBall F × H ⟶ F × H` of `sphereTubeEmbed F H`. -/
private def tubeStereoMap :
    TopCat.of (UnitBall F) ⊗ TopCat.of H ⟶ TopCat.of F ⊗ TopCat.of H :=
  TopCat.ofHom
    ⟨fun p ↦ (tubeStereoAlpha p.1 p.2 • (p.1 : F), tubeStereoBeta p.1 p.2 • p.2),
      ((continuous_tubeStereoAlpha (F := F) (H := H)).smul
          (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_tubeStereoBeta (F := F) (H := H)).smul continuous_snd)⟩

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma stereoIncl_comp_tubeStereoMap (w : UnitBall F) (x : H) :
    stereoIncl (F × H) (tubeStereoMap (F := F) (H := H) (w, x)) =
      sphereTubeEmbed F H (w, stereoIncl H x) := by
  let p := stereoIncl H x
  let R := sphereTubeRadius F H w p
  have hRpos : 0 < R := sphereTubeRadius_pos F H w p
  have hden : 0 < R - (p.1).2 := tubeStereo_denom_pos w x
  have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  let z : F × H := (1 / (R - (p.1).2)) • ((w : F), (p.1).1)
  have hz : (tubeStereoMap (F := F) (H := H) (w, x) : F × H) = z := by
    refine Prod.ext rfl ?_
    change tubeStereoBeta w x • x = (1 / (R - (p.1).2)) • (p.1).1
    rw [stereoIncl_val_fst, smul_smul, tubeStereoBeta]
    congr 1
    change 2 / ((R - (p.1).2) * (1 + ‖x‖ ^ 2)) = 1 / (R - (p.1).2) * (2 / (1 + ‖x‖ ^ 2))
    field_simp
  have hRsq : ‖((w : F), (p.1).1)‖ ^ 2 = R ^ 2 - (p.1).2 ^ 2 := by
    linarith [sphereTubeRadius_sq F H w p]
  have hnz : ‖z‖ ^ 2 = (R + (p.1).2) / (R - (p.1).2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, hRsq]; field_simp; ring
  have h1nz : 1 + ‖z‖ ^ 2 = 2 * R / (R - (p.1).2) := by rw [hnz]; field_simp; ring
  rw [show stereoIncl (F × H) (tubeStereoMap (F := F) (H := H) (w, x)) = stereoIncl (F × H) z from
    congrArg (stereoIncl (F × H)) hz]
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · rw [stereoIncl_val_fst, sphereTubeEmbed_val_fst, h1nz]
    change (2 / (2 * R / (R - (p.1).2))) • ((1 / (R - (p.1).2)) • ((w : F), (p.1).1)) =
      R⁻¹ • ((w : F), (p.1).1)
    rw [smul_smul]; congr 1; field_simp
  · rw [stereoIncl_val_snd, sphereTubeEmbed_val_snd, hnz]
    change ((R + (p.1).2) / (R - (p.1).2) - 1) / (1 + (R + (p.1).2) / (R - (p.1).2)) =
      R⁻¹ * (p.1).2
    have h1 : (R + (p.1).2) / (R - (p.1).2) - 1 = 2 * (p.1).2 / (R - (p.1).2) := by field_simp; ring
    have h2 : 1 + (R + (p.1).2) / (R - (p.1).2) = 2 * R / (R - (p.1).2) := by field_simp; ring
    rw [h1, h2]; field_simp

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma tubeStereoBeta_eq_one_of_norm_le {w : UnitBall F} {x : H}
    (hle : ‖(w : F)‖ ≤ ‖((stereoIncl H x).1).1‖) :
    tubeStereoBeta w x = 1 := by
  let p := stereoIncl H x
  have hmax : ‖((w : F), (p.1).1)‖ = ‖(p.1).1‖ := max_eq_right hle
  have hR : sphereTubeRadius F H w p = 1 := by
    rw [sphereTubeRadius, hmax, p.2, Real.sqrt_one]
  rw [tubeStereoBeta]
  change 2 / ((sphereTubeRadius F H w p - (p.1).2) * (1 + ‖x‖ ^ 2)) = 1
  rw [hR, stereoIncl_val_snd]
  have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  field_simp; ring

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma tubeStereoAlpha_mul_norm_of_norm_gt {w : UnitBall F} {x : H}
    (hgt : ‖((stereoIncl H x).1).1‖ < ‖(w : F)‖) :
    tubeStereoAlpha w x * ‖(w : F)‖ =
      (sphereTubeRadius F H w (stereoIncl H x) + ((stereoIncl H x).1).2) / ‖(w : F)‖ := by
  let p := stereoIncl H x
  let R := sphereTubeRadius F H w p
  have hwpos : 0 < ‖(w : F)‖ := lt_of_le_of_lt (norm_nonneg _) hgt
  have hmax : ‖((w : F), (p.1).1)‖ = ‖(w : F)‖ := max_eq_left hgt.le
  have hRsq : R ^ 2 = ‖(w : F)‖ ^ 2 + (p.1).2 ^ 2 := by
    rw [sphereTubeRadius_sq, hmax]
  have hdiff : (R - (p.1).2) * (R + (p.1).2) = ‖(w : F)‖ ^ 2 := by linarith
  have hden : R - (p.1).2 ≠ 0 := (tubeStereo_denom_pos w x).ne'
  rw [tubeStereoAlpha]
  change 1 / (R - (p.1).2) * ‖(w : F)‖ = (R + (p.1).2) / ‖(w : F)‖
  rw [one_div, inv_mul_eq_div, div_eq_div_iff hden hwpos.ne']
  linarith

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma one_sub_tubeStereoBeta_le {w : UnitBall F} {x : H} {δ : ℝ} (hw : ‖(w : F)‖ ≤ δ) :
    1 - tubeStereoBeta w x ≤ δ ^ 2 * (1 + ‖x‖ ^ 2) / 4 := by
  let p := stereoIncl H x
  let R := sphereTubeRadius F H w p
  have hR1 : 1 ≤ R := one_le_sphereTubeRadius F H w p
  have hden : 0 < R - (p.1).2 := tubeStereo_denom_pos w x
  have hpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  by_cases hle : ‖(w : F)‖ ≤ ‖(p.1).1‖
  · rw [tubeStereoBeta_eq_one_of_norm_le hle, sub_self]
    positivity
  · push Not at hle
    have hmax : ‖((w : F), (p.1).1)‖ = ‖(w : F)‖ := max_eq_left hle.le
    have hRsq : R ^ 2 - 1 ≤ δ ^ 2 := by
      rw [sphereTubeRadius_sq, hmax]
      have hw2 : ‖(w : F)‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
      have hu2 : 0 ≤ ‖(p.1).1‖ ^ 2 := sq_nonneg _
      linarith [p.2]
    have hRsub : R - 1 ≤ δ ^ 2 / 2 := by
      have h1 : (R - 1) * (R + 1) = R ^ 2 - 1 := by ring
      have h2 : (2 : ℝ) ≤ R + 1 := by linarith
      nlinarith
    have h1sub : 1 - tubeStereoBeta w x = (R - 1) / (R - (p.1).2) := by
      rw [tubeStereoBeta]
      change 1 - 2 / ((R - (p.1).2) * (1 + ‖x‖ ^ 2)) = (R - 1) / (R - (p.1).2)
      have ht : (p.1).2 = (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := stereoIncl_val_snd H x
      have h1t : (1 - (p.1).2) * (1 + ‖x‖ ^ 2) = 2 := by rw [ht]; field_simp; ring
      field_simp
      nlinarith [h1t]
    have hden_ge : 2 / (1 + ‖x‖ ^ 2) ≤ R - (p.1).2 := by
      have ht : (p.1).2 = (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := stereoIncl_val_snd H x
      have h1t : 1 - (p.1).2 = 2 / (1 + ‖x‖ ^ 2) := by rw [ht]; field_simp; ring
      linarith
    rw [h1sub, div_le_iff₀ hden]
    have hmul : δ ^ 2 / 2 ≤ (δ ^ 2 * (1 + ‖x‖ ^ 2) / 4) * (2 / (1 + ‖x‖ ^ 2)) := by
      field_simp; ring_nf; rfl
    exact hRsub.trans (hmul.trans (mul_le_mul_of_nonneg_left hden_ge (by positivity)))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma tubeStereoMap_homotopy {K_H : Set H} {M_K η δ ε : ℝ}
    (hMK : ∀ y ∈ K_H, ‖y‖ ≤ M_K) (hMK0 : 0 ≤ M_K) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ_small : δ ^ 2 * (1 + (max 1 (2 * M_K + 1)) ^ 2) * max 1 (2 * M_K + 1) / 4 < η)
    (hε_δ : ε ≤ δ / 3)
    (hmaps0 : Set.MapsTo (unitBallIncl F ⊗ₘ 𝟙 (TopCat.of H))
      (fst (TopCat.of (UnitBall F)) (TopCat.of H) ⁻¹' unitBallComplClosedBall F δ ∪
        snd (TopCat.of (UnitBall F)) (TopCat.of H) ⁻¹' (Metric.cthickening η K_H)ᶜ)
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' K_Hᶜ))
    (hmaps1 : Set.MapsTo (tubeStereoMap (F := F) (H := H))
      (fst (TopCat.of (UnitBall F)) (TopCat.of H) ⁻¹' unitBallComplClosedBall F δ ∪
        snd (TopCat.of (UnitBall F)) (TopCat.of H) ⁻¹' (Metric.cthickening η K_H)ᶜ)
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' K_Hᶜ)) :
    Nonempty (TopPair.Homotopy
      (TopPair.ofSubsetMap (unitBallIncl F ⊗ₘ 𝟙 (TopCat.of H)) hmaps0)
      (TopPair.ofSubsetMap (tubeStereoMap (F := F) (H := H)) hmaps1)) := by
  let Hmap : ContinuousMap.Homotopy
      (TopCat.Hom.hom (unitBallIncl F ⊗ₘ 𝟙 (TopCat.of H)))
      (TopCat.Hom.hom (tubeStereoMap (F := F) (H := H))) :=
    { toFun := fun ⟨s, (w, x)⟩ ↦
        (((1 - (s : ℝ)) + (s : ℝ) * tubeStereoAlpha w x) • (w : F),
          ((1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x) • x)
      continuous_toFun := by
        have hs : Continuous (fun q : unitInterval × (UnitBall F × H) ↦ (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hα : Continuous (fun q : unitInterval × (UnitBall F × H) ↦
            tubeStereoAlpha q.2.1 q.2.2) :=
          (continuous_tubeStereoAlpha (F := F) (H := H)).comp continuous_snd
        have hβ : Continuous (fun q : unitInterval × (UnitBall F × H) ↦
            tubeStereoBeta q.2.1 q.2.2) :=
          (continuous_tubeStereoBeta (F := F) (H := H)).comp continuous_snd
        exact (((continuous_const.sub hs).add (hs.mul hα)).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).prodMk
          (((continuous_const.sub hs).add (hs.mul hβ)).smul
            (continuous_snd.comp continuous_snd))
      map_zero_left := fun ⟨w, x⟩ ↦ by
        change (((1 - (0 : ℝ)) + (0 : ℝ) * tubeStereoAlpha w x) • (w : F),
          ((1 - (0 : ℝ)) + (0 : ℝ) * tubeStereoBeta w x) • x) = ((w : F), x)
        simp
      map_one_left := fun ⟨w, x⟩ ↦ by
        change (((1 - (1 : ℝ)) + (1 : ℝ) * tubeStereoAlpha w x) • (w : F),
          ((1 - (1 : ℝ)) + (1 : ℝ) * tubeStereoBeta w x) • x) =
          (tubeStereoAlpha w x • (w : F), tubeStereoBeta w x • x)
        simp }
  refine ⟨TopPair.ofSubsetHomotopy Hmap ?_⟩
  intro s ⟨w, x⟩ hmem
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hα_gt : (1 / 3 : ℝ) < tubeStereoAlpha w x := one_third_lt_tubeStereoAlpha w x
  have hβ_pos : 0 < tubeStereoBeta w x := tubeStereoBeta_pos w x
  have hA_ge : (1 / 3 : ℝ) ≤ (1 - (s : ℝ)) + (s : ℝ) * tubeStereoAlpha w x := by nlinarith
  have hA_pos : 0 < (1 - (s : ℝ)) + (s : ℝ) * tubeStereoAlpha w x := by linarith
  have hB_pos : 0 < (1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x := by
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · rw [← h0]; norm_num
    · nlinarith
  -- Case 1: `‖w‖ > δ` forces the first coordinate outside `closedBall 0 ε`.
  by_cases hw : δ < ‖(w : F)‖
  · left
    rw [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff]
    change ¬ ‖((1 - (s : ℝ)) + (s : ℝ) * tubeStereoAlpha w x) • (w : F)‖ ≤ ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos]
    nlinarith
  -- Case 2: `‖w‖ ≤ δ`, hence `x ∉ Metric.cthickening η K_H`.
  push Not at hw
  have hx_not : x ∉ Metric.cthickening η K_H := by
    rcases hmem with hw' | hx'
    · exact (hw' (mem_closedBall_zero_iff.2 hw)).elim
    · exact hx'
  -- Subcase 2a: `‖w‖ ≤ ‖u‖` implies `β = 1`, so the second coordinate equals `x ∉ K_H`.
  by_cases hwu : ‖(w : F)‖ ≤ ‖((stereoIncl H x).1).1‖
  · right
    have hβ1 : tubeStereoBeta w x = 1 := tubeStereoBeta_eq_one_of_norm_le hwu
    have hB1 : (1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x = 1 := by rw [hβ1]; ring
    change ((1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x) • x ∉ K_H
    rw [hB1, one_smul]
    exact fun hxK ↦ hx_not (Metric.self_subset_cthickening K_H hxK)
  push Not at hwu
  let R_big := max (1 : ℝ) (2 * M_K + 1)
  -- Subcase 2b: `‖x‖ > R_big`.
  by_cases hx_big : R_big < ‖x‖
  · have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hx_big.le
    have hxMK : 2 * M_K + 1 < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx_big
    by_cases hs_half : (1 / 2 : ℝ) ≤ (s : ℝ)
    · -- First coordinate has norm `≥ (1/2) * (1/δ) > 1/2 > ε`.
      left
      rw [Set.mem_preimage, Set.mem_compl_iff, mem_closedBall_zero_iff]
      change ¬ ‖((1 - (s : ℝ)) + (s : ℝ) * tubeStereoAlpha w x) • (w : F)‖ ≤ ε
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA_pos, add_mul, mul_assoc,
        tubeStereoAlpha_mul_norm_of_norm_gt hwu]
      have ht0 : 0 ≤ ((stereoIncl H x).1).2 := by
        rw [stereoIncl_val_snd]
        exact div_nonneg (by nlinarith) (by positivity)
      have hR1 : 1 ≤ sphereTubeRadius F H w (stereoIncl H x) := one_le_sphereTubeRadius F H w _
      have hwpos : 0 < ‖(w : F)‖ := lt_of_le_of_lt (norm_nonneg _) hwu
      have hdiv : 1 ≤ (sphereTubeRadius F H w (stereoIncl H x) + ((stereoIncl H x).1).2) /
          ‖(w : F)‖ := by
        rw [le_div_iff₀ hwpos]; linarith
      have hnonneg : 0 ≤ (1 - (s : ℝ)) * ‖(w : F)‖ := mul_nonneg (by linarith) (norm_nonneg _)
      nlinarith
    · -- Second coordinate has norm `≥ (1/2) * ‖x‖ > M_K`, so outside `K_H`.
      right
      push Not at hs_half
      change ((1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x) • x ∉ K_H
      intro hmemK
      have hleK := hMK _ hmemK
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB_pos] at hleK
      have hB_half : (1 / 2 : ℝ) ≤ (1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x := by nlinarith
      nlinarith
  -- Subcase 2c: `‖x‖ ≤ R_big`, so displacement from `x` is `< η`.
  · right
    push Not at hx_big
    change ((1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x) • x ∉ K_H
    intro hmemK
    have hdiff_eq : ((1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x) • x - x =
        -((s : ℝ) * (1 - tubeStereoBeta w x)) • x := by
      have hsc : ((1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x) • x =
          (1 - (s : ℝ) * (1 - tubeStereoBeta w x)) • x := by
        congr 1; ring
      rw [hsc, sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
    have hdist_lt : dist x (((1 - (s : ℝ)) + (s : ℝ) * tubeStereoBeta w x) • x) < η := by
      rw [dist_comm, dist_eq_norm, hdiff_eq, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hs0 (sub_nonneg.2 (tubeStereoBeta_le_one w x)))]
      have h1 := one_sub_tubeStereoBeta_le (x := x) hw
      have hx2 : ‖x‖ ^ 2 ≤ R_big ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_big 2
      have h2 : δ ^ 2 * (1 + ‖x‖ ^ 2) / 4 ≤ δ ^ 2 * (1 + R_big ^ 2) / 4 := by gcongr
      have h3 : (s : ℝ) * (1 - tubeStereoBeta w x) * ‖x‖ ≤
          1 * (δ ^ 2 * (1 + R_big ^ 2) / 4) * R_big := by
        have hsβ : (s : ℝ) * (1 - tubeStereoBeta w x) ≤ 1 * (δ ^ 2 * (1 + R_big ^ 2) / 4) :=
          mul_le_mul hs1 (h1.trans h2) (sub_nonneg.2 (tubeStereoBeta_le_one w x)) zero_le_one
        exact mul_le_mul hsβ hx_big (norm_nonneg _) (by positivity)
      linarith
    exact hx_not (Metric.thickening_subset_cthickening η K_H
      ((Metric.mem_thickening_iff).2 ⟨_, hmemK, hdist_lt⟩))

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
private lemma closedBall_prod_subset_image_tubeStereoMap {K_H : Set H} {η δ ε : ℝ}
    (hε_δ : ε ≤ δ / 4) (hε_quarter : ε ≤ 1 / 4) (hε_η : ε ≤ η / 3)
    {v : F} {y : H} (hv : v ∈ Metric.closedBall (0 : F) ε) (hy : y ∈ K_H) :
    ∃ (w : UnitBall F) (x : H),
      w ∈ unitBallClosedBall F δ ∧ x ∈ Metric.cthickening η K_H ∧
        tubeStereoMap (F := F) (H := H) (w, x) = (v, y) := by
  have hv_le : ‖v‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hv
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg v) hv_le
  let q := stereoIncl (F × H) (v, y)
  let D := ‖(v, y)‖ ^ 2
  have hDpos : (0 : ℝ) < 1 + D := by positivity
  let s := Real.sqrt (‖(2 / (1 + D)) • y‖ ^ 2 + ((D - 1) / (1 + D)) ^ 2)
  have h2D : 2 / (1 + D) ≤ 2 := div_le_self (by norm_num) (by linarith [sq_nonneg ‖(v, y)‖])
  have hvy_le : ‖v‖ ≤ ‖y‖ →
      D = ‖y‖ ^ 2 ∧ ‖(2 / (1 + D)) • y‖ ^ 2 + ((D - 1) / (1 + D)) ^ 2 = 1 ∧ s = 1 := by
    intro hvy
    have hD : D = ‖y‖ ^ 2 := by simp [D, Prod.norm_def, max_eq_right hvy]
    have hsum : ‖(2 / (1 + D)) • y‖ ^ 2 + ((D - 1) / (1 + D)) ^ 2 = 1 := by
      rw [hD]; have hy2 := (stereoIncl H y).2; rwa [stereoIncl_val_fst, stereoIncl_val_snd] at hy2
    exact ⟨hD, hsum, by change Real.sqrt _ = 1; rw [hsum, Real.sqrt_one]⟩
  have hvy_gt : ‖y‖ < ‖v‖ →
      D = ‖v‖ ^ 2 ∧ D ≤ 1 / 16 ∧ (D - 1) / (1 + D) ≤ -(15 / 17 : ℝ) := by
    intro hvy
    have hD : D = ‖v‖ ^ 2 := by simp [D, Prod.norm_def, max_eq_left hvy.le]
    have hD_le : D ≤ 1 / 16 := by rw [hD]; nlinarith [norm_nonneg v]
    exact ⟨hD, hD_le, by rw [div_le_iff₀ hDpos]; linarith⟩
  have h1_sub : 1 / 2 ≤ s := by
    by_cases hvy : ‖v‖ ≤ ‖y‖
    · linarith [(hvy_le hvy).2.2]
    · obtain ⟨_, _, hc_le⟩ := hvy_gt (lt_of_not_ge hvy)
      rw [show s = Real.sqrt (‖(2 / (1 + D)) • y‖ ^ 2 + ((D - 1) / (1 + D)) ^ 2) from rfl,
        Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [sq_nonneg ‖(2 / (1 + D)) • y‖]
  have hq1 : (q.1).1 = ((2 / (1 + D)) • v, (2 / (1 + D)) • y) := by rw [stereoIncl_val_fst]; rfl
  have hq2 : (q.1).2 = (D - 1) / (1 + D) := stereoIncl_val_snd (F × H) (v, y)
  have hq_mem : q ∈ sphereTubeRange F H := by
    change ‖((q.1).1).1‖ ^ 2 < ‖((q.1).1).2‖ ^ 2 + (q.1).2 ^ 2
    rw [hq1, hq2]
    have ha_le : ‖(2 / (1 + D)) • v‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [norm_nonneg v]
    have ha2 : ‖(2 / (1 + D)) • v‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg ((2 / (1 + D)) • v)]
    by_cases hvy : ‖v‖ ≤ ‖y‖
    · rw [(hvy_le hvy).2.1]; linarith
    · obtain ⟨_, _, hc_le⟩ := hvy_gt (lt_of_not_ge hvy)
      nlinarith [sq_nonneg ‖(2 / (1 + D)) • y‖]
  let wp := (sphereTubeHomeo F H).symm ⟨q, hq_mem⟩
  let w : UnitBall F := wp.1; let p : SphereComp H := wp.2
  have hΦwp : sphereTubeEmbed F H (w, p) = q :=
    congrArg Subtype.val ((sphereTubeHomeo F H).apply_symm_apply ⟨q, hq_mem⟩)
  have hs_pos : 0 < s := by linarith
  have hw_val : (w : F) = s⁻¹ • ((2 / (1 + D)) • v) := by
    change (Real.sqrt (‖((q.1).1).2‖ ^ 2 + (q.1).2 ^ 2))⁻¹ • ((q.1).1).1 = _; rw [hq1, hq2]
  have hp_fst : (p.1).1 = s⁻¹ • ((2 / (1 + D)) • y) := by
    change (Real.sqrt (‖((q.1).1).2‖ ^ 2 + (q.1).2 ^ 2))⁻¹ • ((q.1).1).2 = _; rw [hq1, hq2]
  have hp_snd : (p.1).2 = s⁻¹ * ((D - 1) / (1 + D)) := by
    change (Real.sqrt (‖((q.1).1).2‖ ^ 2 + (q.1).2 ^ 2))⁻¹ * (q.1).2 = _; rw [hq1, hq2]
  have hw_ball : w ∈ unitBallClosedBall F δ := by
    change (w : F) ∈ Metric.closedBall 0 δ; rw [mem_closedBall_zero_iff]
    rw [hw_val, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hs_pos), abs_of_pos (by positivity)]
    have hsinv : s⁻¹ ≤ 2 := by rw [inv_le_comm₀ hs_pos (by norm_num)]; linarith
    have hmul : 2 / (1 + D) * ‖v‖ ≤ 2 * ε := by nlinarith [norm_nonneg v]
    have hmul2 : s⁻¹ * (2 / (1 + D) * ‖v‖) ≤ 2 * (2 * ε) :=
      mul_le_mul hsinv hmul (by positivity) (by norm_num)
    linarith
  have hp_ne_inf : p ≠ sphereInfty H := by
    intro h
    have h2 := congrArg (fun z : SphereComp H ↦ (z.1).2) h
    rw [hp_snd, sphereInfty_val] at h2
    have hlt : (D - 1) / (1 + D) < s := by
      have hlt1 : (D - 1) / (1 + D) < 1 := by rw [div_lt_one hDpos]; linarith
      by_cases hvy : ‖v‖ ≤ ‖y‖
      · linarith [(hvy_le hvy).2.2]
      · linarith [(hvy_gt (lt_of_not_ge hvy)).2.2]
    have hmul : s⁻¹ * ((D - 1) / (1 + D)) < 1 := by
      rw [inv_mul_lt_iff₀ hs_pos, mul_one]; exact hlt
    linarith
  obtain ⟨x, hx_stereo⟩ : p ∈ Set.range (stereoIncl H) := by rw [range_stereoIncl]; exact hp_ne_inf
  have hx_mem : x ∈ Metric.cthickening η K_H := by
    by_cases hvy : ‖v‖ ≤ ‖y‖
    · obtain ⟨hD, _, hs1⟩ := hvy_le hvy
      have hp_eq : p = stereoIncl H y := Subtype.ext (Prod.ext
        (by rw [hp_fst, hs1, inv_one, one_smul, hD, stereoIncl_val_fst])
        (by rw [hp_snd, hs1, inv_one, one_mul, hD, stereoIncl_val_snd]))
      rw [(isOpenEmbedding_stereoIncl H).injective (hx_stereo.trans hp_eq)]
      exact Metric.self_subset_cthickening K_H hy
    · push Not at hvy
      obtain ⟨_, _, hc_le⟩ := hvy_gt hvy
      have hx_eq : x = (1 / (s - (D - 1) / (1 + D))) • ((2 / (1 + D)) • y) := by
        have hp1 : (p.1).1 = (2 / (1 + ‖x‖ ^ 2)) • x := by rw [← hx_stereo, stereoIncl_val_fst]
        have hp2 : (p.1).2 = (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := by
          rw [← hx_stereo, stereoIncl_val_snd]
        have hxpos : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
        have h1p2 : 1 - (p.1).2 = 2 / (1 + ‖x‖ ^ 2) := by rw [hp2]; field_simp; ring
        have hx1 : (1 / (1 - (p.1).2)) • (p.1).1 = x := by
          rw [h1p2, hp1, smul_smul]
          have hc : 1 / (2 / (1 + ‖x‖ ^ 2)) * (2 / (1 + ‖x‖ ^ 2)) = 1 := by field_simp
          rw [hc, one_smul]
        rw [← hx1, hp_fst, hp_snd, smul_smul]; congr 1
        have hsub : 1 - s⁻¹ * ((D - 1) / (1 + D)) = (s - (D - 1) / (1 + D)) / s := by field_simp
        rw [hsub]; field_simp
      have hden_ge : (1 : ℝ) ≤ s - (D - 1) / (1 + D) := by linarith
      have hx_norm : ‖x‖ < 2 * ε := by
        rw [hx_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (s - (D - 1) / (1 + D))),
          abs_of_pos (by positivity : (0 : ℝ) < 2 / (1 + D))]
        have h1 : 1 / (s - (D - 1) / (1 + D)) ≤ 1 := div_le_one_of_le₀ hden_ge (by linarith)
        have h3 : 2 / (1 + D) * ‖y‖ < 2 * ε := by
          have h4 := mul_le_mul_of_nonneg_right h2D (norm_nonneg y); linarith
        have h5 := mul_le_of_le_one_left (show (0 : ℝ) ≤ 2 / (1 + D) * ‖y‖ by positivity) h1
        linarith
      have hdist : dist x y < η := by
        have htri : dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le x y
        linarith
      exact Metric.thickening_subset_cthickening η K_H
        ((Metric.mem_thickening_iff).2 ⟨y, hy, hdist⟩)
  refine ⟨w, x, hw_ball, hx_mem, ?_⟩
  apply (isOpenEmbedding_stereoIncl (F × H)).injective
  rw [stereoIncl_comp_tubeStereoMap, hx_stereo, hΦwp]

omit [FiniteDimensional ℝ H] in
private lemma thomClassBall_pullback_unitBallIncl_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hεδ : ε ≤ δ)
    (hmaps : Set.MapsTo (unitBallIncl F) (unitBallComplClosedBall F δ)
      (Metric.closedBall (0 : F) ε)ᶜ) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (unitBallIncl F) hmaps)
        (Module.finrank ℝ F) (thomClassBall F hε) =
      thomClassUnitBall F hδ := by
  have hcomp : TopPair.ofSubsetMap (unitBallIncl F) hmaps =
      TopPair.ofSubsetMap (unitBallIncl F) (Set.mapsTo_preimage _ _) ≫
        TopPair.ofSubsetMap (𝟙 (TopCat.of F))
          (mapsTo_id_of_subset
            (Set.compl_subset_compl.2 (Metric.closedBall_subset_closedBall hεδ))) :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hmaps (Category.comp_id _)).symm
  rw [hcomp, TopPair.singularCohomologyMap_comp_apply, thomClassBall_pullback_le F hε hδ hεδ,
    thomClassUnitBall_def]

private def ofSubsetIsoEq {X : TopCat.{0}} {A B : Set X} (h : A = B) :
    TopPair.ofSubset A ≅ TopPair.ofSubset B where
  hom := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset h.subset)
  inv := TopPair.ofSubsetMap (𝟙 X) (mapsTo_id_of_subset h.superset)
  hom_inv_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
    (mapsTo_id_of_subset Set.Subset.rfl) (Category.comp_id (𝟙 X))).trans (TopPair.ofSubsetMap_id _)
  inv_hom_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
    (mapsTo_id_of_subset Set.Subset.rfl) (Category.comp_id (𝟙 X))).trans (TopPair.ofSubsetMap_id _)

private lemma isIso_cohMap_of_iso {P Q : TopPair.{0}} (e : P ≅ Q) (m : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod) e.hom m) :=
  ⟨TopPair.singularCohomologyMap e.inv m,
    by rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id, TopPair.singularCohomologyMap_id],
    by rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id, TopPair.singularCohomologyMap_id]⟩

private lemma mapsTo_stereoIncl_compl_compacts {E : Type 0} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (K : Compacts (TopCat.of ↥U)) :
    Set.MapsTo (stereoIncl E)
      ((K.map (TopCat.ofHom (ContinuousMap.subtypeVal U)) continuous_subtype_val : Set E))ᶜ
      ((K.map (stereoOpenIncl U) (stereoOpenIncl U).hom.continuous : Set (SphereComp E)))ᶜ := by
  intro x hx ⟨y, hyK, hEq⟩
  rw [stereoOpenIncl_apply] at hEq
  exact hx ⟨y, hyK, (isOpenEmbedding_stereoIncl E).injective hEq⟩

private lemma stereoIncl_compacts_cancel {E : Type 0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (K : Compacts (TopCat.of ↥U)) (m : ℕ) :
    (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E) hU) K m).hom ≫
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl hU) K m).inv ≫
      TopPair.singularCohomologyMap
        (TopPair.ofSubsetMap (stereoIncl E) (mapsTo_stereoIncl_compl_compacts K)) m = 𝟙 _ := by
  let eE := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E) hU) K m
  let eS := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_stereoOpenIncl hU) K m
  have hfac : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal U))
        (TopCat.mapsTo_compl_compacts_map
          (isOpenEmbedding_subtypeVal_hom (X := TopCat.of E) hU).injective K) ≫
      TopPair.ofSubsetMap (stereoIncl E) (mapsTo_stereoIncl_compl_compacts K) =
      TopPair.ofSubsetMap (stereoOpenIncl U)
        (TopCat.mapsTo_compl_compacts_map (isOpenEmbedding_stereoOpenIncl hU).injective K) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _
      (TopCat.hom_ext (ContinuousMap.ext fun x ↦ (stereoOpenIncl_apply U x).symm))
  have heS : TopPair.singularCohomologyMap
      (TopPair.ofSubsetMap (stereoIncl E) (mapsTo_stereoIncl_compl_compacts K)) m ≫
      eE.hom = eS.hom := by
    dsimp only [eE, eS]
    rw [TopCat.singularCohomologyComplCompactsMapIso_hom,
      TopCat.singularCohomologyComplCompactsMapIso_hom,
      ← TopPair.singularCohomologyMap_comp, hfac]
  refine (cancel_mono eE.hom).1 ?_
  rw [Category.id_comp, Category.assoc, Category.assoc, heS, Iso.inv_hom_id, Category.comp_id]

private lemma slicePushforward_local_eq {S : Set (F × H)} (hS : IsOpen S) (m : ℕ)
    (K : Compacts (TopCat.of ↥(sliceSet S)))
    (L_S0 : Compacts (TopCat.of ↥(sliceSet S))) (L_S : Compacts (TopCat.of ↥S))
    {M_K η δ ε : ℝ} (hMK0 : 0 ≤ M_K)
    (hMK : ∀ y ∈ (K.map (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S)))
      continuous_subtype_val : Set H), ‖y‖ ≤ M_K)
    (hLH_comp : IsCompact (Metric.cthickening η (K.map (TopCat.ofHom
      (ContinuousMap.subtypeVal (sliceSet S))) continuous_subtype_val : Set H)))
    (hPK_PL : nbhdPairOfCompact (E := H) K ≤ nbhdPairOfCompact (E := H) L_S0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ_small : δ ^ 2 * (1 + (max (1 : ℝ) (2 * M_K + 1)) ^ 2) *
      (max (1 : ℝ) (2 * M_K + 1)) / 4 < η)
    (hδ_L : IsTubeRadius (sphereTubeEmbed F H) Set.univ (closedCompactify (F × H) Sᶜ)
      (nbhdPairOfCompact (E := H) L_S0) δ)
    (hε0 : 0 < ε) (hε_δ4 : ε ≤ δ / 4) (hε_δ3 : ε ≤ δ / 3) (hε_quarter : ε ≤ 1 / 4)
    (hε_η3 : ε ≤ η / 3)
    (hPV_L : ((nbhdPairOfCompact (E := H) L_S0).V : Set (SphereComp H))ᶜ =
      stereoIncl H '' Metric.cthickening η (K.map (TopCat.ofHom
        (ContinuousMap.subtypeVal (sliceSet S))) continuous_subtype_val : Set H))
    (hLS_comp_eq : (L_S.map (TopCat.ofHom (ContinuousMap.subtypeVal S))
      (TopCat.ofHom (ContinuousMap.subtypeVal S)).hom.continuous : Set (TopCat.of (F × H))) =
      tubeStereoMap (F := F) (H := H) '' (unitBallClosedBall F δ ×ˢ Metric.cthickening η
        (K.map (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S)))
          continuous_subtype_val : Set H)))
    (hQL_le : nbhdPairOfCompact (E := F × H) L_S ≤
      tubeTargetPair (sphereTubeEmbed F H) (nbhdPairOfCompact (E := H) L_S0) hδ_L)
    (hKL_LS : ∀ x : ↥S, x.1.1 ∈ Metric.closedBall (0 : F) ε →
      x.1.2 ∈ (K.map (TopCat.ofHom (ContinuousMap.subtypeVal (sliceSet S)))
        continuous_subtype_val : Set H) → x ∈ L_S)
    [IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      (tubeExcisionMap (isOpenEmbedding_sphereTubeEmbed F H)
        (nbhdPairOfCompact (E := H) L_S0) hδ_L) (Module.finrank ℝ F + m))] :
    let S₀ := sliceSet S; let r := Module.finrank ℝ F
    let B₁ := TopCat.of (UnitBall F)
    let K_H : Compacts (TopCat.of H) :=
      K.map (TopCat.ofHom (ContinuousMap.subtypeVal S₀)) continuous_subtype_val
    let P_K := nbhdPairOfCompact (E := H) K; let P_L := nbhdPairOfCompact (E := H) L_S0
    let j_S : TopPair.ofSubset (L_S : Set (TopCat.of ↥S))ᶜ ⟶
        TopPair.ofSubset (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
          snd (TopCat.of F) (TopCat.of H) ⁻¹' (K_H : Set H)ᶜ) :=
      TopPair.ofSubsetMap (TopCat.ofHom ⟨fun x : TopCat.of ↥S ↦ x.1, continuous_subtype_val⟩ :
          TopCat.of ↥S ⟶ TopCat.of F ⊗ TopCat.of H)
        (fun x hx ↦ by_contra fun hnot ↦ hx (hKL_LS x (by_contra fun h ↦ hnot (Or.inl h))
          (by_contra fun h ↦ hnot (Or.inr h))))
    ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
        Metric.isClosed_closedBall.isOpen_compl K_H.isCompact.isClosed.isOpen_compl
        r m (r + m) rfl (thomClassBall F hε0)) ≫
      TopPair.singularCohomologyMap j_S (r + m) ≫
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl hS) L_S (r + m)).inv ≫
      TopPair.singularCohomologyMap
        (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact (E := F × H) L_S).V).inv (r + m) ≫
      TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQL_le) (r + m) =
    (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) (isOpen_sliceSet hS)) K m).hom ≫
      (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
        (isOpenEmbedding_stereoOpenIncl (isOpen_sliceSet hS)) K m).inv ≫
      TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv P_K.V).inv m ≫
      TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPK_PL) m ≫
      TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_L.V_subset_U).inv m ≫
      ModuleCat.ofHom (relProdCross B₁ (TopCat.of ↥P_L.U) (isOpen_unitBallComplClosedBall F δ)
        (P_L.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl
        (thomClassUnitBall F hδ_L.pos)) ≫
      inv (TopPair.singularCohomologyMap
        (tubeExcisionMap (isOpenEmbedding_sphereTubeEmbed F H) P_L hδ_L) (r + m)) := by
  intro S₀ r B₁ K_H P_K P_L j_S
  have hS₀ : IsOpen S₀ := isOpen_sliceSet hS
  let Φ := sphereTubeEmbed F H; have hΦ : IsOpenEmbedding Φ := isOpenEmbedding_sphereTubeEmbed F H
  let eK_H := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀) K m
  let eK_S := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_stereoOpenIncl hS₀) K m
  let stereoU : TopCat.of H ⟶ TopCat.of ↥P_L.U :=
    TopCat.ofHom ⟨fun x ↦ ⟨stereoIncl H x, trivial⟩, (stereoIncl H).hom.continuous.subtype_mk _⟩
  have hstereoU_open : IsOpenEmbedding stereoU :=
    (Homeomorph.Set.univ (SphereComp H)).symm.isOpenEmbedding.comp (isOpenEmbedding_stereoIncl H)
  have hmaps_stereoU : Set.MapsTo stereoU (Metric.cthickening η (K_H : Set H))ᶜ
      (Subtype.val ⁻¹' P_L.V : Set (TopCat.of ↥P_L.U)) := by
    intro x hx; change stereoIncl H x ∈ P_L.V; by_contra hmem
    have hmem' : stereoIncl H x ∈ P_L.Vᶜ := hmem; rw [hPV_L] at hmem'
    obtain ⟨y, hy, heq⟩ := hmem'; exact hx ((isOpenEmbedding_stereoIncl H).injective heq ▸ hy)
  let i_BH : TopPair.ofSubset
      (fst B₁ (TopCat.of H) ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ (TopCat.of H) ⁻¹' (Metric.cthickening η (K_H : Set H))ᶜ) ⟶
      TopPair.ofSubset
        (fst B₁ (TopCat.of ↥P_L.U) ⁻¹' unitBallComplClosedBall F δ ∪
          snd B₁ (TopCat.of ↥P_L.U) ⁻¹' (Subtype.val ⁻¹' P_L.V : Set (TopCat.of ↥P_L.U))) :=
    TopPair.ofSubsetMap (𝟙 B₁ ⊗ₘ stereoU)
      ((TopCat.mapsTo_tensorHom_preimage_fst (𝟙 B₁) stereoU (Set.mapsTo_id _)).union_union
        (TopCat.mapsTo_tensorHom_preimage_snd (𝟙 B₁) stereoU hmaps_stereoU))
  have hi_BH_iso : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
      i_BH (r + m)) := by
    let K_prod : Compacts ↥(B₁ ⊗ TopCat.of H) :=
      ⟨unitBallClosedBall F δ ×ˢ Metric.cthickening η (K_H : Set H),
        (isCompact_unitBallClosedBall F hδ1).prod hLH_comp⟩
    have hf_open : IsOpenEmbedding (𝟙 B₁ ⊗ₘ stereoU) := IsOpenEmbedding.id.prodMap hstereoU_open
    have hset1 : (K_prod : Set ↥(B₁ ⊗ TopCat.of H))ᶜ =
        fst B₁ (TopCat.of H) ⁻¹' unitBallComplClosedBall F δ ∪
          snd B₁ (TopCat.of H) ⁻¹' (Metric.cthickening η (K_H : Set H))ᶜ := by
      ext ⟨w, x⟩
      change ¬ (w ∈ unitBallClosedBall F δ ∧ x ∈ Metric.cthickening η (K_H : Set H)) ↔
        w ∉ unitBallClosedBall F δ ∨ x ∉ Metric.cthickening η (K_H : Set H); tauto
    have hset2 : (K_prod.map (𝟙 B₁ ⊗ₘ stereoU) (𝟙 B₁ ⊗ₘ stereoU).hom.continuous :
          Set ↥(B₁ ⊗ TopCat.of ↥P_L.U))ᶜ =
        fst B₁ (TopCat.of ↥P_L.U) ⁻¹' unitBallComplClosedBall F δ ∪
          snd B₁ (TopCat.of ↥P_L.U) ⁻¹' (Subtype.val ⁻¹' P_L.V : Set (TopCat.of ↥P_L.U)) := by
      ext ⟨w, ⟨p, hp⟩⟩
      change ¬ (w, ⟨p, hp⟩) ∈ (𝟙 B₁ ⊗ₘ stereoU) '' (K_prod : Set _) ↔
        w ∈ unitBallComplClosedBall F δ ∨ p ∈ P_L.V
      constructor
      · intro hnot
        by_cases hw : w ∈ unitBallComplClosedBall F δ
        · exact Or.inl hw
        · right; by_contra hp'; have hpV : p ∈ P_L.Vᶜ := hp'; rw [hPV_L] at hpV
          obtain ⟨x, hx, rfl⟩ := hpV; exact hnot ⟨(w, x), ⟨not_not.mp hw, hx⟩, rfl⟩
      · rintro (hw | hp') ⟨⟨w', x'⟩, ⟨hw', hx'⟩, hEq⟩
        · have hwEq : w' = w := congrArg Prod.fst hEq; exact hw (hwEq ▸ hw')
        · have hpEq : stereoIncl H x' = p := congrArg (fun z : UnitBall F × ↥P_L.U ↦ z.2.1) hEq
          exact (show p ∈ P_L.Vᶜ from hPV_L.symm ▸ ⟨x', hx', hpEq⟩) hp'
    let e1 := ofSubsetIsoEq hset1; let e2 := ofSubsetIsoEq hset2
    have hfac : i_BH = e1.inv ≫ TopPair.ofSubsetMap (𝟙 B₁ ⊗ₘ stereoU)
        (TopCat.mapsTo_compl_compacts_map hf_open.injective K_prod) ≫ e2.hom := by
      dsimp only [i_BH, e1, e2, ofSubsetIsoEq]
      rw [← Category.assoc, TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
          (fun z hz ↦ TopCat.mapsTo_compl_compacts_map hf_open.injective K_prod (hset1 ▸ hz))
          (Category.id_comp _)]
      exact (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm
    rw [hfac, TopPair.singularCohomologyMap_comp, TopPair.singularCohomologyMap_comp]
    have : T2Space ↥(B₁ ⊗ TopCat.of ↥P_L.U) := inferInstanceAs (T2Space (UnitBall F × ↥P_L.U))
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        (TopPair.ofSubsetMap (𝟙 B₁ ⊗ₘ stereoU)
          (TopCat.mapsTo_compl_compacts_map hf_open.injective K_prod)) (r + m)) := by
      rw [← TopCat.singularCohomologyComplCompactsMapIso_hom hf_open K_prod (r + m)]; infer_instance
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        e1.inv (r + m)) := isIso_cohMap_of_iso e1.symm (r + m)
    have : IsIso (TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
        e2.hom (r + m)) := isIso_cohMap_of_iso e2 (r + m)
    exact IsIso.comp_isIso
  refine (cancel_mono (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m) ≫
    TopPair.singularCohomologyMap i_BH (r + m))).1 ?_
  let incFH : TopCat.of (F × H) ⟶ TopCat.of F ⊗ TopCat.of H := TopCat.ofHom ⟨id, continuous_id⟩
  let tubeStereoFH : B₁ ⊗ TopCat.of H ⟶ TopCat.of (F × H) :=
    TopCat.ofHom ⟨tubeStereoMap (F := F) (H := H), (tubeStereoMap (F := F) (H := H)).hom.continuous⟩
  have hmaps_inc : Set.MapsTo incFH
      (L_S.map (TopCat.ofHom (ContinuousMap.subtypeVal S))
        (TopCat.ofHom (ContinuousMap.subtypeVal S)).hom.continuous : Set (TopCat.of (F × H)))ᶜ
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' (K_H : Set H)ᶜ) := by
    rintro ⟨v, y⟩ hnot; by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at h
    obtain ⟨w, x, hw, hx, heq⟩ := closedBall_prod_subset_image_tubeStereoMap hε_δ4
      hε_quarter hε_η3 h.1 h.2
    exact hnot (hLS_comp_eq.symm ▸ ⟨(w, x), ⟨hw, hx⟩, heq⟩)
  have hmaps_g1_LS : Set.MapsTo tubeStereoFH
      (fst B₁ (TopCat.of H) ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ (TopCat.of H) ⁻¹' (Metric.cthickening η (K_H : Set H))ᶜ)
      (L_S.map (TopCat.ofHom (ContinuousMap.subtypeVal S))
        (TopCat.ofHom (ContinuousMap.subtypeVal S)).hom.continuous : Set (TopCat.of (F × H)))ᶜ := by
    rintro ⟨w, x⟩ hmem hLS_mem; rw [hLS_comp_eq] at hLS_mem
    obtain ⟨⟨w', x'⟩, ⟨hw', hx'⟩, heq⟩ := hLS_mem
    have hΦeq : Φ (w', stereoIncl H x') = Φ (w, stereoIncl H x) := by
      rw [← stereoIncl_comp_tubeStereoMap, ← stereoIncl_comp_tubeStereoMap, heq]; rfl
    have hpair := hΦ.injective hΦeq
    rcases hmem with hw | hx
    · have hwEq : w' = w := congrArg Prod.fst hpair; exact hw (hwEq ▸ hw')
    · exact hx (((isOpenEmbedding_stereoIncl H).injective (congrArg Prod.snd hpair)) ▸ hx')
  have hmaps_fst : Set.MapsTo (unitBallIncl F) (unitBallComplClosedBall F δ)
      (Metric.closedBall (0 : F) ε)ᶜ := fun w hw hεw ↦
    hw (Metric.closedBall_subset_closedBall (by linarith) hεw)
  have hmaps_HK : Set.MapsTo (𝟙 (TopCat.of H)) (Metric.cthickening η (K_H : Set H))ᶜ
      (K_H : Set H)ᶜ :=
    mapsTo_id_of_subset (Set.compl_subset_compl.2 (Metric.self_subset_cthickening (K_H : Set H)))
  have hmaps0 : Set.MapsTo (unitBallIncl F ⊗ₘ 𝟙 (TopCat.of H))
      (fst B₁ (TopCat.of H) ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ (TopCat.of H) ⁻¹' (Metric.cthickening η (K_H : Set H))ᶜ)
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' (K_H : Set H)ᶜ) :=
    (TopCat.mapsTo_tensorHom_preimage_fst (unitBallIncl F) (𝟙 (TopCat.of H)) hmaps_fst).union_union
      (TopCat.mapsTo_tensorHom_preimage_snd (unitBallIncl F) (𝟙 (TopCat.of H)) hmaps_HK)
  have hmaps1 : Set.MapsTo (tubeStereoMap (F := F) (H := H))
      (fst B₁ (TopCat.of H) ⁻¹' unitBallComplClosedBall F δ ∪
        snd B₁ (TopCat.of H) ⁻¹' (Metric.cthickening η (K_H : Set H))ᶜ)
      (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' (K_H : Set H)ᶜ) :=
    hmaps_inc.comp hmaps_g1_LS
  have hrhs_simp :
      (eK_H.hom ≫ eK_S.inv ≫
          TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv P_K.V).inv m ≫
          TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPK_PL) m ≫
          TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_L.V_subset_U).inv m ≫
          ModuleCat.ofHom (relProdCross B₁ (TopCat.of ↥P_L.U) (isOpen_unitBallComplClosedBall F δ)
            (P_L.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl
            (thomClassUnitBall F hδ_L.pos)) ≫
          inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m))) ≫
        (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m) ≫
          TopPair.singularCohomologyMap i_BH (r + m)) =
      ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
        Metric.isClosed_closedBall.isOpen_compl K_H.isCompact.isClosed.isOpen_compl
        r m (r + m) rfl (thomClassBall F hε0)) ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (unitBallIncl F ⊗ₘ 𝟙 (TopCat.of H)) hmaps0) (r + m) := by
    have hH_factor : eK_H.hom ≫ eK_S.inv ≫
        TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv P_K.V).inv m ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPK_PL) m ≫
        TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_L.V_subset_U).inv m ≫
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap stereoU hmaps_stereoU) m =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of H)) hmaps_HK) m := by
      have hpull_K : TopPair.ofSubsetMap (𝟙 (TopCat.of H)) hmaps_HK ≫
          TopPair.ofSubsetMap (stereoIncl H) (mapsTo_stereoIncl_compl_compacts K) =
          ((TopPair.ofSubsetMap stereoU hmaps_stereoU ≫
            (ofInclusionIsoOfSubset P_L.V_subset_U).inv) ≫ OpenNhdPair.inclMap hPK_PL) ≫
            (ofSubsetIsoOfInclusionUniv P_K.V).inv := by
        refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦ ?_))
        have hL := (congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap (stereoIncl H) _))
          (TopPair.ofSubsetMap_fst_apply (𝟙 (TopCat.of H)) hmaps_HK x)).trans
          (TopPair.ofSubsetMap_fst_apply (stereoIncl H) (mapsTo_stereoIncl_compl_compacts K) x)
        have hR2 : TopPair.Hom.fst (ofInclusionIsoOfSubset P_L.V_subset_U).inv (stereoU x) =
            stereoU x :=
          congrArg (fun f ↦ f (stereoU x)) (ofInclusionIsoOfSubset_inv_fst P_L.V_subset_U)
        have hR12 := (congrArg (TopPair.Hom.fst (ofInclusionIsoOfSubset P_L.V_subset_U).inv)
          (TopPair.ofSubsetMap_fst_apply stereoU hmaps_stereoU x)).trans hR2
        have hR := (congrArg (fun y ↦ TopPair.Hom.fst (ofSubsetIsoOfInclusionUniv P_K.V).inv
          (TopPair.Hom.fst (OpenNhdPair.inclMap hPK_PL) y)) hR12).trans
          ((ofSubsetIsoOfInclusionUniv_inv_fst_apply P_K.V _).trans
            (OpenNhdPair.inclMap_fst_apply hPK_PL (stereoU x)))
        exact hL.trans hR.symm
      rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp,
        ← TopPair.singularCohomologyMap_comp, ← hpull_K, TopPair.singularCohomologyMap_comp,
        ← Category.assoc eK_S.inv, ← Category.assoc eK_H.hom,
        stereoIncl_compacts_cancel hS₀ K m, Category.id_comp]
    ext β
    let β₀ := TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_L.V_subset_U).inv m
      (TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPK_PL) m
        (TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv P_K.V).inv m
          (eK_S.inv (eK_H.hom β))))
    let y := relProdCross B₁ (TopCat.of ↥P_L.U) (isOpen_unitBallComplClosedBall F δ)
      (P_L.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl
      (thomClassUnitBall F hδ_L.pos) β₀
    have hinv : TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m)
        (inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m)) y) = y := by
      simpa only [ConcreteCategory.comp_apply, ModuleCat.id_apply] using ConcreteCategory.congr_hom
        (IsIso.inv_hom_id (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m))) y
    change TopPair.singularCohomologyMap i_BH (r + m)
        (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m)
          (inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m)) y)) =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (unitBallIncl F ⊗ₘ 𝟙 (TopCat.of H))
        hmaps0) (r + m) (relProdCross (TopCat.of F) (TopCat.of H)
          Metric.isClosed_closedBall.isOpen_compl K_H.isCompact.isClosed.isOpen_compl
          r m (r + m) rfl (thomClassBall F hε0) β)
    rw [hinv]
    have hnat1 := relProdCross_naturality (isOpen_unitBallComplClosedBall F δ)
      Metric.isClosed_cthickening.isOpen_compl (isOpen_unitBallComplClosedBall F δ)
      (P_L.isOpen_V.preimage continuous_subtype_val) (𝟙 (TopCat.of (UnitBall F))) stereoU
      (fun _ hx ↦ hx) hmaps_stereoU r m (r + m) rfl (thomClassUnitBall F hδ_L.pos) β₀
    rw [TopPair.ofSubsetMap_id (B := unitBallComplClosedBall F δ) (fun _ hx ↦ hx),
      TopPair.singularCohomologyMap_id, ModuleCat.id_apply] at hnat1
    have hβ_eq : TopPair.singularCohomologyMap (TopPair.ofSubsetMap stereoU hmaps_stereoU) m β₀ =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of H)) hmaps_HK) m β := by
      simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hH_factor β
    have hnat2 := relProdCross_naturality (isOpen_unitBallComplClosedBall F δ)
      Metric.isClosed_cthickening.isOpen_compl Metric.isClosed_closedBall.isOpen_compl
      K_H.isCompact.isClosed.isOpen_compl (unitBallIncl F) (𝟙 (TopCat.of H))
      hmaps_fst hmaps_HK r m (r + m) rfl (thomClassBall F hε0) β
    rw [thomClassBall_pullback_unitBallIncl_le hε0 hδ_L.pos (by linarith)] at hnat2
    exact (hnat1.symm.trans (by rw [hβ_eq])).trans hnat2
  have hlhs_simp :
      (ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
          Metric.isClosed_closedBall.isOpen_compl K_H.isCompact.isClosed.isOpen_compl
          r m (r + m) rfl (thomClassBall F hε0)) ≫
        TopPair.singularCohomologyMap j_S (r + m) ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
            (isOpenEmbedding_stereoOpenIncl hS) L_S (r + m)).inv ≫
        TopPair.singularCohomologyMap
          (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact (E := F × H) L_S).V).inv (r + m) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQL_le) (r + m)) ≫
      (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m) ≫
        TopPair.singularCohomologyMap i_BH (r + m)) =
      ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
        Metric.isClosed_closedBall.isOpen_compl K_H.isCompact.isClosed.isOpen_compl
        r m (r + m) rfl (thomClassBall F hε0)) ≫
        TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (tubeStereoMap (F := F) (H := H)) hmaps1) (r + m) := by
    simp only [Category.assoc]; congr 1
    have hsub_fac : j_S =
        TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal S))
          (TopCat.mapsTo_compl_compacts_map
            (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS).injective L_S) ≫
        TopPair.ofSubsetMap incFH hmaps_inc :=
      TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun x ↦
        (TopPair.ofSubsetMap_fst_apply _ _ x).trans
          ((congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap incFH hmaps_inc))
            (TopPair.ofSubsetMap_fst_apply _ _ x)).trans
            (TopPair.ofSubsetMap_fst_apply incFH hmaps_inc
              (TopCat.ofHom (ContinuousMap.subtypeVal S) x))).symm))
    have htube_chain : ((i_BH ≫ tubeExcisionMap hΦ P_L hδ_L) ≫ OpenNhdPair.inclMap hQL_le) ≫
        (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact (E := F × H) L_S).V).inv =
        TopPair.ofSubsetMap tubeStereoFH hmaps_g1_LS ≫
          TopPair.ofSubsetMap (stereoIncl (F × H)) (mapsTo_stereoIncl_compl_compacts L_S) := by
      refine TopPair.hom_ext_of_fst _ (TopCat.hom_ext (ContinuousMap.ext fun ⟨w, x⟩ ↦ ?_))
      have hL1 : TopPair.Hom.fst i_BH ((w, x) : ↥(B₁ ⊗ TopCat.of H)) =
          (w, ⟨stereoIncl H x, trivial⟩) :=
        TopPair.ofSubsetMap_fst_apply (𝟙 B₁ ⊗ₘ stereoU) _ ((w, x) : ↥(B₁ ⊗ TopCat.of H))
      have hL := (congrArg (fun y ↦ TopPair.Hom.fst
        (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact (E := F × H) L_S).V).inv
        (TopPair.Hom.fst (OpenNhdPair.inclMap hQL_le)
          (TopPair.Hom.fst (tubeExcisionMap hΦ P_L hδ_L) y))) hL1).trans
        ((ofSubsetIsoOfInclusionUniv_inv_fst_apply _ _).trans
          ((OpenNhdPair.inclMap_fst_apply hQL_le _).trans (tubeExcisionMap_fst_val hΦ P_L hδ_L _)))
      have hR := (congrArg (TopPair.Hom.fst (TopPair.ofSubsetMap (stereoIncl (F × H))
          (mapsTo_stereoIncl_compl_compacts L_S)))
        (TopPair.ofSubsetMap_fst_apply tubeStereoFH hmaps_g1_LS (w, x))).trans
        (TopPair.ofSubsetMap_fst_apply (stereoIncl (F × H))
          (mapsTo_stereoIncl_compl_compacts L_S) (tubeStereoFH (w, x)))
      exact hL.trans ((stereoIncl_comp_tubeStereoMap w x).symm.trans hR.symm)
    have h_g1_fac : TopPair.ofSubsetMap tubeStereoFH hmaps_g1_LS ≫
        TopPair.ofSubsetMap incFH hmaps_inc =
        TopPair.ofSubsetMap (tubeStereoMap (F := F) (H := H)) hmaps1 :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ hmaps1
        (TopCat.hom_ext (ContinuousMap.ext fun _ ↦ rfl))
    have hsub_coh : TopPair.singularCohomologyMap (R := ratMod) (k := ℚ) (M := ratMod)
          j_S (r + m) =
        TopPair.singularCohomologyMap (TopPair.ofSubsetMap incFH hmaps_inc) (r + m) ≫
          (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
            (isOpenEmbedding_subtypeVal_hom (X := TopCat.of (F × H)) hS) L_S (r + m)).hom := by
      rw [hsub_fac, TopPair.singularCohomologyMap_comp,
        TopCat.singularCohomologyComplCompactsMapIso_hom]
    rw [hsub_coh, Category.assoc, ← TopPair.singularCohomologyMap_comp,
      ← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp, htube_chain,
      TopPair.singularCohomologyMap_comp]
    have hcancel := stereoIncl_compacts_cancel hS L_S (r + m)
    rw [← Category.assoc _ _ (TopPair.singularCohomologyMap _ (r + m)),
      ← Category.assoc _ _ (TopPair.singularCohomologyMap _ (r + m)),
      hcancel, Category.id_comp, ← TopPair.singularCohomologyMap_comp, h_g1_fac]
  rw [hlhs_simp, hrhs_simp]
  obtain ⟨Hpair⟩ := tubeStereoMap_homotopy hMK hMK0 hδ0 hδ1 hδ_small hε_δ3 hmaps0 hmaps1
  rw [Hpair.congr_singularCohomologyMap ratMod ℚ ratMod (r + m)]

/-- **Compatibility of `slicePushforward` with `thomGysin` along `compactSupportNbhdIso`**:
for any open `S ⊆ F × H` and any `m : ℕ`, pushing forward via `slicePushforward` then passing to
neighborhood cohomology equals passing to neighborhood cohomology then applying `thomGysin` for
`sphereTubeEmbed F H`. -/
theorem slicePushforward_comp_compactSupportNbhdIso {S : Set (F × H)} (hS : IsOpen S) (m : ℕ) :
    slicePushforward hS m ≫ (compactSupportNbhdIso hS (Module.finrank ℝ F + m)).hom =
      (compactSupportNbhdIso (isOpen_sliceSet hS) m).hom ≫
        thomGysin (isOpenEmbedding_sphereTubeEmbed F H) isClosed_univ
          (isClosed_closedCompactify (F × H) hS.isClosed_compl)
          (Set.subset_univ _)
          (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le m := by
  let S₀ := sliceSet S; have hS₀ : IsOpen S₀ := isOpen_sliceSet hS
  let Φ := sphereTubeEmbed F H; have hΦ : IsOpenEmbedding Φ := isOpenEmbedding_sphereTubeEmbed F H
  let r := Module.finrank ℝ F; let B₁ := TopCat.of (UnitBall F)
  refine TopCat.compactSupportCohomology_hom_ext fun K ↦ ?_
  let eK_H := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_subtypeVal_hom (X := TopCat.of H) hS₀) K m
  let eK_S := TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
    (isOpenEmbedding_stereoOpenIncl hS₀) K m
  refine (cancel_epi eK_H.hom).1 ?_
  let K_H : Compacts (TopCat.of H) :=
    K.map (TopCat.ofHom (ContinuousMap.subtypeVal S₀)) continuous_subtype_val
  have hKH_sub : (K_H : Set H) ⊆ S₀ := by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  obtain ⟨M₀, hM₀⟩ := K_H.isCompact.isBounded.subset_closedBall (0 : H)
  let M_K := max (0 : ℝ) M₀; have hMK0 : 0 ≤ M_K := le_max_left _ _
  have hMK : ∀ y ∈ (K_H : Set H), ‖y‖ ≤ M_K := fun y hy ↦
    le_trans (mem_closedBall_zero_iff.1 (hM₀ hy)) (le_max_right _ _)
  obtain ⟨η₁, hη₁, hcthick_sub⟩ := K_H.isCompact.exists_cthickening_subset_open hS₀ hKH_sub
  obtain ⟨η₂, hη₂, hcthick_comp⟩ := K_H.isCompact.exists_isCompact_cthickening
  let η := min η₁ η₂; have hη : 0 < η := lt_min hη₁ hη₂
  have hLH_sub : Metric.cthickening η (K_H : Set H) ⊆ S₀ :=
    (Metric.cthickening_mono (min_le_left _ _) _).trans hcthick_sub
  have hLH_comp : IsCompact (Metric.cthickening η (K_H : Set H)) :=
    hcthick_comp.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right _ _) _)
  let L_S0 : Compacts (TopCat.of ↥S₀) :=
    ⟨Subtype.val ⁻¹' Metric.cthickening η (K_H : Set H), by
      rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        Set.inter_eq_right.2 hLH_sub]; exact hLH_comp⟩
  have hKL_S0 : K ≤ L_S0 := fun ⟨x, hx⟩ hxK ↦
    Metric.self_subset_cthickening (K_H : Set H) ⟨⟨x, hx⟩, hxK, rfl⟩
  let P_K := nbhdPairOfCompact (E := H) K; let P_L := nbhdPairOfCompact (E := H) L_S0
  have hPK_PL : P_K ≤ P_L :=
    ⟨Set.Subset.rfl, Set.compl_subset_compl.2 (Compacts.map_mono _ _ hKL_S0)⟩
  obtain ⟨δ₀, hδ₀⟩ := exists_isTubeRadius Φ isClosed_univ
    (isClosed_closedCompactify (F × H) hS.isClosed_compl) (Set.subset_univ _)
    (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le P_L
  let R_big := max (1 : ℝ) (2 * M_K + 1)
  have hRbig_pos : 0 < R_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_bound : ℝ := (1 + R_big ^ 2) * R_big / 4; have hC_pos : 0 < C_bound := by positivity
  let δ := min δ₀ (min (1 / 2) (Real.sqrt (η / (2 * C_bound))))
  have hδ0 : 0 < δ := lt_min hδ₀.pos (lt_min (by norm_num) (Real.sqrt_pos.2 (by positivity)))
  have hδ1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_small : δ ^ 2 * (1 + R_big ^ 2) * R_big / 4 < η := by
    have hsq : δ ^ 2 ≤ η / (2 * C_bound) := (pow_le_pow_left₀ hδ0.le
      ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt (by positivity))
    rw [show δ ^ 2 * (1 + R_big ^ 2) * R_big / 4 = δ ^ 2 * C_bound by dsimp only [C_bound]; ring]
    have hmul := mul_le_mul_of_nonneg_right hsq hC_pos.le
    have hsimp : η / (2 * C_bound) * C_bound = η / 2 := by field_simp
    linarith
  have hδ_L : IsTubeRadius Φ Set.univ (closedCompactify (F × H) Sᶜ) P_L δ :=
    hδ₀.mono_radius hδ0 (min_le_left _ _)
  let ε := min (δ / 4) (min (1 / 4) (η / 3))
  have hε0 : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hε_δ4 : ε ≤ δ / 4 := min_le_left _ _; have hε_δ3 : ε ≤ δ / 3 := le_trans hε_δ4 (by linarith)
  have hε_quarter : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_η3 : ε ≤ η / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hPV_L : (P_L.V : Set (SphereComp H))ᶜ =
      stereoIncl H '' Metric.cthickening η (K_H : Set H) := by
    ext p; change p ∈ ((L_S0.map (stereoOpenIncl S₀)
      (stereoOpenIncl S₀).hom.continuous : Set (SphereComp H))ᶜ)ᶜ ↔ _
    simp only [Set.mem_compl_iff, not_not, Compacts.coe_map, Set.mem_image]
    exact ⟨fun ⟨⟨x, _⟩, hxL, h⟩ ↦ ⟨x, hxL, (stereoOpenIncl_apply S₀ _).symm.trans h⟩,
      fun ⟨x, hxL, h⟩ ↦ ⟨⟨x, hLH_sub hxL⟩, hxL, (stereoOpenIncl_apply S₀ _).trans h⟩⟩
  have hg1_sub_S : ∀ w ∈ unitBallClosedBall F δ, ∀ x ∈ Metric.cthickening η (K_H : Set H),
      tubeStereoMap (F := F) (H := H) (w, x) ∈ S := fun w hw x hx ↦ by
    have hnot : Φ (w, stereoIncl H x) ∉ closedCompactify (F × H) Sᶜ :=
      hδ_L.disjoint_V ⟨hw, hPV_L ▸ ⟨x, hx, rfl⟩⟩
    rw [← stereoIncl_comp_tubeStereoMap] at hnot
    exact by_contra fun h ↦ hnot ((mem_closedCompactify (E := F × H)).2 (Or.inl ⟨_, h, rfl⟩))
  let L_S_FH : Set (F × H) := tubeStereoMap (F := F) (H := H) ''
      (unitBallClosedBall F δ ×ˢ Metric.cthickening η (K_H : Set H))
  have hLS_FH_comp : IsCompact L_S_FH := ((isCompact_unitBallClosedBall F hδ1).prod hLH_comp).image
    (tubeStereoMap (F := F) (H := H)).hom.continuous
  have hLS_FH_sub : L_S_FH ⊆ S := by rintro _ ⟨⟨w, x⟩, ⟨hw, hx⟩, rfl⟩; exact hg1_sub_S w hw x hx
  let L_S : Compacts (TopCat.of ↥S) := ⟨Subtype.val ⁻¹' L_S_FH, by
    rw [IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hLS_FH_sub]; exact hLS_FH_comp⟩
  have hLS_comp_eq : (L_S.map (TopCat.ofHom (ContinuousMap.subtypeVal S))
      (TopCat.ofHom (ContinuousMap.subtypeVal S)).hom.continuous : Set (TopCat.of (F × H))) =
      L_S_FH := by
    ext z; change z ∈ Subtype.val '' (Subtype.val ⁻¹' L_S_FH : Set ↥S) ↔ z ∈ L_S_FH
    exact ⟨fun ⟨⟨_, _⟩, hz', h⟩ ↦ h ▸ hz', fun hz ↦ ⟨⟨z, hLS_FH_sub hz⟩, hz, rfl⟩⟩
  have hsub_ε : Metric.closedBall (0 : F) ε ×ˢ (K_H : Set H) ⊆ S := fun ⟨_, _⟩ ⟨hv, hy⟩ ↦ by
    obtain ⟨w, x, hw, hx, heq⟩ :=
      closedBall_prod_subset_image_tubeStereoMap hε_δ4 hε_quarter hε_η3 hv hy
    exact heq ▸ hg1_sub_S w hw x hx
  have hKL_LS : ∀ x : ↥S, x.1.1 ∈ Metric.closedBall (0 : F) ε → x.1.2 ∈ (K_H : Set H) →
      x ∈ L_S := fun ⟨⟨_, _⟩, _⟩ hv hy ↦ by
    obtain ⟨w, x, hw, hx, heq⟩ :=
      closedBall_prod_subset_image_tubeStereoMap hε_δ4 hε_quarter hε_η3 hv hy
    exact ⟨(w, x), ⟨hw, hx⟩, heq⟩
  let Q_L := tubeTargetPair Φ P_L hδ_L
  have hQL_U : Q_L.U = Set.univ := by
    simp [Q_L, tubeTargetPair_U, show P_L.Uᶜ = ∅ from Set.compl_univ]
  have hQL_V : Q_L.V = (nbhdPairOfCompact (E := F × H) L_S).V := by
    ext q; rw [show Q_L.V = _ from tubeTargetPair_V Φ P_L hδ_L]
    change q ∈ _ ↔ q ∈ (L_S.map (stereoOpenIncl S)
      (stereoOpenIncl S).hom.continuous : Set (SphereComp (F × H)))ᶜ
    simp only [Set.mem_compl_iff, Compacts.coe_map, Set.mem_image]; refine not_congr ⟨?_, ?_⟩
    · rintro ⟨⟨w, p⟩, ⟨hw, hp⟩, rfl⟩
      rw [hPV_L] at hp; obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨⟨tubeStereoMap (F := F) (H := H) (w, x), hg1_sub_S w hw x hx⟩, ⟨(w, x), ⟨hw, hx⟩, rfl⟩,
        (stereoOpenIncl_apply S _).trans (stereoIncl_comp_tubeStereoMap w x)⟩
    · rintro ⟨⟨z, hzS⟩, ⟨⟨w, x⟩, ⟨hw, hx⟩, hEq⟩, rfl⟩
      change tubeStereoMap (F := F) (H := H) (w, x) = z at hEq; subst hEq
      exact ⟨(w, stereoIncl H x), ⟨hw, hPV_L ▸ ⟨x, hx, rfl⟩⟩,
        ((stereoOpenIncl_apply S _).trans (stereoIncl_comp_tubeStereoMap w x)).symm⟩
  have hQL_le : nbhdPairOfCompact (E := F × H) L_S ≤ Q_L := ⟨hQL_U.le, hQL_V.le⟩
  let j_S : TopPair.ofSubset (L_S : Set (TopCat.of ↥S))ᶜ ⟶
      TopPair.ofSubset (fst (TopCat.of F) (TopCat.of H) ⁻¹' (Metric.closedBall (0 : F) ε)ᶜ ∪
        snd (TopCat.of F) (TopCat.of H) ⁻¹' (K_H : Set H)ᶜ) :=
    TopPair.ofSubsetMap (TopCat.ofHom ⟨fun x : TopCat.of ↥S ↦ x.1, continuous_subtype_val⟩ :
        TopCat.of ↥S ⟶ TopCat.of F ⊗ TopCat.of H)
      (fun x hx ↦ by_contra fun hnot ↦ hx (hKL_LS x (by_contra fun h ↦ hnot (Or.inl h))
        (by_contra fun h ↦ hnot (Or.inr h))))
  have hlhs_eval : eK_H.hom ≫ TopCat.compactSupportCohomologyι m K ≫ slicePushforward hS m ≫
      (compactSupportNbhdIso hS (r + m)).hom =
      (ModuleCat.ofHom (relProdCross (TopCat.of F) (TopCat.of H)
          Metric.isClosed_closedBall.isOpen_compl K_H.isCompact.isClosed.isOpen_compl
          r m (r + m) rfl (thomClassBall F hε0)) ≫
        TopPair.singularCohomologyMap j_S (r + m) ≫
        (TopCat.singularCohomologyComplCompactsMapIso ratMod ℚ ratMod
            (isOpenEmbedding_stereoOpenIncl hS) L_S (r + m)).inv ≫
        TopPair.singularCohomologyMap
          (ofSubsetIsoOfInclusionUniv (nbhdPairOfCompact (E := F × H) L_S).V).inv (r + m) ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hQL_le) (r + m)) ≫
      nbhdCohomologyι (r + m) Q_L := by
    rw [← Category.assoc (TopCat.compactSupportCohomologyι m K), ← Category.assoc eK_H.hom,
      compactSupportCohomologyι_slicePushforward_eq_relProdCross hS m K hε0 hsub_ε L_S hKL_LS]
    simp only [Category.assoc]
    rw [compactSupportCohomologyι_comp_compactSupportNbhdIso_hom hS (r + m) L_S,
      ← singularCohomologyMap_comp_nbhdCohomologyι (r + m) hQL_le]; rfl
  have := isIso_singularCohomologyMap_tubeExcisionMap hΦ P_L hδ_L (r + m)
  have hrhs_eval : eK_H.hom ≫ TopCat.compactSupportCohomologyι m K ≫
      (compactSupportNbhdIso hS₀ m).hom ≫
      thomGysin hΦ isClosed_univ (isClosed_closedCompactify (F × H) hS.isClosed_compl)
        (Set.subset_univ _)
        (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le m =
      (eK_H.hom ≫ eK_S.inv ≫
        TopPair.singularCohomologyMap (ofSubsetIsoOfInclusionUniv P_K.V).inv m ≫
        TopPair.singularCohomologyMap (OpenNhdPair.inclMap hPK_PL) m ≫
        TopPair.singularCohomologyMap (ofInclusionIsoOfSubset P_L.V_subset_U).inv m ≫
        ModuleCat.ofHom (relProdCross B₁ (TopCat.of ↥P_L.U) (isOpen_unitBallComplClosedBall F δ)
          (P_L.isOpen_V.preimage continuous_subtype_val) r m (r + m) rfl
          (thomClassUnitBall F hδ_L.pos)) ≫
        inv (TopPair.singularCohomologyMap (tubeExcisionMap hΦ P_L hδ_L) (r + m))) ≫
      nbhdCohomologyι (r + m) Q_L := by
    rw [compactSupportCohomologyι_comp_compactSupportNbhdIso_hom_assoc hS₀ m K,
      ← singularCohomologyMap_comp_nbhdCohomologyι_assoc m hPK_PL,
      nbhdCohomologyι_thomGysin hΦ isClosed_univ
        (isClosed_closedCompactify (F × H) hS.isClosed_compl)
        (Set.subset_univ _)
        (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le P_L hδ_L m]
    ext β; simp only [ConcreteCategory.comp_apply, thomGysinComp_apply]; rfl
  rw [hlhs_eval, hrhs_eval]; congr 1
  exact slicePushforward_local_eq hS m K L_S0 L_S hMK0 hMK hLH_comp hPK_PL hδ0 hδ1 hδ_small hδ_L
    hε0 hε_δ4 hε_δ3 hε_quarter hε_η3 hPV_L hLS_comp_eq hQL_le hKL_LS

end SliceCompatibility

/-! ### 3. Alexander Duality Compatibility and Homology Connectivity -/

section HomologyBridge

variable {F H : Type 0} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Alexander duality compatibility for `thomGysin`**: for any open `S ⊆ F × H` and
`p + 2 ≤ dim_ℝ H`, the tubular Gysin map on `(closedCompactify Sᶜ, {∞})` corresponds under
`alexanderDualityIso` to `slicePushforward hS (p + 1)` up to the Koszul sign `(-1) ^ dim_ℝ F`. -/
theorem thomGysin_comp_alexanderDualityIso {S : Set (F × H)} (hS : IsOpen S)
    {p : ℕ} (hp : p + 2 ≤ Module.finrank ℝ H) :
    (alexanderDualityIso (isOpen_sliceSet hS) hp).hom ≫ slicePushforward hS (p + 1) =
      ((-1 : ℚ) ^ Module.finrank ℝ F) •
        (thomGysin (isOpenEmbedding_sphereTubeEmbed F H)
            (isClosed_closedCompactify (F × H) hS.isClosed_compl)
            isClosed_singleton
            (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
            (zeroSection_sphereTubeEmbed_preimage_infty F H).le p ≫
          (alexanderDualityIso hS (by rw [Module.finrank_prod]; omega)).hom) := by
  let r := Module.finrank ℝ F
  have hp' : r + p + 2 ≤ Module.finrank ℝ (F × H) := by rw [Module.finrank_prod]; omega
  refine (cancel_mono (compactSupportNbhdIso hS (r + (p + 1))).hom).1 ?_
  rw [Category.assoc, slicePushforward_comp_compactSupportNbhdIso hS (p + 1),
    alexanderDualityIso_hom_comp_compactSupportNbhdIso_hom_assoc (isOpen_sliceSet hS) hp,
    thomGysin_tripleδ (isOpenEmbedding_sphereTubeEmbed F H) isClosed_univ
      (isClosed_closedCompactify (F × H) hS.isClosed_compl) isClosed_singleton
      (Set.subset_univ _)
      (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
      (zeroSection_sphereTubeEmbed_preimage_infty F H).le p (p + 1) rfl,
    Linear.smul_comp, Category.assoc]
  exact congrArg _ (congrArg _
    (alexanderDualityIso_hom_comp_compactSupportNbhdIso_hom hS hp').symm)

private lemma slicePushforward_eq_conjugate_thomGysin {S : Set (F × H)} (hS : IsOpen S)
    {p : ℕ} (hp : p + 2 ≤ Module.finrank ℝ H) :
    slicePushforward hS (p + 1) =
      ((-1 : ℚ) ^ Module.finrank ℝ F) •
        ((alexanderDualityIso (isOpen_sliceSet hS) hp).inv ≫
          thomGysin (isOpenEmbedding_sphereTubeEmbed F H)
            (isClosed_closedCompactify (F × H) hS.isClosed_compl) isClosed_singleton
            (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
            (zeroSection_sphereTubeEmbed_preimage_infty F H).le p ≫
          (alexanderDualityIso hS (by rw [Module.finrank_prod]; omega)).hom) := by
  have h := congrArg ((alexanderDualityIso (isOpen_sliceSet hS) hp).inv ≫ ·)
    (thomGysin_comp_alexanderDualityIso hS hp)
  simpa only [Iso.inv_hom_id_assoc, Linear.comp_smul, Category.assoc] using h

private lemma isIso_smul_of_isIso {X Y : ModuleCat.{0} ℚ} {f : X ⟶ Y} [IsIso f]
    {c : ℚ} (hc : c ≠ 0) : IsIso (c • f) :=
  ⟨c⁻¹ • inv f, by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ hc],
    by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc]⟩

private lemma epi_smul_of_epi {X Y : ModuleCat.{0} ℚ} {f : X ⟶ Y} [Epi f]
    {c : ℚ} (hc : c ≠ 0) : Epi (c • f) :=
  (ModuleCat.epi_iff_surjective _).2 fun y ↦
    let ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).1 ‹Epi f› (c⁻¹ • y)
    ⟨x, by change c • f x = y; rw [hx, smul_smul, mul_inv_cancel₀ hc, one_smul]⟩

private lemma mono_smul_of_mono {X Y : ModuleCat.{0} ℚ} {f : X ⟶ Y} [Mono f]
    {c : ℚ} (hc : c ≠ 0) : Mono (c • f) :=
  (ModuleCat.mono_iff_injective _).2 fun _ _ h ↦
    (ModuleCat.mono_iff_injective _).1 ‹Mono f› (smul_right_injective _ hc h)

/-- If `thomGysin` on `(closedCompactify Sᶜ, {∞})` is epi in degree `p` (`p + 1 + q = dim_ℝ H`,
`p + 2 ≤ dim_ℝ H`), then `(sliceIncl S)_*` is epi on `H_q(-; ℚ)`. -/
theorem epi_sliceIncl_homology_of_epi_thomGysin {S : Set (F × H)} (hS : IsOpen S)
    {p q : ℕ} (hpq : p + 1 + q = Module.finrank ℝ H) (hp : p + 2 ≤ Module.finrank ℝ H)
    [Epi (thomGysin (isOpenEmbedding_sphereTubeEmbed F H)
      (isClosed_closedCompactify (F × H) hS.isClosed_compl) isClosed_singleton
      (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
      (zeroSection_sphereTubeEmbed_preimage_infty F H).le p)] :
    Epi (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S)) := by
  have : Epi (slicePushforward hS (p + 1)) := slicePushforward_eq_conjugate_thomGysin hS hp ▸
    epi_smul_of_epi (pow_ne_zero _ (by norm_num))
  exact epi_sliceIncl_homology_of_epi_slicePushforward hS (p + 1) q hpq

/-- If `thomGysin` on `(closedCompactify Sᶜ, {∞})` is mono in degree `p` (`p + 1 + q = dim_ℝ H`,
`p + 2 ≤ dim_ℝ H`), then `(sliceIncl S)_*` is mono on `H_q(-; ℚ)`. -/
theorem mono_sliceIncl_homology_of_mono_thomGysin {S : Set (F × H)} (hS : IsOpen S)
    {p q : ℕ} (hpq : p + 1 + q = Module.finrank ℝ H) (hp : p + 2 ≤ Module.finrank ℝ H)
    [Mono (thomGysin (isOpenEmbedding_sphereTubeEmbed F H)
      (isClosed_closedCompactify (F × H) hS.isClosed_compl) isClosed_singleton
      (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
      (zeroSection_sphereTubeEmbed_preimage_infty F H).le p)] :
    Mono (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S)) := by
  have : Mono (slicePushforward hS (p + 1)) := slicePushforward_eq_conjugate_thomGysin hS hp ▸
    mono_smul_of_mono (pow_ne_zero _ (by norm_num))
  exact mono_sliceIncl_homology_of_mono_slicePushforward hS (p + 1) q hpq

/-- If `thomGysin` on `(closedCompactify Sᶜ, {∞})` is an iso in degree `p` (`p + 1 + q = dim_ℝ H`,
`p + 2 ≤ dim_ℝ H`), then `(sliceIncl S)_*` is an iso on `H_q(-; ℚ)`. -/
theorem isIso_sliceIncl_homology_of_isIso_thomGysin {S : Set (F × H)} (hS : IsOpen S)
    {p q : ℕ} (hpq : p + 1 + q = Module.finrank ℝ H) (hp : p + 2 ≤ Module.finrank ℝ H)
    [IsIso (thomGysin (isOpenEmbedding_sphereTubeEmbed F H)
      (isClosed_closedCompactify (F × H) hS.isClosed_compl) isClosed_singleton
      (zeroSection_sphereTubeEmbed_preimage_closedCompactify F H S).le
      (zeroSection_sphereTubeEmbed_preimage_infty F H).le p)] :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratMod).map (sliceIncl S)) := by
  have : IsIso (slicePushforward hS (p + 1)) := slicePushforward_eq_conjugate_thomGysin hS hp ▸
    isIso_smul_of_isIso (pow_ne_zero _ (by norm_num))
  exact isIso_sliceIncl_homology_of_isIso_slicePushforward hS (p + 1) q hpq

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedSpace ℝ H] [FiniteDimensional ℝ H] in
/-- Degree-zero homology connectivity: if both `S` and `sliceSet S` are path-connected, then
`(sliceIncl S)_*` is an isomorphism on `H_0(-; ℚ)`. -/
theorem isIso_sliceIncl_homology_zero_of_pathConnected {S : Set (F × H)}
    [PathConnectedSpace (TopCat.of ↥(sliceSet S))] [PathConnectedSpace (TopCat.of ↥S)] :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map (sliceIncl S)) := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj ratMod).map (sliceIncl S) ≫
      (TopCat.of ↥S).singularHomology₀ε ratMod) := by
    rw [TauCeti.singularHomologyMap_singularHomology₀ε ratMod (sliceIncl S)]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((TopCat.of ↥S).singularHomology₀ε ratMod)
end HomologyBridge
end AlgebraicGeometry
end
