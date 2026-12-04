/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.SasakianCurvature
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Smooth Almost Contact Structures, Compatible Metrics, and Sasakian Curvature

This module develops smooth almost contact structures `(φ, ξ, η)` on smooth manifolds without a
pre-fixed Riemannian metric, proves Hatakeyama–Blair's existence theorem for compatible smooth
Riemannian metrics, defines and analyzes the contact distribution `D = ker η` together with its
dimension formula and bracket non-integrability constancy principle, and establishes the
Boyer–Galicki curvature characterizations and `(2n + 1)`-dimensional Reeb Ricci identity for
Sasakian manifolds. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `ContactGeometry.SmoothAlmostContactStructure`: smooth almost contact structure `(φ, ξ, η)` on
  a smooth manifold `M` without a pre-fixed Riemannian metric.
* `ContactGeometry.SmoothAlmostContactStructure.ofMetric`: forgetful map from an
  `AlmostContactMetricStructure` to `SmoothAlmostContactStructure`.
* `ContactGeometry.contactDistribution`: the contact distribution `D = ker η` on an almost contact
  metric manifold.

## Main results

* `ContactGeometry.SmoothAlmostContactStructure.exists_compatible_metric`: existence of a
  compatible smooth Riemannian metric on any σ-compact Hausdorff finite-dimensional smooth almost
  contact manifold.
* `ContactGeometry.SmoothAlmostContactStructure.exists_almostContactMetricStructure`: induced
  `AlmostContactMetricStructure` on `TauCeti.WithMetric g`.
* `ContactGeometry.mem_contactDistribution_iff_inner_ξ`,
  `ContactGeometry.finrank_contactDistribution`: orthogonal characterization and `2n`-dimensionality
  of the contact distribution in dimension `2n + 1`.
* `ContactGeometry.isSasakian_iff_isKillingField_and_curvatureTensor_ξ`,
  `ContactGeometry.isSasakian_iff_curvatureTensor_ξ_of_isKContact`: Boyer–Galicki curvature
  characterizations of Sasakian manifolds.
* `ContactGeometry.mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution`,
  `ContactGeometry.eq_const_of_mvfderiv_eq_zero_on_contactDistribution`: bracket non-integrability
  constancy along the contact distribution in dimension `2n + 1` with `1 ≤ n`.
* `ContactGeometry.ricciTensor_ξ_eq_two_mul_finrank_inner`: `(2n + 1)`-dimensional Sasakian Ricci
  identity `Ric(ξ, u) = 2n ⟪ξ, u⟫`.

## References

* D. E. Blair, *Riemannian Geometry of Contact and Symplectic Manifolds*, 2nd ed., Progress in
  Mathematics **203**, Birkhäuser, Boston, 2010, `doi:10.1007/978-0-8176-4959-3`.
* C. P. Boyer and K. Galicki, *Sasakian Geometry*, Oxford Mathematical Monographs, Oxford
  University Press, Oxford, 2007, `doi:10.1093/acprof:oso/9780198564959.001.0001`.
* S. Sasaki, *On differentiable manifolds with certain structures which are closely related to
  almost contact structure, I*, Tohoku Math. J. (2) **12** (1960), 459–476,
  `doi:10.2748/tmj/1178244407`.
* M. Okumura, *Some remarks on space with a certain contact structure*, Tohoku Math. J. (2) **14**
  (1962), 135–145, `doi:10.2748/tmj/1178244168`.
* Y. Hatakeyama, *Some notes on differentiable manifolds with almost contact structures*, Tohoku
  Math. J. (2) **15** (1963), 176–181, `doi:10.2748/tmj/1178243844`.

## Tags

almost contact structure, compatible metric, contact distribution, Sasakian manifold, Boyer-Galicki
-/

public section

noncomputable section

namespace ContactGeometry

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

section SmoothAlmostContact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **almost contact structure** `(φ, ξ, η)` on a smooth manifold `M`, without a pre-fixed
Riemannian metric. -/
structure SmoothAlmostContactStructure where
  /-- Pointwise almost contact structure `(φ, ξ, η)` on each tangent space. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- Smoothness of the Reeb vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of `φ` on smooth vector fields. -/
  contMDiff_φ_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (toAlmostContact x).φ (X x))
  /-- Smoothness of `η` on smooth vector fields. -/
  contMDiff_η_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (toAlmostContact x).η (X x))

namespace SmoothAlmostContactStructure

variable {I M}

/-- The `(1, 1)`-tensor field `φ` of a smooth almost contact structure. -/
@[expose] def φ (S : SmoothAlmostContactStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.toAlmostContact x).φ

/-- The characteristic (Reeb) vector field `ξ` of a smooth almost contact structure. -/
@[expose] def ξ (S : SmoothAlmostContactStructure I M) (x : M) : TangentSpace I x :=
  (S.toAlmostContact x).ξ

/-- The contact `1`-form `η` of a smooth almost contact structure. -/
@[expose] def η (S : SmoothAlmostContactStructure I M) (x : M) :
    Module.Dual ℝ (TangentSpace I x) :=
  (S.toAlmostContact x).η

/-- Unfolding lemma for `SmoothAlmostContactStructure.φ`. -/
theorem φ_def (S : SmoothAlmostContactStructure I M) (x : M) :
    S.φ x = (S.toAlmostContact x).φ := rfl

/-- Unfolding lemma for `SmoothAlmostContactStructure.ξ`. -/
theorem ξ_def (S : SmoothAlmostContactStructure I M) (x : M) :
    S.ξ x = (S.toAlmostContact x).ξ := rfl

/-- Unfolding lemma for `SmoothAlmostContactStructure.η`. -/
theorem η_def (S : SmoothAlmostContactStructure I M) (x : M) :
    S.η x = (S.toAlmostContact x).η := rfl

/-- Two smooth almost contact structures with matching pointwise `(φ, ξ, η)` are equal. -/
@[ext]
theorem ext {S₁ S₂ : SmoothAlmostContactStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  funext x; exact TauCeti.AlmostContactStructure.ext (hφ x) (hξ x) (hη x)

/-- Defining identity `φ (φ u) = -u + η u • ξ`. -/
@[simp]
theorem φ_apply_φ (S : SmoothAlmostContactStructure I M) (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ξ x := (S.toAlmostContact x).φ_apply_φ u

/-- Normalization `η ξ = 1`. -/
@[simp]
theorem η_ξ (S : SmoothAlmostContactStructure I M) (x : M) : S.η x (S.ξ x) = 1 :=
  (S.toAlmostContact x).η_ξ

/-- The tensor `φ` annihilates `ξ`. -/
@[simp]
theorem φ_ξ (S : SmoothAlmostContactStructure I M) (x : M) : S.φ x (S.ξ x) = 0 :=
  (S.toAlmostContact x).φ_ξ

/-- The `1`-form `η` vanishes on the range of `φ`. -/
@[simp]
theorem η_φ (S : SmoothAlmostContactStructure I M) (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 := (S.toAlmostContact x).η_φ u

/-- Every smooth almost contact structure on a σ-compact Hausdorff smooth finite-dimensional
manifold admits a smooth Riemannian metric compatible with `(φ, ξ, η)`. -/
theorem exists_compatible_metric [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (S : SmoothAlmostContactStructure I M) :
    ∃ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ x u v, g.inner x (S.φ x u) (S.φ x v) = g.inner x u v - S.η x u * S.η x v) ∧
      (∀ x u, S.η x u = g.inner x u (S.ξ x)) := by
  -- Step 1: Choose a background smooth metric `g₀` and normalize `α(x) = g₀(ξ_x, ξ_x) > 0`.
  let _ : ∀ x : M, IsNormableSpace ℝ (TangentSpace I x) := fun x ↦
    (VectorBundle.continuousLinearEquivAt ℝ E (TangentSpace I) x).isNormableSpace
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := (⊤ : ℕ∞)) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let α : M → ℝ := fun x ↦ g₀.inner x (S.ξ x) (S.ξ x)
  have hα_pos : ∀ x, 0 < α x := fun x ↦
    g₀.pos x (S.ξ x) ((S.toAlmostContact x).ξ_ne_zero)
  have hg₀_inf : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) :=
    g₀.contMDiff
  have hα_triv : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ℝ (E := Trivial M ℝ) x (α x)) :=
    (hg₀_inf.clm_bundle_apply S.contMDiff_ξ).clm_bundle_apply S.contMDiff_ξ
  have hα : ContMDiff I 𝓘(ℝ) ∞ α := fun x ↦ by
    simpa only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply] using hα_triv x
  have hinv_sqrt : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (√(α x))⁻¹) := by
    have hsqrt : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ √(α x)) := fun x ↦
      (Real.contDiffAt_sqrt (hα_pos x).ne').comp_contMDiffAt (hα x)
    exact hsqrt.inv₀ fun x ↦ (Real.sqrt_pos.mpr (hα_pos x)).ne'
  -- Step 2: Build smooth bundle endomorphisms `P`, `Φ`, `Q` and their pullbacks `b₁, b₂, b₃`.
  let Φ (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
    (S.φ x).toContinuousLinearMap
  let ηC (x : M) : TangentSpace I x →L[ℝ] ℝ :=
    (S.η x).toContinuousLinearMap
  let P (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
    ContinuousLinearMap.id ℝ (TangentSpace I x) - (ηC x).smulRight (S.ξ x)
  let Q (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
    ((√(α x))⁻¹ • ηC x).smulRight (S.ξ x)
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (Φ x)) :=
    (contMDiff_hom_iff Φ).mpr fun s hs ↦ S.contMDiff_φ_apply hs
  have hP : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) := by
    rw [contMDiff_hom_iff P]
    intro s hs
    exact hs.sub_section ((S.contMDiff_η_apply hs).smul_section S.contMDiff_ξ)
  have hQ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (Q x)) := by
    rw [contMDiff_hom_iff Q]
    intro s hs
    exact (hinv_sqrt.mul (S.contMDiff_η_apply hs)).smul_section S.contMDiff_ξ
  let b₁ : BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
    ⟨fun x ↦ (g₀.inner x).bilinearComp (P x) (P x), hg₀_inf.bilinearComp_bundle hP⟩
  let b₂ : BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
    ⟨fun x ↦ (g₀.inner x).bilinearComp (Φ x) (Φ x), hg₀_inf.bilinearComp_bundle hΦ⟩
  let b₃ : BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ :=
    ⟨fun x ↦ (g₀.inner x).bilinearComp (Q x) (Q x), hg₀_inf.bilinearComp_bundle hQ⟩
  have hP_eval (x : M) (u : TangentSpace I x) : P x u = u - S.η x u • S.ξ x := rfl
  have hQ_eval (x : M) (u : TangentSpace I x) : Q x u = ((√(α x))⁻¹ * S.η x u) • S.ξ x := rfl
  have hb₃_eval (x : M) (u v : TangentSpace I x) : b₃ x u v = S.η x u * S.η x v := by
    change g₀.inner x (Q x u) (Q x v) = _
    simp only [hQ_eval, map_smul, smul_apply, smul_eq_mul]
    have hsq : √(α x) * √(α x) = α x := Real.mul_self_sqrt (hα_pos x).le
    have hne : √(α x) ≠ 0 := (Real.sqrt_pos.mpr (hα_pos x)).ne'
    change ((√(α x))⁻¹ * S.η x v) * (((√(α x))⁻¹ * S.η x u) * α x) = S.η x u * S.η x v
    calc
      ((√(α x))⁻¹ * S.η x v) * (((√(α x))⁻¹ * S.η x u) * α x)
          = (S.η x u * S.η x v) * ((α x) * ((√(α x))⁻¹ * (√(α x))⁻¹)) := by ring
      _ = (S.η x u * S.η x v) * ((√(α x) * √(α x)) * ((√(α x))⁻¹ * (√(α x))⁻¹)) := by rw [hsq]
      _ = S.η x u * S.η x v := by field_simp [hne]
  have hP_ξ (x : M) : P x (S.ξ x) = 0 := by simp [hP_eval]
  have hP_φ (x : M) (u : TangentSpace I x) : P x (S.φ x u) = S.φ x u := by simp [hP_eval]
  have hΦ_φ (x : M) (u : TangentSpace I x) : Φ x (S.φ x u) = -P x u := by
    simp [Φ, hP_eval]; abel
  -- Step 3: Form `b = b₁ + b₂ + b₃` and verify symmetry and positive definiteness.
  let b : BilinearSection I E (fun x : M ↦ TangentSpace I x) ℝ ∞ := b₁ + b₂ + b₃
  have hb_eval (x : M) (u v : TangentSpace I x) :
      b x u v = g₀.inner x (P x u) (P x v) + g₀.inner x (Φ x u) (Φ x v) + S.η x u * S.η x v := by
    change (b₁ x u v + b₂ x u v) + b₃ x u v = _
    rw [hb₃_eval]; rfl
  have hb : b ∈ positiveDefiniteBilinearSections I ∞ E (fun x : M ↦ TangentSpace I x) := by
    refine (mem_positiveDefiniteBilinearSections b).mpr
      ⟨(mem_symmetricBilinearSections b).mpr fun x u v ↦ ?_, fun x u hu ↦ ?_⟩
    · rw [hb_eval, hb_eval, g₀.symm x (P x u) (P x v), g₀.symm x (Φ x u) (Φ x v),
        mul_comm (S.η x u) (S.η x v)]
    · rw [hb_eval]
      have h1 : 0 ≤ g₀.inner x (P x u) (P x u) := by
        by_cases hp : P x u = 0
        · simp [hp]
        · exact (g₀.pos x (P x u) hp).le
      have h2 : 0 ≤ g₀.inner x (Φ x u) (Φ x u) := by
        by_cases hp : Φ x u = 0
        · simp [hp]
        · exact (g₀.pos x (Φ x u) hp).le
      have h3 : 0 ≤ S.η x u * S.η x u := mul_self_nonneg _
      rcases eq_or_ne (S.η x u) 0 with hη0 | hη0
      · have hPu : P x u = u := by simp [hP_eval, hη0]
        have hpos1 : 0 < g₀.inner x (P x u) (P x u) := by rw [hPu]; exact g₀.pos x u hu
        linarith
      · have hpos3 : 0 < S.η x u * S.η x u := mul_self_pos.mpr hη0
        linarith
  -- Step 4: Verify metric compatibility with `(φ, ξ, η)`.
  refine ⟨Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection b hb, fun x u v ↦ ?_,
    fun x u ↦ ?_⟩
  · simp only [Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, hb_eval,
      S.η_φ, zero_mul, add_zero, hP_φ, hΦ_φ, map_neg, neg_apply, neg_neg]
    change g₀.inner x (Φ x u) (Φ x v) + g₀.inner x (P x u) (P x v) =
      g₀.inner x (P x u) (P x v) + g₀.inner x (Φ x u) (Φ x v) + S.η x u * S.η x v -
        S.η x u * S.η x v
    ring
  · simp only [Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner, hb_eval,
      S.η_ξ, mul_one, hP_ξ, map_zero, zero_add]
    change S.η x u = g₀.inner x (Φ x u) (S.φ x (S.ξ x)) + S.η x u
    rw [S.φ_ξ, map_zero, zero_add]

/-- Every smooth almost contact structure on a σ-compact Hausdorff smooth finite-dimensional
manifold induces an `AlmostContactMetricStructure` on `TauCeti.WithMetric g` for the compatible
smooth Riemannian metric `g` from `exists_compatible_metric`. -/
theorem exists_almostContactMetricStructure [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (S : SmoothAlmostContactStructure I M) :
    ∃ (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (S' : AlmostContactMetricStructure I (TauCeti.WithMetric g)),
      ∀ x : TauCeti.WithMetric g, S'.toAlmostContact x = S.toAlmostContact x.ofWithMetric := by
  obtain ⟨g, hcompat, _⟩ := S.exists_compatible_metric
  have hpull : ∀ {Z : Π y : M, TangentSpace I y},
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun y : M ↦ (⟨y, Z y⟩ : TangentBundle I M)) →
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : TauCeti.WithMetric g ↦
          (⟨x, Z x.ofWithMetric⟩ : TangentBundle I (TauCeti.WithMetric g))) := by
    intro Z hZ x
    let Z' : Π x : TauCeti.WithMetric g, TangentSpace I x := fun x ↦ Z x.ofWithMetric
    change ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ (⟨x, Z' x⟩ : TangentBundle I _)) x
    rw [contMDiffAt_section_iff]
    simp_rw [WithMetric.trivializationAt_apply_snd]
    have hZx := hZ x.ofWithMetric
    rw [contMDiffAt_section_iff] at hZx
    exact hZx.comp x (WithMetric.contMDiff_ofWithMetric x)
  have hpush : ∀ {X : Π x : TauCeti.WithMetric g, TangentSpace I x},
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : TauCeti.WithMetric g ↦ (⟨x, X x⟩ : TangentBundle I (TauCeti.WithMetric g))) →
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun y : M ↦ (⟨y, X (WithMetric.toWithMetric g y)⟩ : TangentBundle I M)) := by
    intro X hX y
    let X' : Π y : M, TangentSpace I y := fun y ↦ X (WithMetric.toWithMetric g y)
    change ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ (⟨y, X' y⟩ : TangentBundle I M)) y
    rw [contMDiffAt_section_iff]
    have hXy := hX (WithMetric.toWithMetric g y)
    rw [contMDiffAt_section_iff] at hXy
    simp_rw [WithMetric.trivializationAt_apply_snd] at hXy
    exact hXy.comp y (WithMetric.contMDiff_toWithMetric y)
  refine ⟨g,
    { toAlmostContact := fun x ↦ S.toAlmostContact x.ofWithMetric
      contMDiff_ξ := hpull S.contMDiff_ξ
      contMDiff_φ_apply := fun X hX ↦ hpull (S.contMDiff_φ_apply (hpush hX))
      inner_φ_φ := fun x u v ↦ by
        rw [WithMetric.inner_def, WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_apply,
          WithMetric.mfderiv_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply,
          WithMetric.mfderiv_ofWithMetric_apply]
        exact hcompat x.ofWithMetric u v },
    fun _ ↦ rfl⟩

end SmoothAlmostContactStructure

end SmoothAlmostContact

/-- Forgetting metric compatibility turns an `AlmostContactMetricStructure` into a
`SmoothAlmostContactStructure`. -/
@[expose] def SmoothAlmostContactStructure.ofMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) : SmoothAlmostContactStructure I M where
  toAlmostContact := S.toAlmostContact
  contMDiff_ξ := S.contMDiff_ξ
  contMDiff_φ_apply := S.contMDiff_φ_apply
  contMDiff_η_apply _ hX := S.contMDiff_η_apply hX

section ContactDistribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The contact distribution `D = ker η ⊂ TM` of an almost contact metric manifold. -/
@[expose] def contactDistribution (S : AlmostContactMetricStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  LinearMap.ker (S.η x)

/-- Membership in `contactDistribution S x` means `η u = 0`. -/
@[simp]
theorem mem_contactDistribution_iff (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) :
    u ∈ contactDistribution S x ↔ S.η x u = 0 := Iff.rfl

/-- Orthogonal characterization of the contact distribution: `u ∈ D_x ↔ ⟪u, ξ_x⟫ = 0`. -/
theorem mem_contactDistribution_iff_inner_ξ (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) :
    u ∈ contactDistribution S x ↔ inner ℝ u (S.ξ x) = 0 := by
  rw [mem_contactDistribution_iff, S.inner_ξ_right]

/-- In dimension `2n + 1`, the contact distribution `D_x` has dimension `2n`. -/
theorem finrank_contactDistribution [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    Module.finrank ℝ (contactDistribution S x) = 2 * n := by
  have h := LinearMap.finrank_range_add_finrank_ker (S.η x)
  have hrange : LinearMap.range (S.η x) = ⊤ :=
    Submodule.eq_top_iff'.mpr fun c ↦ ⟨c • S.ξ x, by simp⟩
  rw [hrange, finrank_top, Module.finrank_self,
    show Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 from hdim] at h
  change 1 + Module.finrank ℝ (contactDistribution S x) = 2 * n + 1 at h
  omega

end ContactDistribution

section SasakianPreliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem covDerivPhi_eq_neg_secondCovariantDerivative_ξ
    {S : AlmostContactMetricStructure I M}
    (hcov : ∀ (y : M) (w : TangentSpace I y),
      leviCivitaConnection I M S.ξ y w = -S.φ y w)
    (U : Π x : M, TangentSpace I x) {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (x : M) :
    S.covDerivPhi U V x =
      -(leviCivitaConnection I M).secondCovariantDerivative
        (leviCivitaConnection I M) S.ξ x (U x) (V x) := by
  let cov := leviCivitaConnection I M
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [cov.secondCovariantDerivative_apply cov hξ x hV]
  have hfun : (fun y ↦ cov S.ξ y (V y)) = fun y ↦ -S.φ y (V y) :=
    funext fun y ↦ hcov y (V y)
  have hφV : CMDiff ∞ (T% fun y ↦ S.φ y (V y)) := S.contMDiff_φ_apply hV
  have hneg : cov (fun y ↦ -S.φ y (V y)) x (U x) = -cov (fun y ↦ S.φ y (V y)) x (U x) := by
    have hadd := (cov.isCovariantDerivativeOn (s := Set.univ)).add
      (hφV.contMDiffAt.mdifferentiableAt (by simp))
      (hφV.neg_section.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x)
    have hz : (fun y ↦ S.φ y (V y)) + (-fun y ↦ S.φ y (V y)) = 0 := add_neg_cancel _
    have h0 := congrArg (fun (L : TangentSpace I x →L[ℝ] TangentSpace I x) ↦ L (U x)) hadd
    rw [hz, cov.zero] at h0
    simp only [add_apply] at h0
    exact eq_neg_of_add_eq_zero_right h0.symm
  rw [hfun, hneg, hcov x (cov V x (U x)), S.covDerivPhi_def]
  abel

/-- **Boyer–Galicki curvature characterization of Sasakian manifolds**: a contact metric manifold
is Sasakian if and only if `ξ` is Killing and `R(u, ξ) v = η(v) u - ⟪u, v⟫ ξ`. -/
theorem isSasakian_iff_isKillingField_and_curvatureTensor_ξ
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) :
    S.IsSasakian ↔ IsKillingField I S.ξ ∧
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) v =
          S.η x v • u - inner ℝ u v • S.ξ x := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  constructor
  · intro hS
    refine ⟨hS.isKContact.2, fun x u v ↦ ?_⟩
    obtain ⟨U, hU, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hsec : cov.curvatureTensor x u (S.ξ x) v =
        cov.secondCovariantDerivative cov S.ξ x u v :=
      (hS.isKContact.2.secondCovariantDerivative_eq_curvatureTensor hmc ht x u v).symm
    have hphi := covDerivPhi_eq_neg_secondCovariantDerivative_ξ hS.covDeriv_ξ U hV x
    rw [hS.covDerivPhi_eq hU hV x, hUx, hVx] at hphi
    change cov.curvatureTensor x u (S.ξ x) v = _
    rw [hsec]
    exact neg_inj.mp (by rw [← hphi]; abel)
  · rintro ⟨hK, hR⟩
    have hcov : ∀ (y : M) (w : TangentSpace I y), cov S.ξ y w = -S.φ y w :=
      (hc.isKContact_iff_covDeriv_ξ.mp ⟨hc, hK⟩)
    rw [S.isSasakian_iff_covDerivPhi]
    intro U V _hU hV x
    rw [covDerivPhi_eq_neg_secondCovariantDerivative_ξ hcov U hV x,
      hK.secondCovariantDerivative_eq_curvatureTensor hmc ht x (U x) (V x),
      hR x (U x) (V x)]
    abel

/-- A K-contact manifold is Sasakian if and only if
`R(u, ξ) v = η(v) u - ⟪u, v⟫ ξ` for all tangent vectors `u, v`. -/
theorem isSasakian_iff_curvatureTensor_ξ_of_isKContact
    {S : AlmostContactMetricStructure I M} (hK : S.IsKContact) :
    S.IsSasakian ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) v =
          S.η x v • u - inner ℝ u v • S.ξ x := by
  obtain ⟨hc, hKill⟩ := S.isKContact_iff.mp hK
  rw [isSasakian_iff_isKillingField_and_curvatureTensor_ξ hc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hKill, h⟩⟩

/-- On a `(2n + 1)`-dimensional contact metric manifold with `1 ≤ n`, bracket non-integrability
of `D = ker η` forces any smooth function with `dg|_{D} = 0` to have vanishing differential `dg = 0`
everywhere. -/
theorem mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hc : S.IsContactMetric) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hD : ∀ (x : M) (u : TangentSpace I x), u ∈ contactDistribution S x →
      mvfderiv I g x u = 0)
    (x : M) : mfderiv I 𝓘(ℝ) g x = 0 := by
  -- Step 1: Pick a nonzero horizontal vector `u ∈ D_x` and extend to horizontal fields `U, V`.
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hfinD : Module.finrank ℝ (contactDistribution S x) = 2 * n :=
    finrank_contactDistribution S hdim x
  have : Nontrivial (contactDistribution S x) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : contactDistribution S x)
  have hu_ne : u ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  let U : Π z : M, TangentSpace I z := fun z ↦ Y z - S.η z (Y z) • S.ξ z
  have hU : CMDiff ∞ (T% U) := hY.sub_section ((S.contMDiff_η_apply hY).smul_section S.contMDiff_ξ)
  let V : Π z : M, TangentSpace I z := fun z ↦ S.φ z (U z)
  have hV : CMDiff ∞ (T% V) := S.contMDiff_φ_apply hU
  have hUD : ∀ z, U z ∈ contactDistribution S z := fun z ↦ by simp [U, contactDistribution]
  have hVD : ∀ z, V z ∈ contactDistribution S z := fun z ↦ by simp [V, contactDistribution]
  -- Step 2: Vanishing of `dg` on `U` and `V` forces `dg_x([U, V]_x) = 0`.
  have hdgU : (fun z ↦ mvfderiv I g z (U z)) = fun _ ↦ (0 : ℝ) :=
    funext fun z ↦ hD z (U z) (hUD z)
  have hdgV : (fun z ↦ mvfderiv I g z (V z)) = fun _ ↦ (0 : ℝ) :=
    funext fun z ↦ hD z (V z) (hVD z)
  have hbr_g : mvfderiv I g x (mlieBracket I U V x) = 0 := by
    rw [mvfderiv_mlieBracket (hg.contMDiffAt) (by simp)
      (hU.contMDiffAt.mdifferentiableAt (by simp))
      (hV.contMDiffAt.mdifferentiableAt (by simp)), hdgU, hdgV, mvfderiv_const]
    simp only [zero_apply, sub_self]
  have hsplit : ∀ w : TangentSpace I x, mvfderiv I g x w = S.η x w * mvfderiv I g x (S.ξ x) := by
    intro w
    have hwD : w - S.η x w • S.ξ x ∈ contactDistribution S x := by simp [contactDistribution]
    have h0 := hD x (w - S.η x w • S.ξ x) hwD
    rw [map_sub, map_smul, smul_eq_mul] at h0
    linarith
  -- Step 3: Contact metric non-integrability gives `η_x([U, V]_x) = 2 ⟪u, u⟫ > 0`, so `dg_x ξ = 0`.
  have hcm := (S.isContactMetric_iff_twoDEta.mp hc) hU hV x
  have hηU0 : (fun z ↦ S.η z (U z)) = fun _ ↦ (0 : ℝ) := funext fun z ↦ hUD z
  have hηV0 : (fun z ↦ S.η z (V z)) = fun _ ↦ (0 : ℝ) := funext fun z ↦ hVD z
  rw [S.twoDEta_def, hηU0, hηV0, mvfderiv_const,
    S.fundamentalForm_def, show V x = S.φ x (U x) from rfl, S.φ_apply_φ,
    show S.η x (U x) = 0 from hUD x, zero_smul, add_zero, inner_neg_right,
    show U x = u from by simp [U, hYx, show S.η x u = 0 from hu]] at hcm
  simp only [zero_apply, sub_zero, zero_sub] at hcm
  have hη_br : S.η x (mlieBracket I U V x) = 2 * inner ℝ u u := by linarith
  have hξ_zero : mvfderiv I g x (S.ξ x) = 0 := by
    have h1 := hsplit (mlieBracket I U V x)
    rw [hbr_g, hη_br, eq_comm] at h1
    rcases mul_eq_zero.mp h1 with hnorm | hres
    · exfalso
      have hpos : 0 < 2 * inner ℝ u u := by positivity [real_inner_self_pos.mpr hu_ne]
      linarith
    · exact hres
  ext w
  rw [zero_apply, show mfderiv I 𝓘(ℝ) g x w = mvfderiv I g x w from rfl, hsplit w, hξ_zero,
    mul_zero]
  rfl

/-- On a preconnected `(2n + 1)`-dimensional contact metric manifold with `1 ≤ n`, bracket
non-integrability of `D = ker η` forces any smooth function with `dg|_{D} = 0` to be constant. -/
theorem eq_const_of_mvfderiv_eq_zero_on_contactDistribution
    [PreconnectedSpace M] {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hc : S.IsContactMetric) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hD : ∀ (x : M) (u : TangentSpace I x), u ∈ contactDistribution S x →
      mvfderiv I g x u = 0)
    (x y : M) : g x = g y :=
  (hg.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
    (mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution hn hdim hc hg hD) x y

/-- On a `(2n + 1)`-dimensional Sasakian manifold, the Ricci tensor satisfies
`Ric(ξ, u) = 2n ⟪ξ, u⟫`. -/
theorem ricciTensor_ξ_eq_two_mul_finrank_inner
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) u =
      (2 * n : ℝ) * inner ℝ (S.ξ x) u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  rw [IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M) hmc ht x (S.ξ x) u,
    hS.ricciTensor_ξ_of_finrank hdim x u, ← S.inner_ξ_right, real_inner_comm u (S.ξ x)]

end SasakianPreliminaries

end ContactGeometry
