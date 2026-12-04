/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.TransSasakianCurvature

/-!
# Kenmotsu Manifolds and Kenmotsu Space Form Curvature Tensor

Smooth Kenmotsu manifolds (`1`-Kenmotsu / trans-Sasakian structures of type `(0, 1)`), their
characteristic covariant-derivative, normality, and `ξ`-curvature identities, and the model
`(1, 3)` curvature tensor and predicate for a Kenmotsu space form of constant `φ`-sectional
curvature `c`.

## Main declarations
- `Contact.Kenmotsu.IsKenmotsu`, `isKenmotsu_def`, `isKenmotsu_iff`,
  `IsKenmotsu.covDeriv_ξ`, `IsKenmotsu.covDerivEta_eq`, `IsKenmotsu.isNormal`,
  `IsKenmotsu.curvatureTensor_ξ`: smooth Kenmotsu structures and core identities.
- `Contact.Kenmotsu.kenmotsuSpaceFormTensor`, `kenmotsuSpaceFormTensor_def`,
  `kenmotsuSpaceFormTensor_neg_one`, `kenmotsuSpaceFormTensor_ξ_right`,
  `kenmotsuSpaceFormTensor_right_ξ`, `inner_kenmotsuSpaceFormTensor_phi`: the model curvature tensor
  of a Kenmotsu space form of constant `φ`-sectional curvature `c`.
- `Contact.Kenmotsu.IsKenmotsuSpaceForm`, `isKenmotsuSpaceForm_def`, `isKenmotsuSpaceForm_iff`,
  `IsKenmotsuSpaceForm.isKenmotsu`, `IsKenmotsuSpaceForm.curvatureTensor_eq`: Kenmotsu space form
  predicate and curvature characterization.
-/

public section

open Bundle CovariantDerivative FiberBundle Module TauCeti.Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Contact.Kenmotsu

/-! ### Smooth Kenmotsu Manifolds -/

section Kenmotsu

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth almost contact metric structure `S` is *Kenmotsu* if it is `1`-Kenmotsu
(trans-Sasakian of type `(0, 1)`), i.e. `(∇_X φ)(Y) = -⟪X, φ Y⟫ ξ - η(Y) φ X`. -/
@[expose] def IsKenmotsu (S : AlmostContactMetricStructure I M) : Prop :=
  S.IsBetaKenmotsu (fun _ ↦ 1)

/-- Unfolding lemma for `Contact.Kenmotsu.IsKenmotsu`. -/
theorem isKenmotsu_def (S : AlmostContactMetricStructure I M) :
    IsKenmotsu S ↔ S.IsBetaKenmotsu (fun _ ↦ 1) := Iff.rfl

/-- Characterization of smooth Kenmotsu structures in terms of `(∇_X φ)(Y)`. -/
@[simp, grind =]
theorem isKenmotsu_iff (S : AlmostContactMetricStructure I M) :
    IsKenmotsu S ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x =
          -inner ℝ (X x) (S.φ x (Y x)) • S.ξ x - S.η x (Y x) • S.φ x (X x) := by
  rw [isKenmotsu_def, AlmostContactMetricStructure.isBetaKenmotsu_iff]
  refine ⟨fun ⟨_, h⟩ X Y hX hY x ↦ ?_, fun h ↦ ⟨contMDiff_const, fun X Y hX hY x ↦ ?_⟩⟩
  · simpa [S.inner_φ_left x (X x) (Y x), sub_eq_add_neg] using h hX hY x
  · simpa [S.inner_φ_left x (X x) (Y x), sub_eq_add_neg] using h hX hY x

namespace IsKenmotsu

/-- On a Kenmotsu manifold, `∇_u ξ = u - η(u) ξ`. -/
theorem covDeriv_ξ [T2Space M] {S : AlmostContactMetricStructure I M} (h : IsKenmotsu S)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = u - S.η x u • S.ξ x := by
  simpa using AlmostContactMetricStructure.IsTransSasakian.covDeriv_ξ h x u

/-- On a Kenmotsu manifold, `(∇_X η)(Y) = ⟪X, Y⟫ - η(X) η(Y)`. -/
theorem covDerivEta_eq [T2Space M] {S : AlmostContactMetricStructure I M} (h : IsKenmotsu S)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = inner ℝ (X x) (Y x) - S.η x (X x) * S.η x (Y x) := by
  have h1 := AlmostContactMetricStructure.IsTransSasakian.covDerivEta_eq h X hY x
  simpa [S.inner_φ_φ'] using h1

/-- Every Kenmotsu manifold is normal (`N^(1) = 0`). -/
theorem isNormal [T2Space M] {S : AlmostContactMetricStructure I M} (h : IsKenmotsu S) :
    S.IsNormal :=
  AlmostContactMetricStructure.IsTransSasakian.isNormal h

/-- On any Kenmotsu manifold, `R(u, v) ξ = η(u) v - η(v) u`. -/
theorem curvatureTensor_ξ [T2Space M] {S : AlmostContactMetricStructure I M} (h : IsKenmotsu S)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) = S.η x u • v - S.η x v • u := by
  have h1 := AlmostContactMetricStructure.IsTransSasakian.curvatureTensor_ξ h x u v
  rw [show (0 : M → ℝ) = fun _ ↦ (0 : ℝ) from rfl, mvfderiv_const, mvfderiv_const] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_pow,
    zero_sub, neg_smul, mul_zero, zero_mul, zero_smul, add_zero, zero_apply, sub_zero,
    one_smul] at h1
  rw [h1, neg_sub]

end IsKenmotsu

end Kenmotsu

/-! ### Kenmotsu Space Form Curvature Tensor -/

section SpaceFormTensor

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The model `(1, 3)` curvature tensor of a Kenmotsu space form of constant `φ`-sectional
curvature `c`. -/
@[expose] def kenmotsuSpaceFormTensor (S : AlmostContactMetricStructure I M) (c : ℝ)
    (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  ((c - 3) / 4) • (inner ℝ v w • u - inner ℝ u w • v) +
    ((c + 1) / 4) •
      ((S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
        (S.η x v * inner ℝ u w - S.η x u * inner ℝ v w) • S.ξ x +
        inner ℝ (S.φ x v) w • S.φ x u - inner ℝ (S.φ x u) w • S.φ x v -
        (2 * inner ℝ (S.φ x u) v) • S.φ x w)

/-- Unfolding lemma for `Contact.Kenmotsu.kenmotsuSpaceFormTensor`. -/
theorem kenmotsuSpaceFormTensor_def (S : AlmostContactMetricStructure I M) (c : ℝ)
    (x : M) (u v w : TangentSpace I x) :
    kenmotsuSpaceFormTensor S c x u v w =
      ((c - 3) / 4) • (inner ℝ v w • u - inner ℝ u w • v) +
        ((c + 1) / 4) •
          ((S.η x u * S.η x w) • v - (S.η x v * S.η x w) • u +
            (S.η x v * inner ℝ u w - S.η x u * inner ℝ v w) • S.ξ x +
            inner ℝ (S.φ x v) w • S.φ x u - inner ℝ (S.φ x u) w • S.φ x v -
            (2 * inner ℝ (S.φ x u) v) • S.φ x w) := rfl

/-- At `c = -1`, `kenmotsuSpaceFormTensor` reduces to the constant-curvature tensor of curvature
`-1`. -/
@[simp]
theorem kenmotsuSpaceFormTensor_neg_one (S : AlmostContactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    kenmotsuSpaceFormTensor S (-1) x u v w =
      (-1 : ℝ) • (inner ℝ v w • u - inner ℝ u w • v) := by
  rw [kenmotsuSpaceFormTensor_def]
  norm_num

/-- Evaluating `kenmotsuSpaceFormTensor` with `w = ξ` yields `η(u) v - η(v) u`, independently of
`c`. -/
@[simp]
theorem kenmotsuSpaceFormTensor_ξ_right (S : AlmostContactMetricStructure I M) (c : ℝ)
    (x : M) (u v : TangentSpace I x) :
    kenmotsuSpaceFormTensor S c x u v (S.ξ x) = S.η x u • v - S.η x v • u := by
  rw [kenmotsuSpaceFormTensor_def]
  simp only [S.inner_ξ_right, S.η_ξ, mul_one, S.φ_ξ, S.η_φ, smul_zero, zero_smul, sub_zero]
  rw [mul_comm (S.η x v) (S.η x u), sub_self, zero_smul, add_zero]
  module

/-- Evaluating `kenmotsuSpaceFormTensor` with `v = ξ` yields `⟪u, w⟫ ξ - η(w) u`, independently
of `c`. -/
@[simp]
theorem kenmotsuSpaceFormTensor_right_ξ (S : AlmostContactMetricStructure I M) (c : ℝ)
    (x : M) (u w : TangentSpace I x) :
    kenmotsuSpaceFormTensor S c x u (S.ξ x) w = inner ℝ u w • S.ξ x - S.η x w • u := by
  rw [kenmotsuSpaceFormTensor_def]
  simp only [S.inner_ξ_left, S.inner_ξ_right, S.η_ξ, one_mul, S.φ_ξ, S.η_φ,
    inner_zero_left, zero_smul, add_zero]
  module

/-- For any unit horizontal vector `u ∈ ker η`, the `φ`-sectional curvature numerator of
`kenmotsuSpaceFormTensor c` equals `c`. -/
@[simp]
theorem inner_kenmotsuSpaceFormTensor_phi (S : AlmostContactMetricStructure I M) (c : ℝ)
    (x : M) {u : TangentSpace I x} (huη : S.η x u = 0) (hunorm : ‖u‖ = 1) :
    inner ℝ (kenmotsuSpaceFormTensor S c x u (S.φ x u) (S.φ x u)) u = c := by
  have hu2 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hunorm, one_pow]
  have hφ2 : inner ℝ (S.φ x u) (S.φ x u) = 1 := by
    rw [S.inner_φ_φ', huη, mul_zero, sub_zero, hu2]
  rw [kenmotsuSpaceFormTensor_def]
  simp only [S.η_φ, huη, zero_mul, mul_zero, zero_smul, sub_zero, add_zero, hφ2,
    S.inner_φ_self, inner_add_left, real_inner_smul_left, inner_sub_left,
    real_inner_comm (S.φ x u) u, S.φ_apply_φ, inner_neg_left, inner_zero_left, hu2]
  ring

end SpaceFormTensor

/-! ### Kenmotsu Space Forms -/

section SpaceForm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth almost contact metric structure `S` is a *Kenmotsu space form* of constant
`φ`-sectional curvature `c` if it is Kenmotsu and its Levi-Civita curvature tensor equals
`kenmotsuSpaceFormTensor S c` everywhere. -/
@[expose] def IsKenmotsuSpaceForm (S : AlmostContactMetricStructure I M) (c : ℝ) : Prop :=
  IsKenmotsu S ∧
    ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).curvatureTensor x u v w =
        kenmotsuSpaceFormTensor S c x u v w

/-- Unfolding lemma for `Contact.Kenmotsu.IsKenmotsuSpaceForm`. -/
theorem isKenmotsuSpaceForm_def (S : AlmostContactMetricStructure I M) (c : ℝ) :
    IsKenmotsuSpaceForm S c ↔
      IsKenmotsu S ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).curvatureTensor x u v w =
            kenmotsuSpaceFormTensor S c x u v w := Iff.rfl

/-- Characterization of Kenmotsu space forms of constant `φ`-sectional curvature `c`. -/
@[simp, grind =]
theorem isKenmotsuSpaceForm_iff (S : AlmostContactMetricStructure I M) (c : ℝ) :
    IsKenmotsuSpaceForm S c ↔
      IsKenmotsu S ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).curvatureTensor x u v w =
            kenmotsuSpaceFormTensor S c x u v w := Iff.rfl

namespace IsKenmotsuSpaceForm

/-- A Kenmotsu space form is Kenmotsu. -/
theorem isKenmotsu {S : AlmostContactMetricStructure I M} {c : ℝ}
    (h : IsKenmotsuSpaceForm S c) : IsKenmotsu S := h.1

/-- Curvature tensor formula on a Kenmotsu space form. -/
theorem curvatureTensor_eq {S : AlmostContactMetricStructure I M} {c : ℝ}
    (h : IsKenmotsuSpaceForm S c) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v w =
      kenmotsuSpaceFormTensor S c x u v w := h.2 x u v w

end IsKenmotsuSpaceForm

end SpaceForm

end Contact.Kenmotsu

end
