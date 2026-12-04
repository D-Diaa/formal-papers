/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Contact.Kenmotsu.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Derivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Sectional Curvature and Rigidity for Kenmotsu Space Forms

Computes the `φ`-holomorphic sectional curvature of a Kenmotsu space form of constant curvature
`c`, proves that `∇_ξ R = 0` on any Kenmotsu space form, and deduces Kenmotsu's Second Bianchi
rigidity theorem: every Kenmotsu space form of dimension at least `3` has `c = -1` (constant
sectional curvature `-1`).

## Main declarations
- `Contact.Kenmotsu.IsKenmotsuSpaceForm.phiSectionalCurvature_eq`: every unit horizontal vector
  `u ∈ ker η` spans a `φ`-section of sectional curvature `c`.
- `Contact.Kenmotsu.IsKenmotsuSpaceForm.eq_neg_one_of_three_le_finrank`: Second Bianchi rigidity
  (`c = -1` when `3 ≤ Module.finrank ℝ E`).
-/

public section

open Bundle CovariantDerivative FiberBundle Module TauCeti.Manifold VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Contact.Kenmotsu

namespace IsKenmotsuSpaceForm

section Rigidity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a Kenmotsu space form of constant `φ`-sectional curvature `c`, every unit horizontal
vector `u ∈ ker η` spans a `φ`-section of sectional curvature `c`. -/
theorem phiSectionalCurvature_eq {S : AlmostContactMetricStructure I M} {c : ℝ}
    (h : IsKenmotsuSpaceForm S c) (x : M) {u : TangentSpace I x}
    (huη : S.η x u = 0) (hunorm : ‖u‖ = 1) :
    (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u (S.φ x u) = c := by
  have hφnorm : ‖S.φ x u‖ = 1 := by
    have hsq : ‖S.φ x u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, S.inner_φ_φ', huη, mul_zero, sub_zero,
        real_inner_self_eq_norm_sq, hunorm, one_pow]
    nlinarith [norm_nonneg (S.φ x u)]
  have hgram : (Matrix.gram ℝ ![u, S.φ x u]).det = 1 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hunorm, hφnorm, real_inner_comm, S.inner_φ_self]
    norm_num
  rw [CovariantDerivative.sectionalCurvature_apply, hgram, div_one, h.curvatureTensor_eq,
    inner_kenmotsuSpaceFormTensor_phi S c x huη hunorm]

private theorem covDeriv_kenmotsuSpaceFormTensor_ξ
    {S : AlmostContactMetricStructure I M} {c : ℝ}
    (h : IsKenmotsuSpaceForm S c) (x : M)
    {Y Z W : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) :
    leviCivitaConnection I M (fun y ↦ kenmotsuSpaceFormTensor S c y (Y y) (Z y) (W y)) x
        (S.ξ x) =
      kenmotsuSpaceFormTensor S c x (leviCivitaConnection I M Y x (S.ξ x)) (Z x) (W x) +
        kenmotsuSpaceFormTensor S c x (Y x) (leviCivitaConnection I M Z x (S.ξ x)) (W x) +
        kenmotsuSpaceFormTensor S c x (Y x) (Z x) (leviCivitaConnection I M W x (S.ξ x)) := by
  let cov := leviCivitaConnection I M
  change cov (fun y ↦ kenmotsuSpaceFormTensor S c y (Y y) (Z y) (W y)) x (S.ξ x) =
    kenmotsuSpaceFormTensor S c x (cov Y x (S.ξ x)) (Z x) (W x) +
      kenmotsuSpaceFormTensor S c x (Y x) (cov Z x (S.ξ x)) (W x) +
      kenmotsuSpaceFormTensor S c x (Y x) (Z x) (cov W x (S.ξ x))
  have hξ_cov : cov S.ξ x (S.ξ x) = 0 := by
    rw [h.isKenmotsu.covDeriv_ξ, S.η_ξ, one_smul, sub_self]
  have hφ_cov (A : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) :
      cov (fun y ↦ S.φ y (A y)) x (S.ξ x) = S.φ x (cov A x (S.ξ x)) := by
    have hcovφ := (isKenmotsu_iff S).mp h.isKenmotsu S.contMDiff_ξ hA x
    rw [AlmostContactMetricStructure.covDerivPhi_def] at hcovφ
    change cov (fun y ↦ S.φ y (A y)) x (S.ξ x) - S.φ x (cov A x (S.ξ x)) =
      -inner ℝ (S.ξ x) (S.φ x (A x)) • S.ξ x - S.η x (A x) • S.φ x (S.ξ x) at hcovφ
    rw [S.φ_ξ, smul_zero, sub_zero, S.inner_ξ_left, S.η_φ, neg_zero, zero_smul] at hcovφ
    exact sub_eq_zero.mp hcovφ
  have hη_deriv (A : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) :
      mvfderiv I (fun y ↦ S.η y (A y)) x (S.ξ x) = S.η x (cov A x (S.ξ x)) := by
    have hηc := h.isKenmotsu.covDerivEta_eq S.ξ hA x
    rw [AlmostContactMetricStructure.covDerivEta_def, S.inner_ξ_left, S.η_ξ, one_mul, sub_self]
      at hηc
    exact sub_eq_zero.mp hηc
  have hinner_deriv {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) :
      mvfderiv I (fun y ↦ inner ℝ (A y) (B y)) x (S.ξ x) =
        inner ℝ (cov A x (S.ξ x)) (B x) + inner ℝ (A x) (cov B x (S.ξ x)) :=
    (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq S.ξ
      (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
  have hYd := hY.mdifferentiableAt (x := x) (by simp)
  have hZd := hZ.mdifferentiableAt (x := x) (by simp)
  have hWd := hW.mdifferentiableAt (x := x) (by simp)
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) := S.contMDiff_φ_apply hY
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
  have hφW : CMDiff ∞ (T% fun y ↦ S.φ y (W y)) := S.contMDiff_φ_apply hW
  have hφYd : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := hφY.mdifferentiableAt (x := x) (by simp)
  have hφZd : MDiffAt (T% fun y ↦ S.φ y (Z y)) x := hφZ.mdifferentiableAt (x := x) (by simp)
  have hφWd : MDiffAt (T% fun y ↦ S.φ y (W y)) x := hφW.mdifferentiableAt (x := x) (by simp)
  have hξd := S.mdifferentiableAt_ξ x
  have hηYd := (S.contMDiff_η_apply hY).mdifferentiableAt (x := x) (by simp)
  have hηZd := (S.contMDiff_η_apply hZ).mdifferentiableAt (x := x) (by simp)
  have hηWd := (S.contMDiff_η_apply hW).mdifferentiableAt (x := x) (by simp)
  have hmd_inner {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A))
      (hB : CMDiff ∞ (T% B)) :
      MDiffAt (fun y ↦ inner ℝ (A y) (B y)) x :=
    mdifferentiableAt_inner (hA.mdifferentiableAt (by simp)) (hB.mdifferentiableAt (by simp))
  let hcovOn := cov.isCovariantDerivativeOnUniv
  have hsub_leibniz {f : M → ℝ} (hf : MDiffAt f x) {A : Π y : M, TangentSpace I y}
      (hA : MDiffAt (T% A) x) :
      cov (fun y ↦ f y • A y) x (S.ξ x) =
        mvfderiv I f x (S.ξ x) • A x + f x • cov A x (S.ξ x) := by
    have h1 := congrArg (fun L ↦ L (S.ξ x)) (hcovOn.leibniz hA hf)
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at h1
    rw [show (fun y ↦ f y • A y) = f • A from rfl, h1, add_comm]
  have hfun : (fun y ↦ kenmotsuSpaceFormTensor S c y (Y y) (Z y) (W y)) =
      (fun y ↦ ((c - 3) / 4 * inner ℝ (Z y) (W y)) • Y y) +
      ((fun y ↦ (-((c - 3) / 4 * inner ℝ (Y y) (W y))) • Z y) +
      ((fun y ↦ ((c + 1) / 4 * (S.η y (Y y) * S.η y (W y))) • Z y) +
      ((fun y ↦ (-((c + 1) / 4 * (S.η y (Z y) * S.η y (W y)))) • Y y) +
      ((fun y ↦ ((c + 1) / 4 * (S.η y (Z y) * inner ℝ (Y y) (W y) -
          S.η y (Y y) * inner ℝ (Z y) (W y))) • S.ξ y) +
      ((fun y ↦ ((c + 1) / 4 * inner ℝ (S.φ y (Z y)) (W y)) • S.φ y (Y y)) +
      ((fun y ↦ (-((c + 1) / 4 * inner ℝ (S.φ y (Y y)) (W y))) • S.φ y (Z y)) +
      (fun y ↦ (-((c + 1) / 4 * (2 * inner ℝ (S.φ y (Y y)) (Z y)))) • S.φ y (W y)))))))) := by
    funext y
    simp only [Pi.add_apply, kenmotsuSpaceFormTensor_def]
    module
  have hZW := hmd_inner hZ hW
  have hYW := hmd_inner hY hW
  have hφZW := hmd_inner hφZ hW
  have hφYW := hmd_inner hφY hW
  have hφYZ := hmd_inner hφY hZ
  have h1m : MDiffAt (fun y ↦ (c - 3) / 4 * inner ℝ (Z y) (W y)) x :=
    mdifferentiableAt_const.mul hZW
  have h2m : MDiffAt (fun y ↦ -((c - 3) / 4 * inner ℝ (Y y) (W y))) x :=
    (mdifferentiableAt_const.mul hYW).neg
  have h3m : MDiffAt (fun y ↦ (c + 1) / 4 * (S.η y (Y y) * S.η y (W y))) x :=
    mdifferentiableAt_const.mul (hηYd.mul hηWd)
  have h4m : MDiffAt (fun y ↦ -((c + 1) / 4 * (S.η y (Z y) * S.η y (W y)))) x :=
    (mdifferentiableAt_const.mul (hηZd.mul hηWd)).neg
  have h5m : MDiffAt (fun y ↦ (c + 1) / 4 * (S.η y (Z y) * inner ℝ (Y y) (W y) -
      S.η y (Y y) * inner ℝ (Z y) (W y))) x :=
    mdifferentiableAt_const.mul ((hηZd.mul hYW).sub (hηYd.mul hZW))
  have h6m : MDiffAt (fun y ↦ (c + 1) / 4 * inner ℝ (S.φ y (Z y)) (W y)) x :=
    mdifferentiableAt_const.mul hφZW
  have h7m : MDiffAt (fun y ↦ -((c + 1) / 4 * inner ℝ (S.φ y (Y y)) (W y))) x :=
    (mdifferentiableAt_const.mul hφYW).neg
  have h8m : MDiffAt (fun y ↦ -((c + 1) / 4 * (2 * inner ℝ (S.φ y (Y y)) (Z y)))) x :=
    (mdifferentiableAt_const.mul (mdifferentiableAt_const.mul hφYZ)).neg
  have hs1 : MDiffAt (T% fun y ↦ ((c - 3) / 4 * inner ℝ (Z y) (W y)) • Y y) x :=
    h1m.smul_section hYd
  have hs2 : MDiffAt (T% fun y ↦ (-((c - 3) / 4 * inner ℝ (Y y) (W y))) • Z y) x :=
    h2m.smul_section hZd
  have hs3 : MDiffAt (T% fun y ↦ ((c + 1) / 4 * (S.η y (Y y) * S.η y (W y))) • Z y) x :=
    h3m.smul_section hZd
  have hs4 : MDiffAt (T% fun y ↦ (-((c + 1) / 4 * (S.η y (Z y) * S.η y (W y)))) • Y y) x :=
    h4m.smul_section hYd
  have hs5 : MDiffAt (T% fun y ↦ ((c + 1) / 4 * (S.η y (Z y) * inner ℝ (Y y) (W y) -
      S.η y (Y y) * inner ℝ (Z y) (W y))) • S.ξ y) x := h5m.smul_section hξd
  have hs6 : MDiffAt (T% fun y ↦ ((c + 1) / 4 * inner ℝ (S.φ y (Z y)) (W y)) • S.φ y (Y y)) x :=
    h6m.smul_section hφYd
  have hs7 : MDiffAt (T% fun y ↦
      (-((c + 1) / 4 * inner ℝ (S.φ y (Y y)) (W y))) • S.φ y (Z y)) x :=
    h7m.smul_section hφZd
  have hs8 : MDiffAt (T% fun y ↦
      (-((c + 1) / 4 * (2 * inner ℝ (S.φ y (Y y)) (Z y)))) • S.φ y (W y)) x :=
    h8m.smul_section hφWd
  rw [hfun,
    hcovOn.add hs1 (mdifferentiableAt_add_section hs2 (mdifferentiableAt_add_section hs3
      (mdifferentiableAt_add_section hs4 (mdifferentiableAt_add_section hs5
        (mdifferentiableAt_add_section hs6 (mdifferentiableAt_add_section hs7 hs8)))))),
    add_apply,
    hcovOn.add hs2 (mdifferentiableAt_add_section hs3 (mdifferentiableAt_add_section hs4
      (mdifferentiableAt_add_section hs5 (mdifferentiableAt_add_section hs6
        (mdifferentiableAt_add_section hs7 hs8))))),
    add_apply,
    hcovOn.add hs3 (mdifferentiableAt_add_section hs4 (mdifferentiableAt_add_section hs5
      (mdifferentiableAt_add_section hs6 (mdifferentiableAt_add_section hs7 hs8)))),
    add_apply,
    hcovOn.add hs4 (mdifferentiableAt_add_section hs5 (mdifferentiableAt_add_section hs6
      (mdifferentiableAt_add_section hs7 hs8))),
    add_apply,
    hcovOn.add hs5 (mdifferentiableAt_add_section hs6 (mdifferentiableAt_add_section hs7 hs8)),
    add_apply,
    hcovOn.add hs6 (mdifferentiableAt_add_section hs7 hs8), add_apply,
    hcovOn.add hs7 hs8, add_apply,
    hsub_leibniz h1m hYd, hsub_leibniz h2m hZd, hsub_leibniz h3m hZd, hsub_leibniz h4m hYd,
    hsub_leibniz h5m hξd, hsub_leibniz h6m hφYd, hsub_leibniz h7m hφZd, hsub_leibniz h8m hφWd,
    hξ_cov, smul_zero, add_zero, hφ_cov Y hY, hφ_cov Z hZ, hφ_cov W hW]
  repeat rw [mvfderiv_fun_neg]
  simp only [neg_apply, neg_smul]
  have hconst_mul {g : M → ℝ} (a : ℝ) (hg : MDiffAt g x) :
      mvfderiv I (fun y ↦ a * g y) x (S.ξ x) = a * mvfderiv I g x (S.ξ x) := by
    have h1 := congrArg (fun L ↦ L (S.ξ x))
      (mvfderiv_fun_mul (mdifferentiableAt_const (c := a)) hg)
    simpa only [add_apply, smul_apply, mvfderiv_const, zero_apply, mul_zero, add_zero,
      smul_eq_mul] using h1
  rw [hconst_mul (g := fun y ↦ inner ℝ (Z y) (W y)) _ hZW,
    hconst_mul (g := fun y ↦ inner ℝ (Y y) (W y)) _ hYW,
    hconst_mul (g := fun y ↦ S.η y (Y y) * S.η y (W y)) _ (hηYd.mul hηWd),
    hconst_mul (g := fun y ↦ S.η y (Z y) * S.η y (W y)) _ (hηZd.mul hηWd),
    hconst_mul
      (g := fun y ↦ S.η y (Z y) * inner ℝ (Y y) (W y) - S.η y (Y y) * inner ℝ (Z y) (W y))
      _ ((hηZd.mul hYW).sub (hηYd.mul hZW)),
    hconst_mul (g := fun y ↦ inner ℝ (S.φ y (Z y)) (W y)) _ hφZW,
    hconst_mul (g := fun y ↦ inner ℝ (S.φ y (Y y)) (W y)) _ hφYW,
    hconst_mul (g := fun y ↦ 2 * inner ℝ (S.φ y (Y y)) (Z y)) _
      (mdifferentiableAt_const.mul hφYZ),
    hconst_mul (g := fun y ↦ inner ℝ (S.φ y (Y y)) (Z y)) _ hφYZ]
  have hm1 := congrArg (fun L ↦ L (S.ξ x)) (mvfderiv_fun_mul hηYd hηWd)
  have hm2 := congrArg (fun L ↦ L (S.ξ x)) (mvfderiv_fun_mul hηZd hηWd)
  have hm3 := congrArg (fun L ↦ L (S.ξ x)) (mvfderiv_fun_mul hηZd hYW)
  have hm4 := congrArg (fun L ↦ L (S.ξ x)) (mvfderiv_fun_mul hηYd hZW)
  have hs5' := congrArg (fun L ↦ L (S.ξ x))
    (mvfderiv_fun_sub
      (g := fun y ↦ S.η y (Z y) * inner ℝ (Y y) (W y))
      (g' := fun y ↦ S.η y (Y y) * inner ℝ (Z y) (W y))
      (hηZd.mul hYW) (hηYd.mul hZW))
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul] at hm1 hm2 hm3 hm4 hs5' ⊢
  rw [hs5', hm1, hm2, hm3, hm4, hinner_deriv hZ hW, hinner_deriv hY hW,
    hinner_deriv hφZ hW, hinner_deriv hφY hW, hinner_deriv hφY hZ,
    hη_deriv Y hY, hη_deriv Z hZ, hη_deriv W hW,
    hφ_cov Y hY, hφ_cov Z hZ]
  simp only [kenmotsuSpaceFormTensor_def]
  module

private theorem derivCurvatureTensor_ξ_eq_zero {S : AlmostContactMetricStructure I M} {c : ℝ}
    (h : IsKenmotsuSpaceForm S c) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
        (S.ξ x) u v w = 0 := by
  let cov := leviCivitaConnection I M
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  change (cov.derivCurvatureTensor cov x (S.ξ x) (Y x) (Z x)) (W x) = 0
  rw [cov.derivCurvatureTensor_apply cov x (S.ξ x) hY hZ hW]
  have hRop : cov.curvatureOperator Y Z W =
      fun y ↦ kenmotsuSpaceFormTensor S c y (Y y) (Z y) (W y) :=
    funext fun y ↦ by rw [← cov.curvatureTensor_apply y hY hZ hW, h.curvatureTensor_eq]
  rw [hRop, covDeriv_kenmotsuSpaceFormTensor_ξ h x hY hZ hW,
    h.curvatureTensor_eq, h.curvatureTensor_eq, h.curvatureTensor_eq]
  module

private theorem derivCurvatureTensor_right_ξ {S : AlmostContactMetricStructure I M} {c : ℝ}
    (h : IsKenmotsuSpaceForm S c) (x : M) {u v w : TangentSpace I x}
    (hu : S.η x u = 0) (hw : S.η x w = 0) :
    (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
        u v (S.ξ x) w =
      inner ℝ v w • u - inner ℝ u w • v -
        (leviCivitaConnection I M).curvatureTensor x v u w := by
  let cov := leviCivitaConnection I M
  obtain ⟨X, hX, hXu⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hderiv := cov.derivCurvatureTensor_apply cov x (X x) hY S.contMDiff_ξ hW
  rw [hXu] at hderiv
  change cov.derivCurvatureTensor cov x u (Y x) (S.ξ x) (W x) = _
  rw [show (S.ξ x : TangentSpace I x) = (S.toAlmostContact x).ξ from rfl, hderiv]
  have hRop : cov.curvatureOperator Y (fun y ↦ (S.toAlmostContact y).ξ) W =
      fun y ↦ inner ℝ (Y y) (W y) • S.ξ y - S.η y (W y) • Y y := by
    funext y
    rw [← cov.curvatureTensor_apply y hY S.contMDiff_ξ hW,
      show (S.toAlmostContact y).ξ = S.ξ y from rfl, h.curvatureTensor_eq,
      kenmotsuSpaceFormTensor_right_ξ]
  have hYW := mdifferentiableAt_inner (hY.mdifferentiableAt (x := x) (by simp))
    (hW.mdifferentiableAt (x := x) (by simp))
  have hηW := (S.contMDiff_η_apply hW).mdifferentiableAt (x := x) (by simp)
  have hcovOn := cov.isCovariantDerivativeOnUniv
  have h1 : cov (fun y ↦ inner ℝ (Y y) (W y) • S.ξ y - S.η y (W y) • Y y) x u =
      (mvfderiv I (fun y ↦ inner ℝ (Y y) (W y)) x u • S.ξ x +
        inner ℝ (Y x) (W x) • cov S.ξ x u) -
      (mvfderiv I (fun y ↦ S.η y (W y)) x u • Y x + S.η x (W x) • cov Y x u) := by
    rw [show (fun y ↦ inner ℝ (Y y) (W y) • S.ξ y - S.η y (W y) • Y y) =
        (fun y ↦ inner ℝ (Y y) (W y)) • S.ξ - (fun y ↦ S.η y (W y)) • Y from rfl,
      hcovOn.sub (hYW.smul_section (S.mdifferentiableAt_ξ x))
        (hηW.smul_section (hY.mdifferentiableAt (by simp))),
      sub_apply, hcovOn.leibniz (S.mdifferentiableAt_ξ x) hYW,
      hcovOn.leibniz (hY.mdifferentiableAt (by simp)) hηW]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    abel
  have hinner_deriv : mvfderiv I (fun y ↦ inner ℝ (Y y) (W y)) x u =
      inner ℝ (cov Y x u) (W x) + inner ℝ (Y x) (cov W x u) := by
    simpa [hXu] using (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X
      (hY.mdifferentiableAt (x := x) (by simp)) (hW.mdifferentiableAt (x := x) (by simp))
  have hη_deriv : mvfderiv I (fun y ↦ S.η y (W y)) x u =
      inner ℝ u (W x) + S.η x (cov W x u) := by
    have hηc := h.isKenmotsu.covDerivEta_eq X hW x
    rw [AlmostContactMetricStructure.covDerivEta_def, hXu, hu, zero_mul, sub_zero] at hηc
    linarith [hηc]
  change cov (cov.curvatureOperator Y (fun y ↦ (S.toAlmostContact y).ξ) W) x u - _ - _ - _ = _
  rw [hRop, h1, hinner_deriv, hη_deriv]
  change (inner ℝ (cov Y x u) (W x) + inner ℝ (Y x) (cov W x u)) • S.ξ x +
      inner ℝ (Y x) (W x) • cov S.ξ x u -
      ((inner ℝ u (W x) + S.η x (cov W x u)) • Y x + S.η x (W x) • cov Y x u) -
      cov.curvatureTensor x (cov Y x u) (S.ξ x) (W x) -
      cov.curvatureTensor x (Y x) (cov S.ξ x u) (W x) -
      cov.curvatureTensor x (Y x) (S.ξ x) (cov W x u) = _
  rw [h.isKenmotsu.covDeriv_ξ x u, hu, zero_smul, sub_zero, hw, zero_smul, add_zero,
    h.curvatureTensor_eq, h.curvatureTensor_eq, h.curvatureTensor_eq,
    kenmotsuSpaceFormTensor_right_ξ, kenmotsuSpaceFormTensor_right_ξ, ← h.curvatureTensor_eq,
    hw, zero_smul, sub_zero]
  module

/-- **Kenmotsu space-form rigidity**: every Kenmotsu space form of dimension at least `3` has
constant `φ`-sectional curvature `c = -1`. -/
theorem eq_neg_one_of_three_le_finrank [Nonempty M] {S : AlmostContactMetricStructure I M} {c : ℝ}
    (h : IsKenmotsuSpaceForm S c) (hdim : 3 ≤ Module.finrank ℝ E) : c = -1 := by
  let x : M := Classical.arbitrary M
  have hker_dim : 2 ≤ Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hrange : LinearMap.range (S.η x) = ⊤ :=
      eq_top_iff.mpr fun a _ ↦ ⟨a • S.ξ x, by simp⟩
    have hfin : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
    rw [hrange, finrank_top, Module.finrank_self, hfin] at hsum
    omega
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u₀, hu₀⟩, hu₀_ne⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  set u : TangentSpace I x := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm fun h0 ↦ hu₀_ne (Subtype.ext h0)
  have hu_η : S.η x u = 0 := by simp [u, LinearMap.mem_ker.mp hu₀]
  set v : TangentSpace I x := S.φ x u
  have hv_η : S.η x v = 0 := S.η_φ x u
  have hbianchi := (leviCivitaConnection I M).derivCurvatureTensor_cyclic_eq_zero
    (leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I) x (S.ξ x) u v
  have hbianchi_v := LinearMap.congr_fun hbianchi v
  simp only [LinearMap.add_apply, LinearMap.zero_apply] at hbianchi_v
  have h1 : (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
      (S.ξ x) u v v = 0 := h.derivCurvatureTensor_ξ_eq_zero x u v v
  have h2 : (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
      u v (S.ξ x) v = inner ℝ v v • u - inner ℝ u v • v -
        (leviCivitaConnection I M).curvatureTensor x v u v :=
    h.derivCurvatureTensor_right_ξ x hu_η hv_η
  have h3 : (leviCivitaConnection I M).derivCurvatureTensor (leviCivitaConnection I M) x
      v (S.ξ x) u v = -(inner ℝ u v • v - inner ℝ v v • u -
        (leviCivitaConnection I M).curvatureTensor x u v v) := by
    rw [(leviCivitaConnection I M).derivCurvatureTensor_antisymm, LinearMap.neg_apply,
      h.derivCurvatureTensor_right_ξ x hv_η hv_η]
  rw [h1, h2, h3, zero_add,
    (leviCivitaConnection I M).curvatureTensor_antisymm x v u, LinearMap.neg_apply] at hbianchi_v
  have hcurv : (2 : ℝ) • (leviCivitaConnection I M).curvatureTensor x u v v =
      (2 : ℝ) • (inner ℝ u v • v - inner ℝ v v • u) := by
    apply eq_of_sub_eq_zero
    rw [← hbianchi_v]
    module
  have hcurv' : (leviCivitaConnection I M).curvatureTensor x u v v =
      inner ℝ u v • v - inner ℝ v v • u :=
    smul_right_injective (TangentSpace I x) two_ne_zero hcurv
  have huv : inner ℝ u v = 0 := by rw [real_inner_comm]; exact S.inner_φ_self x u
  have hvv : inner ℝ v v = 1 := by
    rw [S.inner_φ_φ', hu_η, mul_zero, sub_zero, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hinner := congrArg (fun w ↦ inner ℝ w u) hcurv'
  rw [h.curvatureTensor_eq, inner_kenmotsuSpaceFormTensor_phi S c x hu_η hu_norm,
    huv, hvv, zero_smul, one_smul, zero_sub, inner_neg_left, huu] at hinner
  linarith

end Rigidity

end IsKenmotsuSpaceForm

end Contact.Kenmotsu

end
