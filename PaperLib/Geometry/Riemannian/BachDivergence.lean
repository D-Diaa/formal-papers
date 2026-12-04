/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BachTensor

import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Weyl.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Divergence of the Bach Tensor, Three-Dimensional Identity, and Witnesses

This module develops the Riemannian divergence of the Bach tensor $B$, the three-dimensional
Ricci–Cotton divergence identity, naturality under local Riemannian isometries, and positive and
negative witnesses:

1. **Divergence of the Bach tensor**: `CovariantDerivative.bachDivergence`,
   `CovariantDerivative.IsDivergenceFreeBach`, orthonormal basis independence
   (`CovariantDerivative.bachDivergence_eq_sum_orthonormalBasis`), and vanishing for Bach-flat
   connections (`CovariantDerivative.isDivergenceFreeBach_of_isBachFlat`).
2. **Three-dimensional Bach divergence identity**: on a smooth $3$-dimensional Riemannian manifold
   with Levi-Civita connection $\nabla$,
   $$(\mathrm{div}\,B)(u) = -\sum_{i, l} \mathrm{Ric}(e_i, e_l)\,C(e_l, e_i, u)$$
   (`CovariantDerivative`
   `.bachDivergence_eq_neg_sum_ricciTensor_mul_cottonTensor_of_finrank_eq_three`),
   together with its vanishing on $3$-dimensional Bach-flat manifolds
   (`CovariantDerivative.sum_ricciTensor_mul_cottonTensor_eq_zero_of_isBachFlat`).
3. **Local Riemannian isometry naturality**: preservation of `bachDivergence` and
   `IsDivergenceFreeBach` under smooth local Riemannian isometries
   (`TauCeti.IsLocalRiemannianIsometry.bachDivergence_mfderiv`,
   `TauCeti.IsLocalRiemannianIsometry.isDivergenceFreeBach_of_isLocalRiemannianIsometry`,
   `TauCeti.IsLocalRiemannianIsometry`
   `.isDivergenceFreeBach_iff_of_isLocalRiemannianIsometry_of_surjective`).
4. **Model-space and Heisenberg witnesses**: divergence-free Bach tensor on Euclidean space
   (`CovariantDerivative.isDivergenceFreeBach_euclideanSpace`), explicit computation of the Bach
   tensor on Thurston's Heisenberg manifold `TauCeti.Nil` showing it is not Bach-flat
   (`TauCeti.Nil.bachTensor_eq`, `TauCeti.Nil.not_isBachFlat`), and verification that `TauCeti.Nil`
   is nonetheless divergence-free Bach (`TauCeti.Nil.isDivergenceFreeBach`).

## Main declarations

- `CovariantDerivative.bachDivergence`, `CovariantDerivative.bachDivergence_def`,
  `CovariantDerivative.bachDivergence_apply`, `CovariantDerivative.IsDivergenceFreeBach`,
  `CovariantDerivative.isDivergenceFreeBach_def`, `CovariantDerivative.isDivergenceFreeBach_iff`,
  `CovariantDerivative.bachDivergence_eq_sum_orthonormalBasis`,
  `CovariantDerivative.isDivergenceFreeBach_of_isBachFlat`:
  divergence of the Bach tensor, basis invariance, and vanishing on Bach-flat manifolds.
- `CovariantDerivative.bachDivergence_eq_neg_sum_ricciTensor_mul_cottonTensor_of_finrank_eq_three`,
  `CovariantDerivative.sum_ricciTensor_mul_cottonTensor_eq_zero_of_isBachFlat`:
  three-dimensional Bach divergence formula and Bach-flat Ricci–Cotton orthogonality.
- `TauCeti.IsLocalRiemannianIsometry.bachDivergence_mfderiv`,
  `TauCeti.IsLocalRiemannianIsometry.isDivergenceFreeBach_of_isLocalRiemannianIsometry`,
  `TauCeti.IsLocalRiemannianIsometry`
  `.isDivergenceFreeBach_iff_of_isLocalRiemannianIsometry_of_surjective`:
  naturality under local Riemannian isometries.
- `CovariantDerivative.isDivergenceFreeBach_euclideanSpace`, `TauCeti.Nil.bachTensor_eq`,
  `TauCeti.Nil.not_isBachFlat`, `TauCeti.Nil.isDivergenceFreeBach`:
  Euclidean and Heisenberg witnesses separating Bach-flatness from divergence-freeness.
-/

public noncomputable section

open Bundle FiberBundle Filter Function LinearMap.BilinForm Manifold Metric Module Set
open TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace CovariantDerivative

/-! ### 1. Divergence of the Bach Tensor -/

section BachDivergenceGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- **Divergence of the Bach tensor** at `x : M`: the continuous linear functional
`u ↦ ∑ i, (∇_{e i} B)(e i, u)` in an orthonormal basis `e` of `T_x M`. -/
def bachDivergence (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ ∑ i, cov.derivBilinearTensor cov.bachTensor x (e i) u (e i)
      map_add' := fun u₁ u₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.mul_sum] }

/-- Unfolding identity for `CovariantDerivative.bachDivergence`. -/
theorem bachDivergence_def (x : M) :
    cov.bachDivergence x =
      let e := stdOrthonormalBasis ℝ (TangentSpace I x)
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ ∑ i, cov.derivBilinearTensor cov.bachTensor x (e i) u (e i)
          map_add' := fun u₁ u₂ ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by simp [Finset.mul_sum] } := by
  rw [bachDivergence]

/-- Evaluation of `CovariantDerivative.bachDivergence` in `stdOrthonormalBasis`. -/
@[simp, grind =]
theorem bachDivergence_apply (x : M) (u : TangentSpace I x) :
    cov.bachDivergence x u =
      ∑ i, cov.derivBilinearTensor cov.bachTensor x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) u
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) := by
  rw [bachDivergence_def]
  rfl

/-- A smooth connection `cov` on a Riemannian manifold has **divergence-free Bach tensor** if
`cov.bachDivergence x u = 0` for every `x : M` and `u ∈ T_x M`. -/
def IsDivergenceFreeBach : Prop :=
  ∀ x (u : TangentSpace I x), cov.bachDivergence x u = 0

/-- Unfolding identity for `CovariantDerivative.IsDivergenceFreeBach`. -/
theorem isDivergenceFreeBach_def :
    cov.IsDivergenceFreeBach =
      ∀ x (u : TangentSpace I x), cov.bachDivergence x u = 0 := by
  rw [IsDivergenceFreeBach]

/-- Definitional characterization of `CovariantDerivative.IsDivergenceFreeBach`. -/
@[simp, grind =]
theorem isDivergenceFreeBach_iff :
    cov.IsDivergenceFreeBach ↔
      ∀ x (u : TangentSpace I x), cov.bachDivergence x u = 0 := by
  rw [IsDivergenceFreeBach]

/-- Orthonormal basis independence of `CovariantDerivative.bachDivergence`:
`(div B)(u) = ∑ i, (∇_{e i} B)(e i, u)` in every orthonormal basis `e` of `T_x M`. -/
theorem bachDivergence_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    cov.bachDivergence x u =
      ∑ i, cov.derivBilinearTensor cov.bachTensor x (e i) u (e i) := by
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a d ↦ cov.derivBilinearTensor cov.bachTensor x a u d)
      (by simp) (by simp) (by simp) (by simp)
  rw [bachDivergence_apply]
  exact sum_diag_orthonormalBasis_eq B (stdOrthonormalBasis ℝ (TangentSpace I x)) e

section SmoothMetric

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Evaluation of `derivBilinearTensor cov.bachTensor` on vector fields differentiable at `x`. -/
private theorem derivBilinearTensor_bachTensor_apply
    {A B : Π y : M, TangentSpace I y} {x : M}
    (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (d : TangentSpace I x) :
    cov.derivBilinearTensor cov.bachTensor x (A x) (B x) d =
      mvfderiv I (fun y ↦ cov.bachTensor y (A y) (B y)) x d -
        cov.bachTensor x (cov A x d) (B x) - cov.bachTensor x (A x) (cov B x d) := by
  refine cov.derivBilinearTensor_apply (fun σ τ hσ hτ ↦ ?_) hA hB d
  have hc := ((cov.contMDiff_bachTensor x).mdifferentiableAt (by simp)).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hσ hτ
  rw [mdifferentiableAt_totalSpace] at hc
  exact hc.2

/-- Every Bach-flat smooth connection has a divergence-free Bach tensor. -/
theorem isDivergenceFreeBach_of_isBachFlat (hB : cov.IsBachFlat) :
    cov.IsDivergenceFreeBach := by
  intro x u
  rw [bachDivergence_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  obtain ⟨A, hA, hAx⟩ := exists_contMDiff_section_eq I E ∞ (e i)
  obtain ⟨B, hB', hBx⟩ := exists_contMDiff_section_eq I E ∞ u
  rw [← hAx, ← hBx, cov.derivBilinearTensor_bachTensor_apply
    ((hA x).mdifferentiableAt (by simp)) ((hB' x).mdifferentiableAt (by simp)) (A x)]
  have hzero : ∀ y, cov.bachTensor y = 0 := fun y ↦ by
    ext a b
    exact ((isBachFlat_iff cov).mp hB) y a b
  have hfun : (fun y ↦ cov.bachTensor y (A y) (B y)) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [hzero y]
  rw [hfun, mvfderiv_const, hzero x]
  simp

end SmoothMetric

end BachDivergenceGeneral

/-! ### 2. Three-Dimensional Divergence of the Bach Tensor -/

section BachDivergenceThreeDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private theorem mdifferentiableAt_trilinSection_eval
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    {A B C : Π y : M, TangentSpace I y} {x : M}
    (hT : MDiffAt (trilinSection T) x)
    (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x) :
    MDiffAt (fun y ↦ T y (A y) (B y) (C y)) x := by
  have hc := (hT.clm_bundle_apply hA).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hB hC
  rw [mdifferentiableAt_totalSpace] at hc
  exact hc.2

/-- Cut off a local smooth orthonormal frame by a smooth bump function to obtain globally smooth
vector fields that form an orthonormal frame on an open neighborhood `U` of `x`. -/
private theorem exists_contMDiff_orthonormalFrame (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ F : Fin (finrank ℝ E) → Π y : M, TangentSpace I y,
        (∀ k, CMDiff ∞ (T% (F k))) ∧ ∀ y ∈ U, Orthonormal ℝ (fun k ↦ F k y) := by
  obtain ⟨O, hO, hxO, f, hf_frame, hf_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  obtain ⟨ρ, hρ, -⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (hO.mem_nhds hxO)).mem_iff.mp
      (hO.mem_nhds hxO)
  have hnhds : {y ∈ O | ρ y = 1} ∈ 𝓝 x :=
    Filter.inter_mem (hO.mem_nhds hxO) ρ.eventuallyEq_one
  obtain ⟨U, hUO1, hUopen, hxU⟩ := mem_nhds_iff.mp hnhds
  refine ⟨U, hUopen, hxU, fun k ↦ (ρ : M → ℝ) • f k, fun k ↦ ?_, fun y hy ↦ ?_⟩
  · exact ρ.contMDiff.contMDiffOn.smul_section_of_tsupport hO hρ
      fun y hy ↦ (hf_frame.contMDiffAt hO hy k).contMDiffWithinAt
  · obtain ⟨hyO, hρy⟩ := hUO1 hy
    simpa [Pi.smul_apply', hρy] using hf_ortho y hyO

/-- In dimension `3`, `(∇_d B)(a, b) = ∑ k, (∇²C)(d, e k)(b, a, e k)` in every orthonormal
basis `e` of `T_x M`. -/
private theorem derivBilinearTensor_bachTensor_eq_sum_secondCovariantDerivative_of_finrank_eq_three
    {ι : Type*} [Fintype ι] (hn : finrank ℝ E = 3) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (d a b : TangentSpace I x) :
    (leviCivitaConnection I M).derivBilinearTensor (leviCivitaConnection I M).bachTensor x a b d =
      ∑ k, (leviCivitaConnection I M).trilinTensorConn.secondCovariantDerivative
        (leviCivitaConnection I M) (leviCivitaConnection I M).cottonTensorCLM
        x d (e k) b a (e k) := by
  let lc := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  obtain ⟨U, hU, hxU, F, hF, hFortho⟩ := exists_contMDiff_orthonormalFrame (I := I) (E := E) x
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  let bx : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hFortho x hxU)
      ((hFortho x hxU).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
  have hbx (k : Fin (finrank ℝ E)) : bx k = F k x := by simp [bx, OrthonormalBasis.coe_mk]
  let Q : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun p q ↦ lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
      x d p (B x) (A x) q)
      (by simp) (by simp) (by simp) (by simp)
  rw [show ∑ k, lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
      x d (e k) (B x) (A x) (e k) = ∑ k, Q (e k) (e k) from rfl,
    sum_diag_orthonormalBasis_eq Q e bx]
  simp only [Q, LinearMap.mk₂_apply, hbx]
  have hf_at (k : Fin (finrank ℝ E)) : MDiffAt (T% (F k)) x :=
    (hF k x).mdifferentiableAt (by simp)
  have hA_at : MDiffAt (T% A) x := (hA x).mdifferentiableAt (by simp)
  have hB_at : MDiffAt (T% B) x := (hB x).mdifferentiableAt (by simp)
  let D : Fin (finrank ℝ E) → Π y : M,
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun k y ↦ lc.derivCottonTensor y (F k y)
  have hD_smooth (k : Fin (finrank ℝ E)) : CMDiff ∞ (trilinSection (D k)) := by
    simpa only [D, derivCottonTensor_def] using
      lc.trilinTensorConn.contMDiff_apply (hF k) lc.contMDiff_cottonTensorCLM
  have hterm_diff (k : Fin (finrank ℝ E)) :
      MDiffAt (fun y ↦ lc.derivCottonTensor y (F k y) (B y) (A y) (F k y)) x :=
    mdifferentiableAt_trilinSection_eval ((hD_smooth k x).mdifferentiableAt (by simp))
      hB_at hA_at (hf_at k)
  have hev : (fun y ↦ lc.bachTensor y (A y) (B y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k, lc.derivCottonTensor y (F k y) (B y) (A y) (F k y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    let by_ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
      OrthonormalBasis.mk (hFortho y hy)
        ((hFortho y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
    simpa [by_, OrthonormalBasis.coe_mk] using
      bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three hn y by_ (A y) (B y)
  have hleib_k (k : Fin (finrank ℝ E)) :
      mvfderiv I (fun y ↦ lc.derivCottonTensor y (F k y) (B y) (A y) (F k y)) x d =
        lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
          x d (F k x) (B x) (A x) (F k x) +
        lc.derivCottonTensor x (lc (F k) x d) (B x) (A x) (F k x) +
        lc.derivCottonTensor x (F k x) (B x) (A x) (lc (F k) x d) +
        lc.derivCottonTensor x (F k x) (lc B x d) (A x) (F k x) +
        lc.derivCottonTensor x (F k x) (B x) (lc A x d) (F k x) := by
    have h1 := lc.trilinTensorConn_apply ((hD_smooth k x).mdifferentiableAt (by simp))
      hB_at hA_at (hf_at k) d
    have hsec := congrArg
      (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦
        L (B x) (A x) (F k x))
      (CovariantDerivative.secondCovariantDerivative_apply lc.trilinTensorConn lc
        lc.contMDiff_cottonTensorCLM x (hF k) d)
    simp only [D, _root_.sub_apply, ← derivCottonTensor_def] at h1 hsec ⊢
    linarith
  have hd_sum : mvfderiv I (fun y ↦ lc.bachTensor y (A y) (B y)) x d =
      ∑ k, mvfderiv I (fun y ↦ lc.derivCottonTensor y (F k y) (B y) (A y) (F k y)) x d := by
    rw [hev.mvfderiv_eq, mvfderiv_finset_sum_apply Finset.univ (fun k _ ↦ hterm_diff k) d]
  let Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun p q ↦ lc.derivCottonTensor x p (B x) (A x) q)
      (by simp) (by simp) (by simp) (by simp)
  have hcancel := hmc.sum_frame_covDeriv_cancel hU hxU hf_at hFortho Φ d
  simp only [Φ, LinearMap.mk₂_apply, Finset.sum_add_distrib] at hcancel
  have hbA : lc.bachTensor x (lc A x d) (B x) =
      ∑ k, lc.derivCottonTensor x (F k x) (B x) (lc A x d) (F k x) := by
    simpa only [hbx] using
      bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three hn x bx (lc A x d) (B x)
  have hbB : lc.bachTensor x (A x) (lc B x d) =
      ∑ k, lc.derivCottonTensor x (F k x) (lc B x d) (A x) (F k x) := by
    simpa only [hbx] using
      bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three hn x bx (A x) (lc B x d)
  rw [lc.derivBilinearTensor_bachTensor_apply hA_at hB_at d, hd_sum]
  simp_rw [hleib_k]
  simp only [Finset.sum_add_distrib]
  linarith

/-- Antisymmetry in the last two slots of `secondCovariantDerivative` of `cottonTensorCLM`. -/
private theorem secondCovariantDerivative_cottonTensorCLM_antisymm_last
    (x : M) (d₁ d₂ u v w : TangentSpace I x) :
    (leviCivitaConnection I M).trilinTensorConn.secondCovariantDerivative
        (leviCivitaConnection I M) (leviCivitaConnection I M).cottonTensorCLM x d₁ d₂ u v w =
      -(leviCivitaConnection I M).trilinTensorConn.secondCovariantDerivative
        (leviCivitaConnection I M) (leviCivitaConnection I M).cottonTensorCLM x d₁ d₂ u w v := by
  let lc := leviCivitaConnection I M
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ d₂
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let D₁ : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ lc.derivCottonTensor y (Y y)
  have hD₁ : CMDiff ∞ (trilinSection D₁) := by
    simpa only [D₁, derivCottonTensor_def] using
      lc.trilinTensorConn.contMDiff_apply hY lc.contMDiff_cottonTensorCLM
  have hsec := CovariantDerivative.secondCovariantDerivative_apply
    lc.trilinTensorConn lc lc.contMDiff_cottonTensorCLM x hY d₁
  have happ₁ := congrArg
    (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦
      L (U x) (V x) (W x)) hsec
  have happ₂ := congrArg
    (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦
      L (U x) (W x) (V x)) hsec
  simp only [_root_.sub_apply, ← derivCottonTensor_def] at happ₁ happ₂
  rw [happ₁, happ₂]
  have hfun : (fun y ↦ D₁ y (U y) (V y) (W y)) = -(fun y ↦ D₁ y (U y) (W y) (V y)) :=
    funext fun y ↦ lc.derivCottonTensor_antisymm_last y (Y y) (U y) (V y) (W y)
  have hq₁ := lc.trilinTensorConn_apply ((hD₁ x).mdifferentiableAt (by simp))
    ((hU x).mdifferentiableAt (by simp)) ((hV x).mdifferentiableAt (by simp))
    ((hW x).mdifferentiableAt (by simp)) d₁
  have hq₂ := lc.trilinTensorConn_apply ((hD₁ x).mdifferentiableAt (by simp))
    ((hU x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp))
    ((hV x).mdifferentiableAt (by simp)) d₁
  change lc.trilinTensorConn D₁ x d₁ (U x) (V x) (W x) -
      lc.derivCottonTensor x (lc Y x d₁) (U x) (V x) (W x) =
    -(lc.trilinTensorConn D₁ x d₁ (U x) (W x) (V x) -
      lc.derivCottonTensor x (lc Y x d₁) (U x) (W x) (V x))
  rw [hq₁, hq₂, hfun, mvfderiv_neg]
  simp only [_root_.neg_apply, D₁,
    lc.derivCottonTensor_antisymm_last x (Y x) (lc U x d₁) (V x) (W x),
    lc.derivCottonTensor_antisymm_last x (Y x) (U x) (lc V x d₁) (W x),
    lc.derivCottonTensor_antisymm_last x (Y x) (U x) (V x) (lc W x d₁),
    lc.derivCottonTensor_antisymm_last x (lc Y x d₁) (U x) (V x) (W x)]
  ring

omit [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)] in
private theorem curvatureTensor_trivial_eq_zero (x : M) (u v : TangentSpace I x)
    (c : Bundle.Trivial M ℝ x) :
    (CovariantDerivative.trivial (I := I) (M := M) ℝ).curvatureTensor x u v c = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  let σ : Π y : M, Bundle.Trivial M ℝ y := fun _ ↦ c
  have hσ : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (σ y)) := by
    intro y
    rw [contMDiffAt_totalSpace_iff]
    exact ⟨contMDiffAt_id, contMDiffAt_const⟩
  rw [curvatureTensor_apply (CovariantDerivative.trivial (I := I) (M := M) ℝ) x hX hY hσ,
    curvatureOperator_apply]
  have htriv (f : M → ℝ) (y : M) (w : TangentSpace I y) :
      (CovariantDerivative.trivial (I := I) (M := M) ℝ f y w : ℝ) = mvfderiv I f y w :=
    congrArg (fun L : TangentSpace I y →L[ℝ] ℝ ↦ L w)
      (CovariantDerivative.trivial_apply (I := I) (F := ℝ) f y)
  have hz (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ CovariantDerivative.trivial (I := I) (M := M) ℝ σ y (Z y)) = 0 := by
    funext y
    change (CovariantDerivative.trivial (I := I) (M := M) ℝ σ y (Z y) : ℝ) = 0
    rw [htriv (fun _ ↦ (c : ℝ)) y (Z y), mvfderiv_const]
    rfl
  simp only [hz]
  change (CovariantDerivative.trivial (I := I) (M := M) ℝ (0 : M → ℝ) x (X x) : ℝ) -
      (CovariantDerivative.trivial (I := I) (M := M) ℝ (0 : M → ℝ) x (Y x) : ℝ) -
      (CovariantDerivative.trivial (I := I) (M := M) ℝ σ x _ : ℝ) = 0
  rw [htriv 0, htriv 0, htriv (fun _ ↦ (c : ℝ)), mvfderiv_const]
  have h0 : mvfderiv I (0 : M → ℝ) x = 0 := mvfderiv_const (I := I) (c := (0 : ℝ))
  rw [h0]
  simp only [_root_.zero_apply, sub_self]

/-- **Ricci identity for smooth `(0, 3)`-tensors** under the Levi-Civita connection:
`(∇²T)(d₁, d₂)(a, b, c) - (∇²T)(d₂, d₁)(a, b, c) =
-T(R(d₁, d₂)a, b, c) - T(a, R(d₁, d₂)b, c) - T(a, b, R(d₁, d₂)c)`. -/
private theorem secondCovariantDerivative_trilinTensor_sub_swap
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hT : CMDiff ∞ (trilinSection T)) (x : M) (d₁ d₂ a b c : TangentSpace I x) :
    (leviCivitaConnection I M).trilinTensorConn.secondCovariantDerivative
        (leviCivitaConnection I M) T x d₁ d₂ a b c -
      (leviCivitaConnection I M).trilinTensorConn.secondCovariantDerivative
        (leviCivitaConnection I M) T x d₂ d₁ a b c =
      -T x ((leviCivitaConnection I M).curvatureTensor x d₁ d₂ a) b c -
        T x a ((leviCivitaConnection I M).curvatureTensor x d₁ d₂ b) c -
        T x a b ((leviCivitaConnection I M).curvatureTensor x d₁ d₂ c) := by
  let lc := leviCivitaConnection I M
  let cov' := lc.hom (lc.hom (lc.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ)))
  have hcov' : lc.trilinTensorConn = cov' := lc.trilinTensorConn_def
  have hcurv : lc.trilinTensorConn.curvatureTensor x d₁ d₂ (T x) a b c =
      -T x (lc.curvatureTensor x d₁ d₂ a) b c -
        T x a (lc.curvatureTensor x d₁ d₂ b) c -
        T x a b (lc.curvatureTensor x d₁ d₂ c) := by
    obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ d₁
    obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ d₂
    have hcurv_eq : lc.trilinTensorConn.curvatureTensor x (X x) (Y x) (T x) =
        cov'.curvatureTensor x (X x) (Y x) (T x) := by
      rw [curvatureTensor_apply lc.trilinTensorConn x hX hY hT,
        curvatureTensor_apply cov' x hX hY hT]
      simp only [curvatureOperator_apply, hcov']
    rw [hcurv_eq]
    simp only [cov', CovariantDerivative.curvatureTensor_hom_apply, _root_.sub_apply,
      curvatureTensor_trivial_eq_zero]
    change (0 : ℝ) - T x a b (lc.curvatureTensor x (X x) (Y x) c) -
        T x a (lc.curvatureTensor x (X x) (Y x) b) c -
        T x (lc.curvatureTensor x (X x) (Y x) a) b c = _
    ring
  have hricci := CovariantDerivative.secondCovariantDerivative_sub_swap_of_isTorsionFree
    lc.trilinTensorConn lc
    ((isTorsionFree_iff_torsion_eq_zero _).mpr (torsion_leviCivitaConnection_eq_zero I))
    hT x d₁ d₂
  have happ := congrArg
    (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦
      L a b c) hricci
  simpa only [_root_.sub_apply, hcurv] using happ

/-- Vanishing of `∑ i, ∑ k, C(u, R(e i, e k)(e i), e k)` in any orthonormal basis `e` of
`T_x M`. -/
private theorem sum_cottonTensor_curvature_second_eq_zero {ι : Type*} [Fintype ι]
    (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    ∑ i, ∑ k, (leviCivitaConnection I M).cottonTensor x u
      ((leviCivitaConnection I M).curvatureTensor x (e i) (e k) (e i)) (e k) = 0 := by
  let lc := leviCivitaConnection I M
  change ∑ i, ∑ k, lc.cottonTensor x u (lc.curvatureTensor x (e i) (e k) (e i)) (e k) = 0
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hexp (i k : ι) :
      lc.cottonTensor x u (lc.curvatureTensor x (e i) (e k) (e i)) (e k) =
        ∑ l, inner ℝ (e l) (lc.curvatureTensor x (e i) (e k) (e i)) *
          lc.cottonTensor x u (e l) (e k) := by
    conv_lhs => rw [← e.sum_repr' (lc.curvatureTensor x (e i) (e k) (e i))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner : ∑ k, ∑ i, ∑ l, inner ℝ (e l) (lc.curvatureTensor x (e i) (e k) (e i)) *
      lc.cottonTensor x u (e l) (e k) =
      -∑ k, ∑ l, lc.ricciTensor x (e l) (e k) * lc.cottonTensor x u (e l) (e k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul]
    have htr : ∑ i, inner ℝ (e l) (lc.curvatureTensor x (e i) (e k) (e i)) =
        -lc.ricciTensor x (e l) (e k) := by
      rw [IsMetricCompatible.ricciTensor_comm (cov := lc) hmc ht x (e l) (e k),
        lc.ricciTensor_eq_sum_riemannCurvatureTensor x e, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm, ← riemannCurvatureTensor_apply,
        IsMetricCompatible.riemannCurvatureTensor_antisymm_last lc hmc x (e i) (e k) (e i) (e l)]
    rw [htr, neg_mul]
  rw [hinner, neg_eq_zero, Finset.sum_comm]
  exact sum_symm_mul_antisymm_eq_zero e (lc.ricciTensor x) (lc.cottonTensor x u)
    (IsMetricCompatible.ricciTensor_isSymm (cov := lc) hmc ht x).eq
    (lc.cottonTensor_antisymm_last x u)

/-- Vanishing of `∑ i, ∑ k, C(u, e i, R(e i, e k)(e k))` in any orthonormal basis `e` of
`T_x M`. -/
private theorem sum_cottonTensor_curvature_third_eq_zero {ι : Type*} [Fintype ι]
    (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    ∑ i, ∑ k, (leviCivitaConnection I M).cottonTensor x u (e i)
      ((leviCivitaConnection I M).curvatureTensor x (e i) (e k) (e k)) = 0 := by
  let lc := leviCivitaConnection I M
  change ∑ i, ∑ k, lc.cottonTensor x u (e i) (lc.curvatureTensor x (e i) (e k) (e k)) = 0
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hexp (i k : ι) :
      lc.cottonTensor x u (e i) (lc.curvatureTensor x (e i) (e k) (e k)) =
        ∑ l, inner ℝ (e l) (lc.curvatureTensor x (e i) (e k) (e k)) *
          lc.cottonTensor x u (e i) (e l) := by
    conv_lhs => rw [← e.sum_repr' (lc.curvatureTensor x (e i) (e k) (e k))]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [hexp]
  have hinner : ∑ i, ∑ k, ∑ l, inner ℝ (e l) (lc.curvatureTensor x (e i) (e k) (e k)) *
      lc.cottonTensor x u (e i) (e l) =
      ∑ i, ∑ l, lc.ricciTensor x (e i) (e l) * lc.cottonTensor x u (e i) (e l) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul]
    have htr : ∑ k, inner ℝ (e l) (lc.curvatureTensor x (e i) (e k) (e k)) =
        lc.ricciTensor x (e i) (e l) := by
      rw [lc.ricciTensor_eq_sum_riemannCurvatureTensor x e]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm, ← riemannCurvatureTensor_apply,
        lc.riemannCurvatureTensor_antisymm_first x (e i) (e k) (e k) (e l),
        IsMetricCompatible.riemannCurvatureTensor_antisymm_last lc hmc x (e k) (e i) (e k) (e l),
        neg_neg]
    rw [htr]
  rw [hinner]
  exact sum_symm_mul_antisymm_eq_zero e (lc.ricciTensor x) (lc.cottonTensor x u)
    (IsMetricCompatible.ricciTensor_isSymm (cov := lc) hmc ht x).eq
    (lc.cottonTensor_antisymm_last x u)

/-- In dimension `3`, `-∑ i, ∑ k, C(R(e i, e k) u, e i, e k) =
-2 * ∑ i, ∑ l, Ric(e i, e l) * C(e l, e i, u)` in every orthonormal basis `e` of `T_x M`. -/
private theorem neg_sum_cottonTensor_curvature_first_eq_of_finrank_eq_three
    {ι : Type*} [Fintype ι] (hn : finrank ℝ E = 3) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    -∑ i, ∑ k, (leviCivitaConnection I M).cottonTensor x
        ((leviCivitaConnection I M).curvatureTensor x (e i) (e k) u) (e i) (e k) =
      -2 * ∑ i, ∑ l, (leviCivitaConnection I M).ricciTensor x (e i) (e l) *
        (leviCivitaConnection I M).cottonTensor x (e l) (e i) u := by
  classical
  let lc := leviCivitaConnection I M
  change -∑ i, ∑ k, lc.cottonTensor x (lc.curvatureTensor x (e i) (e k) u) (e i) (e k) =
    -2 * ∑ i, ∑ l, lc.ricciTensor x (e i) (e l) * lc.cottonTensor x (e l) (e i) u
  have hmc := isMetricCompatible_leviCivitaConnection I (M := M)
  have hn2 : finrank ℝ E ≠ 2 := by omega
  have hexp (i k : ι) :
      lc.cottonTensor x (lc.curvatureTensor x (e i) (e k) u) (e i) (e k) =
        ∑ l, lc.riemannCurvatureTensor x (e i) (e k) u (e l) *
          lc.cottonTensor x (e l) (e i) (e k) := by
    conv_lhs => rw [← e.sum_repr' (lc.curvatureTensor x (e i) (e k) u)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      real_inner_comm (e _), riemannCurvatureTensor_apply]
  have hkn (i k l : ι) :
      lc.riemannCurvatureTensor x (e i) (e k) u (e l) =
        lc.schoutenTensor x (e i) (e l) * inner ℝ (e k) u +
          lc.schoutenTensor x (e k) u * inner ℝ (e i) (e l) -
          lc.schoutenTensor x (e i) u * inner ℝ (e k) (e l) -
          lc.schoutenTensor x (e k) (e l) * inner ℝ (e i) u := by
    rw [IsMetricCompatible.riemannCurvatureTensor_eq_kulkarniNomizu_of_finrank_eq_three lc hmc x
      (by rwa [TauCeti.finrank_tangentSpace])]
    simp only [kulkarniNomizu_apply, innerₗ_apply_apply]
  have h1 : ∑ i, ∑ k, ∑ l, lc.schoutenTensor x (e i) (e l) * inner ℝ (e k) u *
      lc.cottonTensor x (e l) (e i) (e k) =
      ∑ i, ∑ l, lc.schoutenTensor x (e i) (e l) * lc.cottonTensor x (e l) (e i) u := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hu : ∑ k, inner ℝ (e k) u * lc.cottonTensor x (e l) (e i) (e k) =
        lc.cottonTensor x (e l) (e i) u := by
      conv_rhs => rw [← e.sum_repr' u]
      simp only [map_sum, map_smul, smul_eq_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum, hu]
  have h2 : ∑ i, ∑ k, ∑ l, lc.schoutenTensor x (e k) u * inner ℝ (e i) (e l) *
      lc.cottonTensor x (e l) (e i) (e k) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ∑ i, ∑ l, lc.schoutenTensor x (e k) u * inner ℝ (e i) (e l) *
        lc.cottonTensor x (e l) (e i) (e k) =
        lc.schoutenTensor x (e k) u * ∑ i, lc.cottonTensor x (e i) (e i) (e k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [orthonormal_iff_ite.mp e.orthonormal i, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hk, sum_cottonTensor_self_first_second_eq_zero hn2 x e (e k), mul_zero]
  have h3 : ∑ i, ∑ k, ∑ l, lc.schoutenTensor x (e i) u * inner ℝ (e k) (e l) *
      lc.cottonTensor x (e l) (e i) (e k) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : ∑ k, ∑ l, lc.schoutenTensor x (e i) u * inner ℝ (e k) (e l) *
        lc.cottonTensor x (e l) (e i) (e k) =
        lc.schoutenTensor x (e i) u * ∑ k, lc.cottonTensor x (e k) (e i) (e k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [orthonormal_iff_ite.mp e.orthonormal k, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hi, sum_cottonTensor_self_first_third_eq_zero hn2 x e (e i), mul_zero]
  have h4 : ∑ i, ∑ k, ∑ l, lc.schoutenTensor x (e k) (e l) * inner ℝ (e i) u *
      lc.cottonTensor x (e l) (e i) (e k) =
      -∑ i, ∑ l, lc.schoutenTensor x (e i) (e l) * lc.cottonTensor x (e l) (e i) u := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hu : ∑ i, inner ℝ (e i) u * lc.cottonTensor x (e l) (e i) (e k) =
        -lc.cottonTensor x (e l) (e k) u := by
      have hrep : ∑ i, inner ℝ (e i) u * lc.cottonTensor x (e l) (e i) (e k) =
          lc.cottonTensor x (e l) u (e k) := by
        conv_rhs => rw [← e.sum_repr' u]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hrep, lc.cottonTensor_antisymm_last x (e l) u (e k)]
    simp_rw [mul_assoc, ← Finset.mul_sum, hu, mul_neg]
  have hP_to_Ric : ∑ i, ∑ l, lc.schoutenTensor x (e i) (e l) * lc.cottonTensor x (e l) (e i) u =
      ∑ i, ∑ l, lc.ricciTensor x (e i) (e l) * lc.cottonTensor x (e l) (e i) u := by
    have hP (i l : ι) : lc.schoutenTensor x (e i) (e l) =
        lc.ricciTensor x (e i) (e l) - (lc.scalarCurvature x / 4) * inner ℝ (e i) (e l) := by
      rw [schoutenTensor_apply, TauCeti.finrank_tangentSpace, hn]
      norm_num
    simp_rw [hP, sub_mul, Finset.sum_sub_distrib]
    have hdiag : ∑ i, ∑ l, lc.scalarCurvature x / 4 * inner ℝ (e i) (e l) *
        lc.cottonTensor x (e l) (e i) u = 0 := by
      have heq : ∑ i, ∑ l, lc.scalarCurvature x / 4 * inner ℝ (e i) (e l) *
          lc.cottonTensor x (e l) (e i) u =
          (lc.scalarCurvature x / 4) * ∑ i, lc.cottonTensor x (e i) (e i) u := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [orthonormal_iff_ite.mp e.orthonormal i, mul_ite, mul_one, mul_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [heq, sum_cottonTensor_self_first_second_eq_zero hn2 x e u, mul_zero]
    rw [hdiag, sub_zero]
  simp_rw [hexp, hkn, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, hP_to_Ric]
  ring

/-- **Three-dimensional Bach divergence identity**: on a smooth `3`-dimensional Riemannian manifold
with Levi-Civita connection `∇`, for every `x : M`, every orthonormal basis `e` of `T_x M`, and
every `u ∈ T_x M`, `(div B)(u) = -∑ i, ∑ l, Ric(e i, e l) * C(e l, e i, u)`. -/
theorem bachDivergence_eq_neg_sum_ricciTensor_mul_cottonTensor_of_finrank_eq_three
    {ι : Type*} [Fintype ι] (hn : finrank ℝ E = 3) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    (leviCivitaConnection I M).bachDivergence x u =
      -∑ i, ∑ l, (leviCivitaConnection I M).ricciTensor x (e i) (e l) *
        (leviCivitaConnection I M).cottonTensor x (e l) (e i) u := by
  let lc := leviCivitaConnection I M
  rw [lc.bachDivergence_eq_sum_orthonormalBasis x e u]
  have hS : ∑ i, lc.derivBilinearTensor lc.bachTensor x (e i) u (e i) =
      ∑ i, ∑ k, lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
        x (e i) (e k) u (e i) (e k) :=
    Finset.sum_congr rfl fun i _ ↦
      derivBilinearTensor_bachTensor_eq_sum_secondCovariantDerivative_of_finrank_eq_three
        hn x e (e i) (e i) u
  rw [hS]
  set S := ∑ i, ∑ k, lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
    x (e i) (e k) u (e i) (e k)
  have hswap : S = -∑ i, ∑ k, lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
      x (e k) (e i) u (e i) (e k) := by
    dsimp only [S]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact secondCovariantDerivative_cottonTensorCLM_antisymm_last x (e k) (e i) u (e k) (e i)
  have htwo : 2 * S =
      -∑ i, ∑ k, lc.cottonTensor x (lc.curvatureTensor x (e i) (e k) u) (e i) (e k) -
        ∑ i, ∑ k, lc.cottonTensor x u (lc.curvatureTensor x (e i) (e k) (e i)) (e k) -
        ∑ i, ∑ k, lc.cottonTensor x u (e i) (lc.curvatureTensor x (e i) (e k) (e k)) := by
    have hdiff : 2 * S = ∑ i, ∑ k,
        (lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
          x (e i) (e k) u (e i) (e k) -
        lc.trilinTensorConn.secondCovariantDerivative lc lc.cottonTensorCLM
          x (e k) (e i) u (e i) (e k)) := by
      simp_rw [Finset.sum_sub_distrib]
      linarith
    rw [hdiff]
    dsimp only [lc]
    have hricci (i k : ι) :=
      secondCovariantDerivative_trilinTensor_sub_swap lc.contMDiff_cottonTensorCLM
        x (e i) (e k) u (e i) (e k)
    dsimp only [lc] at hricci
    simp only [cottonTensorCLM_apply] at hricci
    simp_rw [hricci, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hI₁ := neg_sum_cottonTensor_curvature_first_eq_of_finrank_eq_three hn x e u
  have hI₂ := sum_cottonTensor_curvature_second_eq_zero x e u
  have hI₃ := sum_cottonTensor_curvature_third_eq_zero x e u
  dsimp only [lc] at hI₁ hI₂ hI₃ htwo
  linarith

/-- On a Bach-flat `3`-dimensional Riemannian manifold, the Ricci–Cotton contraction vanishes
identically: `∑ i, ∑ l, Ric(e i, e l) * C(e l, e i, u) = 0`. -/
theorem sum_ricciTensor_mul_cottonTensor_eq_zero_of_isBachFlat
    {ι : Type*} [Fintype ι] (hn : finrank ℝ E = 3)
    (hB : (leviCivitaConnection I M).IsBachFlat)
    (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    ∑ i, ∑ l, (leviCivitaConnection I M).ricciTensor x (e i) (e l) *
      (leviCivitaConnection I M).cottonTensor x (e l) (e i) u = 0 := by
  have hdiv : (leviCivitaConnection I M).bachDivergence x u = 0 :=
    ((isDivergenceFreeBach_iff (leviCivitaConnection I M)).mp
      ((leviCivitaConnection I M).isDivergenceFreeBach_of_isBachFlat hB)) x u
  rw [bachDivergence_eq_neg_sum_ricciTensor_mul_cottonTensor_of_finrank_eq_three hn x e u] at hdiv
  linarith

end BachDivergenceThreeDim

end CovariantDerivative

/-! ### 3. Local Riemannian Isometry Naturality of `bachDivergence` -/

namespace TauCeti.IsLocalRiemannianIsometry

open CovariantDerivative

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  {f : M' → M}

private theorem derivBilinearTensor_bachTensor_mfderiv (hf : IsLocalRiemannianIsometry I' I f)
    (x : M') (u v d : TangentSpace I' x) :
    (leviCivitaConnection I M).derivBilinearTensor (leviCivitaConnection I M).bachTensor
        (f x) (mfderiv I' I f x u) (mfderiv I' I f x v) (mfderiv I' I f x d) =
      (leviCivitaConnection I' M').derivBilinearTensor (leviCivitaConnection I' M').bachTensor
        x u v d := by
  obtain ⟨U, hU, hUu, -⟩ := hf.exists_contMDiff_mpullback_apply_eq u
  obtain ⟨V, hV, hVv, -⟩ := hf.exists_contMDiff_mpullback_apply_eq v
  have hUd := hU.mdifferentiableAt (by simp) (x := f x)
  have hVd := hV.mdifferentiableAt (by simp) (x := f x)
  have hBdiff : MDiffAt (fun y ↦ (leviCivitaConnection I M).bachTensor y (U y) (V y)) (f x) :=
    ((leviCivitaConnection I M).contMDiff_bachTensor_apply hU hV (f x)).mdifferentiableAt (by simp)
  have hpair : (fun y ↦ (leviCivitaConnection I' M').bachTensor y
      (VectorField.mpullback I' I f U y) (VectorField.mpullback I' I f V y)) =
      (fun y ↦ (leviCivitaConnection I M).bachTensor y (U y) (V y)) ∘ f := by
    funext y
    rw [← hf.bachTensor_eq, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback]
    rfl
  rw [← hUu, ← hVv, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback,
    derivBilinearTensor_bachTensor_apply (leviCivitaConnection I M) hUd hVd,
    derivBilinearTensor_bachTensor_apply (leviCivitaConnection I' M')
      (hf.mdifferentiableAt_mpullback hUd) (hf.mdifferentiableAt_mpullback hVd),
    hpair, mvfderiv_comp_apply x hBdiff (hf.mdifferentiableAt x)]
  simp only [← hf.mfderiv_leviCivitaConnection_mpullback hUd,
    ← hf.mfderiv_leviCivitaConnection_mpullback hVd,
    ← hf.mfderiv_apply_mpullback U x, ← hf.mfderiv_apply_mpullback V x, hf.bachTensor_eq]

/-- **Naturality of `bachDivergence` under local Riemannian isometries**:
`(div B)_{f x}(df_x u) = (div B')_x(u)`. -/
theorem bachDivergence_mfderiv (hf : IsLocalRiemannianIsometry I' I f) (x : M')
    (u : TangentSpace I' x) :
    (leviCivitaConnection I M).bachDivergence (f x) (mfderiv I' I f x u) =
      (leviCivitaConnection I' M').bachDivergence x u := by
  obtain ⟨e, he⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let b := stdOrthonormalBasis ℝ (TangentSpace I' x)
  rw [(leviCivitaConnection I' M').bachDivergence_eq_sum_orthonormalBasis x b u,
    (leviCivitaConnection I M).bachDivergence_eq_sum_orthonormalBasis (f x) (b.map e)]
  simp only [OrthonormalBasis.map_apply, he, hf.derivBilinearTensor_bachTensor_mfderiv]

/-- Pulling back along a smooth local Riemannian isometry preserves `IsDivergenceFreeBach`. -/
theorem isDivergenceFreeBach_of_isLocalRiemannianIsometry (hf : IsLocalRiemannianIsometry I' I f)
    (hdiv : (leviCivitaConnection I M).IsDivergenceFreeBach) :
    (leviCivitaConnection I' M').IsDivergenceFreeBach := by
  intro x u
  rw [← hf.bachDivergence_mfderiv x u]
  exact hdiv (f x) _

/-- For a surjective local Riemannian isometry `f : M' → M`, `(M, g)` has divergence-free Bach
tensor if and only if `(M', g')` does. -/
theorem isDivergenceFreeBach_iff_of_isLocalRiemannianIsometry_of_surjective
    (hf : IsLocalRiemannianIsometry I' I f) (hsurj : Function.Surjective f) :
    (leviCivitaConnection I M).IsDivergenceFreeBach ↔
      (leviCivitaConnection I' M').IsDivergenceFreeBach := by
  refine ⟨hf.isDivergenceFreeBach_of_isLocalRiemannianIsometry, fun hdiv' y u ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨u', rfl⟩ := hf.mfderiv_surjective x u
  rw [hf.bachDivergence_mfderiv x u']
  exact hdiv' x u'

end TauCeti.IsLocalRiemannianIsometry

/-! ### 4. Euclidean and Heisenberg Witnesses -/

namespace CovariantDerivative

/-- **Positive witness (Euclidean space)**: flat `EuclideanSpace ℝ (Fin n)` has a divergence-free
Bach tensor. -/
theorem isDivergenceFreeBach_euclideanSpace (n : ℕ) :
    (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).IsDivergenceFreeBach :=
  isDivergenceFreeBach_of_isBachFlat _
    (isBachFlat_of_curvatureTensor_eq_zero _
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space)

end CovariantDerivative

namespace TauCeti.Nil

section NilWitness

local notation "P" => ℝ × ℝ × ℝ
local notation "J" => 𝓘(ℝ, P)
local notation "∇N" => CovariantDerivative.leviCivitaConnection J Nil
local notation "X" => mulInvariantVectorField (I := J) (G := Nil)

local instance instIsManifoldInftyNil_bachDiv : IsManifold J ∞ Nil :=
  IsManifold.of_le (n := ω) (by simp)

local instance instIsContMDiffRiemannianBundleInftyNil_bachDiv :
    IsContMDiffRiemannianBundle J ∞ P (fun p : Nil ↦ TangentSpace J p) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

private lemma contMDiffMul_nil : ContMDiffMul J ∞ Nil := ⟨by
  have h1 : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, P)) J ∞
      (fun pq : Nil × Nil ↦ toProdDiffeomorph pq.1) :=
    toProdDiffeomorph.contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, P).prod 𝓘(ℝ, P)) J ∞
      (fun pq : Nil × Nil ↦ toProdDiffeomorph pq.2) :=
    toProdDiffeomorph.contMDiff.comp contMDiff_snd
  have hp1 : ContMDiff J 𝓘(ℝ) ∞ (fun r : P ↦ r.1) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).contDiff.contMDiff
  have hp2 : ContMDiff J 𝓘(ℝ) ∞ (fun r : P ↦ r.2.1) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff
  have hp3 : ContMDiff J 𝓘(ℝ) ∞ (fun r : P ↦ r.2.2) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).contDiff.contMDiff
  have hx := (hp1.comp h1).add (hp1.comp h2)
  have hy := (hp2.comp h1).add (hp2.comp h2)
  have hz := ((hp3.comp h1).add (hp3.comp h2)).add ((hp1.comp h1).mul (hp2.comp h2))
  refine (toProdDiffeomorph.symm.contMDiff.comp
    (hx.prodMk_space (hy.prodMk_space hz))).congr fun pq ↦ ?_
  ext <;> simp⟩

private lemma mdifferentiableAt_mulInvariantVectorField (u : P) (p : Nil) :
    MDifferentiableAt J (𝓘(ℝ, P).tangent) (fun q ↦ (X u q : TangentBundle J Nil)) p := by
  let _ := contMDiffMul_nil
  exact (contMDiff_mulInvariantVectorField_infty (I := J) (G := Nil) u p).mdifferentiableAt
    (by simp)

private def frameVec : Fin 3 → P
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)

private def orthoBasis (p : Nil) : OrthonormalBasis (Fin 3) ℝ (TangentSpace J p) :=
  OrthonormalBasis.mk (v := fun i ↦ X (frameVec i) p)
    (by
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      rw [inner_def]
      simp only [tangentSpaceCastModel_mulInvariantVectorField]
      fin_cases i <;> fin_cases j <;> simp [frameVec])
    (by
      rw [top_le_iff]
      refine Submodule.eq_top_iff'.mpr fun v ↦ ?_
      set V := tangentSpaceCastModel J p v
      have hv : v = V.1 • X (frameVec 0) p + V.2.1 • X (frameVec 1) p +
          (V.2.2 - p.x * V.2.1) • X (frameVec 2) p := by
        apply (tangentSpaceCastModel J p).injective
        simp only [map_add, map_smul, tangentSpaceCastModel_mulInvariantVectorField, frameVec]
        exact Prod.ext (by simp [V]) (Prod.ext (by simp [V]) (by simp [V]; ring))
      rw [hv]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))

private lemma orthoBasis_apply (p : Nil) (i : Fin 3) :
    orthoBasis p i = X (frameVec i) p := by
  rw [orthoBasis, OrthonormalBasis.coe_mk]

private lemma finrank_R3 : finrank ℝ P = 3 := by
  simp only [finrank_prod, finrank_self]

private lemma ricciTensor_mulInvariantVectorField (p : Nil) (a b : P) :
    ∇N.ricciTensor p (X a p) (X b p) =
      (-a.1 * b.1 - a.2.1 * b.2.1 + a.2.2 * b.2.2) / 2 := by
  simp only [ricciTensor_eq, tangentSpaceCastModel_mulInvariantVectorField]
  ring

private lemma scalarCurvature_nil (p : Nil) : ∇N.scalarCurvature p = -1 / 2 := by
  rw [∇N.scalarCurvature_eq_sum p (orthoBasis p), Fin.sum_univ_three]
  simp only [orthoBasis_apply, ricciTensor_mulInvariantVectorField, frameVec]
  norm_num

private lemma schoutenTensor_mulInvariantVectorField (p : Nil) (a b : P) :
    ∇N.schoutenTensor p (X a p) (X b p) =
      (-3 * a.1 * b.1 - 3 * a.2.1 * b.2.1 + 5 * a.2.2 * b.2.2) / 8 := by
  rw [∇N.schoutenTensor_apply, TauCeti.finrank_tangentSpace, finrank_R3, scalarCurvature_nil,
    ricciTensor_mulInvariantVectorField, inner_def, tangentSpaceCastModel_mulInvariantVectorField,
    tangentSpaceCastModel_mulInvariantVectorField]
  ring

private lemma cottonTensor_mulInvariantVectorField (p : Nil) (a b c : P) :
    ∇N.cottonTensor p (X a p) (X b p) (X c p) =
      a.2.2 * (b.1 * c.2.1 - c.1 * b.2.1) +
        (b.2.2 * (a.1 * c.2.1 - c.1 * a.2.1) - c.2.2 * (a.1 * b.2.1 - b.1 * a.2.1)) / 2 := by
  rw [∇N.cottonTensor_apply_of_mdifferentiableAt
    (mdifferentiableAt_mulInvariantVectorField a p)
    (mdifferentiableAt_mulInvariantVectorField b p)
    (mdifferentiableAt_mulInvariantVectorField c p)]
  simp only [mvfderiv_const, _root_.zero_apply,
    leviCivitaConnection_mulInvariantVectorField, schoutenTensor_mulInvariantVectorField]
  ring

private lemma derivCottonTensor_mulInvariantVectorField (p : Nil) (d a b c : P) :
    ∇N.derivCottonTensor p (X d p) (X a p) (X b p) (X c p) =
      -∇N.cottonTensor p (∇N (X a) p (X d p)) (X b p) (X c p) -
        ∇N.cottonTensor p (X a p) (∇N (X b) p (X d p)) (X c p) -
        ∇N.cottonTensor p (X a p) (X b p) (∇N (X c) p (X d p)) := by
  rw [∇N.derivCottonTensor_apply_of_mdifferentiableAt
    (mdifferentiableAt_mulInvariantVectorField a p)
    (mdifferentiableAt_mulInvariantVectorField b p)
    (mdifferentiableAt_mulInvariantVectorField c p)]
  have hc : (fun y : Nil ↦ ∇N.cottonTensor y (X a y) (X b y) (X c y)) =
      fun _ ↦ a.2.2 * (b.1 * c.2.1 - c.1 * b.2.1) +
        (b.2.2 * (a.1 * c.2.1 - c.1 * a.2.1) - c.2.2 * (a.1 * b.2.1 - b.1 * a.2.1)) / 2 :=
    funext fun y ↦ cottonTensor_mulInvariantVectorField y a b c
  rw [hc, mvfderiv_const, _root_.zero_apply, zero_sub]

/-- **Bach tensor of `TauCeti.Nil`**: in global coordinates `(x, y, z)`,
`B(u, v) = (3 / 4) u₁ v₁ + (3 / 4) u₂ v₂ - (3 / 2) (u₃ - x u₂) (v₃ - x v₂)`. -/
theorem bachTensor_eq (p : Nil) (u v : TangentSpace J p) :
    let a := tangentSpaceCastModel J p u
    let b := tangentSpaceCastModel J p v
    ∇N.bachTensor p u v =
      (3 / 4) * a.1 * b.1 + (3 / 4) * a.2.1 * b.2.1 -
        (3 / 2) * (a.2.2 - p.x * a.2.1) * (b.2.2 - p.x * b.2.1) := by
  intro a b
  let u' : P := (a.1, a.2.1, a.2.2 - p.x * a.2.1)
  let v' : P := (b.1, b.2.1, b.2.2 - p.x * b.2.1)
  have hu : u = X u' p := by
    apply (tangentSpaceCastModel J p).injective
    simp only [tangentSpaceCastModel_mulInvariantVectorField, u', a]
    ext <;> simp
  have hv : v = X v' p := by
    apply (tangentSpaceCastModel J p).injective
    simp only [tangentSpaceCastModel_mulInvariantVectorField, v', b]
    ext <;> simp
  rw [hu, hv,
    CovariantDerivative.bachTensor_eq_sum_derivCottonTensor_of_finrank_eq_three
      finrank_R3 p (orthoBasis p),
    Fin.sum_univ_three]
  simp only [orthoBasis_apply, derivCottonTensor_mulInvariantVectorField,
    leviCivitaConnection_mulInvariantVectorField, cottonTensor_mulInvariantVectorField, frameVec]
  dsimp only [u', v']
  ring

/-- **Negative witness**: Thurston's Heisenberg manifold `TauCeti.Nil` is not Bach-flat
(`B_1(E₂, E₂) = -3 / 2 ≠ 0`). -/
theorem not_isBachFlat : ¬ ∇N.IsBachFlat := by
  intro hB
  let e₂ : TangentSpace J (1 : Nil) := (tangentSpaceCastModel J (1 : Nil)).symm (0, 0, 1)
  have h := ((CovariantDerivative.isBachFlat_iff ∇N).mp hB) (1 : Nil) e₂ e₂
  rw [bachTensor_eq] at h
  simp only [e₂, ContinuousLinearEquiv.apply_symm_apply, x_one] at h
  norm_num at h

/-- **Divergence-free non-Bach-flat witness**: although `TauCeti.Nil` is not Bach-flat, its Bach
tensor is divergence-free (`∇N.IsDivergenceFreeBach`), because in dimension `3` the Ricci tensor is
diagonal in the left-invariant orthonormal frame while `C(Eᵢ, Eᵢ, ·) = 0`. -/
theorem isDivergenceFreeBach : ∇N.IsDivergenceFreeBach := by
  intro p u
  let a := tangentSpaceCastModel J p u
  let u' : P := (a.1, a.2.1, a.2.2 - p.x * a.2.1)
  have hu : u = X u' p := by
    apply (tangentSpaceCastModel J p).injective
    simp only [tangentSpaceCastModel_mulInvariantVectorField, u', a]
    ext <;> simp
  rw [CovariantDerivative.bachDivergence_eq_neg_sum_ricciTensor_mul_cottonTensor_of_finrank_eq_three
    finrank_R3 p (orthoBasis p) u, hu, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, orthoBasis_apply, ricciTensor_mulInvariantVectorField,
    cottonTensor_mulInvariantVectorField, frameVec]
  ring

end NilWitness

end TauCeti.Nil
