module

public import PaperLib.Geometry.Manifold.LieGroupoid.Bisection
public import TauCeti.Geometry.Lie.RightInvariantVectorField

import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Trivial Lie Groupoids, Isotropy Bundles, and Semidirect Bisection Groups

This module develops the trivial Lie groupoid `M × 𝔊 × M ⇉ M` attached to a smooth real manifold
`M` and a smooth real Lie group `𝔊`, following Mackenzie (2005):

1. `trivialLieGroupoid M 𝔊`: the Lie groupoid structure on `M × 𝔊 × M` over `M` with
   `src (x, a, y) = x`, `tgt (x, a, y) = y`, `unit x = (x, 1, x)`, `inv (x, a, y) = (y, a⁻¹, x)`,
   and `mul (x₁, a₁, y₁) (x₂, a₂, y₂) = (x₂, a₁ * a₂, y₁)`.
2. `trivialLieGroupoid_isRegular`: regularity of `M × 𝔊 × M ⇉ M` when `M` has constant model
   dimension (anchor rank `2 * dim M`).
3. `trivialIsotropyEquiv`: homeomorphism `M × 𝔊 ≃ₜ (trivialLieGroupoid M 𝔊).isotropySet`
   identifying the isotropy locus with the trivial Lie group bundle `M × 𝔊 ⇉ M`.
4. `trivialBisectionMk`, `trivialBisection_eq`, and `trivialBisection_mul_apply`: explicit
   semidirect-product parameterization of bisections `σ(x) = (x, g(x), φ(x))` by diffeomorphisms
   `φ : M ≃ₘ^∞ M` and smooth maps `g : C^∞⟮IM, M; I𝔊, 𝔊⟯`, with bisection multiplication
   `(φ₁, g₁) * (φ₂, g₂) = (φ₂.trans φ₁, fun x ↦ g₁ (φ₂ x) * g₂ x)`.
5. `trivialRightTrans_tangent`: on `M × 𝔊 × M`, right translation by `(x, a, y)` on the `src`-fiber
   `{y} × 𝔊 × M` acts as `(y, b, z) ↦ (x, b * a, z)`, whose differential at the unit `(y, 1, y)`
   splits as `(X, U) ↦ (X, mfderiv (· * a) 1 U)` on `TangentSpace IM y × GroupLieAlgebra I𝔊 𝔊`.

## Main declarations

* `LieGroupoid.trivialLieGroupoid`: the trivial Lie groupoid `M × 𝔊 × M ⇉ M`.
* `LieGroupoid.trivialLieGroupoid_isRegular`: constant anchor rank `2 * finrank ℝ EM`.
* `LieGroupoid.trivialIsotropyEquiv`: identification of `(trivialLieGroupoid M 𝔊).isotropySet`
  with `M × 𝔊`.
* `LieGroupoid.trivialBisectionMk`, `LieGroupoid.trivialBisection_mul_apply`: semidirect-product
  bisection constructor and multiplication law on `M × 𝔊 × M`.
* `LieGroupoid.trivialRightTrans_tangent`: explicit splitting of right-translation differentials on
  `M × 𝔊 × M`.
-/

public section

open Function Manifold Module Set Topology
open scoped ContDiff LieGroup Manifold

universe u v w z

namespace LieGroupoid

section Trivial

variable {EM HM : Type u} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  {EG HG : Type v} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
  (M : Type w) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  (𝔊 : Type z) [TopologicalSpace 𝔊] [ChartedSpace HG 𝔊] [Group 𝔊] [LieGroup IG ∞ 𝔊]

/-- The trivial Lie groupoid `M × 𝔊 × M ⇉ M` over a smooth real manifold `M` with structure Lie
group `𝔊`, defined by `src (x, a, y) = x`, `tgt (x, a, y) = y`, `unit x = (x, 1, x)`,
`inv (x, a, y) = (y, a⁻¹, x)`, and `mul (x₁, a₁, y₁) (x₂, a₂, y₂) = (x₂, a₁ * a₂, y₁)`. -/
@[expose] def trivialLieGroupoid :
    LieGroupoid IM (IM.prod (IG.prod IM)) M (M × 𝔊 × M) where
  src p := p.1
  tgt p := p.2.2
  unit x := (x, 1, x)
  inv p := (p.2.2, p.2.1⁻¹, p.1)
  mul p q := (q.1, p.2.1 * q.2.1, p.2.2)
  src_unit _ := rfl
  tgt_unit _ := rfl
  src_mul _ := rfl
  tgt_mul _ := rfl
  mul_unit_right p := by simp
  mul_unit_left p := by simp
  mul_assoc _ _ := by simp [_root_.mul_assoc]
  src_inv _ := rfl
  tgt_inv _ := rfl
  mul_inv_right p := by simp
  mul_inv_left p := by simp
  contMDiff_src := contMDiff_fst
  contMDiff_tgt := contMDiff_snd.comp contMDiff_snd
  contMDiff_unit := contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_id)
  contMDiff_inv := by
    have hinv : ContMDiff (IM.prod (IG.prod IM)) IG ∞
        (fun p : M × 𝔊 × M ↦ p.2.1⁻¹) :=
      (_root_.contMDiff_inv IG ∞).comp (contMDiff_fst.comp contMDiff_snd)
    exact (contMDiff_snd.comp contMDiff_snd).prodMk (hinv.prodMk contMDiff_fst)
  contMDiffOn_mul := by
    have hq1 : ContMDiff ((IM.prod (IG.prod IM)).prod (IM.prod (IG.prod IM))) IM ∞
        (fun r : (M × 𝔊 × M) × (M × 𝔊 × M) ↦ r.2.1) :=
      contMDiff_fst.comp contMDiff_snd
    have hp21 : ContMDiff ((IM.prod (IG.prod IM)).prod (IM.prod (IG.prod IM))) IG ∞
        (fun r : (M × 𝔊 × M) × (M × 𝔊 × M) ↦ r.1.2.1) :=
      contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst)
    have hq21 : ContMDiff ((IM.prod (IG.prod IM)).prod (IM.prod (IG.prod IM))) IG ∞
        (fun r : (M × 𝔊 × M) × (M × 𝔊 × M) ↦ r.2.2.1) :=
      contMDiff_fst.comp (contMDiff_snd.comp contMDiff_snd)
    have hp22 : ContMDiff ((IM.prod (IG.prod IM)).prod (IM.prod (IG.prod IM))) IM ∞
        (fun r : (M × 𝔊 × M) × (M × 𝔊 × M) ↦ r.1.2.2) :=
      contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst)
    exact (hq1.prodMk ((hp21.mul hq21).prodMk hp22)).contMDiffOn
  isSubmersion_src := Manifold.isSubmersion_fst (I := IM) (J := IG.prod IM)
  isSubmersion_tgt := by
    refine Manifold.IsSubmersionOfComplement.isSubmersion (F := EM × EG)
      (Manifold.isSubmersionOfComplement_iff.2 fun p ↦ ?_)
    let eqv : (EM × (EG × EM)) ≃L[ℝ] (EM × (EM × EG)) :=
      { toFun v := (v.2.2, (v.1, v.2.1))
        invFun w := (w.2.1, (w.2.2, w.1))
        left_inv v := by cases v with | mk a bc => cases bc; rfl
        right_inv w := by cases w with | mk c ab => cases ab; rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        continuous_toFun :=
          (continuous_snd.comp continuous_snd).prodMk
            (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
        continuous_invFun :=
          (continuous_fst.comp continuous_snd).prodMk
            ((continuous_snd.comp continuous_snd).prodMk continuous_fst) }
    refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt
      (continuous_snd.comp continuous_snd).continuousAt
      eqv
      (chartAt (ModelProd HM (ModelProd HG HM)) p)
      (chartAt HM p.2.2)
      (mem_chart_source _ p) (mem_chart_source _ p.2.2)
      (IsManifold.chart_mem_maximalAtlas p) (IsManifold.chart_mem_maximalAtlas p.2.2)
      (fun v hv ↦ ?_)
    rw [← extChartAt, ← extChartAt] at *
    rw [extChartAt_prod, extChartAt_prod] at hv ⊢
    exact (extChartAt IM p.2.2).right_inv hv.2.2

/-- The trivial Lie groupoid `M × 𝔊 × M ⇉ M` is regular of constant anchor rank
`2 * finrank ℝ EM` whenever `EM` is finite-dimensional. -/
theorem trivialLieGroupoid_isRegular [FiniteDimensional ℝ EM] :
    (trivialLieGroupoid IM IG M 𝔊).IsRegular := by
  refine ⟨2 * Module.finrank ℝ EM, fun p ↦ ?_⟩
  have hsubm : Manifold.IsSubmersion (IM.prod (IG.prod IM)) (IM.prod IM) ∞
      (fun q : M × 𝔊 × M ↦
        ((trivialLieGroupoid IM IG M 𝔊).tgt q, (trivialLieGroupoid IM IG M 𝔊).src q)) := by
    refine Manifold.IsSubmersionOfComplement.isSubmersion (F := EG)
      (Manifold.isSubmersionOfComplement_iff.2 fun q ↦ ?_)
    let eqv : (EM × (EG × EM)) ≃L[ℝ] ((EM × EM) × EG) :=
      { toFun v := ((v.2.2, v.1), v.2.1)
        invFun w := (w.1.2, (w.2, w.1.1))
        left_inv v := by cases v with | mk a bc => cases bc; rfl
        right_inv w := by cases w with | mk ca b => cases ca; rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl
        continuous_toFun :=
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst).prodMk
            (continuous_fst.comp continuous_snd)
        continuous_invFun :=
          (continuous_snd.comp continuous_fst).prodMk
            (continuous_snd.prodMk (continuous_fst.comp continuous_fst)) }
    have hcont : ContinuousAt
        (fun r : M × 𝔊 × M ↦
          ((trivialLieGroupoid IM IG M 𝔊).tgt r, (trivialLieGroupoid IM IG M 𝔊).src r)) q :=
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst).continuousAt
    refine Manifold.IsSubmersionAtOfComplement.mk_of_continuousAt hcont eqv
      (chartAt (ModelProd HM (ModelProd HG HM)) q)
      (chartAt (ModelProd HM HM)
        ((trivialLieGroupoid IM IG M 𝔊).tgt q, (trivialLieGroupoid IM IG M 𝔊).src q))
      (mem_chart_source _ q)
      (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas q)
      (IsManifold.chart_mem_maximalAtlas _)
      (fun v hv ↦ ?_)
    rw [← extChartAt, ← extChartAt] at *
    rw [extChartAt_prod, extChartAt_prod] at hv ⊢
    exact Prod.ext ((extChartAt IM _).right_inv hv.2.2) ((extChartAt IM _).right_inv hv.1)
  have hsurj : Function.Surjective
      (mfderiv (IM.prod (IG.prod IM)) (IM.prod IM)
        (fun q : M × 𝔊 × M ↦
          ((trivialLieGroupoid IM IG M 𝔊).tgt q, (trivialLieGroupoid IM IG M 𝔊).src q)) p) :=
    hsubm.surjective_mfderiv (by simp) p
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  change Module.finrank ℝ (EM × EM) = 2 * Module.finrank ℝ EM
  rw [Module.finrank_prod]
  ring

/-- Homeomorphism identifying `M × 𝔊` with the isotropy locus
`{(x, a, y) ∈ M × 𝔊 × M | x = y}` of the trivial Lie groupoid. -/
def trivialIsotropyEquiv :
    (M × 𝔊) ≃ₜ (trivialLieGroupoid IM IG M 𝔊).isotropySet where
  toFun p := ⟨(p.1, p.2, p.1), ((trivialLieGroupoid IM IG M 𝔊).mem_isotropySet_iff _).mpr rfl⟩
  invFun q := (q.1.1, q.1.2.1)
  left_inv _ := rfl
  right_inv q := by
    ext
    · rfl
    · rfl
    · exact ((trivialLieGroupoid IM IG M 𝔊).mem_isotropySet_iff _).mp q.2
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_fst)).subtype_mk _
  continuous_invFun :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

/-- Construct a smooth bisection `x ↦ (x, g(x), φ(x))` of the trivial Lie groupoid `M × 𝔊 × M`
from a diffeomorphism `φ : M ≃ₘ^∞ M` and a smooth map `g : C^∞⟮IM, M; I𝔊, 𝔊⟯`. -/
@[expose] def trivialBisectionMk (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (g : C^∞⟮IM, M; IG, 𝔊⟯) :
    (trivialLieGroupoid IM IG M 𝔊).Bisection where
  toContMDiffMap :=
    ⟨fun x ↦ (x, g x, φ x),
      contMDiff_id.prodMk (g.contMDiff.prodMk φ.contMDiff)⟩
  src_apply _ := rfl
  tgtEquiv := φ
  tgtEquiv_apply _ := rfl

/-- Pointwise evaluation of `trivialBisectionMk`. -/
@[simp] theorem trivialBisectionMk_apply (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (g : C^∞⟮IM, M; IG, 𝔊⟯) (x : M) :
    trivialBisectionMk IM IG M 𝔊 φ g x = (x, g x, φ x) := rfl

/-- Every bisection `σ` of `M × 𝔊 × M` has the form `σ(x) = (x, g(x), φ(x))` where
`φ = σ.tgtEquiv` and `g(x) = (σ x).2.1`. -/
theorem trivialBisection_eq (σ : (trivialLieGroupoid IM IG M 𝔊).Bisection) :
    ∃ (φ : M ≃ₘ^∞⟮IM, IM⟯ M) (g : C^∞⟮IM, M; IG, 𝔊⟯),
      σ = trivialBisectionMk IM IG M 𝔊 φ g := by
  refine ⟨σ.tgtEquiv, ⟨fun x ↦ (σ x).2.1, (contMDiff_fst.comp contMDiff_snd).comp σ.contMDiff⟩, ?_⟩
  ext x
  · exact σ.src_apply x
  · rfl
  · exact (σ.tgtEquiv_apply x).symm
  · rfl

/-- Semidirect-product multiplication law for bisections of `M × 𝔊 × M`:
`(trivialBisectionMk φ₁ g₁ * trivialBisectionMk φ₂ g₂) x = (x, g₁ (φ₂ x) * g₂ x, φ₁ (φ₂ x))`. -/
@[simp] theorem trivialBisection_mul_apply
    (φ₁ φ₂ : M ≃ₘ^∞⟮IM, IM⟯ M) (g₁ g₂ : C^∞⟮IM, M; IG, 𝔊⟯) (x : M) :
    (trivialBisectionMk IM IG M 𝔊 φ₁ g₁ * trivialBisectionMk IM IG M 𝔊 φ₂ g₂) x =
      (x, g₁ (φ₂ x) * g₂ x, φ₁ (φ₂ x)) := rfl

/-- On the trivial Lie groupoid `M × 𝔊 × M`, right multiplication by `g = (x, a, y)` on the
`src`-fiber `{y} × 𝔊 × M` acts as `(b, z) ↦ (x, b * a, z)`. Its manifold derivative at `(1, y)`
acts on `(U, X) ∈ GroupLieAlgebra IG 𝔊 × TangentSpace IM y` by `(0, mfderiv (· * a) 1 U, X)`. -/
theorem trivialRightTrans_tangent (x y : M) (a : 𝔊)
    (U : GroupLieAlgebra IG 𝔊) (X : TangentSpace IM y) :
    mfderiv (IG.prod IM) (IM.prod (IG.prod IM))
      (fun p : 𝔊 × M ↦ (trivialLieGroupoid IM IG M 𝔊).mul (y, p.1, p.2) (x, a, y)) (1, y)
      (U, X) =
      (0, mfderiv IG IG (fun b : 𝔊 ↦ b * a) 1 U, X) := by
  have hfun : (fun p : 𝔊 × M ↦
        (trivialLieGroupoid IM IG M 𝔊).mul (y, p.1, p.2) (x, a, y)) =
      fun p : 𝔊 × M ↦ (x, (p.1 * a, p.2)) := rfl
  rw [hfun]
  have hmul_cd : ContMDiff IG IG ∞ (fun b : 𝔊 ↦ b * a) :=
    (contMDiff_id (I := IG)).mul (contMDiff_const (c := a))
  have hd1 : MDifferentiableAt (IG.prod IM) IM (fun _ : 𝔊 × M ↦ x) (1, y) :=
    mdifferentiableAt_const
  have hd2 : MDifferentiableAt (IG.prod IM) (IG.prod IM)
      (fun p : 𝔊 × M ↦ (p.1 * a, p.2)) (1, y) :=
    ((hmul_cd.comp contMDiff_fst).prodMk contMDiff_snd).mdifferentiableAt (by simp)
  have hd2a : MDifferentiableAt (IG.prod IM) IG (fun p : 𝔊 × M ↦ p.1 * a) (1, y) :=
    (hmul_cd.comp contMDiff_fst).mdifferentiableAt (by simp)
  have hd2b : MDifferentiableAt (IG.prod IM) IM (@Prod.snd 𝔊 M) (1, y) :=
    mdifferentiableAt_snd
  have hcomp : (fun p : 𝔊 × M ↦ p.1 * a) = (fun b : 𝔊 ↦ b * a) ∘ (@Prod.fst 𝔊 M) := rfl
  rw [mfderiv_prodMk hd1 hd2]
  change ((mfderiv (IG.prod IM) IM (fun _ : 𝔊 × M ↦ x) (1, y)) (U, X),
      (mfderiv (IG.prod IM) (IG.prod IM) (fun p : 𝔊 × M ↦ (p.1 * a, p.2)) (1, y)) (U, X)) =
    (0, (mfderiv IG IG (fun b : 𝔊 ↦ b * a) 1) U, X)
  rw [mfderiv_prodMk hd2a hd2b]
  change ((mfderiv (IG.prod IM) IM (fun _ : 𝔊 × M ↦ x) (1, y)) (U, X),
      ((mfderiv (IG.prod IM) IG (fun p : 𝔊 × M ↦ p.1 * a) (1, y)) (U, X),
        (mfderiv (IG.prod IM) IM (@Prod.snd 𝔊 M) (1, y)) (U, X))) = _
  rw [hcomp, mfderiv_comp (1, y) (hmul_cd.mdifferentiableAt (by simp)) mdifferentiableAt_fst]
  rw [mfderiv_const, mfderiv_fst, mfderiv_snd]
  rfl

end Trivial

end LieGroupoid
