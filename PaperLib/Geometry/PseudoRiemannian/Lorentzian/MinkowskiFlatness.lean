/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.FlatCoordinatesExt

import PaperLib.Geometry.PseudoRiemannian.Conformal.ConformalChange
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Three-Dimensional Lorentzian Flat Coordinates and Minkowski Benchmarks

Specializes the general-signature local flatness theorem of
`PaperLib.Geometry.PseudoRiemannian.FlatCoordinatesExt` to three-dimensional Lorentzian manifolds
of signature `(2, 1)` modeled on `minkowskiMetric3`, and provides flat and conformally curved
three-dimensional Lorentzian benchmarks under standard Lean axioms.

## Main declarations

- `curvatureTensor_eq_zero_of_isLocalIsometry_minkowskiMetric3`
- `exists_lorentzianOrthonormalFrame3`
- `exists_diffeomorph_ball_minkowskiMetric3_of_curvatureTensor_eq_zero`
- `isLorentzianMetric_minkowskiMetric3`
- `expConformalMinkowski3`, `expConformalMinkowski3_apply`,
  `isLorentzianMetric_expConformalMinkowski3`,
  `curvatureTensor_expConformalMinkowski3_ne_zero`,
  `not_exists_isLocalIsometry_expConformalMinkowski3`

All public declarations live in `namespace PaperLib.Geometry.PseudoRiemannian.Lorentzian`.

## References

- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018. `doi:10.1007/978-3-319-91755-9`.
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. 1, John Wiley & Sons,
  1996. `isbn:978-0-471-15733-5`.
-/

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace
  TauCeti TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
  PaperLib.Geometry.PseudoRiemannian
open scoped ContDiff Manifold Topology

noncomputable section

namespace PaperLib.Geometry.PseudoRiemannian.Lorentzian

/-! ### 1. Three-Dimensional Minkowski Specialization -/

section Minkowski3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma signatureBilinCLM_2_1_eq : signatureBilinCLM 2 1 = minkowskiBilin3CLM := by
  ext u v
  rw [signatureBilinCLM_apply, minkowskiBilin3CLM_apply, Fin.sum_univ_three]
  simp; ring

private lemma minkowskiMetric3_eq_const_signatureBilinCLM :
    minkowskiMetric3 = constNondegenerateMetric (signatureBilinCLM 2 1)
      (signatureBilinCLM_isSymm 2 1) (signatureBilinCLM_nondegenerate 2 1) := by
  ext y u v
  rw [minkowskiMetric3_apply, ← signatureBilinCLM_2_1_eq]
  rfl

/-- If an open neighborhood `U` of `x` admits a local isometry into an open subset of
3-dimensional Minkowski space `minkowskiMetric3`, then `g` has vanishing curvature tensor at `x`. -/
public theorem curvatureTensor_eq_zero_of_isLocalIsometry_minkowskiMetric3 [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {U : Opens M} {V : Opens (EuclideanSpace ℝ (Fin 3))} {f : U → V}
    (hf : (g.restrictOpenTangentSpace U).IsLocalIsometry
      (minkowskiMetric3.restrictOpenTangentSpace V) f)
    {x : M} (hxU : x ∈ U) :
    g.leviCivitaConnection.curvatureTensor x = 0 :=
  curvatureTensor_eq_zero_of_isLocalIsometry_constNondegenerateMetric g
    (minkowskiMetric3_eq_const_signatureBilinCLM ▸ hf) hxU

/-- **Three-dimensional Lorentzian orthonormal frame**: at any point `x` of a 3-dimensional
Lorentzian manifold `(M, g)` of signature `(2, 1)`, there exists a continuous linear equivalence
`L₀ : TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ (Fin 3)` pulling `minkowskiBilin3CLM` back to `g x`.
-/
public theorem exists_lorentzianOrthonormalFrame3
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3) (hg : IsLorentzianMetric 2 g) (x : M) :
    ∃ L₀ : TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ u v : TangentSpace I x, minkowskiBilin3CLM (L₀ u) (L₀ v) = g x u v := by
  obtain ⟨L₀, hL₀⟩ :=
    exists_pseudoOrthonormalFrame g (p := 2) (q := 1) hdim ((isLorentzianMetric_def 2 g).1 hg x)
  exact ⟨L₀, fun u v ↦ by simpa [signatureBilinCLM_2_1_eq] using hL₀ u v⟩

/-- **Local flat Minkowski coordinates for 3-dimensional Lorentzian manifolds**: around any point
`x` of a boundaryless Hausdorff 3-dimensional Lorentzian manifold `(M, g)` whose curvature tensor
vanishes on a neighborhood, there exist an open neighborhood `U` of `x`, `r > 0`, and a smooth
diffeomorphism `Φ` onto `Metric.ball 0 r` in `EuclideanSpace ℝ (Fin 3)` sending `x` to `0` which
is a local isometry from `g|_U` to `minkowskiMetric3|_{B(0, r)}`. -/
public theorem exists_diffeomorph_ball_minkowskiMetric3_of_curvatureTensor_eq_zero
    [I.Boundaryless] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 3) (hg : IsLorentzianMetric 2 g)
    {x : M} (hflat : ∀ᶠ y in 𝓝 x, g.leviCivitaConnection.curvatureTensor y = 0) :
    ∃ (U : Opens M) (hxU : x ∈ U) (r : ℝ), 0 < r ∧
      ∃ Φ : U ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, Metric.isOpen_ball⟩ :
            Opens (EuclideanSpace ℝ (Fin 3))),
        (Φ ⟨x, hxU⟩ : EuclideanSpace ℝ (Fin 3)) = 0 ∧
        (g.restrictOpenTangentSpace U).IsLocalIsometry
          (minkowskiMetric3.restrictOpenTangentSpace
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, Metric.isOpen_ball⟩) Φ := by
  obtain ⟨U, hxU, r, hr, Φ, hΦ0, hiso⟩ :=
    exists_diffeomorph_ball_signatureBilin_of_curvatureTensor_eq_zero g (p := 2) (q := 1) hdim
      ((isLorentzianMetric_def 2 g).1 hg x) hflat
  exact ⟨U, hxU, r, hr, Φ, hΦ0, by rwa [minkowskiMetric3_eq_const_signatureBilinCLM]⟩

end Minkowski3

/-! ### 2. Concrete Flat and Curved 3D Lorentzian Benchmarks -/

section LorentzianBenchmarks

private lemma minkowskiMetric3_flat (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMetric3.leviCivitaConnection.curvatureTensor x = 0 :=
  curvatureTensor_eq_zero_of_isLocalIsometry_minkowskiMetric3 minkowskiMetric3
    (U := ⊤) (V := ⊤) (IsLocalIsometry.id _) True.intro

private lemma isLorentzianMetric_fin3_of_ortho
    {g : ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3))}
    (v : Fin 3 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)))
    (h0 : 0 < g 0 (v 0) (v 0)) (h1 : 0 < g 0 (v 1) (v 1)) (h2 : g 0 (v 2) (v 2) < 0)
    (h01 : g 0 (v 0) (v 1) = 0) : IsLorentzianMetric 2 g := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : EuclideanSpace ℝ (Fin 3))) ?_
  let B := (g 0).toBilinForm
  have hp : 2 ≤ sigPos B.toQuadraticMap := by
    have hq : B.iIsOrtho (![v 0, v 1] : Fin 2 → _) := LinearMap.BilinForm.iIsOrtho_def.2 fun i j h ↦
      by fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact h01 |
        exact (g.apply_comm 0 (v 1) (v 0)).trans h01
    simpa using B.card_le_sigPos_toQuadraticMap_of_iIsOrtho hq fun i ↦ by fin_cases i <;> assumption
  have hn : 1 ≤ sigNeg B.toQuadraticMap := by
    have hq : B.iIsOrtho (![v 2] : Fin 1 → _) := LinearMap.BilinForm.iIsOrtho_def.2 fun i j h ↦
      by fin_cases i; fin_cases j; exact (h rfl).elim
    simpa using B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hq fun i ↦ by fin_cases i; exact h2
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
    ((g.nondegenerate 0).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm 0)))
  rw [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (0 : EuclideanSpace ℝ (Fin 3))) = 3 from finrank_euclideanSpace_fin] at hsum
  exact Prod.ext (by rw [signature_fst]; change sigPos B.toQuadraticMap = 2; omega)
    (by rw [signature_snd]; change sigNeg B.toQuadraticMap = 1; omega)

/-- Three-dimensional Minkowski space `minkowskiMetric3` is a Lorentzian metric of signature
`(2, 1)`. -/
public theorem isLorentzianMetric_minkowskiMetric3 : IsLorentzianMetric 2 minkowskiMetric3 := by
  let v : Fin 3 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ EuclideanSpace.basisFun (Fin 3) ℝ i
  refine isLorentzianMetric_fin3_of_ortho v ?_ ?_ ?_ ?_ <;>
    (rw [minkowskiMetric3_apply]; simp [v, minkowskiBilin3CLM_apply])

-- Positive benchmark: around every point of 3D Minkowski space, flat coordinates exist.
example (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ (U : Opens (EuclideanSpace ℝ (Fin 3))) (hxU : x ∈ U) (r : ℝ), 0 < r ∧
      ∃ Φ : U ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯
          (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, Metric.isOpen_ball⟩ :
            Opens (EuclideanSpace ℝ (Fin 3))),
        (Φ ⟨x, hxU⟩ : EuclideanSpace ℝ (Fin 3)) = 0 ∧
        (minkowskiMetric3.restrictOpenTangentSpace U).IsLocalIsometry
          (minkowskiMetric3.restrictOpenTangentSpace
            ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, Metric.isOpen_ball⟩) Φ :=
  exists_diffeomorph_ball_minkowskiMetric3_of_curvatureTensor_eq_zero minkowskiMetric3
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) isLorentzianMetric_minkowskiMetric3
    (Eventually.of_forall minkowskiMetric3_flat)

private def expFactor3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.exp (x 0)

private lemma expFactor3_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < expFactor3 x := Real.exp_pos _

private lemma contMDiff_expFactor3 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) ∞ expFactor3 :=
  contMDiff_iff_contDiff.2
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (0 : Fin 3)).contDiff)

/-- The curved 3-dimensional conformally rescaled Lorentzian metric
`expConformalMinkowski3 = e^{2 x₀} η₃` on `EuclideanSpace ℝ (Fin 3)`. -/
public def expConformalMinkowski3 : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := EuclideanSpace ℝ (Fin 3)) :=
  minkowskiMetric3.conformalScale expFactor3 contMDiff_expFactor3 expFactor3_pos

private lemma expConformalMinkowski3_def : expConformalMinkowski3 =
    minkowskiMetric3.conformalScale expFactor3 contMDiff_expFactor3 expFactor3_pos := rfl

/-- Pointwise evaluation formula `expConformalMinkowski3 x u v = e^{2 x₀} η₃(u, v)`. -/
@[simp, grind =]
public theorem expConformalMinkowski3_apply
    (x : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    expConformalMinkowski3 x u v = Real.exp (2 * x 0) * minkowskiBilin3CLM u v := by
  rw [expConformalMinkowski3_def, conformalScale_apply, expFactor3, minkowskiMetric3_apply,
    ← Real.exp_nat_mul, Nat.cast_ofNat]

/-- `expConformalMinkowski3` is a Lorentzian metric of signature `(2, 1)`. -/
public theorem isLorentzianMetric_expConformalMinkowski3 :
    IsLorentzianMetric 2 expConformalMinkowski3 := by
  let v : Fin 3 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ EuclideanSpace.basisFun (Fin 3) ℝ i
  refine isLorentzianMetric_fin3_of_ortho v ?_ ?_ ?_ ?_ <;>
    (rw [expConformalMinkowski3_def, conformalScale_apply, minkowskiMetric3_apply];
      simp [v, expFactor3, minkowskiBilin3CLM_apply])

/-- At every point `x`, `expConformalMinkowski3` has nonvanishing Levi-Civita curvature tensor. -/
public theorem curvatureTensor_expConformalMinkowski3_ne_zero (x : EuclideanSpace ℝ (Fin 3)) :
    expConformalMinkowski3.leviCivitaConnection.curvatureTensor x ≠ 0 := by
  intro hflat; let I3 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  let e0 : TangentSpace I3 x := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let e1 : TangentSpace I3 x := EuclideanSpace.basisFun (Fin 3) ℝ 1
  let Υ := logDerivForm (I := I3) expFactor3
  have hlaw := minkowskiMetric3.schoutenTensor_conformalScale expFactor3 contMDiff_expFactor3
    expFactor3_pos (by simp) x e1 e1
  dsimp only at hlaw; rw [← expConformalMinkowski3_def,
    show expConformalMinkowski3.schoutenTensor _ x e1 e1 = 0 from by
      rw [expConformalMinkowski3.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero _ x hflat]; simp,
    show minkowskiMetric3.schoutenTensor _ x e1 e1 = 0 from by
      rw [minkowskiMetric3.schoutenTensor_eq_zero_of_curvatureTensor_eq_zero _ x
        (minkowskiMetric3_flat x)]; simp] at hlaw
  have hΥ_apply y (w : TangentSpace I3 y) :
      Υ y w = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 w := by
    change logDerivForm (I := I3) expFactor3 y w = _
    rw [logDerivForm_eq_mvfderiv_log (contMDiff_expFactor3.mdifferentiableAt (by simp))
      (expFactor3_pos y).ne', show (fun z : EuclideanSpace ℝ (Fin 3) ↦ Real.log (expFactor3 z)) =
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 from funext fun z ↦ Real.log_exp (z 0),
      mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]; rfl
  have hΥ_e1 : Υ x e1 = 0 := by rw [hΥ_apply]; simp [e1, EuclideanSpace.proj]
  have hsharp0 : minkowskiMetric3.sharp x (Υ x) = e0 := by
    refine ((minkowskiMetric3.eq_sharp_iff x e0 (Υ x)).2 fun w ↦ ?_).symm
    rw [minkowskiMetric3_apply, ContinuousLinearMap.coe_coe, hΥ_apply]
    let u0 : EuclideanSpace ℝ (Fin 3) := e0; let w0 : EuclideanSpace ℝ (Fin 3) := w
    change minkowskiBilin3CLM u0 w0 = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 w0
    rw [minkowskiBilin3CLM_apply]; simp [u0, e0, EuclideanSpace.proj]
  have hnormΥ : expConformalMinkowski3 x (expConformalMinkowski3.sharp x (Υ x))
      (expConformalMinkowski3.sharp x (Υ x)) * expConformalMinkowski3 x e1 e1 = 1 := by
    rw [expConformalMinkowski3_def, sharp_conformalScale, hsharp0]
    simp only [conformalScale_apply, map_smul, smul_apply, smul_eq_mul, minkowskiMetric3_apply,
      show minkowskiBilin3CLM e0 e0 = 1 by simp [e0, minkowskiBilin3CLM_apply],
      show minkowskiBilin3CLM e1 e1 = 1 by simp [e1, minkowskiBilin3CLM_apply]]
    field_simp [(expFactor3_pos x).ne']
  have hΥdiff := mdifferentiableAt_logDerivForm contMDiff_expFactor3
    (fun y ↦ (expFactor3_pos y).ne') x
  have hhom0 : minkowskiMetric3.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ)
      Υ x e1 e1 = 0 := by
    let C1 : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace I3 y := fun _ ↦ e1
    have hC1 : MDiffAt (T% C1) x := ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
      contDiff_const).mdifferentiableAt (by simp)
    rw [show (e1 : TangentSpace I3 x) = C1 x from rfl,
      minkowskiMetric3.leviCivitaConnection.hom_apply (CovariantDerivative.trivial ℝ) hΥdiff hC1
        e1, CovariantDerivative.trivial_apply, show (fun y ↦ Υ y (C1 y)) = fun _ ↦ 0 from
        funext fun y ↦ by rw [hΥ_apply]; simp [C1, e1, EuclideanSpace.proj], mvfderiv_const,
      zero_apply, show minkowskiMetric3.leviCivitaConnection C1 x e1 = 0 from by
        rw [minkowskiMetric3_eq_const_signatureBilinCLM,
          leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hC1 e1]
        exact (tangentSpaceCastModel _ x).injective <| (leviCivitaConnection_eq_fderiv_model_space
          (differentiableAt_const _) _).trans (by rw [fderiv_const_apply]; rfl),
      map_zero, sub_self]
  have hhom_trans := minkowskiMetric3.hom_trivial_of_conformalScale expFactor3 contMDiff_expFactor3
    expFactor3_pos hΥdiff e1 e1
  rw [← expConformalMinkowski3_def] at hhom_trans
  have htrans_val : Υ x (expConformalMinkowski3.conformalTransitionTensor Υ x e1 e1) = -1 := by
    rw [conformalTransitionTensor_apply, map_sub, map_add, map_smul, map_smul, hΥ_e1, zero_smul,
      add_zero, zero_sub, smul_eq_mul, ← ContinuousLinearMap.coe_coe (Υ x),
      ← expConformalMinkowski3.apply_sharp_apply x (Υ x), mul_comm]; linarith
  rw [show logDerivForm (I := I3) expFactor3 = Υ from rfl] at hlaw
  rw [hΥ_e1, mul_assoc, hnormΥ] at hlaw; linarith

/-- **Negative benchmark**: no open neighborhood `U` of any point `x` in the curved 3-dimensional
Lorentzian manifold `(ℝ³, expConformalMinkowski3)` admits a local isometry into any open subset of
3-dimensional Minkowski space. -/
public theorem not_exists_isLocalIsometry_expConformalMinkowski3 (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ ∃ (U V : Opens (EuclideanSpace ℝ (Fin 3))) (f : U → V), x ∈ U ∧
      (expConformalMinkowski3.restrictOpenTangentSpace U).IsLocalIsometry
        (minkowskiMetric3.restrictOpenTangentSpace V) f := by
  rintro ⟨U, V, f, hxU, hf⟩
  exact curvatureTensor_expConformalMinkowski3_ne_zero x
    (curvatureTensor_eq_zero_of_isLocalIsometry_minkowskiMetric3 expConformalMinkowski3 hf hxU)

end LorentzianBenchmarks

end PaperLib.Geometry.PseudoRiemannian.Lorentzian

end
