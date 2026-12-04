module

public import PaperLib.Geometry.MeanCurvatureBernstein.MeanCurvatureType

import PaperLib.Geometry.MeanCurvatureBernstein.SimonBernsteinProof

/-!
# Simon's Mean-Curvature-Type Bernstein Theorem on `ℝ²`

Canonical missing-pillar megatheorem establishing Leon Simon's 1977 Bernstein theorem for entire
`C²` solutions of quasilinear non-divergence equations of mean curvature type on `ℝ²`
(`namespace TauCeti`), together with its standard geometric, algebraic, multiplier-rescaling,
rank-one perturbation, and orthogonal-frame tilted-plane corollaries, plus (in Lean with standard
axioms) base-case and
sharpness-counterexample summary witnesses.

## Main declarations
- Pillar: `TauCeti.simon_meanCurvatureType_bernstein` (L. Simon 1977, *Acta Math.* 139, 19–51,
  Theorem 4.1).
- Characterizations (`@[megatheorem_corollary]`): `TauCeti.hasMeanCurvatureTypeBernsteinAt`,
  `TauCeti.simon_meanCurvatureType_bernstein_uncurried`,
  `TauCeti.satisfiesMeanCurvatureTypePDE_iff_isAffineGraphFun`,
  `TauCeti.exists_affine_eq_of_meanCurvatureType`.
- Geometric/curvature vanishing (`@[megatheorem_corollary]`):
  `TauCeti.eq_origin_add_inner_gradient_of_meanCurvatureType`,
  `TauCeti.gradient_eq_origin_of_meanCurvatureType`,
  `TauCeti.fderiv_fderiv_eq_zero_of_meanCurvatureType`,
  `TauCeti.isTotallyGeodesicAt_of_meanCurvatureType`,
  `TauCeti.graphMeanCurvature_eq_zero_of_meanCurvatureType`,
  `TauCeti.graphGaussCurvature2D_eq_zero_of_meanCurvatureType`,
  `TauCeti.graphGaussMapEnergy_eq_zero_of_meanCurvatureType`,
  `TauCeti.graphUpwardNormal_eq_origin_of_meanCurvatureType`,
  `TauCeti.range_graphImmersion_eq_affineHyperplane_of_meanCurvatureType`.
- Rescaling & perturbations (`@[megatheorem_corollary]`):
  `TauCeti.isAffineGraphFun_of_smul_coeffs_of_meanCurvatureType`,
  `TauCeti.isAffineGraphFun_of_inv_smul_coeffs_of_meanCurvatureType`,
  `TauCeti.isAffineGraphFun_of_quadForm_bounds_of_meanCurvatureType`,
  `TauCeti.isAffineGraphFun_of_rankOnePerturb_of_meanCurvatureType`.
- Tilted planes in `ℝ³` (`@[megatheorem_corollary]`):
  `TauCeti.tiltedGraphUpwardNormal_eq_origin_of_meanCurvatureType`,
  `TauCeti.range_tiltedGraphImmersion_eq_affineHyperplane_of_meanCurvatureType`,
  `TauCeti.exists_plane_range_tiltedGraphImmersion_of_meanCurvatureType`.
- Under standard Lean axioms, summary witnesses: `TauCeti.simon_bernstein_pure_zfc_base_cases`,
  `TauCeti.simon_bernstein_pure_zfc_sharpness_counterexamples`.
-/

public section

open InnerProductSpace
open scoped ContDiff Gradient Matrix RealInnerProductSpace

namespace TauCeti

/-! ### Part 1: Canonical Megatheorem Pillar — Leon Simon's Bernstein Theorem (1977) -/

/-- **Simon's Mean-Curvature-Type Bernstein Theorem** (L. Simon 1977, *Acta Math.* 139, 19–51,
Theorem 4.1): for every `C : ℝ`, every coefficient tensor `A : ℝ² → ℝ → ℝ² → M₂(ℝ)` of
`C`-mean-curvature type on `ℝ²`, and every entire classical `C²` solution `u : ℝ² → ℝ` of
`meanCurvatureTypeOp A u = 0`, the height function `u` is globally affine on `ℝ²`. -/
theorem simon_meanCurvatureType_bernstein {C : ℝ}
    {A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA : IsMeanCurvatureTypeCoeffs C A)
    (hu : SatisfiesMeanCurvatureTypePDE A u) :
    IsAffineGraphFun u :=
  simon_meanCurvatureType_bernstein_proof hA hu

/-! ### Part 2: Standard `@[megatheorem_corollary]` Corollaries -/

section SimonBernsteinCorollaries

variable {C : ℝ}
  {A : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
  {u : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- `TauCeti.HasMeanCurvatureTypeBernsteinAt C` holds at every real scale `C : ℝ`. -/
theorem hasMeanCurvatureTypeBernsteinAt (C : ℝ) : HasMeanCurvatureTypeBernsteinAt C :=
  hasMeanCurvatureTypeBernsteinAt_iff.mpr fun _ _ hA hu ↦ simon_meanCurvatureType_bernstein hA hu

/-- Uncurried form of Simon's theorem for `A : ℝ² × ℝ × ℝ² → M₂(ℝ)`. -/
theorem simon_meanCurvatureType_bernstein_uncurried
    {A : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsMeanCurvatureTypeCoeffs C (fun x z p ↦ A (x, z, p)))
    (hu : SatisfiesMeanCurvatureTypePDE (fun x z p ↦ A (x, z, p)) u) :
    IsAffineGraphFun u :=
  simon_meanCurvatureType_bernstein hA hu

/-- For `C`-mean-curvature-type `A` on `ℝ²`, `u` solves `L_A u = 0` iff `u` is globally affine. -/
theorem satisfiesMeanCurvatureTypePDE_iff_isAffineGraphFun
    (hA : IsMeanCurvatureTypeCoeffs C A) :
    SatisfiesMeanCurvatureTypePDE A u ↔ IsAffineGraphFun u :=
  ⟨simon_meanCurvatureType_bernstein hA, fun hu ↦ hu.satisfiesMeanCurvatureTypePDE⟩

/-- Explicit affine formula `u(x) = a + ⟪c, x⟫_ℝ` for entire `C²` mean-curvature-type solutions. -/
theorem exists_affine_eq_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u) :
    ∃ (a : ℝ) (c : EuclideanSpace ℝ (Fin 2)), ∀ x, u x = a + ⟪c, x⟫_ℝ :=
  isAffineGraphFun_iff.mp (simon_meanCurvatureType_bernstein hA hu)

/-- Origin-centered Taylor identity `u(x) = u(0) + ⟪∇ u(0), x⟫_ℝ` on `ℝ²`. -/
theorem eq_origin_add_inner_gradient_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : u x = u 0 + ⟪∇ u 0, x⟫_ℝ :=
  (simon_meanCurvatureType_bernstein hA hu).eq_origin_add_inner_gradient x

/-- Global gradient constancy `∇ u(x) = ∇ u(0)` for entire `C²` mean-curvature-type solutions. -/
theorem gradient_eq_origin_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : ∇ u x = ∇ u 0 :=
  (simon_meanCurvatureType_bernstein hA hu).gradient_eq_origin x

/-- Identical vanishing `D²u(x) = 0` for entire `C²` mean-curvature-type solutions on `ℝ²`. -/
theorem fderiv_fderiv_eq_zero_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fderiv ℝ u) x = 0 :=
  (simon_meanCurvatureType_bernstein hA hu).fderiv_fderiv_eq_zero x

/-- Every entire `C²` mean-curvature-type solution on `ℝ²` has totally geodesic graph. -/
theorem isTotallyGeodesicAt_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : IsTotallyGeodesicAt (graphImmersion u) x :=
  (simon_meanCurvatureType_bernstein hA hu).isTotallyGeodesicAt_graphImmersion x

/-- Vanishing scalar mean curvature `H_u(x) = 0` for entire `C²` mean-curvature-type solutions. -/
theorem graphMeanCurvature_eq_zero_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : graphMeanCurvature u x = 0 :=
  (simon_meanCurvatureType_bernstein hA hu).graphMeanCurvature_eq_zero x

/-- Vanishing Gaussian curvature `K_u(x) = 0` for entire `C²` mean-curvature-type solutions. -/
theorem graphGaussCurvature2D_eq_zero_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : graphGaussCurvature2D u x = 0 :=
  (simon_meanCurvatureType_bernstein hA hu).graphGaussCurvature2D_eq_zero x

/-- Vanishing intrinsic Gauss-map Dirichlet energy `|S_ν|_g² = 0` on `ℝ²`. -/
theorem graphGaussMapEnergy_eq_zero_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : graphGaussMapEnergy u x = 0 :=
  (simon_meanCurvatureType_bernstein hA hu).graphGaussMapEnergy_eq_zero x

/-- Global upward-normal constancy `ν_u(x) = ν_u(0)` on `ℝ²`. -/
theorem graphUpwardNormal_eq_origin_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u)
    (x : EuclideanSpace ℝ (Fin 2)) : graphUpwardNormal u x = graphUpwardNormal u 0 :=
  (simon_meanCurvatureType_bernstein hA hu).graphUpwardNormal_eq_origin x

/-- Planar graph image `X_u(ℝ²) = Π(ν_u(0), ⟪ν_u(0), X_u(0)⟫_ℝ)` in `ℝ³`. -/
theorem range_graphImmersion_eq_affineHyperplane_of_meanCurvatureType
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u) :
    Set.range (graphImmersion u) =
      affineHyperplane (graphUpwardNormal u 0) ⟪graphUpwardNormal u 0, graphImmersion u 0⟫_ℝ :=
  range_graphImmersion_eq_affineHyperplane (simon_meanCurvatureType_bernstein hA hu)

/-- Nonvanishing scalar multiplier rescaling: if `c(x, u(x), ∇ u(x)) ≠ 0` everywhere and `A` is of
`C`-mean-curvature type on `ℝ²`, every entire `C²` solution of `L_{c A} u = 0` is affine. -/
theorem isAffineGraphFun_of_smul_coeffs_of_meanCurvatureType
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : ∀ x, c x (u x) (∇ u x) ≠ 0) (hA : IsMeanCurvatureTypeCoeffs C A)
    (hu : SatisfiesMeanCurvatureTypePDE (fun x z p ↦ c x z p • A x z p) u) :
    IsAffineGraphFun u :=
  simon_meanCurvatureType_bernstein hA ((satisfiesMeanCurvatureTypePDE_smul_iff hc).mp hu)

/-- Inverse scalar rescaling: if `c ≠ 0` everywhere and `c⁻¹ • B` is of `C`-mean-curvature type on
`ℝ²`, every entire `C²` solution of `L_B u = 0` is globally affine. -/
theorem isAffineGraphFun_of_inv_smul_coeffs_of_meanCurvatureType
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {B : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hc : ∀ x z p, c x z p ≠ 0)
    (hB : IsMeanCurvatureTypeCoeffs C (fun x z p ↦ (c x z p)⁻¹ • B x z p))
    (hu : SatisfiesMeanCurvatureTypePDE B u) :
    IsAffineGraphFun u :=
  simon_meanCurvatureType_bernstein hB
    ((satisfiesMeanCurvatureTypePDE_smul_iff fun x ↦ inv_ne_zero (hc x (u x) (∇ u x))).mpr hu)

/-- Positive quadratic-form sandwich: if `B` is symmetric with
`c · invGraphMetricForm p ≤ ⟨B ξ, ξ⟩ ≤ (1 + C) · (c · invGraphMetricForm p)` for everywhere
positive `c`, then every entire `C²` solution of `L_B u = 0` on `ℝ²` is globally affine. -/
theorem isAffineGraphFun_of_quadForm_bounds_of_meanCurvatureType
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {B : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hC : 0 ≤ C) (hc : ∀ x z p, 0 < c x z p) (hBsymm : ∀ x z p, (B x z p).IsSymm)
    (hBbounds : ∀ x z p (ξ : EuclideanSpace ℝ (Fin 2)),
      c x z p * invGraphMetricForm p ξ ≤ (∑ i : Fin 2, ∑ j : Fin 2, B x z p i j * ξ i * ξ j) ∧
      (∑ i : Fin 2, ∑ j : Fin 2, B x z p i j * ξ i * ξ j) ≤
        (1 + C) * (c x z p * invGraphMetricForm p ξ))
    (hu : SatisfiesMeanCurvatureTypePDE B u) :
    IsAffineGraphFun u := by
  refine isAffineGraphFun_of_inv_smul_coeffs_of_meanCurvatureType (fun x z p ↦ (hc x z p).ne')
    (isMeanCurvatureTypeCoeffs_iff.mpr ⟨hC, fun x z p ↦ ⟨?_, fun ξ ↦ ?_⟩⟩) hu
  · rw [Matrix.IsSymm, Matrix.transpose_smul, (hBsymm x z p).eq]
  · have hpos := hc x z p
    have hinv_nn : 0 ≤ (c x z p)⁻¹ := inv_nonneg.mpr hpos.le
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, ((c x z p)⁻¹ • B x z p) i j * ξ i * ξ j) =
        (c x z p)⁻¹ * (∑ i : Fin 2, ∑ j : Fin 2, B x z p i j * ξ i * ξ j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsum]; have hb := hBbounds x z p ξ
    refine ⟨?_, ?_⟩
    · calc invGraphMetricForm p ξ
          = (c x z p)⁻¹ * (c x z p * invGraphMetricForm p ξ) :=
            (inv_mul_cancel_left₀ hpos.ne' _).symm
        _ ≤ (c x z p)⁻¹ * (∑ i : Fin 2, ∑ j : Fin 2, B x z p i j * ξ i * ξ j) :=
            mul_le_mul_of_nonneg_left hb.1 hinv_nn
    · calc (c x z p)⁻¹ * (∑ i : Fin 2, ∑ j : Fin 2, B x z p i j * ξ i * ξ j)
          ≤ (c x z p)⁻¹ * ((1 + C) * (c x z p * invGraphMetricForm p ξ)) :=
            mul_le_mul_of_nonneg_left hb.2 hinv_nn
        _ = (1 + C) * invGraphMetricForm p ξ := by
            rw [mul_left_comm, inv_mul_cancel_left₀ hpos.ne']

/-- Rank-one inverse-metric perturbations: if `0 ≤ R` and `R (‖v‖² + ⟪p, v⟫²) ≤ C` everywhere,
every entire `C²` solution of `L_{g⁻¹ + R v vᵀ} u = 0` on `ℝ²` is globally affine. -/
theorem isAffineGraphFun_of_rankOnePerturb_of_meanCurvatureType
    {R : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {v : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hC : 0 ≤ C) (hR : ∀ x z p, 0 ≤ R x z p)
    (hbound : ∀ x z p, R x z p * (‖v x z p‖ ^ 2 + ⟪p, v x z p⟫_ℝ ^ 2) ≤ C)
    (hu : SatisfiesMeanCurvatureTypePDE
      (fun x z p ↦ invGraphMetricRankOnePerturb p (R x z p) (v x z p)) u) :
    IsAffineGraphFun u :=
  simon_meanCurvatureType_bernstein
    (by
      rw [isMeanCurvatureTypeCoeffs_def]
      exact isMeanCurvatureTypeCoeffsOn_invGraphMetricRankOnePerturb hC
        (fun x _ z p ↦ mul_nonneg (hR x z p) (by positivity)) (fun x _ z p ↦ hbound x z p))
    hu

/-- Global constancy of `tiltedGraphUpwardNormal M u` for any ambient frame `M : M₃(ℝ)`. -/
theorem tiltedGraphUpwardNormal_eq_origin_of_meanCurvatureType
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsMeanCurvatureTypeCoeffs C A)
    (hu : SatisfiesMeanCurvatureTypePDE A u) (x : EuclideanSpace ℝ (Fin 2)) :
    tiltedGraphUpwardNormal M u x = tiltedGraphUpwardNormal M u 0 := by
  rw [tiltedGraphUpwardNormal_apply, tiltedGraphUpwardNormal_apply,
    (simon_meanCurvatureType_bernstein hA hu).graphUpwardNormal_eq_origin x]

/-- For `M ∈ O(3)`, `Set.range (tiltedGraphImmersion M u)` equals the affine plane orthogonal to
`tiltedGraphUpwardNormal M u 0` through `tiltedGraphImmersion M u 0`. -/
theorem range_tiltedGraphImmersion_eq_affineHyperplane_of_meanCurvatureType
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u) :
    Set.range (tiltedGraphImmersion M u) =
      affineHyperplane (tiltedGraphUpwardNormal M u 0)
        ⟪tiltedGraphUpwardNormal M u 0, tiltedGraphImmersion M u 0⟫_ℝ :=
  range_tiltedGraphImmersion_eq_affineHyperplane hM (simon_meanCurvatureType_bernstein hA hu)

/-- Existential affine-plane image form for orthogonal-frame tilted graphs in `ℝ³` (`M ∈ O(3)`). -/
theorem exists_plane_range_tiltedGraphImmersion_of_meanCurvatureType
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hA : IsMeanCurvatureTypeCoeffs C A) (hu : SatisfiesMeanCurvatureTypePDE A u) :
    ∃ (n₀ : EuclideanSpace ℝ (Fin 3)) (d₀ : ℝ),
      ‖n₀‖ = 1 ∧ Set.range (tiltedGraphImmersion M u) = affineHyperplane n₀ d₀ :=
  ⟨tiltedGraphUpwardNormal M u 0,
    ⟪tiltedGraphUpwardNormal M u 0, tiltedGraphImmersion M u 0⟫_ℝ,
    norm_tiltedGraphUpwardNormal_eq_one hM u 0,
    range_tiltedGraphImmersion_eq_affineHyperplane_of_meanCurvatureType hM hA hu⟩

end SimonBernsteinCorollaries

/-! ### Part 3: Unmarked Base-Case and Sharpness (under standard Lean axioms) Summary Witnesses -/

section StandardAxiomsWitnesses

/-- **Base cases (under standard Lean axioms) (`C = 0` on `ℝ²` and arbitrary `C` on `ℝ¹`)**: without
invoking any
megatheorem axiom, `TauCeti.HasMeanCurvatureTypeBernsteinAt 0` holds unconditionally on `ℝ²` (via
Nitsche–Jörgens–Bernstein), and every entire classical `C²` solution of a `C`-mean-curvature-type
equation on `ℝ¹` is globally affine for arbitrary `C ∈ ℝ`. -/
theorem simon_bernstein_pure_zfc_base_cases :
    HasMeanCurvatureTypeBernsteinAt 0 ∧
      ∀ (C : ℝ)
        (A : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
        (u : EuclideanSpace ℝ (Fin 1) → ℝ),
        IsMeanCurvatureTypeCoeffs C A → SatisfiesMeanCurvatureTypePDE A u →
        IsAffineGraphFun u :=
  ⟨hasMeanCurvatureTypeBernsteinAt_of_nonpos le_rfl,
    fun _ _ _ hA hu ↦ isAffineGraphFun_of_meanCurvatureType_fin_one hA hu⟩

/-- **Sharpness counterexamples (under standard Lean axioms) (bounded domain and isotropic uniform
ellipticity)**:
without invoking any megatheorem axiom, (1) `TauCeti.scherkSurfaceFun` is a non-affine classical
`C²` solution of the `0`-mean-curvature-type PDE on the open bounded nonempty domain
`TauCeti.scherkSquare`, and (2) the constant identity tensor `A₀ ≡ I₂` fails
`TauCeti.IsMeanCurvatureTypeCoeffs C` for all `C ∈ ℝ` while admitting the entire non-affine
classical solution `TauCeti.harmonicSaddle2D`. -/
theorem simon_bernstein_pure_zfc_sharpness_counterexamples :
    (IsOpen scherkSquare ∧ Bornology.IsBounded scherkSquare ∧ scherkSquare.Nonempty ∧
      IsMeanCurvatureTypeCoeffsOn scherkSquare 0 (fun _ _ p ↦ invGraphMetricMatrix p) ∧
      SatisfiesMeanCurvatureTypePDEOn scherkSquare (fun _ _ p ↦ invGraphMetricMatrix p)
        scherkSurfaceFun ∧
      ¬ IsAffineGraphFunOn scherkSquare scherkSurfaceFun) ∧
    ((∀ C : ℝ, ¬ IsMeanCurvatureTypeCoeffs C
        (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      SatisfiesMeanCurvatureTypePDE
        (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) ↦
          (1 : Matrix (Fin 2) (Fin 2) ℝ))
        harmonicSaddle2D ∧
      ¬ IsAffineGraphFun harmonicSaddle2D) :=
  ⟨⟨isOpen_scherkSquare, isBounded_scherkSquare, nonempty_scherkSquare,
      isMeanCurvatureTypeCoeffs_invGraphMetricMatrix.isMeanCurvatureTypeCoeffsOn scherkSquare,
      satisfiesMeanCurvatureTypePDEOn_scherkSquare, not_isAffineGraphFunOn_scherkSquare⟩,
    ⟨not_isMeanCurvatureTypeCoeffs_one, satisfiesMeanCurvatureTypePDE_one_harmonicSaddle2D,
      not_isAffineGraphFun_harmonicSaddle2D⟩⟩

end StandardAxiomsWitnesses

end TauCeti
