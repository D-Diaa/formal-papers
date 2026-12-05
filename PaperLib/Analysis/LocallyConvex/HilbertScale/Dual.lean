/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.HilbertScale.TestSpace
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Gel'fand Triples, Coordinate/Fock Transform, and Strong Dual Inductive Limit

Dual embeddings `dualIncl`, Riesz embedding `rieszEmbed`, coordinate / Fock transform
`coordTransform`, Parseval characterization of `StrongDual 𝕜 (ScaleSpace b w p)` inside
`StrongDual 𝕜 (TestSpace b w)`, strong-dual inductive-limit characterization, and a concrete
sequence-space realization on $\ell^2(\mathbb{N}, \mathbb{C})$ for countably Hilbertian scales
over `[RCLike 𝕜]`.

## Main definitions

- `PaperLib.HilbertScale.dualIncl`: canonical dual inclusion
  `StrongDual 𝕜 (ScaleSpace b w p) →L[𝕜] StrongDual 𝕜 (TestSpace b w)` given by precomposition
  with `TestSpace.toScaleCLM b w p`.
- `PaperLib.HilbertScale.rieszEmbed`: conjugate-linear continuous Gel'fand-triple embedding
  `H →L⋆[𝕜] StrongDual 𝕜 (TestSpace b w)`.
- `PaperLib.HilbertScale.coordTransform`: the coordinate / Fock transform
  `StrongDual 𝕜 (TestSpace b w) →ₗ[𝕜] (ι → 𝕜)` sending `Φ` to `(i ↦ Φ (TestSpace.basisVec b w i))`.
- `PaperLib.HilbertScale.stdComplexBasis`, `PaperLib.HilbertScale.stdComplexWeight`: canonical
  orthonormal Hilbert basis and linear-growth weight on $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main results

- `PaperLib.HilbertScale.dualIncl_injective`, `PaperLib.HilbertScale.rieszEmbed_injective`,
  `PaperLib.HilbertScale.coordTransform_injective`: injectivity of the dual scale inclusions,
  Riesz embedding, and coordinate transform when `∀ i, 1 ≤ w i`.
- `PaperLib.HilbertScale.hasSum_norm_sq_dualScale`,
  `PaperLib.HilbertScale.norm_sq_dualScale_eq`,
  `PaperLib.HilbertScale.dualIncl_norm_sq_eq_tsum`: exact dual Parseval identities on
  `StrongDual 𝕜 (ScaleSpace b w p)`.
- `PaperLib.HilbertScale.mem_range_dualIncl_iff`,
  `PaperLib.HilbertScale.mem_range_dualIncl_iff_summable`,
  `PaperLib.HilbertScale.exists_dualIncl_eq`,
  `PaperLib.HilbertScale.exists_coordTransform_bound`,
  `PaperLib.HilbertScale.existsUnique_coordTransform_eq`,
  `PaperLib.HilbertScale.existsUnique_strongDual_of_summable`: seminorm-bound and Parseval
  weighted-`ℓ²` characterizations of `range (dualIncl b w p)` and `StrongDual 𝕜 (TestSpace b w)`.
- `PaperLib.HilbertScale.strongTopology_eq_finalLocallyConvexTopology`,
  `PaperLib.HilbertScale.continuous_of_continuous_comp_dualIncl`,
  `PaperLib.HilbertScale.tendsto_strongDual_of_coordTransform`: identification of the strong dual
  topology with the locally convex inductive limit of `StrongDual 𝕜 (ScaleSpace b w p)`.
- `PaperLib.HilbertScale.stdComplex_testSpace_gelfand_triple`: concrete nontrivial nuclear
  Gel'fand triple on $\ell^2(\mathbb{N}, \mathbb{C})$, all proved on standard Lean axioms.

## References

- S. G. Krein and Yu. I. Petunin, *Scales of Banach Spaces*, Russian Math. Surveys **21** (1966),
  no. 2, 85–159.
- Yu. M. Berezanskiĭ, *Selfadjoint Operators in Spaces of Functions of Infinitely Many Variables*,
  Transl. Math. Monogr. **63**, Amer. Math. Soc., 1986.
- P. Mathé and S. V. Pereverzev, *Geometry of linear ill-posed problems in variable Hilbert
  scales*, Inverse Problems **19** (2003), no. 3, 789–803.
- J. E. Roberts, *The Dirac bra and ket formalism*, J. Math. Phys. **7** (1966), 1097–1104.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Vol. I, Academic Press, 1972.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010.
-/

public section

open Filter Function Set Topology UniformSpace
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace NNReal lp Pointwise

namespace PaperLib.HilbertScale

/-! ### 3. Gel'fand Triple Duality and Coordinate / Fock Transform -/

section DualEmbeddings

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Canonical dual inclusion `dualIncl b w p : StrongDual 𝕜 (ScaleSpace b w p) →L[𝕜]
StrongDual 𝕜 (TestSpace b w)` given by precomposition with `TestSpace.toScaleCLM b w p`. -/
noncomputable def dualIncl (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ) :
    StrongDual 𝕜 (ScaleSpace b w p) →L[𝕜] StrongDual 𝕜 (TestSpace b w) :=
  ContinuousLinearMap.precomp 𝕜 (TestSpace.toScaleCLM b w p)

@[simp, grind =]
theorem dualIncl_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (p : ℕ)
    (φ : StrongDual 𝕜 (ScaleSpace b w p)) (x : TestSpace b w) :
    dualIncl b w p φ x = φ (TestSpace.toScaleCLM b w p x) := by
  rfl

/-- `dualIncl b w p` is injective when `∀ i, 1 ≤ w i` (since `TestSpace.toScaleCLM b w p` has
dense range). -/
theorem dualIncl_injective (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ) :
    Function.Injective (dualIncl b w p) := by
  intro φ ψ h
  ext1
  exact congr_fun ((TestSpace.denseRange_toScaleCLM b hw p).equalizer
    φ.continuous ψ.continuous (funext fun x ↦ congr_arg (fun θ ↦ θ x) h)) _

/-- Compatibility of `dualIncl` with transpose of scale inclusions `scaleIncl`. -/
theorem dualIncl_comp_precomp (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p q : ℕ} (hpq : p ≤ q) :
    (dualIncl b w q).comp
        (ContinuousLinearMap.precomp 𝕜 (scaleIncl b hw hpq) :
          StrongDual 𝕜 (ScaleSpace b w p) →L[𝕜] StrongDual 𝕜 (ScaleSpace b w q)) =
      dualIncl b w p := by
  ext φ x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, dualIncl_apply]
  change φ (scaleIncl b hw hpq (TestSpace.toScaleCLM b w q x)) = φ (TestSpace.toScaleCLM b w p x)
  exact congrArg φ (ScaleSpace.ext (by
    rw [val_scaleIncl, TestSpace.toScaleCLM_apply, TestSpace.toScaleCLM_apply,
      TestSpace.toScale_val, TestSpace.toScale_val]))

/-- Conjugate-linear continuous Gel'fand-triple embedding `rieszEmbed b w : H →L⋆[𝕜]
StrongDual 𝕜 (TestSpace b w)` given by `v ↦ (x ↦ ⟪v, x.val⟫_𝕜)`. -/
noncomputable def rieszEmbed (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    H →L⋆[𝕜] StrongDual 𝕜 (TestSpace b w) :=
  (ContinuousLinearMap.precomp 𝕜 (TestSpace.toHilbertCLM b w)).comp
    (InnerProductSpace.toDualMap 𝕜 H).toContinuousLinearMap

@[simp, grind =]
theorem rieszEmbed_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (v : H) (x : TestSpace b w) :
    rieszEmbed b w v x = ⟪v, x.val⟫_𝕜 := by
  change ⟪v, TestSpace.toHilbertCLM b w x⟫_𝕜 = ⟪v, x.val⟫_𝕜
  rw [TestSpace.toHilbertCLM_apply]

/-- `rieszEmbed b w` factors through `dualIncl b w 0` via the Riesz map on `H`. -/
theorem rieszEmbed_eq_dualIncl_zero (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (v : H) :
    rieszEmbed b w v =
      dualIncl b w 0 ((InnerProductSpace.toDualMap 𝕜 H v).comp
        (scaleZeroEquiv b w).toContinuousLinearEquiv.toContinuousLinearMap) := by
  ext x
  rw [rieszEmbed_apply, dualIncl_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    scaleZeroEquiv_apply, TestSpace.toScaleCLM_apply, TestSpace.toScale_val]
  rfl

/-- `rieszEmbed b w` is injective when `∀ i, 1 ≤ w i`. -/
theorem rieszEmbed_injective (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    Function.Injective (rieszEmbed b w) := by
  intro u v huv
  have h0 : (InnerProductSpace.toDualMap 𝕜 H u).comp (TestSpace.toHilbertCLM b w) =
      (InnerProductSpace.toDualMap 𝕜 H v).comp (TestSpace.toHilbertCLM b w) := huv
  have heq : InnerProductSpace.toDualMap 𝕜 H u = InnerProductSpace.toDualMap 𝕜 H v := by
    ext1
    exact congr_fun ((TestSpace.denseRange_toHilbertCLM b hw).equalizer
      (InnerProductSpace.toDualMap 𝕜 H u).continuous
      (InnerProductSpace.toDualMap 𝕜 H v).continuous
      (funext fun x ↦ congr_arg (fun θ ↦ θ x) h0)) _
  exact (InnerProductSpace.toDualMap 𝕜 H).injective heq

end DualEmbeddings

section CoordTransform

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The **Coordinate / Fock transform** `coordTransform b w : StrongDual 𝕜 (TestSpace b w) →ₗ[𝕜]
(ι → 𝕜)` sending a generalized functional `Φ` to `(i ↦ Φ (TestSpace.basisVec b w i))`. -/
noncomputable def coordTransform (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    StrongDual 𝕜 (TestSpace b w) →ₗ[𝕜] (ι → 𝕜) where
  toFun Φ i := Φ (TestSpace.basisVec b w i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem coordTransform_apply (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ)
    (Φ : StrongDual 𝕜 (TestSpace b w)) (i : ι) :
    coordTransform b w Φ i = Φ (TestSpace.basisVec b w i) := by
  rfl

/-- Injectivity of `coordTransform` when `∀ i, 1 ≤ w i`. -/
theorem coordTransform_injective (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    Function.Injective (coordTransform b w) := fun _ _ h ↦
  TestSpace.eq_of_eq_basisVec b hw (congr_fun h)

/-- On `rieszEmbed b w v`, the coordinate transform computes the conjugate-linear Fourier
coefficients `coordTransform b w (rieszEmbed b w v) i = ⟪v, b i⟫_𝕜`. -/
@[grind =]
theorem coordTransform_rieszEmbed (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) (v : H) (i : ι) :
    coordTransform b w (rieszEmbed b w v) i = ⟪v, b i⟫_𝕜 := by
  rw [coordTransform_apply, rieszEmbed_apply, TestSpace.val_basisVec]

/-- Exact dual-Hilbert Parseval identity on `StrongDual 𝕜 (ScaleSpace b w p)`:
`HasSum (fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖φ (ScaleSpace.basisVec b w p i)‖ ^ 2) (‖φ‖ ^ 2)`. -/
theorem hasSum_norm_sq_dualScale (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (φ : StrongDual 𝕜 (ScaleSpace b w p)) :
    HasSum (fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖φ (ScaleSpace.basisVec b w p i)‖ ^ 2) (‖φ‖ ^ 2) := by
  let y : ScaleSpace b w p := (InnerProductSpace.toDual 𝕜 (ScaleSpace b w p)).symm φ
  have hnorm : ‖φ‖ = ‖y‖ := ((InnerProductSpace.toDual 𝕜 (ScaleSpace b w p)).symm.norm_map φ).symm
  rw [hnorm]
  have hy := (ScaleSpace.scaleBasis b hw p).hasSum_norm_sq_inner y
  refine hy.congr_fun fun i ↦ ?_
  have hinner : ⟪ScaleSpace.scaleBasis b hw p i, y⟫_𝕜 =
      (((w i) ^ p : ℝ)⁻¹ : 𝕜) * starRingEnd 𝕜 (φ (ScaleSpace.basisVec b w p i)) := by
    rw [ScaleSpace.scaleBasis_apply b hw p i, inner_smul_left, map_inv₀, RCLike.conj_ofReal,
      ← inner_conj_symm (ScaleSpace.basisVec b w p i) y, InnerProductSpace.toDual_symm_apply]
  rw [hinner, norm_mul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos (pow_pos (lt_of_lt_of_le one_pos (hw i)) _),
    RCLike.norm_conj, mul_pow, inv_pow, ← pow_mul, mul_comm p 2]

/-- Norm-squared formula on `StrongDual 𝕜 (ScaleSpace b w p)` in terms of basis evaluations. -/
theorem norm_sq_dualScale_eq (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (φ : StrongDual 𝕜 (ScaleSpace b w p)) :
    ‖φ‖ ^ 2 = ∑' i, ((w i) ^ (2 * p))⁻¹ * ‖φ (ScaleSpace.basisVec b w p i)‖ ^ 2 :=
  (hasSum_norm_sq_dualScale b hw p φ).tsum_eq.symm

/-- Parseval norm formula on `range (dualIncl b w p) ⊆ StrongDual 𝕜 (TestSpace b w)`: for any
`φ : StrongDual 𝕜 (ScaleSpace b w p)`,
`‖φ‖ ^ 2 = ∑' i, ((w i) ^ (2 * p))⁻¹ * ‖dualIncl b w p φ (TestSpace.basisVec b w i)‖ ^ 2`. -/
theorem dualIncl_norm_sq_eq_tsum (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (φ : StrongDual 𝕜 (ScaleSpace b w p)) :
    ‖φ‖ ^ 2 =
      ∑' i, ((w i) ^ (2 * p))⁻¹ * ‖dualIncl b w p φ (TestSpace.basisVec b w i)‖ ^ 2 := by
  simpa only [dualIncl_apply, TestSpace.toScaleCLM_basisVec] using
    norm_sq_dualScale_eq b hw p φ

/-- Range membership criterion for `dualIncl b w p`: `Φ` lies in the range of `dualIncl b w p`
iff `‖Φ x‖ ≤ C * TestSpace.seminorm b w p x` for some `C : ℝ`. -/
theorem mem_range_dualIncl_iff (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (Φ : StrongDual 𝕜 (TestSpace b w)) :
    Φ ∈ Set.range (dualIncl b w p) ↔
      ∃ C : ℝ, ∀ x : TestSpace b w, ‖Φ x‖ ≤ C * TestSpace.seminorm b w p x := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨‖φ‖, fun x ↦ by
      rw [dualIncl_apply, TestSpace.seminorm_apply, ← TestSpace.toScaleCLM_apply]
      exact φ.le_opNorm _⟩
  · rintro ⟨C, hC⟩
    let ψ : TestSpace b w →ₗ[𝕜] 𝕜 := Φ.toLinearMap
    let e : TestSpace b w →ₗ[𝕜] ScaleSpace b w p := (TestSpace.toScaleCLM b w p).toLinearMap
    have hdense : DenseRange e := TestSpace.denseRange_toScaleCLM b hw p
    have hbd : ∀ x : TestSpace b w, ‖ψ x‖ ≤ max C 0 * ‖e x‖ := fun x ↦ by
      calc ‖Φ x‖ ≤ C * TestSpace.seminorm b w p x := hC x
        _ = C * ‖e x‖ := by rw [TestSpace.seminorm_apply, ← TestSpace.toScaleCLM_apply]; rfl
        _ ≤ max C 0 * ‖e x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    let φ : StrongDual 𝕜 (ScaleSpace b w p) := ψ.extendOfNorm e
    refine ⟨φ, ?_⟩
    ext x
    rw [dualIncl_apply]
    exact LinearMap.extendOfNorm_eq hdense ⟨max C 0, hbd⟩ x

/-- Exhaustion theorem: every `Φ : StrongDual 𝕜 (TestSpace b w)` factors through `dualIncl b w p`
for some `p : ℕ`. -/
theorem exists_dualIncl_eq (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (Φ : StrongDual 𝕜 (TestSpace b w)) :
    ∃ (p : ℕ) (φ : StrongDual 𝕜 (ScaleSpace b w p)), dualIncl b w p φ = Φ := by
  obtain ⟨s, C, -, hle⟩ := Seminorm.bound_of_continuous (TestSpace.withSeminorms b w)
    ((normSeminorm 𝕜 𝕜).comp Φ.toLinearMap) (continuous_norm.comp Φ.continuous)
  obtain ⟨p, hp⟩ := (TestSpace.monotone_seminorm b hw).directed_le.finset_le s
  have hmem : Φ ∈ Set.range (dualIncl b w p) := by
    refine (mem_range_dualIncl_iff b hw p Φ).mpr ⟨C, fun x ↦ ?_⟩
    have h1 := hle x
    change ‖Φ x‖ ≤ (C : ℝ) * s.sup (TestSpace.seminorm b w) x at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    exact (Finset.sup_le fun k hk ↦ hp k hk) x
  obtain ⟨φ, hφ⟩ := hmem
  exact ⟨p, φ, hφ⟩

/-- Every `Φ : StrongDual 𝕜 (TestSpace b w)` has weighted square-summable coordinate transform
at some scale level `p : ℕ`. -/
theorem exists_coordTransform_bound (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (Φ : StrongDual 𝕜 (TestSpace b w)) :
    ∃ p : ℕ, Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖coordTransform b w Φ i‖ ^ 2 := by
  obtain ⟨p, φ, rfl⟩ := exists_dualIncl_eq b hw Φ
  refine ⟨p, (hasSum_norm_sq_dualScale b hw p φ).summable.congr fun i ↦ ?_⟩
  rw [coordTransform_apply, dualIncl_apply, TestSpace.toScaleCLM_basisVec]

private lemma memℓp_inv_weight_conj (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) {c : ι → 𝕜} (hc : Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖c i‖ ^ 2) :
    Memℓp (fun i ↦ (((w i) ^ p : ℝ)⁻¹ : 𝕜) * starRingEnd 𝕜 (c i)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  refine hc.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [norm_mul, norm_inv, RCLike.norm_ofReal,
    abs_of_pos (pow_pos (lt_of_lt_of_le one_pos (hw i)) _),
    RCLike.norm_conj, mul_pow, inv_pow, ← pow_mul, mul_comm p 2]

private lemma dual_eval_of_repr_lp (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) {c : ι → 𝕜} (hc : Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖c i‖ ^ 2) :
    let g : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, memℓp_inv_weight_conj w hw p hc⟩
    let y : ScaleSpace b w p := (scaleEquivLp b hw p).symm g
    let φ : StrongDual 𝕜 (ScaleSpace b w p) := InnerProductSpace.toDual 𝕜 (ScaleSpace b w p) y
    ∀ i, φ (ScaleSpace.basisVec b w p i) = c i := by
  classical
  intro g y φ i
  change ⟪y, ScaleSpace.basisVec b w p i⟫_𝕜 = c i
  have hvec : ScaleSpace.basisVec b w p i = ((w i : 𝕜) ^ p) • ScaleSpace.scaleBasis b hw p i := by
    rw [ScaleSpace.scaleBasis_apply b hw p i, smul_smul]
    have hne : (w i : 𝕜) ^ p ≠ 0 :=
      pow_ne_zero p (RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (hw i)).ne')
    push_cast
    rw [mul_inv_cancel₀ hne, one_smul]
  rw [hvec, inner_smul_right, ← inner_conj_symm,
    ← HilbertBasis.repr_apply_apply (ScaleSpace.scaleBasis b hw p) y i]
  have hy_repr : (ScaleSpace.scaleBasis b hw p).repr y i = g i := by
    have hbasis_i : ScaleSpace.scaleBasis b hw p i =
        (((w i) ^ p : ℝ)⁻¹ : 𝕜) • ScaleSpace.basisVec b w p i :=
      ScaleSpace.scaleBasis_apply b hw p i
    have hterm :
        HasSum (fun j ↦ ((w j) ^ (2 * p) : 𝕜) *
            starRingEnd 𝕜 (b.repr (ScaleSpace.scaleBasis b hw p i).val j) * b.repr y.val j)
          (⟪ScaleSpace.scaleBasis b hw p i, y⟫_𝕜) :=
      ScaleSpace.hasSum_inner hw (ScaleSpace.scaleBasis b hw p i) y
    have hsingle : ∀ j, ((w j) ^ (2 * p) : 𝕜) *
          starRingEnd 𝕜 (b.repr (ScaleSpace.scaleBasis b hw p i).val j) * b.repr y.val j =
          if j = i then (w i : 𝕜) ^ p * b.repr y.val i else 0 := fun j ↦ by
      rw [hbasis_i, ScaleSpace.val_smul, ScaleSpace.val_basisVec, map_smul, lp.coeFn_smul,
        Pi.smul_apply, smul_eq_mul, b.repr_self, lp.single_apply]
      by_cases hji : j = i
      · subst hji
        simp only [Pi.single_eq_same, mul_one, map_inv₀, map_pow, RCLike.conj_ofReal, ↓reduceIte]
        have hpos : (w j : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (hw j)).ne'
        have hpow : (w j : 𝕜) ^ (2 * p) = (w j : 𝕜) ^ p * (w j : 𝕜) ^ p := by
          rw [two_mul, pow_add]
        rw [hpow]
        field_simp [hpos]
      · simp [hji]
    have hsum_single := hterm.congr_fun fun j ↦ (hsingle j).symm
    have hit := hasSum_ite_eq i ((w i : 𝕜) ^ p * b.repr y.val i)
    have hinner : ⟪ScaleSpace.scaleBasis b hw p i, y⟫_𝕜 = (w i : 𝕜) ^ p * b.repr y.val i :=
      hsum_single.unique hit
    have hrepr_y : (w i : 𝕜) ^ p * b.repr y.val i = g i := by
      rw [← scaleEquivLp_apply b hw p y i]
      exact congr_arg (fun z : lp (fun _ : ι ↦ 𝕜) 2 ↦ z i)
        ((scaleEquivLp b hw p).apply_symm_apply g)
    rw [HilbertBasis.repr_apply_apply, hinner, hrepr_y]
  rw [hy_repr]
  change (w i : 𝕜) ^ p * starRingEnd 𝕜 ((((w i) ^ p : ℝ)⁻¹ : 𝕜) * starRingEnd 𝕜 (c i)) = c i
  rw [map_mul, map_inv₀, RCLike.conj_ofReal, starRingEnd_self_apply]
  push_cast
  have hne : (w i : 𝕜) ^ p ≠ 0 :=
    pow_ne_zero p (RCLike.ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (hw i)).ne')
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Inverse coordinate-transform theorem: any sequence `c : ι → 𝕜` with
`Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖c i‖ ^ 2` is the `coordTransform` of a unique
functional `Φ : StrongDual 𝕜 (TestSpace b w)` factoring through `dualIncl b w p`. -/
theorem existsUnique_coordTransform_eq (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {p : ℕ} {c : ι → 𝕜} (hc : Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖c i‖ ^ 2) :
    ∃! Φ : StrongDual 𝕜 (TestSpace b w), coordTransform b w Φ = c := by
  let g : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, memℓp_inv_weight_conj w hw p hc⟩
  let y : ScaleSpace b w p := (scaleEquivLp b hw p).symm g
  let φ : StrongDual 𝕜 (ScaleSpace b w p) := InnerProductSpace.toDual 𝕜 (ScaleSpace b w p) y
  let Φ : StrongDual 𝕜 (TestSpace b w) := dualIncl b w p φ
  have hcoord : coordTransform b w Φ = c := funext fun i ↦ by
    change φ (TestSpace.toScaleCLM b w p (TestSpace.basisVec b w i)) = c i
    rw [TestSpace.toScaleCLM_basisVec]
    exact dual_eval_of_repr_lp b hw p hc i
  exact ⟨Φ, hcoord, fun Ψ hΨ ↦ coordTransform_injective b hw (hΨ.trans hcoord.symm)⟩

/-- **Parseval characterization of `range (dualIncl b w p) ⊆ StrongDual 𝕜 (TestSpace b w)`**:
a functional `Φ : StrongDual 𝕜 (TestSpace b w)` belongs to `Set.range (dualIncl b w p)` if and
only if `Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖Φ (TestSpace.basisVec b w i)‖ ^ 2`. -/
theorem mem_range_dualIncl_iff_summable (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (p : ℕ) (Φ : StrongDual 𝕜 (TestSpace b w)) :
    Φ ∈ Set.range (dualIncl b w p) ↔
      Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖Φ (TestSpace.basisVec b w i)‖ ^ 2 := by
  constructor
  · rintro ⟨φ, rfl⟩
    simpa only [dualIncl_apply, TestSpace.toScaleCLM_basisVec] using
      (hasSum_norm_sq_dualScale b hw p φ).summable
  · intro hsum
    let g : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, memℓp_inv_weight_conj w hw p hsum⟩
    let y : ScaleSpace b w p := (scaleEquivLp b hw p).symm g
    let φ : StrongDual 𝕜 (ScaleSpace b w p) := InnerProductSpace.toDual 𝕜 (ScaleSpace b w p) y
    refine ⟨φ, TestSpace.eq_of_eq_basisVec b hw fun i ↦ ?_⟩
    rw [dualIncl_apply, TestSpace.toScaleCLM_basisVec]
    exact dual_eval_of_repr_lp b hw p hsum i

/-- Converse to Parseval in `StrongDual 𝕜 (TestSpace b w)`: any sequence `c : ι → 𝕜` satisfying
`Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖c i‖ ^ 2` uniquely determines
`Φ : StrongDual 𝕜 (TestSpace b w)` with `∀ i, Φ (TestSpace.basisVec b w i) = c i`. -/
theorem existsUnique_strongDual_of_summable (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ}
    (hw : ∀ i, 1 ≤ w i) (p : ℕ) {c : ι → 𝕜}
    (hc : Summable fun i ↦ ((w i) ^ (2 * p))⁻¹ * ‖c i‖ ^ 2) :
    ∃! Φ : StrongDual 𝕜 (TestSpace b w), ∀ i, Φ (TestSpace.basisVec b w i) = c i := by
  obtain ⟨Φ, hΦ, huniq⟩ := existsUnique_coordTransform_eq b hw hc
  refine ⟨Φ, congr_fun hΦ, fun Ψ hΨ ↦ huniq Ψ (funext hΨ)⟩

end CoordTransform

/-! ### 4. Strong Dual Topology as Final Locally Convex Inductive Limit -/

section StrongDualInductiveLimit

variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every Hilbert space over `[RCLike 𝕜]` is reflexive (`StrongDual 𝕜 (StrongDual 𝕜 E)` consists of
evaluations at vectors of `E`). -/
private lemma exists_eval_eq_of_hilbert {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] (Ψ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    ∃ y : E, ∀ φ : StrongDual 𝕜 E, Ψ φ = φ y := by
  let J_clm := InnerProductSpace.toDual 𝕜 E
  let Ψ' : E →L⋆[𝕜] 𝕜 :=
    { toFun := fun x ↦ Ψ (J_clm x)
      map_add' := fun x₁ x₂ ↦ by simp only [map_add]
      map_smul' := fun c x ↦ by
        simp only [LinearIsometryEquiv.map_smulₛₗ, map_smul, smul_eq_mul]
      cont := Ψ.continuous.comp J_clm.continuous }
  let L : StrongDual 𝕜 E :=
    { toFun := fun x ↦ starRingEnd 𝕜 (Ψ' x)
      map_add' := fun x₁ x₂ ↦ by simp [map_add]
      map_smul' := fun c x ↦ by
        simp only [map_smulₛₗ, starRingEnd_apply, smul_eq_mul, map_mul, star_star]
        rfl
      cont := continuous_star.comp Ψ'.continuous }
  let y : E := J_clm.symm L
  refine ⟨y, fun φ ↦ ?_⟩
  let z : E := J_clm.symm φ
  have hφ : φ = J_clm z := (J_clm.apply_symm_apply φ).symm
  rw [hφ]
  have h1 : Ψ (J_clm z) = starRingEnd 𝕜 (L z) := by
    change Ψ (J_clm z) = starRingEnd 𝕜 (starRingEnd 𝕜 (Ψ (J_clm z)))
    rw [starRingEnd_self_apply]
  have h2 : L z = ⟪y, z⟫_𝕜 := by
    rw [← InnerProductSpace.toDual_symm_apply]
  have h3 : J_clm z y = ⟪z, y⟫_𝕜 := InnerProductSpace.toDual_apply_apply
  rw [h1, h2, h3, inner_conj_symm]

/-- Every continuous `𝕜`-linear functional on `StrongDual 𝕜 (TestSpace b w)` equipped with the
final locally convex topology `tFin` is evaluation at a unique element `x₀ : TestSpace b w`. -/
private lemma exists_testSpace_eval_eq_of_continuous_final {b : HilbertBasis ι 𝕜 H}
    {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (g : StrongDual 𝕜 (TestSpace b w) →ₗ[𝕜] 𝕜)
    (hg : @Continuous _ _ (TauCeti.finalLocallyConvexTopology
      fun p : ℕ ↦ (dualIncl b w p).toLinearMap.restrictScalars ℝ) inferInstance g) :
    ∃ x₀ : TestSpace b w, ∀ Φ : StrongDual 𝕜 (TestSpace b w), g Φ = Φ x₀ := by
  let fR : ∀ p : ℕ, StrongDual 𝕜 (ScaleSpace b w p) →ₗ[ℝ] StrongDual 𝕜 (TestSpace b w) :=
    fun p ↦ (dualIncl b w p).toLinearMap.restrictScalars ℝ
  have hgp : ∀ p : ℕ, ∃ y : ScaleSpace b w p,
      ∀ φ : StrongDual 𝕜 (ScaleSpace b w p), g (dualIncl b w p φ) = φ y := fun p ↦ by
    have hg_cont_p :
        Continuous (fun φ : StrongDual 𝕜 (ScaleSpace b w p) ↦ g (dualIncl b w p φ)) := by
      let _ : TopologicalSpace (StrongDual 𝕜 (TestSpace b w)) :=
        TauCeti.finalLocallyConvexTopology fR
      exact hg.comp (TauCeti.FinalLocallyConvexTopology.continuous fR p)
    let gp : StrongDual 𝕜 (StrongDual 𝕜 (ScaleSpace b w p)) :=
      ⟨g.comp (dualIncl b w p).toLinearMap, hg_cont_p⟩
    exact exists_eval_eq_of_hilbert gp
  choose y hy using hgp
  have hy_eq : ∀ p : ℕ, (y p).val = (y 0).val := fun p ↦ by
    have hval0 : ∀ φ : StrongDual 𝕜 (ScaleSpace b w 0),
        φ (scaleIncl b hw (Nat.zero_le p) (y p)) = φ (y 0) := fun φ ↦ by
      have h1 := hy p (φ.comp (scaleIncl b hw (Nat.zero_le p)))
      have h2 := hy 0 φ
      have heq : dualIncl b w p (φ.comp (scaleIncl b hw (Nat.zero_le p))) = dualIncl b w 0 φ := by
        ext x
        rw [dualIncl_apply, dualIncl_apply, ContinuousLinearMap.comp_apply]
        exact congrArg φ (ScaleSpace.ext (by
          rw [val_scaleIncl, TestSpace.toScaleCLM_apply, TestSpace.toScaleCLM_apply,
            TestSpace.toScale_val, TestSpace.toScale_val]))
      rw [heq] at h1
      exact h1.symm.trans h2
    have hsc : scaleIncl b hw (Nat.zero_le p) (y p) = y 0 :=
      (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ hval0 φ
    have hval := congr_arg (ScaleSpace.val (p := 0)) hsc
    rwa [val_scaleIncl] at hval
  let x₀ : TestSpace b w := ⟨(y 0).val, (mem_testSubmodule_iff b w (y 0).val).mpr
    fun p ↦ by
      rw [← hy_eq p]
      exact (y p).mem⟩
  refine ⟨x₀, fun Φ ↦ ?_⟩
  obtain ⟨p, φ, rfl⟩ := exists_dualIncl_eq b hw Φ
  rw [hy p φ, dualIncl_apply]
  congr 1
  exact ScaleSpace.ext (by rw [TestSpace.toScaleCLM_apply, TestSpace.toScale_val, hy_eq p])

private def WithFinTop {α : Type*} (_ : TopologicalSpace α) : Type _ := α

section WithFinTopInst
variable {α : Type*} (τ : TopologicalSpace α)
private instance [AddGroup α] : AddGroup (WithFinTop τ) := inferInstanceAs (AddGroup α)

private instance [AddCommGroup α] : AddCommGroup (WithFinTop τ) :=
  inferInstanceAs (AddCommGroup α)

private instance {R : Type*} [SMul R α] : SMul R (WithFinTop τ) := inferInstanceAs (SMul R α)

private instance {R : Type*} [Semiring R] [AddCommGroup α] [Module R α] :
    Module R (WithFinTop τ) := inferInstanceAs (Module R α)

private instance {R₁ R₂ : Type*} [SMul R₁ R₂] [SMul R₁ α] [SMul R₂ α]
    [IsScalarTower R₁ R₂ α] : IsScalarTower R₁ R₂ (WithFinTop τ) :=
  inferInstanceAs (IsScalarTower R₁ R₂ α)

private instance : TopologicalSpace (WithFinTop τ) := τ
end WithFinTopInst

private lemma final_le_strongTopology (b : HilbertBasis ι 𝕜 H) (w : ι → ℝ) :
    (TauCeti.finalLocallyConvexTopology
      fun p : ℕ ↦ (dualIncl b w p).toLinearMap.restrictScalars ℝ) ≤
      (inferInstance : TopologicalSpace (StrongDual 𝕜 (TestSpace b w))) := by
  have : ContinuousSMul ℝ (StrongDual 𝕜 (TestSpace b w)) := IsScalarTower.continuousSMul 𝕜
  exact (TauCeti.FinalLocallyConvexTopology.le_iff
    (fun p : ℕ ↦ (dualIncl b w p).toLinearMap.restrictScalars ℝ)
    (inferInstance : TopologicalSpace (StrongDual 𝕜 (TestSpace b w)))).mpr
    fun p ↦ (dualIncl b w p).continuous

private lemma strongTopology_le_final (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) :
    (inferInstance : TopologicalSpace (StrongDual 𝕜 (TestSpace b w))) ≤
      TauCeti.finalLocallyConvexTopology
        fun p : ℕ ↦ (dualIncl b w p).toLinearMap.restrictScalars ℝ := by
  let f : ∀ p : ℕ, StrongDual 𝕜 (ScaleSpace b w p) →ₗ[𝕜] StrongDual 𝕜 (TestSpace b w) :=
    fun p ↦ (dualIncl b w p).toLinearMap
  let fR : ∀ p : ℕ, StrongDual 𝕜 (ScaleSpace b w p) →ₗ[ℝ] StrongDual 𝕜 (TestSpace b w) :=
    fun p ↦ (f p).restrictScalars ℝ
  let tFin := TauCeti.finalLocallyConvexTopology fR
  let X := WithFinTop tFin
  have hAddFin : IsTopologicalAddGroup X :=
    (inferInstance : @IsTopologicalAddGroup (StrongDual 𝕜 (TestSpace b w)) tFin _)
  have hSMulFin : ContinuousSMul 𝕜 X := TauCeti.FinalLocallyConvexTopology.continuousSMul f
  have _ : ContinuousSMul ℝ X := IsScalarTower.continuousSMul 𝕜
  have hLCFin : LocallyConvexSpace ℝ X :=
    (inferInstance : @LocallyConvexSpace ℝ (StrongDual 𝕜 (TestSpace b w)) _ _ _ _ tFin)
  have hPolyFin : PolynormableSpace 𝕜 X := TauCeti.FinalLocallyConvexTopology.polynormableSpace f
  let idAdd : StrongDual 𝕜 (TestSpace b w) →+ X :=
    { toFun := fun x ↦ (x : X)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hzero : @ContinuousAt (StrongDual 𝕜 (TestSpace b w)) X
      ContinuousLinearMap.topologicalSpace inferInstance idAdd 0 := by
    change Filter.Tendsto idAdd (@nhds (StrongDual 𝕜 (TestSpace b w))
      ContinuousLinearMap.topologicalSpace 0) (@nhds X inferInstance 0)
    rw [(PolynormableSpace.hasBasis_zero_ball 𝕜 X).tendsto_right_iff]
    intro q hq
    let K : Set X := q.closedBall 0 1
    have hK_closed : IsClosed K :=
      isClosed_le (hq.comp (continuous_id.sub continuous_const)) continuous_const
    have hK_abs : AbsConvex 𝕜 K :=
      ⟨q.balanced_closedBall_zero 1, convex_RCLike_iff_convex_real.mpr (q.convex_closedBall 0 1)⟩
    have hK_ne : K.Nonempty := ⟨0, by simp [K]⟩
    let S := StrongDual.polar 𝕜 K
    have hrep : ∀ ψ : StrongDual 𝕜 X,
        ∃ x : TestSpace b w, ∀ Φ : StrongDual 𝕜 (TestSpace b w), ψ (Φ : X) = Φ x := fun ψ ↦
      exists_testSpace_eval_eq_of_continuous_final hw ψ.toLinearMap ψ.continuous
    choose xOf hxOf using hrep
    let B : Set (TestSpace b w) := Set.range fun ψ : S ↦ xOf ψ.1
    have hB_bdd : Bornology.IsVonNBounded 𝕜 B := by
      rw [(TestSpace.withSeminorms b w).isVonNBounded_iff_seminorm_bounded]
      intro p
      have hqp : Continuous (q.comp (f p : StrongDual 𝕜 (ScaleSpace b w p) →ₗ[𝕜] X)) :=
        (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff f q).mp hq p
      obtain ⟨M, hM_pos, hM⟩ := Seminorm.bound_of_continuous_normedSpace _ hqp
      refine ⟨M + 1, by positivity, ?_⟩
      rintro _ ⟨⟨ψ, hψ⟩, rfl⟩
      have hle_ψ : ∀ φ : StrongDual 𝕜 (ScaleSpace b w p),
          ‖ψ (dualIncl b w p φ : X)‖ ≤ M * ‖φ‖ := fun φ ↦ by
        refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
        let c : ℝ := (M * ‖φ‖ + δ / 2)⁻¹
        have hc_pos : 0 < c := inv_pos.mpr (by positivity)
        let y : X := dualIncl b w p φ
        have hcK : ((c : ℝ) : 𝕜) • y ∈ K := by
          refine (Seminorm.mem_closedBall_zero q).mpr ?_
          rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos hc_pos]
          have hqφ : q y ≤ M * ‖φ‖ := hM φ
          calc
            c * q y ≤ c * (M * ‖φ‖) := mul_le_mul_of_nonneg_left hqφ hc_pos.le
            _ ≤ c * (M * ‖φ‖ + δ / 2) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
            _ = 1 := inv_mul_cancel₀ (by positivity)
        have hpol := (StrongDual.mem_polar_iff 𝕜 K).mp hψ _ hcK
        have hψsmul : ψ (((c : ℝ) : 𝕜) • y) = ((c : ℝ) : 𝕜) * ψ y := ψ.map_smul _ _
        rw [hψsmul, norm_mul, RCLike.norm_ofReal, abs_of_pos hc_pos,
          inv_mul_le_iff₀ (by positivity), mul_one] at hpol
        linarith
      let φ₀ := InnerProductSpace.toDual 𝕜 (ScaleSpace b w p) (TestSpace.toScaleCLM b w p (xOf ψ))
      have hφ₀ : ψ (dualIncl b w p φ₀ : X) =
          ⟪TestSpace.toScaleCLM b w p (xOf ψ), TestSpace.toScaleCLM b w p (xOf ψ)⟫_𝕜 := by
        rw [hxOf ψ, dualIncl_apply]
        rfl
      have hsq : ‖TestSpace.toScaleCLM b w p (xOf ψ)‖ ^ 2 ≤
          M * ‖TestSpace.toScaleCLM b w p (xOf ψ)‖ := by
        have hnrm :
            ‖⟪TestSpace.toScaleCLM b w p (xOf ψ), TestSpace.toScaleCLM b w p (xOf ψ)⟫_𝕜‖ =
              ‖TestSpace.toScaleCLM b w p (xOf ψ)‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg _)]
        have hφnorm : ‖φ₀‖ = ‖TestSpace.toScaleCLM b w p (xOf ψ)‖ :=
          (InnerProductSpace.toDual 𝕜 (ScaleSpace b w p)).norm_map _
        simpa only [hφ₀, hnrm, hφnorm] using hle_ψ φ₀
      have hleM : TestSpace.seminorm b w p (xOf ψ) ≤ M := by
        rw [← TestSpace.norm_toScaleCLM]
        by_cases hz : ‖TestSpace.toScaleCLM b w p (xOf ψ)‖ = 0
        · rw [hz]; exact hM_pos.le
        · have hpos : 0 < ‖TestSpace.toScaleCLM b w p (xOf ψ)‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          nlinarith
      exact hleM.trans_lt (lt_add_one _)
    have hnhds : {Φ : StrongDual 𝕜 (TestSpace b w) | ∀ x ∈ B, ‖Φ x‖ < 1 / 2} ∈
        @nhds (StrongDual 𝕜 (TestSpace b w)) ContinuousLinearMap.topologicalSpace 0 := by
      have h0 := (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
        (𝕜₁ := 𝕜) (𝕜₂ := 𝕜) (σ := RingHom.id 𝕜) (E := TestSpace b w) (F := 𝕜)
        (Metric.nhds_basis_ball (x := (0 : 𝕜)))).mem_of_mem
        (i := ⟨B, (1 / 2 : ℝ)⟩) ⟨hB_bdd, by norm_num⟩
      simpa only [mem_ball_zero_iff] using h0
    refine Filter.mem_of_superset hnhds fun Φ hΦ ↦ ?_
    have hq_lt : q (Φ : X) < 1 := by
      let ΦX : X := Φ
      have hbip : (((2 : ℝ) : 𝕜) • ΦX) ∈ (topDualPairing 𝕜 X).polar S := by
        rintro ψ hψ
        change ‖ψ (((2 : ℝ) : 𝕜) • ΦX)‖ ≤ 1
        have hxB : xOf ψ ∈ B := ⟨⟨ψ, hψ⟩, rfl⟩
        have hψsmul : ψ (((2 : ℝ) : 𝕜) • ΦX) = ((2 : ℝ) : 𝕜) * ψ ΦX := ψ.map_smul _ _
        rw [hψsmul]
        have hψΦ : ψ ΦX = Φ (xOf ψ) := hxOf ψ Φ
        rw [hψΦ, norm_mul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlt := (hΦ (xOf ψ) hxB).le
        linarith
      have hK_bip := hK_abs.bipolar_eq_closure hK_ne
      rw [hK_closed.closure_eq] at hK_bip
      have h2ΦK : (((2 : ℝ) : 𝕜) • ΦX) ∈ K := hK_bip ▸ hbip
      have hq2 : q (((2 : ℝ) : 𝕜) • ΦX) ≤ 1 := (Seminorm.mem_closedBall_zero q).mp h2ΦK
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hq2
      linarith
    exact (q.mem_ball_zero).mpr hq_lt
  have hcont : @Continuous (StrongDual 𝕜 (TestSpace b w)) X
      ContinuousLinearMap.topologicalSpace inferInstance idAdd :=
    @continuous_of_continuousAt_zero (StrongDual 𝕜 (TestSpace b w))
      ContinuousLinearMap.topologicalSpace _ ContinuousLinearMap.isTopologicalAddGroup X
      (StrongDual 𝕜 (TestSpace b w) →+ X) _ inferInstance hAddFin.toContinuousAdd _ _
      idAdd hzero
  exact (@continuous_id_iff_le (StrongDual 𝕜 (TestSpace b w))
    ContinuousLinearMap.topologicalSpace tFin).mp hcont

/-- **Strong dual as locally convex inductive limit**: whenever `∀ i, 1 ≤ w i`, the strong dual
topology `β(S*, S)` on `StrongDual 𝕜 (TestSpace b w)` coincides with the final locally convex
inductive-limit topology generated by the dual inclusions `dualIncl b w p :
StrongDual 𝕜 (ScaleSpace b w p) →ₗ[ℝ] StrongDual 𝕜 (TestSpace b w)`. -/
theorem strongTopology_eq_finalLocallyConvexTopology (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ}
    (hw : ∀ i, 1 ≤ w i) :
    (inferInstance : TopologicalSpace (StrongDual 𝕜 (TestSpace b w))) =
      TauCeti.finalLocallyConvexTopology
        fun p : ℕ ↦ (dualIncl b w p).toLinearMap.restrictScalars ℝ :=
  le_antisymm (strongTopology_le_final b hw) (final_le_strongTopology b w)

/-- Universal continuity criterion for linear maps out of `StrongDual 𝕜 (TestSpace b w)` into any
locally convex space `G` over `𝕜`: a `𝕜`-linear map `T` is strongly continuous iff each
composite `T ∘ dualIncl b w p` is continuous on the Hilbert space `StrongDual 𝕜 (ScaleSpace b w p)`.
-/
theorem continuous_of_continuous_comp_dualIncl {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    [Module ℝ G] [IsScalarTower ℝ 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    (T : StrongDual 𝕜 (TestSpace b w) →ₗ[𝕜] G)
    (hT : ∀ p : ℕ, Continuous (T ∘ dualIncl b w p)) :
    Continuous T := by
  have htop := strongTopology_eq_finalLocallyConvexTopology b hw
  change @Continuous (StrongDual 𝕜 (TestSpace b w)) G inferInstance inferInstance T
  rw [htop]
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun p : ℕ ↦ (dualIncl b w p).toLinearMap.restrictScalars ℝ) T).mpr hT

/-- Sequence / filter convergence in `StrongDual 𝕜 (TestSpace b w)` induced by convergence of
coordinates in some dual scale space `StrongDual 𝕜 (ScaleSpace b w p)`: if a family `Φ : α →
StrongDual 𝕜 (TestSpace b w)` factors through a single scale `p` and converges in weighted
`ℓ²_{-p}` norm to `Φ₀ = dualIncl b w p φ₀`, then `Φ` converges strongly to `Φ₀` in
`StrongDual 𝕜 (TestSpace b w)`. -/
theorem tendsto_strongDual_of_coordTransform {α : Type*} {l : Filter α}
    (b : HilbertBasis ι 𝕜 H) {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (p : ℕ)
    {Φ : α → StrongDual 𝕜 (TestSpace b w)} {Φ₀ : StrongDual 𝕜 (TestSpace b w)}
    {φ : α → StrongDual 𝕜 (ScaleSpace b w p)} {φ₀ : StrongDual 𝕜 (ScaleSpace b w p)}
    (hΦ : ∀ a, Φ a = dualIncl b w p (φ a)) (hΦ₀ : Φ₀ = dualIncl b w p φ₀)
    (htend : Tendsto
      (fun a ↦ ∑' i, ((w i) ^ (2 * p))⁻¹ * ‖coordTransform b w (Φ a - Φ₀) i‖ ^ 2)
      l (𝓝 0)) :
    Tendsto Φ l (𝓝 Φ₀) := by
  have hnorm_sq : Tendsto (fun a ↦ ‖φ a - φ₀‖ ^ 2) l (𝓝 0) := by
    refine htend.congr fun a ↦ ?_
    rw [norm_sq_dualScale_eq b hw p (φ a - φ₀)]
    refine tsum_congr fun i ↦ ?_
    congr 2
    have heval : (Φ a - Φ₀) (TestSpace.basisVec b w i) =
        (φ a - φ₀) (ScaleSpace.basisVec b w p i) := by
      rw [sub_apply, sub_apply, hΦ a, hΦ₀, dualIncl_apply, dualIncl_apply,
        TestSpace.toScaleCLM_basisVec]
    rw [coordTransform_apply, heval]
  have hnorm : Tendsto (fun a ↦ ‖φ a - φ₀‖) l (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hφ : Tendsto φ l (𝓝 φ₀) := tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
  have hincl := (dualIncl b w p).continuous.tendsto φ₀ |>.comp hφ
  simpa only [Function.comp_def, ← hΦ, ← hΦ₀] using hincl

end StrongDualInductiveLimit

/-! ### 5. Concrete Gel'fand Triple on $\ell^2(\mathbb{N}, \mathbb{C})$ -/

section ConcreteGelfandTriple

/-- Canonical orthonormal Hilbert basis of $\ell^2(\mathbb{N}, \mathbb{C})$. -/
noncomputable def stdComplexBasis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

@[simp, grind =]
theorem stdComplexBasis_apply (n : ℕ) :
    stdComplexBasis n = lp.single 2 n (1 : ℂ) := by
  apply stdComplexBasis.repr.injective
  change (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) (stdComplexBasis n) = lp.single 2 n 1
  exact stdComplexBasis.repr_self n

/-- Canonical polynomial weight `n ↦ (n : ℝ) + 1` on `ℕ`. -/
def stdComplexWeight (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Definitional unfolding of `stdComplexWeight`. -/
theorem stdComplexWeight_def (n : ℕ) : stdComplexWeight n = (n : ℝ) + 1 := by rfl

/-- Lower bound `1 ≤ stdComplexWeight n`. -/
theorem one_le_stdComplexWeight (n : ℕ) : 1 ≤ stdComplexWeight n := by
  rw [stdComplexWeight_def]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- **Concrete Gel'fand triple on $\ell^2(\mathbb{N}, \mathbb{C})$**: with `stdComplexBasis`
and weights `stdComplexWeight n = n + 1`,
1. `TestSpace stdComplexBasis stdComplexWeight` is a nontrivial nuclear Fréchet space over `ℂ`;
2. `rieszEmbed` embeds $\ell^2(\mathbb{N}, \mathbb{C})$ injectively into
   `StrongDual ℂ (TestSpace stdComplexBasis stdComplexWeight)`;
3. the coordinate transform sends `(e_n)^* = rieszEmbed (e_n)` to `Pi.single n 1`;
4. the functional `Φ(x) = ∑' n, (n + 1) * x_n` belongs to `StrongDual ℂ (TestSpace ...)` at
   scale `p = 2` with `coordTransform Φ n = n + 1`, hence lies outside `range rieszEmbed`. -/
theorem stdComplex_testSpace_gelfand_triple :
    Nontrivial (TestSpace stdComplexBasis stdComplexWeight) ∧
      IsFrechetSpace ℂ (TestSpace stdComplexBasis stdComplexWeight) ∧
      IsNuclearSpace ℂ (TestSpace stdComplexBasis stdComplexWeight) ∧
      Function.Injective (rieszEmbed stdComplexBasis stdComplexWeight) ∧
      (∀ n : ℕ, coordTransform stdComplexBasis stdComplexWeight
          (rieszEmbed stdComplexBasis stdComplexWeight (stdComplexBasis n)) =
        Pi.single n (1 : ℂ)) ∧
      ∃ Φ : StrongDual ℂ (TestSpace stdComplexBasis stdComplexWeight),
        (∀ n : ℕ, coordTransform stdComplexBasis stdComplexWeight Φ n = ((n : ℂ) + 1)) ∧
        Φ ∉ Set.range (rieszEmbed stdComplexBasis stdComplexWeight) := by
  have hw := one_le_stdComplexWeight
  have hsum : Summable fun n : ℕ ↦ ((stdComplexWeight n) ^ (2 * 1))⁻¹ := by
    have hp : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    refine hp.congr fun n ↦ ?_
    simp [stdComplexWeight_def]
  let _ : IsNuclearSpace ℂ (TestSpace stdComplexBasis stdComplexWeight) :=
    TestSpace.isNuclearSpace stdComplexBasis hw hsum
  have hnt : Nontrivial (TestSpace stdComplexBasis stdComplexWeight) :=
    ⟨⟨TestSpace.basisVec stdComplexBasis stdComplexWeight 0, 0, fun h ↦ by
      have h0 := congr_arg (fun z : TestSpace stdComplexBasis stdComplexWeight ↦ z.val 0) h
      rw [TestSpace.val_basisVec, TestSpace.val_zero, stdComplexBasis_apply] at h0
      simp at h0⟩⟩
  have hcoord_basis : ∀ n : ℕ,
      coordTransform stdComplexBasis stdComplexWeight
          (rieszEmbed stdComplexBasis stdComplexWeight (stdComplexBasis n)) =
        Pi.single n (1 : ℂ) := by
    intro n
    ext m
    rw [coordTransform_rieszEmbed]
    by_cases hm : m = n
    · subst hm
      have h1 := stdComplexBasis.orthonormal.1 m
      rw [inner_self_eq_norm_sq_to_K, h1]
      simp
    · rw [stdComplexBasis.orthonormal.2 (Ne.symm hm)]
      simp [hm]
  let c : ℕ → ℂ := fun n ↦ (n : ℂ) + 1
  have hc_sum : Summable fun n : ℕ ↦ ((stdComplexWeight n) ^ (2 * 2))⁻¹ * ‖c n‖ ^ 2 := by
    refine hsum.of_nonneg_of_le (fun n ↦ mul_nonneg (inv_nonneg.mpr (pow_nonneg
      (lt_of_lt_of_le one_pos (hw n)).le _)) (sq_nonneg _)) fun n ↦ ?_
    have hnorm_eq : ‖c n‖ = stdComplexWeight n := by
      have hc_eq : c n = ((stdComplexWeight n : ℝ) : ℂ) := by
        dsimp [c]; rw [stdComplexWeight_def]; push_cast; rfl
      have hw0 : 0 ≤ stdComplexWeight n := (lt_of_lt_of_le one_pos (hw n)).le
      rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg hw0]
    rw [hnorm_eq]
    have hpos : 0 < stdComplexWeight n := lt_of_lt_of_le one_pos (hw n)
    have hpow : (stdComplexWeight n ^ (2 * 2))⁻¹ * stdComplexWeight n ^ 2 =
        (stdComplexWeight n ^ (2 * 1))⁻¹ := by
      field_simp [hpos.ne']
      ring
    rw [hpow]
  obtain ⟨Φ, hΦ_coord, -⟩ := existsUnique_coordTransform_eq stdComplexBasis hw hc_sum
  have hΦ_not_L2 : Φ ∉ Set.range (rieszEmbed stdComplexBasis stdComplexWeight) := by
    rintro ⟨v, hv⟩
    have hsum_v : Summable fun n : ℕ ↦ ‖⟪v, stdComplexBasis n⟫_ℂ‖ ^ 2 :=
      (stdComplexBasis.summable_norm_sq_inner v).congr fun n ↦ by rw [norm_inner_symm]
    have hcoord_v : ∀ n : ℕ, ‖⟪v, stdComplexBasis n⟫_ℂ‖ ^ 2 = ((n : ℝ) + 1) ^ 2 := fun n ↦ by
      have h1 := congr_fun (congr_arg (coordTransform stdComplexBasis stdComplexWeight) hv) n
      rw [coordTransform_rieszEmbed, hΦ_coord] at h1
      rw [h1]
      have hc_eq : c n = (((n : ℝ) + 1 : ℝ) : ℂ) := by dsimp [c]; push_cast; rfl
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      rw [hc_eq, Complex.norm_real, Real.norm_of_nonneg hn0]
    have hdiv : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 := hsum_v.congr hcoord_v
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := hdiv.tendsto_atTop_zero
    have hlim_lt := (tendsto_order.1 htend).2 1 one_pos
    obtain ⟨n, hn⟩ := hlim_lt.exists
    have _ : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith
  exact ⟨hnt, TestSpace.isFrechetSpace stdComplexBasis stdComplexWeight, inferInstance,
    rieszEmbed_injective stdComplexBasis hw, hcoord_basis, Φ, congr_fun hΦ_coord, hΦ_not_L2⟩

example :
    ∃ Φ : StrongDual ℂ (TestSpace stdComplexBasis stdComplexWeight),
      Φ ∈ Set.range (dualIncl stdComplexBasis stdComplexWeight 2) ∧
      Φ ∉ Set.range (dualIncl stdComplexBasis stdComplexWeight 0) := by
  obtain ⟨_, _, _, _, _, Φ, hΦ, hnot⟩ := stdComplex_testSpace_gelfand_triple
  have hsum2 : Summable fun n : ℕ ↦
      ((stdComplexWeight n) ^ (2 * 2))⁻¹ *
        ‖Φ (TestSpace.basisVec stdComplexBasis stdComplexWeight n)‖ ^ 2 := by
    have hbase : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    refine hbase.congr fun n ↦ ?_
    have hn : Φ (TestSpace.basisVec stdComplexBasis stdComplexWeight n) =
        (((n : ℝ) + 1 : ℝ) : ℂ) := by
      simpa [coordTransform_apply] using hΦ n
    rw [hn, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [stdComplexWeight_def, Nat.cast_add, Nat.cast_one]
    field_simp [hpos.ne']
  refine ⟨Φ,
    (mem_range_dualIncl_iff_summable stdComplexBasis one_le_stdComplexWeight 2 Φ).mpr hsum2,
    fun ⟨φ, hφ⟩ ↦ ?_⟩
  let y := (InnerProductSpace.toDual ℂ (ScaleSpace stdComplexBasis stdComplexWeight 0)).symm φ
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := scaleZeroEquiv stdComplexBasis stdComplexWeight y
  refine hnot ⟨v, ?_⟩
  ext x
  rw [← hφ, rieszEmbed_apply, dualIncl_apply]
  have hφy : φ = InnerProductSpace.toDual ℂ (ScaleSpace stdComplexBasis stdComplexWeight 0) y :=
    ((InnerProductSpace.toDual ℂ
      (ScaleSpace stdComplexBasis stdComplexWeight 0)).apply_symm_apply φ).symm
  rw [hφy, InnerProductSpace.toDual_apply_apply]
  have heq : ⟪y, TestSpace.toScaleCLM stdComplexBasis stdComplexWeight 0 x⟫_ℂ =
      ⟪scaleZeroEquiv stdComplexBasis stdComplexWeight y, x.val⟫_ℂ := by
    have h0 := (scaleZeroEquiv stdComplexBasis stdComplexWeight).inner_map_map y
      (TestSpace.toScaleCLM stdComplexBasis stdComplexWeight 0 x)
    have hx0 : (scaleZeroEquiv stdComplexBasis stdComplexWeight)
        (TestSpace.toScaleCLM stdComplexBasis stdComplexWeight 0 x) = x.val := by
      rw [TestSpace.toScaleCLM_apply, scaleZeroEquiv_apply, TestSpace.toScale_val]
    rw [hx0] at h0
    exact h0.symm
  exact heq.symm

end ConcreteGelfandTriple

end PaperLib.HilbertScale
