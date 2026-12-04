module

public import PaperLib.Geometry.DiscreteDifferential.WhitneyFormGaussBonnet.BarycentricCochain
public import PaperLib.Geometry.DiscreteDifferential.DiscreteExterior.CochainOperators
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes

import PaperLib.Geometry.DiscreteDifferential.DeRhamHodgeCochainInterop.ChainHodgePairing
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.FullSimplex

/-!
# Whitney Elementary Forms, Biorthogonal Simplicial Periods, and De Rham Cochain Isomorphism

Defines Whitney `k`-forms `whitneyCellForm`, smooth forms `whitneyCellSmoothForm`, cochain
lifting `whitneyFormMap`, geometric simplices `cellSimplex`, affine charts `cellAffineMap`,
smooth singular simplices `smoothSimplexOfCell`, and `simplicialDeRhamPeriod`.
Proves `dW_σ = (k+1)! ⋀ dλ`, biorthogonality `∫_τ W_σ = δ_{σ,τ}`, `P ∘ d = δ ∘ P`,
`P ∘ W = id`, `d(W c) = W(δ c)` (globally on `⊤` and cell-wise on `K`),
`whitneyElementForm_deRhamCochainIso`, and sharpness witnesses on `Fin 3`.

All declarations use standard Lean axioms.

## Main declarations

In `PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds`:
- `whitneyCellForm`, `whitneyCellSmoothForm`, `whitneyFormMap`, `cellSimplex`, `cellAffineMap`,
  `smoothSimplexOfCell`, `simplicialDeRhamPeriod`, `whitneyFormEquivRange`.
- `extDeriv_whitneyCellForm`, `whitneyCellForm_integral_eq`, `simplicialDeRhamPeriod_mextDeriv`,
  `simplicialDeRhamPeriod_whitneyFormMap`, `mextDeriv_whitneyFormMap_eq_of_top`,
  `mpullback_mextDeriv_whitneyFormMap_eq`, `whitneyElementForm_deRhamCochainIso`.
- `stdEuclideanAffineBasis`, `positive_witness_whitneyForm_top_fin_three`,
  `exists_sharpness_deRhamPeriod_kernel_witness_top_fin_three`.
-/

public section

namespace PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds

open MeasureTheory TauCeti PaperLib.Geometry.DeRhamSimplexHodgeInterop
open PaperLib.AbstractSimplicialComplex (SimplicialCochain)
open scoped Manifold ContDiff PaperLib.AbstractSimplicialComplex

/-! ### 1. Standard simplex volume -/

private theorem integral_one_sub_sum_pow_fullSimplex :
    ∀ (k m : ℕ), ∫ x in fullSimplex k, (1 - ∑ i : Fin k, x i) ^ m =
        (m.factorial : ℝ) / ((k + m).factorial : ℝ)
  | 0, m => by
    have h1 : (fun x : EuclideanSpace ℝ (Fin 0) ↦ (1 - ∑ i : Fin 0, x i) ^ m) = fun _ ↦ 1 := by
      ext x; simp
    rw [h1, setIntegral_const, volume_real_fullSimplex_zero, smul_eq_mul, mul_one, zero_add]
    exact (div_self (by positivity : ((m.factorial : ℝ) ≠ 0))).symm
  | k + 1, m => by
    have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
        (1 - ∑ i : Fin (k + 1), x i) ^ m) (fullSimplex (k + 1)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_fullSimplex (k + 1))
    rw [setIntegral_fullSimplex_eq_iterated hint 0]
    have hslice : ∀ y ∈ coordinateSimplex (Fin k),
        (∫ t in Set.Icc 0 (1 - ∑ l : Fin k, y l),
          (1 - ∑ i : Fin (k + 1), (WithLp.toLp 2 ((0 : Fin (k + 1)).insertNth t y)) i) ^ m) =
        (1 - ∑ l : Fin k, y l) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := fun y hy ↦ by
      have ha : 0 ≤ 1 - ∑ l : Fin k, y l :=
        sub_nonneg.mpr ((mem_coordinateSimplex _ _).mp hy).2
      have hsub (t : ℝ) : 1 - ∑ i : Fin (k + 1),
          (WithLp.toLp 2 ((0 : Fin (k + 1)).insertNth t y)) i = (1 - ∑ l : Fin k, y l) - t := by
        simp [Fin.sum_univ_succ]; ring
      simp_rw [hsub]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ m) _, sub_self, sub_zero]
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (1 - ∑ l : Fin k, y l),
          HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (u ^ m) u := fun u _ ↦
        ((hasDerivAt_pow (m + 1) u).div_const ((m + 1 : ℕ) : ℝ)).congr_deriv (by
          have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_pow m).intervalIntegrable 0 _), zero_pow (Nat.succ_ne_zero m), zero_div,
        sub_zero]
    rw [setIntegral_congr_fun (isClosed_coordinateSimplex (Fin k)).measurableSet hslice]
    have hΔ : WithLp.ofLp ⁻¹' coordinateSimplex (Fin k) = fullSimplex k := by ext x; simp
    rw [integral_div, ← (PiLp.volume_preserving_ofLp (Fin k)).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurableEmbedding, hΔ,
      integral_one_sub_sum_pow_fullSimplex k (m + 1)]
    have _hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.factorial_succ m, show k + 1 + m = k + (m + 1) by omega]; push_cast; field_simp

private theorem volume_real_fullSimplex (k : ℕ) :
    volume.real (fullSimplex k) = (k.factorial : ℝ)⁻¹ := by
  have h := integral_one_sub_sum_pow_fullSimplex k 0
  simp only [pow_zero, setIntegral_const, smul_eq_mul, mul_one, Nat.factorial_zero, Nat.cast_one,
    add_zero, one_div] at h; exact h

/-! ### 2. Whitney elementary forms, smooth simplices, and simplicial de Rham periods -/

section WhitneyForms

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Elementary Whitney `k`-form `W_σ` associated to a `k`-cell `σ` of `K` with respect to `b`. -/
noncomputable def whitneyCellForm [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) : E → E [⋀^Fin k]→L[ℝ] ℝ :=
  fun x ↦ (k.factorial : ℝ) • ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
    (baryCoord b (σ.vertexEmbedding i) x • wedgeOneForms (fun j : Fin k ↦
      baryDiffOneForm b (σ.vertexEmbedding (i.succAbove j)) x))

/-- Definitional formula for `whitneyCellForm`. -/
theorem whitneyCellForm_def [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) :
    whitneyCellForm K b k σ = fun x ↦ (k.factorial : ℝ) • ∑ i : Fin (k + 1),
      (-1 : ℝ) ^ (i : ℕ) • (baryCoord b (σ.vertexEmbedding i) x • wedgeOneForms (fun j : Fin k ↦
        baryDiffOneForm b (σ.vertexEmbedding (i.succAbove j)) x)) := by rfl

/-- Pointwise evaluation of `whitneyCellForm K b k σ x` on `v : Fin k → E`. -/
@[simp, grind =]
theorem whitneyCellForm_apply [Finite ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) (x : E) (v : Fin k → E) :
    whitneyCellForm K b k σ x v =
      (k.factorial : ℝ) * ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        (baryCoord b (σ.vertexEmbedding i) x * Matrix.det (Matrix.of fun j m : Fin k ↦
          (b.coord (σ.vertexEmbedding (i.succAbove j))).linear (v m))) := by
  rw [whitneyCellForm_def, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.sum_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, wedgeOneForms_apply]
  congr 2; refine congrArg Matrix.det ?_; ext j m
  exact (baryDiffOneForm_apply b (σ.vertexEmbedding (i.succAbove j)) x ![v m]).trans (by simp)

/-- Every elementary Whitney form `whitneyCellForm K b k σ` is `C^n` smooth for every `n`. -/
@[fun_prop]
theorem contDiff_whitneyCellForm [Finite ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (whitneyCellForm K b k σ) := by
  rw [whitneyCellForm_def]
  refine ContDiff.const_smul (k.factorial : ℝ) (ContDiff.sum fun i _ ↦ ?_)
  refine ContDiff.const_smul ((-1 : ℝ) ^ (i : ℕ)) ((contDiff_baryCoord b _).smul ?_)
  have hconst : (fun x ↦ wedgeOneForms (fun j : Fin k ↦
      baryDiffOneForm b (σ.vertexEmbedding (i.succAbove j)) x)) = fun _ ↦ wedgeOneForms
      (fun j : Fin k ↦ baryDiffOneForm b (σ.vertexEmbedding (i.succAbove j)) 0) :=
    funext fun x ↦ congrArg wedgeOneForms
      (funext fun j ↦ by ext w; simp only [baryDiffOneForm_apply])
  rw [hconst]; exact contDiff_const

/-- Elementary Whitney `k`-form packaged as a bundled `TauCeti.SmoothForm 𝓘(ℝ, E) E ℝ k`. -/
noncomputable def whitneyCellSmoothForm [Finite ι] [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (b : AffineBasis ι ℝ E) (k : ℕ)
    (σ : K.RealizationCell k) : SmoothForm 𝓘(ℝ, E) E ℝ k :=
  diffFormToSmoothForm
    (whitneyCellForm K b k σ) (contDiff_whitneyCellForm K b k σ)

/-- Definitional formula for `whitneyCellSmoothForm`. -/
theorem whitneyCellSmoothForm_def [Finite ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) :
    (whitneyCellSmoothForm K b k σ : RoughForm 𝓘(ℝ, E) E ℝ k) =
      fun x ↦ (whitneyCellForm K b k σ x).compContinuousLinearMap
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toContinuousLinearMap := by
  rw [whitneyCellSmoothForm, coe_diffFormToSmoothForm,
    diffFormToRoughForm_def]

/-- Pointwise evaluation of `whitneyCellSmoothForm K b k σ` at `x` and `v`. -/
@[simp, grind =]
theorem whitneyCellSmoothForm_apply [Finite ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) (x : E)
    (v : Fin k → TangentSpace 𝓘(ℝ, E) x) :
    (whitneyCellSmoothForm K b k σ).1 x v =
      whitneyCellForm K b k σ x (fun i ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v i)) := by
  rw [whitneyCellSmoothForm, coe_diffFormToSmoothForm,
    diffFormToRoughForm_apply]

/-- Linear Whitney lifting `W : C^k(K; ℝ) →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) E ℝ k`. -/
noncomputable def whitneyFormMap [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) :
    SimplicialCochain K ℝ k →ₗ[ℝ] SmoothForm 𝓘(ℝ, E) E ℝ k where
  toFun c := ∑ σ : K.RealizationCell k, c σ • whitneyCellSmoothForm K b k σ
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    smul_smul]

/-- Definitional equation for `whitneyFormMap`. -/
theorem whitneyFormMap_def [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (c : SimplicialCochain K ℝ k) :
    whitneyFormMap K b k c = ∑ σ : K.RealizationCell k, c σ • whitneyCellSmoothForm K b k σ :=
  by rfl

/-- Evaluating `whitneyFormMap K b k c` expands as the finite sum of elementary Whitney forms. -/
theorem whitneyFormMap_apply [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (c : SimplicialCochain K ℝ k) :
    whitneyFormMap K b k c = ∑ σ : K.RealizationCell k, c σ • whitneyCellSmoothForm K b k σ :=
  by rfl

/-- Evaluating `whitneyFormMap K b k` on `Pi.single σ 1` returns `whitneyCellSmoothForm K b k σ`. -/
@[simp]
theorem whitneyFormMap_single [Fintype ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) :
    whitneyFormMap K b k (Pi.single σ (1 : ℝ)) = whitneyCellSmoothForm K b k σ := by
  classical
  rw [whitneyFormMap_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτσ; simp [Pi.single_eq_of_ne hτσ]
  · intro h; exact (h (Finset.mem_univ σ)).elim

/-- Geometric `k`-simplex in `E` spanned by the ordered vertices of a `k`-cell `σ`. -/
noncomputable def cellSimplex [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) : Affine.Simplex ℝ E k :=
  ⟨b ∘ σ.vertexEmbedding, b.ind.comp_embedding σ.vertexEmbedding⟩

/-- Definitional formula for `cellSimplex`. -/
theorem cellSimplex_def [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) :
    cellSimplex b k σ = ⟨b ∘ σ.vertexEmbedding, b.ind.comp_embedding σ.vertexEmbedding⟩ := by
  rfl

/-- The `j`-th vertex of `cellSimplex b k σ` is `b (σ.vertexEmbedding j)`. -/
@[simp, grind =]
theorem cellSimplex_points [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) (j : Fin (k + 1)) :
    (cellSimplex b k σ).points j = b (σ.vertexEmbedding j) := by rfl

/-- Ambient affine parameterization `EuclideanSpace ℝ (Fin k) → E` of a `k`-cell `σ`, defined
directly via the canonical simplex chart `(cellSimplex b k σ).coordMap`. -/
noncomputable def cellAffineMap [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) : EuclideanSpace ℝ (Fin k) → E :=
  (cellSimplex b k σ).coordMap

/-- Definitional formula for `cellAffineMap`. -/
theorem cellAffineMap_def [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) :
    cellAffineMap b k σ = (cellSimplex b k σ).coordMap := by rfl

/-- Pointwise barycentric evaluation of `cellAffineMap`. -/
@[simp, grind =]
theorem cellAffineMap_apply [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) (x : EuclideanSpace ℝ (Fin k)) :
    cellAffineMap b k σ x =
      ∑ j : Fin (k + 1), Affine.Simplex.coordBarycentric x j • b (σ.vertexEmbedding j) := by
  rw [cellAffineMap_def, (cellSimplex b k σ).coordMap_eq_sum_coordBarycentric x]
  rfl

/-- Every cell affine map `cellAffineMap b k σ` is `C^n` smooth for every `n`. -/
@[fun_prop]
theorem contDiff_cellAffineMap [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cellAffineMap b k σ) := by
  rw [show cellAffineMap b k σ = fun x ↦
      ∑ j : Fin (k + 1), Affine.Simplex.coordBarycentric x j • b (σ.vertexEmbedding j) from
    funext fun x ↦ cellAffineMap_apply b k σ x]
  exact ContDiff.sum fun j _ ↦ (contDiff_coordBarycentric k j).smul contDiff_const

/-- Directional derivative of `cellAffineMap b k σ` along `e_m`. -/
@[simp, grind =]
theorem fderiv_cellAffineMap_single_one [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k)
    (x : EuclideanSpace ℝ (Fin k)) (m : Fin k) :
    fderiv ℝ (cellAffineMap b k σ) x (EuclideanSpace.single m (1 : ℝ)) =
      b (σ.vertexEmbedding m.succ) - b (σ.vertexEmbedding 0) :=
  (cellSimplex b k σ).fderiv_coordMap_single_one x m

/-- `cellAffineMap b k σ x` lies in `(cellSimplex b k σ).closedSimplex` iff `x ∈ fullSimplex k`. -/
@[grind =]
theorem cellAffineMap_mem_closedSimplex_iff [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) {x : EuclideanSpace ℝ (Fin k)} :
    cellAffineMap b k σ x ∈ (cellSimplex b k σ).closedSimplex ↔ x ∈ fullSimplex k :=
  (cellSimplex b k σ).coordMap_mem_closedSimplex_iff

/-- Smooth singular `k`-simplex in `E` realizing `σ` via `cellAffineMap b k σ`. -/
noncomputable def smoothSimplexOfCell [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) : SmoothSimplex 𝓘(ℝ, E) E k :=
  SmoothSimplex.ofContMDiff (contDiff_cellAffineMap b k σ).contMDiff

/-- Definitional equation for `smoothSimplexOfCell`. -/
theorem smoothSimplexOfCell_def [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) : smoothSimplexOfCell b k σ =
      SmoothSimplex.ofContMDiff (contDiff_cellAffineMap b k σ).contMDiff := by rfl

/-- Evaluating `smoothSimplexOfCell b k σ` on `Δ^k` agrees with `cellAffineMap b k σ`. -/
@[simp, grind =]
theorem toContinuousMap_smoothSimplexOfCell_apply [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k)
    (x : fullSimplex k) : (smoothSimplexOfCell b k σ).toContinuousMap x = cellAffineMap b k σ x.1 :=
  SmoothSimplex.toContinuousMap_ofContMDiff_apply _ x

/-- Simplicial face compatibility: `(smoothSingularSubcomplex ...).δ j` matches `σ.face j`. -/
@[simp]
theorem smoothSimplexOfCell_δ [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell (k + 1)) (j : Fin (k + 2)) :
    (dsimp% only [CategoryTheory.Subfunctor.toFunctor_obj]
      ((smoothSingularSubcomplex 𝓘(ℝ, E) E : SSet).δ j (smoothSimplexOfCell b (k + 1) σ))) =
      smoothSimplexOfCell b k (σ.face j) := by
  refine SmoothSimplex.ext fun x ↦ ?_
  rw [SmoothSimplex.toContinuousMap_δ_apply, toContinuousMap_smoothSimplexOfCell_apply,
    toContinuousMap_smoothSimplexOfCell_apply, cellAffineMap_apply, cellAffineMap_apply]
  have hwt (m : ℕ) (y : fullSimplex m) (r : Fin (m + 1)) :
      Affine.Simplex.coordBarycentric y.1 r = (fullSimplexEquivStdSimplex m y).weights r :=
    (Affine.Simplex.fullSimplexEquivStdSimplex_weights_apply y r).symm
  simp_rw [hwt]
  rw [Fin.sum_univ_succAbove _ j, fullSimplexEquivStdSimplex_simplexFace_self, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [fullSimplexEquivStdSimplex_simplexFace_succAbove,
      congrFun (σ.vertexEmbedding_face j) s]; rfl

/-- De Rham simplicial period map `SmoothForm 𝓘(ℝ, E) E ℝ k →ₗ[ℝ] SimplicialCochain K ℝ k`. -/
noncomputable def simplicialDeRhamPeriod [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) : SmoothForm 𝓘(ℝ, E) E ℝ k →ₗ[ℝ] SimplicialCochain K ℝ k where
  toFun φ σ := (smoothSimplexOfCell b k σ).integral φ.1
  map_add' φ ψ := by
    ext σ; exact (smoothSimplexOfCell b k σ).integral_add
      (φ.isSmoothForm.of_le (by simp)) (ψ.isSmoothForm.of_le (by simp))
  map_smul' r φ := by ext σ; exact (smoothSimplexOfCell b k σ).integral_smul r φ.1

/-- Definitional formula for `simplicialDeRhamPeriod`. -/
theorem simplicialDeRhamPeriod_def [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) E ℝ k) :
    simplicialDeRhamPeriod K b k φ = fun σ ↦ (smoothSimplexOfCell b k σ).integral φ.1 := by rfl

/-- Pointwise evaluation of `simplicialDeRhamPeriod` on a `k`-cell `σ`. -/
@[simp, grind =]
theorem simplicialDeRhamPeriod_apply [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) E ℝ k) (σ : K.RealizationCell k) :
    simplicialDeRhamPeriod K b k φ σ = (smoothSimplexOfCell b k σ).integral φ.1 := by rfl

end WhitneyForms

/-! ### 3. Exterior derivative and biorthogonality of Whitney forms -/

section ExteriorDerivativeAndBiorthogonality

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem wedge_oneForm_wedgeOneForms {k : ℕ}
    (α₀ : E [⋀^Fin 1]→L[ℝ] ℝ) (β : Fin k → (E [⋀^Fin 1]→L[ℝ] ℝ)) (v : Fin (k + 1) → E) :
    ContinuousAlternatingMap.wedge α₀ (wedgeOneForms β)
        (v ∘ Fin.cast (Nat.add_comm 1 k)) = wedgeOneForms (Fin.cons α₀ β) v := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
    wedgeOneForms_apply]
  simp only [Nat.factorial_one, ContinuousLinearMap.mul_apply', Nat.cast_one, one_mul,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, smul_eq_mul, Function.comp_apply]
  have hdet_sub (σ : Equiv.Perm (Fin (1 + k))) :
      wedgeOneForms β (fun j ↦ v ((σ (Fin.natAdd 1 j)).cast (Nat.add_comm 1 k))) =
        ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℝ) *
          ∏ j : Fin k, β j ![v ((σ (Fin.natAdd 1 (τ j))).cast (Nat.add_comm 1 k))] := by
    rw [wedgeOneForms_apply, ← Matrix.det_transpose (Matrix.of fun i j : Fin k ↦
      β i ![v ((σ (Fin.natAdd 1 j)).cast (Nat.add_comm 1 k))]), Matrix.det_apply']
    simp [Matrix.transpose_apply, Matrix.of_apply]
  simp_rw [hdet_sub, Finset.mul_sum]
  rw [Finset.sum_comm, ← Matrix.det_transpose (Matrix.of fun i j : Fin (k + 1) ↦
    (Fin.cons α₀ β : Fin (k + 1) → E [⋀^Fin 1]→L[ℝ] ℝ) i ![v j]), Matrix.det_apply']
  simp_rw [Matrix.transpose_apply, Matrix.of_apply]
  let emb : Fin k ↪ Fin (1 + k) :=
    ⟨Fin.natAdd 1, fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have hconst (τ : Equiv.Perm (Fin k)) :
      (∑ σ : Equiv.Perm (Fin (1 + k)), (k.factorial : ℝ)⁻¹ * ((Equiv.Perm.sign σ : ℝ) *
        (α₀ (fun j : Fin 1 ↦ v ((σ (Fin.castAdd k j)).cast (Nat.add_comm 1 k))) *
          ((Equiv.Perm.sign τ : ℝ) * ∏ j : Fin k,
            β j ![v ((σ (Fin.natAdd 1 (τ j))).cast (Nat.add_comm 1 k))])))) =
        (k.factorial : ℝ)⁻¹ * ∑ ρ : Equiv.Perm (Fin (k + 1)),
          (Equiv.Perm.sign ρ : ℝ) * ∏ i : Fin (k + 1),
            (Fin.cons α₀ β : Fin (k + 1) → E [⋀^Fin 1]→L[ℝ] ℝ) i ![v (ρ i)] := by
    rw [← Finset.mul_sum]; congr 1
    let τext : Equiv.Perm (Fin (1 + k)) := τ.viaFintypeEmbedding emb
    have hmul : (∑ σ : Equiv.Perm (Fin (1 + k)), (Equiv.Perm.sign σ : ℝ) *
        (α₀ (fun j : Fin 1 ↦ v ((σ (Fin.castAdd k j)).cast (Nat.add_comm 1 k))) *
          ((Equiv.Perm.sign τ : ℝ) * ∏ j : Fin k,
            β j ![v ((σ (Fin.natAdd 1 (τ j))).cast (Nat.add_comm 1 k))]))) =
        ∑ ρ : Equiv.Perm (Fin (1 + k)), (Equiv.Perm.sign ρ : ℝ) *
          (α₀ ![v ((ρ (Fin.castAdd k 0)).cast (Nat.add_comm 1 k))] *
            ∏ j : Fin k, β j ![v ((ρ (Fin.natAdd 1 j)).cast (Nat.add_comm 1 k))]) := by
      refine Fintype.sum_equiv (Equiv.mulRight τext) _ _ fun σ ↦ ?_
      have hsign : (Equiv.Perm.sign (σ * τext) : ℝ) =
          (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.viaFintypeEmbedding_sign]; push_cast; rfl
      have h0 : (σ * τext) (Fin.castAdd k 0) = σ (Fin.castAdd k 0) := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb (by
          rintro ⟨j, hj⟩; have hv : (1 : ℕ) + j = 0 := congrArg Fin.val hj; omega)]
      have harg : (fun j : Fin 1 ↦ v ((σ (Fin.castAdd k j)).cast (Nat.add_comm 1 k))) =
          ![v ((σ (Fin.castAdd k 0)).cast (Nat.add_comm 1 k))] := by ext j; fin_cases j; rfl
      have hprod : ∏ j : Fin k, β j ![v (((σ * τext) (Fin.natAdd 1 j)).cast (Nat.add_comm 1 k))] =
          ∏ j : Fin k, β j ![v ((σ (Fin.natAdd 1 (τ j))).cast (Nat.add_comm 1 k))] :=
        Finset.prod_congr rfl fun j _ ↦ by
          have htau : τext (Fin.natAdd 1 j) = Fin.natAdd 1 (τ j) :=
            Equiv.Perm.viaFintypeEmbedding_apply_image τ emb j
          rw [Equiv.Perm.mul_apply, htau]
      simp only [Equiv.coe_mulRight]; rw [hsign, h0, harg, hprod]; ring
    rw [hmul]; refine Fintype.sum_equiv ((finCongr (Nat.add_comm 1 k)).permCongr) _ _ fun ρ ↦ ?_
    simp only [Equiv.permCongr_apply, Equiv.Perm.sign_permCongr, Fin.prod_univ_succ]
    have h0 : (finCongr (Nat.add_comm 1 k)).symm 0 = Fin.castAdd k 0 := Fin.ext rfl
    simp only [h0, show ∀ j : Fin k, (finCongr (Nat.add_comm 1 k)).symm j.succ = Fin.natAdd 1 j
      from fun j ↦ Fin.ext (by simp [Nat.add_comm]), finCongr_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Finset.sum_congr rfl fun τ _ ↦ hconst τ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (k.factorial : ℝ) ≠ 0), one_mul]

private theorem wedgeOneForms_cons_succAbove {k : ℕ}
    (α : Fin (k + 1) → (E [⋀^Fin 1]→L[ℝ] ℝ)) (i : Fin (k + 1)) :
    wedgeOneForms (Fin.cons (α i) (fun j : Fin k ↦ α (i.succAbove j))) =
      (-1 : ℝ) ^ (i : ℕ) • wedgeOneForms α := by
  have hfun : Fin.cons (α i) (fun j : Fin k ↦ α (i.succAbove j)) = α ∘ i.cycleRange.symm :=
    Fin.cons_removeNth_eq_comp_cycleRange_symm α i
  rw [hfun, wedgeOneForms_comp_perm α i.cycleRange.symm, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  simp

private theorem extDeriv_finsetSum {α : Type*} {m : ℕ} (s : Finset α)
    (f : α → E → E [⋀^Fin m]→L[ℝ] ℝ) (x : E) (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    extDeriv (∑ a ∈ s, f a) x = ∑ a ∈ s, extDeriv (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext v; rw [Finset.sum_empty, Finset.sum_empty]
    change (extDeriv (fun _ ↦ (0 : E [⋀^Fin m]→L[ℝ] ℝ)) x) v = (0 : E [⋀^Fin (m + 1)]→L[ℝ] ℝ) v
    rw [extDeriv_apply (differentiableAt_const (0 : E [⋀^Fin m]→L[ℝ] ℝ))]; simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := DifferentiableAt.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [extDeriv_add ha hs, ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- Exterior derivative of `whitneyCellForm`: `dW_σ(x) = (k + 1)! • dλ_{σ(0)} ∧ ⋯ ∧ dλ_{σ(k)}`. -/
theorem extDeriv_whitneyCellForm [Finite ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) (x : E) :
    extDeriv (whitneyCellForm K b k σ) x = ((k + 1).factorial : ℝ) • wedgeOneForms
      (fun j : Fin (k + 1) ↦ baryDiffOneForm b (σ.vertexEmbedding j) x) := by
  let dlam : ι → (E [⋀^Fin 1]→L[ℝ] ℝ) := fun v ↦ baryDiffOneForm b v 0
  have hdlam : ∀ v y, baryDiffOneForm b v y = dlam v := fun v y ↦ by
    ext w; simp only [dlam, baryDiffOneForm_apply]
  let term : Fin (k + 1) → E → E [⋀^Fin k]→L[ℝ] ℝ := fun i y ↦
    (-1 : ℝ) ^ (i : ℕ) • (baryCoord b (σ.vertexEmbedding i) y •
      wedgeOneForms (fun j : Fin k ↦ dlam (σ.vertexEmbedding (i.succAbove j))))
  have hterm_diff (i : Fin (k + 1)) : DifferentiableAt ℝ (term i) x :=
    ((differentiable_baryCoord b (σ.vertexEmbedding i) x).smul_const
      (wedgeOneForms fun j : Fin k ↦ dlam (σ.vertexEmbedding (i.succAbove j)))).const_smul
      ((-1 : ℝ) ^ (i : ℕ))
  have hw : whitneyCellForm K b k σ = (k.factorial : ℝ) • ∑ i : Fin (k + 1), term i := by
    ext y v; rw [whitneyCellForm_def]
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.sum_apply,
      ContinuousAlternatingMap.sum_apply, term]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hdlam]
  ext v; rw [hw, extDeriv_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    extDeriv_finsetSum Finset.univ term x (fun i _ ↦ hterm_diff i),
    ContinuousAlternatingMap.sum_apply]
  have hterm_val (i : Fin (k + 1)) : extDeriv (term i) x v =
      wedgeOneForms (fun j : Fin (k + 1) ↦ dlam (σ.vertexEmbedding j)) v := by
    have hsm : term i = fun y ↦ ((-1 : ℝ) ^ (i : ℕ) * baryCoord b (σ.vertexEmbedding i) y) •
        wedgeOneForms (fun j : Fin k ↦ dlam (σ.vertexEmbedding (i.succAbove j))) := by
      ext y w; simp [term, mul_smul]
    rw [hsm, extDeriv_smul_const_form
      ((differentiable_baryCoord b (σ.vertexEmbedding i) x).const_mul _)]
    have hpre : extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        ((-1 : ℝ) ^ (i : ℕ) * baryCoord b (σ.vertexEmbedding i) y)) x =
        (-1 : ℝ) ^ (i : ℕ) • dlam (σ.vertexEmbedding i) := by
      ext w; rw [extDeriv_constOfIsEmpty, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        ((differentiable_baryCoord b (σ.vertexEmbedding i) x).hasFDerivAt.const_mul _).fderiv]
      simp only [smul_apply, smul_eq_mul, ← hdlam (σ.vertexEmbedding i) x, baryDiffOneForm_def]
      rw [extDeriv_constOfIsEmpty, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rw [hpre, ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, wedge_oneForm_wedgeOneForms,
      wedgeOneForms_cons_succAbove (fun r ↦ dlam (σ.vertexEmbedding r)) i,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow]; norm_num
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc, Nat.factorial_succ]
  push_cast
  rw [show (fun j : Fin (k + 1) ↦ baryDiffOneForm b (σ.vertexEmbedding j) x) =
      fun j ↦ dlam (σ.vertexEmbedding j) from funext fun j ↦ hdlam _ x]
  ring

/-- Exterior derivative of the bundled `whitneyCellSmoothForm K b k σ`. -/
theorem mextDerivₗ_whitneyCellSmoothForm [Finite ι] [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k)
    (x : E) (v : Fin (k + 1) → TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) k (whitneyCellSmoothForm K b k σ)).1 x v = ((k + 1).factorial : ℝ) *
      wedgeOneForms (fun j : Fin (k + 1) ↦ baryDiffOneForm b (σ.vertexEmbedding j) x)
        (fun m ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v m)) := by
  have h := smoothFormToDiffForm_mextDerivₗ
    (whitneyCellSmoothForm K b k σ)
  have hv := DFunLike.congr_fun (congrFun h x)
    (fun m ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) x (v m))
  have hsm : smoothFormToDiffForm
      (whitneyCellSmoothForm K b k σ) = whitneyCellForm K b k σ :=
    smoothFormToDiffForm_diffFormToSmoothForm _ _
  rw [hsm, extDeriv_whitneyCellForm] at hv
  simpa [smoothFormToDiffForm_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] using hv

private theorem det_baryEdge_succAbove (k : ℕ) (i : Fin (k + 1)) :
    Matrix.det (Matrix.of fun j m : Fin k ↦ (if i.succAbove j = m.succ then (1 : ℝ) else 0) -
      (if i.succAbove j = 0 then 1 else 0)) = (-1 : ℝ) ^ (i : ℕ) := by
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a c ↦ Fin.cases (if a = i then (1 : ℝ) else 0)
      (fun m ↦ (if a = m.succ then (1 : ℝ) else 0) - (if a = 0 then 1 else 0)) c
  have hdetB_exp : B.det = (-1 : ℝ) ^ (i : ℕ) * Matrix.det (Matrix.of fun j m : Fin k ↦
      (if i.succAbove j = m.succ then (1 : ℝ) else 0) -
        (if i.succAbove j = 0 then 1 else 0)) := by
    rw [Matrix.det_succ_column_zero, Finset.sum_eq_single i]
    · have hsub : B.submatrix i.succAbove Fin.succ = Matrix.of fun j m : Fin k ↦
          (if i.succAbove j = m.succ then (1 : ℝ) else 0) -
            (if i.succAbove j = 0 then 1 else 0) := by ext j m; simp [B]
      rw [hsub]; simp [B]
    · intro a _ hai; simp [B, hai]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun a c ↦ if a = 0 then 1 else if a = c then 1 else 0
  have hU_upper : U.IsUpperTriangular := fun a c hca ↦ by
    have ha0 : a ≠ 0 := fun h0 ↦ by subst h0; exact (Fin.not_lt_zero c) hca
    simp [U, ha0, ne_of_gt (by simpa using hca)]
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    exact Finset.prod_eq_one fun a _ ↦ by by_cases ha : a = 0 <;> simp [U, ha]
  have hUB_succ (r m : Fin k) : (U * B) r.succ m.succ = if r = m then 1 else 0 := by
    have har : (r.succ : Fin (k + 1)) ≠ 0 := Fin.succ_ne_zero r
    simp only [Matrix.mul_apply, U, B, Matrix.of_apply, har, ite_false, Fin.cases_succ]
    rw [Finset.sum_eq_single r.succ]
    · by_cases hrm : r = m <;> simp [hrm]
    · intro b _ hbr; simp [Ne.symm hbr]
    · intro hr; exact (hr (Finset.mem_univ _)).elim
  have hUB_lower : (U * B).IsLowerTriangular := fun a c hca ↦ by
    cases a using Fin.cases with
    | zero => cases c using Fin.cases with
      | zero => exact (lt_irrefl 0 hca).elim
      | succ m =>
        simp only [Matrix.mul_apply, U, B, Matrix.of_apply, ite_true, one_mul, Fin.cases_succ,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]; ring
    | succ r => cases c using Fin.cases with
      | zero => exact (Fin.not_lt_zero r.succ hca).elim
      | succ m =>
        rw [hUB_succ, ite_eq_right_iff.mpr fun h ↦ by subst h; exact (lt_irrefl _ hca).elim]
  have hdetUB : (U * B).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (U * B) hUB_lower]
    exact Finset.prod_eq_one fun a _ ↦ by cases a using Fin.cases with
      | zero => simp [Matrix.mul_apply, U, B]
      | succ r => simp [hUB_succ]
  have hdetB : B.det = 1 := by rw [Matrix.det_mul, hdetU, one_mul] at hdetUB; exact hdetUB
  have hmul := congrArg ((-1 : ℝ) ^ (i : ℕ) * ·) hdetB_exp
  rw [hdetB, mul_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  exact hmul.symm

private theorem coord_cellAffineMap [Finite ι] [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (τ : K.RealizationCell k) (v : ι)
    (x : EuclideanSpace ℝ (Fin k)) : baryCoord b v (cellAffineMap b k τ x) =
      ∑ r : Fin (k + 1),
        Affine.Simplex.coordBarycentric x r * (if v = τ.vertexEmbedding r then 1 else 0) := by
  let _ := Fintype.ofFinite ι
  let w : ι → ℝ := fun u ↦ ∑ r : Fin (k + 1),
    if τ.vertexEmbedding r = u then Affine.Simplex.coordBarycentric x r else 0
  have hw_sum : ∑ u : ι, w u = 1 := by
    simp only [w]; rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Affine.Simplex.sum_coordBarycentric x
  have hcomb : cellAffineMap b k τ x = (Finset.univ : Finset ι).affineCombination ℝ b w := by
    rw [Finset.univ.affineCombination_eq_linear_combination _ _ hw_sum, cellAffineMap_apply]
    simp only [w, Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; simp [Finset.sum_ite_eq, Finset.mem_univ]
  rw [baryCoord_apply, hcomb, b.coord_apply_combination_of_mem (Finset.mem_univ v) hw_sum]
  simp only [w]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : v = τ.vertexEmbedding r <;> simp [h, eq_comm]

private theorem coord_linear_sub_edge [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    (b : AffineBasis ι ℝ E) (k : ℕ) (τ : K.RealizationCell k) (v : ι) (m : Fin k) :
    (b.coord v).linear (b (τ.vertexEmbedding m.succ) - b (τ.vertexEmbedding 0)) =
      (if v = τ.vertexEmbedding m.succ then (1 : ℝ) else 0) -
        (if v = τ.vertexEmbedding 0 then 1 else 0) := by
  have hm := (b.coord v).map_vadd (b (τ.vertexEmbedding 0))
    (b (τ.vertexEmbedding m.succ) - b (τ.vertexEmbedding 0))
  rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at hm
  rw [(by linarith : (b.coord v).linear (b (τ.vertexEmbedding m.succ) - b (τ.vertexEmbedding 0)) =
    b.coord v (b (τ.vertexEmbedding m.succ)) - b.coord v (b (τ.vertexEmbedding 0))),
    b.coord_apply, b.coord_apply]

private theorem exists_vertex_notMem_of_ne [LinearOrder ι] {m : ℕ}
    {K : AbstractSimplicialComplex ι} {ρ τ : K.RealizationCell m} (hρτ : ρ ≠ τ) :
    ∃ i₀ : Fin (m + 1), ∀ r : Fin (m + 1), ρ.vertexEmbedding i₀ ≠ τ.vertexEmbedding r := by
  by_contra hall; push Not at hall
  have hsub : ρ.1.1 ⊆ τ.1.1 := fun w hw ↦ by
    rw [← ρ.image_vertexEmbedding, Finset.mem_image] at hw
    obtain ⟨i₀, -, rfl⟩ := hw; obtain ⟨r, hr⟩ := hall i₀; exact hr ▸ τ.vertexEmbedding_mem r
  exact hρτ (AbstractSimplicialComplex.RealizationCell.ext
    (Finset.eq_of_subset_of_card_le hsub (by rw [ρ.2, τ.2])))

/-- Evaluating `whitneyCellForm K b k σ` on the edge frame of `τ` gives `k!` or `0`. -/
theorem whitneyCellForm_eval_cell [Finite ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ τ : K.RealizationCell k) (x : EuclideanSpace ℝ (Fin k)) :
    whitneyCellForm K b k σ (cellAffineMap b k τ x)
        (fun m : Fin k ↦ b (τ.vertexEmbedding m.succ) - b (τ.vertexEmbedding 0)) =
      if σ = τ then (k.factorial : ℝ) else 0 := by
  rw [whitneyCellForm_apply]; by_cases hστ : σ = τ
  · subst hστ; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hcoord (i : Fin (k + 1)) :
        baryCoord b (σ.vertexEmbedding i) (cellAffineMap b k σ x) =
          Affine.Simplex.coordBarycentric x i := by
      rw [coord_cellAffineMap, Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [σ.vertexEmbedding.injective.eq_iff, hri.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have hdet (i : Fin (k + 1)) : Matrix.det (Matrix.of fun j m : Fin k ↦
        (b.coord (σ.vertexEmbedding (i.succAbove j))).linear
          (b (σ.vertexEmbedding m.succ) - b (σ.vertexEmbedding 0))) = (-1 : ℝ) ^ (i : ℕ) := by
      have hmat : (Matrix.of fun j m : Fin k ↦
          (b.coord (σ.vertexEmbedding (i.succAbove j))).linear
            (b (σ.vertexEmbedding m.succ) - b (σ.vertexEmbedding 0))) =
          Matrix.of fun j m : Fin k ↦ (if i.succAbove j = m.succ then (1 : ℝ) else 0) -
            (if i.succAbove j = 0 then 1 else 0) := by
        ext j m; rw [Matrix.of_apply, Matrix.of_apply, coord_linear_sub_edge]
        simp [σ.vertexEmbedding.injective.eq_iff]
      rw [hmat, det_baryEdge_succAbove]
    simp_rw [hcoord, hdet]
    have hterm (i : Fin (k + 1)) : (-1 : ℝ) ^ (i : ℕ) *
        (Affine.Simplex.coordBarycentric x i * (-1 : ℝ) ^ (i : ℕ)) =
        Affine.Simplex.coordBarycentric x i := by
      rw [← mul_assoc, mul_comm ((-1 : ℝ) ^ (i : ℕ)), mul_assoc, ← mul_pow]; norm_num
    simp_rw [hterm, Affine.Simplex.sum_coordBarycentric, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hστ h).elim)]
    obtain ⟨i₀, hnot_eq⟩ := exists_vertex_notMem_of_ne hστ
    have hzero (i : Fin (k + 1)) :
        baryCoord b (σ.vertexEmbedding i) (cellAffineMap b k τ x) *
          Matrix.det (Matrix.of fun j m : Fin k ↦
            (b.coord (σ.vertexEmbedding (i.succAbove j))).linear
              (b (τ.vertexEmbedding m.succ) - b (τ.vertexEmbedding 0))) = 0 := by
      by_cases hii₀ : i = i₀
      · subst hii₀; rw [coord_cellAffineMap, Finset.sum_eq_zero (fun r _ ↦ by simp [hnot_eq r]),
          zero_mul]
      · obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq (Ne.symm hii₀)
        refine mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_row_eq_zero j₀ fun m ↦ ?_)
        rw [Matrix.of_apply, hj₀, coord_linear_sub_edge]; simp [hnot_eq m.succ, hnot_eq 0]
    simp_rw [hzero, mul_zero, Finset.sum_const_zero, mul_zero]

/-- **Biorthogonality of Whitney forms and simplicial cells**: `∫_τ W_σ = δ_{σ,τ}`. -/
theorem whitneyCellForm_integral_eq [Finite ι] [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (σ τ : K.RealizationCell k) :
    (smoothSimplexOfCell b k τ).integral (whitneyCellSmoothForm K b k σ).1 =
      if σ = τ then 1 else 0 := by
  rw [smoothSimplexOfCell_def, SmoothSimplex.integral_ofContMDiff]
  have hintegrand (x : EuclideanSpace ℝ (Fin k)) :
      mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (cellAffineMap b k τ)
          (whitneyCellSmoothForm K b k σ).1 x (fun m ↦ EuclideanSpace.single m (1 : ℝ)) =
        if σ = τ then (k.factorial : ℝ) else 0 := by
    have hp := SmoothForm.mpullback_apply (cellAffineMap b k τ)
      (contDiff_cellAffineMap b k τ).contMDiff (whitneyCellSmoothForm K b k σ) x
      (fun m ↦ EuclideanSpace.single m (1 : ℝ))
    rw [SmoothForm.coe_mpullback] at hp; rw [hp, whitneyCellSmoothForm_apply]
    have hvec : (fun m : Fin k ↦ NormedSpace.fromTangentSpace (𝕜 := ℝ) (cellAffineMap b k τ x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E) (cellAffineMap b k τ) x
          (EuclideanSpace.single m (1 : ℝ)))) =
        fun m : Fin k ↦ b (τ.vertexEmbedding m.succ) - b (τ.vertexEmbedding 0) := by
      ext m; rw [mfderiv_eq_fderiv]; simp only [NormedSpace.fromTangentSpace_apply]
      exact fderiv_cellAffineMap_single_one b k τ x m
    rw [hvec, whitneyCellForm_eval_cell]
  simp_rw [hintegrand, setIntegral_const, smul_eq_mul, volume_real_fullSimplex]
  split_ifs with h
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · exact mul_zero _

end ExteriorDerivativeAndBiorthogonality

/-! ### 4. Stokes intertwining, coboundary commutation, and de Rham cochain isomorphism -/

section DeRhamCochainIntertwining

variable {ι : Type*} [LinearOrder ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Stokes intertwining**: `P_{k+1} ∘ d = δ_k ∘ P_k`. -/
theorem simplicialDeRhamPeriod_mextDeriv (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (φ : SmoothForm 𝓘(ℝ, E) E ℝ k) :
    simplicialDeRhamPeriod K b (k + 1) (mextDerivₗ 𝓘(ℝ, E) k φ) =
      PaperLib.AbstractSimplicialComplex.extDeriv K ℝ k (simplicialDeRhamPeriod K b k φ) := by
  ext σ; rw [simplicialDeRhamPeriod_apply, SmoothSimplex.integral_mextDerivₗ,
    PaperLib.AbstractSimplicialComplex.extDeriv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smoothSimplexOfCell_δ, simplicialDeRhamPeriod_apply]

private theorem smoothFormToDiffForm_injective {m : ℕ} : Function.Injective
    (smoothFormToDiffForm (V := E) (k := m)) :=
  fun _ _ h ↦ Subtype.ext (by
    rw [smoothFormToDiffForm_def,
      smoothFormToDiffForm_def] at h
    simpa using congrArg diffFormToRoughForm h)

private theorem smoothFormToDiffForm_whitneyCellSmoothForm [Finite ι]
    (K : AbstractSimplicialComplex ι) (b : AffineBasis ι ℝ E) (k : ℕ) (σ : K.RealizationCell k) :
    smoothFormToDiffForm (whitneyCellSmoothForm K b k σ) =
      whitneyCellForm K b k σ :=
  smoothFormToDiffForm_diffFormToSmoothForm _ _

private theorem smoothFormToDiffForm_sum {α : Type*} {m : ℕ} (s : Finset α)
    (g : α → SmoothForm 𝓘(ℝ, E) E ℝ m) :
    smoothFormToDiffForm (∑ i ∈ s, g i) =
      ∑ i ∈ s, smoothFormToDiffForm (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has,
      smoothFormToDiffForm_add, ih]

private def topCellOfCell {K : AbstractSimplicialComplex ι} {k : ℕ} (σ : K.RealizationCell k) :
    (⊤ : AbstractSimplicialComplex ι).RealizationCell k :=
  ⟨⟨σ.1.1, (AbstractSimplicialComplex.mem_top_iff).mpr (Finset.card_pos.mp (by rw [σ.2]; omega))⟩,
    σ.2⟩

private theorem topCellOfCell_vertexEmbedding {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : K.RealizationCell k) : ⇑(topCellOfCell σ).vertexEmbedding = ⇑σ.vertexEmbedding := by
  refine (StrictMono.range_inj_of_wellFoundedLT (topCellOfCell σ).strictMono_vertexEmbedding
    σ.strictMono_vertexEmbedding).mp ?_
  ext v
  have hm {α : AbstractSimplicialComplex ι} (τ : α.RealizationCell k) :
      v ∈ Set.range τ.vertexEmbedding ↔ v ∈ τ.1.1 := by
    rw [← τ.image_vertexEmbedding, Finset.mem_image]; simp
  rw [hm, hm]; rfl

omit [LinearOrder ι] in
private theorem topCellOfCell_injective {K : AbstractSimplicialComplex ι} {k : ℕ} :
    Function.Injective (topCellOfCell (K := K) (k := k)) := fun _ _ h ↦
  AbstractSimplicialComplex.RealizationCell.ext (congrArg (fun τ ↦ τ.1.1) h)

private theorem topCellOfCell_face {K : AbstractSimplicialComplex ι} {k : ℕ}
    (σ : K.RealizationCell (k + 1)) (j : Fin (k + 2)) :
    (topCellOfCell σ).face j = topCellOfCell (σ.face j) := by
  apply AbstractSimplicialComplex.RealizationCell.ext
  change ((topCellOfCell σ).face j).1.1 = (σ.face j).1.1
  rw [AbstractSimplicialComplex.RealizationCell.face_val,
    AbstractSimplicialComplex.RealizationCell.face_val,
    congrFun (topCellOfCell_vertexEmbedding σ) j]; rfl

private noncomputable def topCellAdjoin {k : ℕ}
    (σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k) (v : ι) (hv : v ∉ σ.1.1) :
    (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) :=
  ⟨⟨insert v σ.1.1, (AbstractSimplicialComplex.mem_top_iff).mpr (Finset.insert_nonempty v σ.1.1)⟩,
    by rw [Finset.card_insert_of_notMem hv, σ.2]⟩

private theorem topCellAdjoin_face {k : ℕ}
    (σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k) (v : ι) (hv : v ∉ σ.1.1) :
    ∃ j : Fin (k + 2),
      (topCellAdjoin σ v hv).vertexEmbedding j = v ∧ (topCellAdjoin σ v hv).face j = σ := by
  have hv_mem : v ∈ (topCellAdjoin σ v hv).1.1 := Finset.mem_insert_self v σ.1.1
  rw [← (topCellAdjoin σ v hv).image_vertexEmbedding, Finset.mem_image] at hv_mem
  obtain ⟨j, -, hj⟩ := hv_mem
  refine ⟨j, hj, AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  rw [AbstractSimplicialComplex.RealizationCell.face_val, hj]; exact Finset.erase_insert hv

private theorem neg_one_pow_succAbove_predAbove (k : ℕ) (j : Fin (k + 2)) (r : Fin (k + 1)) :
    (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ ((j.succAbove r : Fin (k + 2)) : ℕ) *
        (-1 : ℝ) ^ ((r.predAbove j : Fin (k + 1)) : ℕ) = - (-1 : ℝ) ^ (r : ℕ) := by
  rcases Fin.lt_or_le r.castSucc j with hlt | hle
  · have hj_pos : 1 ≤ (j : ℕ) := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc,
      Fin.predAbove_of_castSucc_lt _ _ hlt, Fin.val_pred, ← pow_add, ← pow_add,
      show (j : ℕ) + (r : ℕ) + ((j : ℕ) - 1) = 2 * ((j : ℕ) - 1) + (r + 1) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]; ring
  · rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ, Fin.predAbove_of_le_castSucc _ _ hle,
      Fin.coe_castPred, ← pow_add, ← pow_add,
      show (j : ℕ) + ((r : ℕ) + 1) + (j : ℕ) = 2 * (j : ℕ) + (r + 1) by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]; ring

private theorem wedgeOneForms_linear_update {m : ℕ} (α : Fin m → (E [⋀^Fin 1]→L[ℝ] ℝ))
    (r : Fin m) (s : Finset ι) (g : ι → (E [⋀^Fin 1]→L[ℝ] ℝ)) :
    ∑ v ∈ s, wedgeOneForms (Function.update α r (g v)) =
      wedgeOneForms (Function.update α r (∑ v ∈ s, g v)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; ext w
    rw [ContinuousAlternatingMap.coe_zero, Pi.zero_apply, wedgeOneForms_apply]
    symm; exact Matrix.det_eq_zero_of_row_eq_zero r fun j ↦ by simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ih]; ext w
    rw [ContinuousAlternatingMap.add_apply, wedgeOneForms_apply, wedgeOneForms_apply,
      wedgeOneForms_apply]
    let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j : Fin m ↦ α i ![w j]
    have hrow (β : E [⋀^Fin 1]→L[ℝ] ℝ) : (Matrix.of fun i j : Fin m ↦
        (Function.update α r β) i ![w j]) = M.updateRow r (fun j ↦ β ![w j]) := by
      ext i j; by_cases hir : i = r <;> simp [M, hir]
    rw [hrow (g a), hrow (∑ v ∈ s, g v), hrow (g a + ∑ v ∈ s, g v),
      show (fun j : Fin m ↦ (g a + ∑ v ∈ s, g v) ![w j]) =
        (fun j ↦ g a ![w j]) + (fun j ↦ (∑ v ∈ s, g v) ![w j]) from funext fun _ ↦ rfl,
      Matrix.det_updateRow_add]

private theorem wedgeOneForms_update_neg_sum {k : ℕ}
    (f : Fin (k + 1) → (E [⋀^Fin 1]→L[ℝ] ℝ)) (r : Fin (k + 1)) :
    wedgeOneForms (Function.update f r (- ∑ s : Fin (k + 1), f s)) = - wedgeOneForms f := by
  ext w; rw [ContinuousAlternatingMap.neg_apply, wedgeOneForms_apply, wedgeOneForms_apply]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun i j ↦ f i ![w j]
  have hrow : (Matrix.of fun i j : Fin (k + 1) ↦
      (Function.update f r (- ∑ s : Fin (k + 1), f s)) i ![w j]) =
      M.updateRow r ((-1 : ℝ) • ∑ s : Fin (k + 1), (1 : ℝ) • M s) := by
    ext i j; by_cases hir : i = r
    · subst hir
      simp only [Matrix.of_apply, Function.update_self, ContinuousAlternatingMap.neg_apply,
        ContinuousAlternatingMap.sum_apply, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul,
        neg_one_mul, neg_inj]
      rw [Finset.sum_apply (g := fun s ↦ (1 : ℝ) • M s)]; simp [M]
    · simp [M, hir]
  rw [hrow, Matrix.det_updateRow_smul, Matrix.det_updateRow_sum]; simp [M]

private theorem whitney_top_face_sum_eq {k : ℕ} (b : AffineBasis ι ℝ E)
    (σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k)
    (τ : (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1))
    (j : Fin (k + 2)) (hj : τ.face j = σ) (x : E) :
    (∑ i : Fin (k + 2), (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) • (baryCoord b (τ.vertexEmbedding i) x •
      wedgeOneForms (fun m : Fin (k +
        1) ↦ baryDiffOneForm b (τ.vertexEmbedding (i.succAbove m)) x))) =
      baryCoord b (τ.vertexEmbedding j) x • wedgeOneForms (fun m : Fin (k + 1) ↦
        baryDiffOneForm b (σ.vertexEmbedding m) x) -
      ∑ r : Fin (k + 1), baryCoord b (σ.vertexEmbedding r) x • wedgeOneForms (Function.update
        (fun m : Fin (k + 1) ↦ baryDiffOneForm b (σ.vertexEmbedding m) x) r
        (baryDiffOneForm b (τ.vertexEmbedding j) x)) := by
  let dlam : ι → (E [⋀^Fin 1]→L[ℝ] ℝ) := fun u ↦ baryDiffOneForm b u x
  change (∑ i : Fin (k + 2), (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) •
    (baryCoord b (τ.vertexEmbedding i) x •
      wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (τ.vertexEmbedding (i.succAbove m))))) = _
  have hσ_emb (r : Fin (k + 1)) : σ.vertexEmbedding r = τ.vertexEmbedding (j.succAbove r) := by
    rw [← hj, congrFun (τ.vertexEmbedding_face j) r]; rfl
  rw [Fin.sum_univ_succAbove _ j]
  have hdiag : (-1 : ℝ) ^ ((j : ℕ) + (j : ℕ)) • (baryCoord b (τ.vertexEmbedding j) x •
      wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (τ.vertexEmbedding (j.succAbove m)))) =
      baryCoord b (τ.vertexEmbedding j) x •
        wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (σ.vertexEmbedding m)) := by
    have hpow : (-1 : ℝ) ^ ((j : ℕ) + (j : ℕ)) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp_rw [hpow, one_smul, hσ_emb]
  rw [hdiag, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  let i := j.succAbove r; let q := r.predAbove j
  have hq_v : τ.vertexEmbedding (i.succAbove q) = τ.vertexEmbedding j := by
    rw [Fin.succAbove_succAbove_predAbove]
  have hq_face (m : Fin k) :
      τ.vertexEmbedding (i.succAbove (q.succAbove m)) = σ.vertexEmbedding (r.succAbove m) := by
    rw [Fin.succAbove_succAbove_succAbove_predAbove, hσ_emb]
  let rhsTup := Function.update
    (fun m : Fin (k + 1) ↦ dlam (σ.vertexEmbedding m)) r (dlam (τ.vertexEmbedding j))
  let tailT : Fin k → E [⋀^Fin 1]→L[ℝ] ℝ := fun m ↦ dlam (σ.vertexEmbedding (r.succAbove m))
  have hconsL : Fin.cons (α := fun _ ↦ E [⋀^Fin 1]→L[ℝ] ℝ)
      (dlam (τ.vertexEmbedding (i.succAbove q)))
      (fun m ↦ dlam (τ.vertexEmbedding (i.succAbove (q.succAbove m)))) =
      Fin.cons (α := fun _ ↦ E [⋀^Fin 1]→L[ℝ] ℝ) (dlam (τ.vertexEmbedding j)) tailT := by
    funext m; cases m using Fin.cases <;> simp [tailT, hq_v, hq_face]
  have hconsR : Fin.cons (α := fun _ ↦ E [⋀^Fin 1]→L[ℝ] ℝ) (rhsTup r)
      (fun m ↦ rhsTup (r.succAbove m)) =
      Fin.cons (α := fun _ ↦ E [⋀^Fin 1]→L[ℝ] ℝ) (dlam (τ.vertexEmbedding j)) tailT := by
    funext m; cases m using Fin.cases <;> simp [tailT, rhsTup, Fin.succAbove_ne]
  have h1 : (-1 : ℝ) ^ (q : ℕ) • wedgeOneForms (fun m ↦ dlam (τ.vertexEmbedding (i.succAbove m))) =
      (-1 : ℝ) ^ (r : ℕ) • wedgeOneForms rhsTup := by
    rw [← wedgeOneForms_cons_succAbove _ q, hconsL, ← hconsR, wedgeOneForms_cons_succAbove]
  have hw_eq : wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (τ.vertexEmbedding (i.succAbove m))) =
      ((-1 : ℝ) ^ (q : ℕ) * (-1 : ℝ) ^ (r : ℕ)) • wedgeOneForms rhsTup := by
    simpa [smul_smul, ← mul_pow] using congrArg ((-1 : ℝ) ^ (q : ℕ) • ·) h1
  have hr2 : (-1 : ℝ) ^ (r : ℕ) * (-1 : ℝ) ^ (r : ℕ) = 1 := by rw [← mul_pow]; norm_num
  have hs : (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) * ((-1 : ℝ) ^ (q : ℕ) * (-1 : ℝ) ^ (r : ℕ)) = -1 := by
    rw [pow_add]
    linear_combination ((-1 : ℝ) ^ (r : ℕ)) * neg_one_pow_succAbove_predAbove k j r - hr2
  rw [hw_eq, ← hσ_emb r, smul_comm (baryCoord b (σ.vertexEmbedding r) x), smul_smul, hs]
  exact neg_one_smul ℝ (baryCoord b (σ.vertexEmbedding r) x • wedgeOneForms rhsTup)

private theorem mpullback_whitneyCellSmoothForm_eq_zero_of_ne [Finite ι]
    (K : AbstractSimplicialComplex ι) (b : AffineBasis ι ℝ E) (m : ℕ)
    {ρ τ : K.RealizationCell m} (hρτ : ρ ≠ τ) :
    SmoothForm.mpullback (cellAffineMap b m τ) (contDiff_cellAffineMap b m τ).contMDiff
      (whitneyCellSmoothForm K b m ρ) = 0 := by
  apply SmoothBundleForm.ext; intro x v
  rw [SmoothForm.mpullback_apply, whitneyCellSmoothForm_apply, whitneyCellForm_apply]
  obtain ⟨i₀, hnot_eq⟩ := exists_vertex_notMem_of_ne hρτ
  have hlin_zero (u : EuclideanSpace ℝ (Fin m)) :
      (b.coord (ρ.vertexEmbedding i₀)).linear (fderiv ℝ (cellAffineMap b m τ) x u) = 0 := by
    rw [cellAffineMap_def, ((cellSimplex b m τ).hasFDerivAt_coordMap x).fderiv,
      LinearMap.coe_toContinuousLinearMap', Affine.Simplex.coordLinear_apply, map_sum]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [cellSimplex_points, cellSimplex_points, map_smul, coord_linear_sub_edge]
      simp [hnot_eq q.succ, hnot_eq 0]
  have hterm_zero (i : Fin (m + 1)) : baryCoord b (ρ.vertexEmbedding i) (cellAffineMap b m τ x) *
      Matrix.det (Matrix.of fun j q : Fin m ↦ (b.coord (ρ.vertexEmbedding (i.succAbove j))).linear
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (cellAffineMap b m τ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (cellAffineMap b m τ) x (v q)))) = 0 := by
    by_cases hii₀ : i = i₀
    · subst hii₀; rw [coord_cellAffineMap, Finset.sum_eq_zero fun r _ ↦ by simp [hnot_eq r],
      zero_mul]
    · obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq (Ne.symm hii₀)
      refine mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_row_eq_zero j₀ fun q ↦ ?_)
      rw [Matrix.of_apply, hj₀, mfderiv_eq_fderiv]; simp only [NormedSpace.fromTangentSpace_apply]
      exact hlin_zero _
  simp_rw [hterm_zero, mul_zero, Finset.sum_const_zero, mul_zero]; rfl

section FiniteCochains

variable [Fintype ι]

/-- **Right inverse / projection law**: `P_k (W_k c) = c`. -/
@[simp]
theorem simplicialDeRhamPeriod_whitneyFormMap (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (c : SimplicialCochain K ℝ k) :
    simplicialDeRhamPeriod K b k (whitneyFormMap K b k c) = c := by
  ext τ; rw [whitneyFormMap_apply, map_sum, Finset.sum_apply]
  simp [simplicialDeRhamPeriod_apply, whitneyCellForm_integral_eq, mul_ite]

/-- Injectivity of the Whitney lifting `whitneyFormMap K b k`. -/
theorem whitneyFormMap_injective (K : AbstractSimplicialComplex ι) (b : AffineBasis ι ℝ E)
    (k : ℕ) : Function.Injective (whitneyFormMap K b k) := fun _ _ h ↦ by
  simpa only [simplicialDeRhamPeriod_whitneyFormMap] using congrArg (simplicialDeRhamPeriod K b k) h

/-- Linear isomorphism identifying `SimplicialCochain K ℝ k` with
`LinearMap.range (whitneyFormMap K b k)`. -/
noncomputable def whitneyFormEquivRange (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) :
    SimplicialCochain K ℝ k ≃ₗ[ℝ] LinearMap.range (whitneyFormMap K b k) where
  toFun c := ⟨whitneyFormMap K b k c, LinearMap.mem_range_self _ c⟩
  invFun φ := simplicialDeRhamPeriod K b k φ.1
  left_inv c := simplicialDeRhamPeriod_whitneyFormMap K b k c
  right_inv φ := by
    obtain ⟨c, hc⟩ := φ.2; apply Subtype.ext
    change whitneyFormMap K b k (simplicialDeRhamPeriod K b k φ.1) = φ.1
    rw [← hc, simplicialDeRhamPeriod_whitneyFormMap]
  map_add' c₁ c₂ := Subtype.ext (map_add (whitneyFormMap K b k) c₁ c₂)
  map_smul' r c := Subtype.ext (map_smul (whitneyFormMap K b k) r c)

/-- Forward map of `whitneyFormEquivRange`. -/
@[simp]
theorem whitneyFormEquivRange_apply (K : AbstractSimplicialComplex ι) (b : AffineBasis ι ℝ E)
    (k : ℕ) (c : SimplicialCochain K ℝ k) :
    (whitneyFormEquivRange K b k c : SmoothForm 𝓘(ℝ, E) E ℝ k) =
      whitneyFormMap K b k c := by rfl

/-- Inverse map of `whitneyFormEquivRange`. -/
@[simp]
theorem whitneyFormEquivRange_symm_apply (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (φ : LinearMap.range (whitneyFormMap K b k)) :
    (whitneyFormEquivRange K b k).symm φ = simplicialDeRhamPeriod K b k φ.1 := by rfl

private theorem top_extend_cochain_eq {K : AbstractSimplicialComplex ι} {k : ℕ}
    (b : AffineBasis ι ℝ E) (c : SimplicialCochain K ℝ k)
    (cTop : SimplicialCochain (⊤ : AbstractSimplicialComplex ι) ℝ k)
    (hcTop : ∀ σ : K.RealizationCell k, cTop (topCellOfCell σ) = c σ)
    (hcTop0 : ∀ τ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k,
      τ ∉ Set.range (topCellOfCell (K := K) (k := k)) → cTop τ = 0) :
    whitneyFormMap K b k c = whitneyFormMap ⊤ b k cTop := by
  classical
  rw [whitneyFormMap_apply, whitneyFormMap_apply, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (topCellOfCell (K := K) (k := k)))) (fun τ _ hτ ↦ by
      rw [hcTop0 τ (by simpa using hτ), zero_smul]),
    Finset.sum_image (fun _ _ _ _ h ↦ topCellOfCell_injective h)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hw : whitneyCellSmoothForm ⊤ b k (topCellOfCell σ) = whitneyCellSmoothForm K b k σ := by
    apply SmoothBundleForm.ext; intro x v
    simp only [whitneyCellSmoothForm_apply, whitneyCellForm_apply]
    simp_rw [congrFun (topCellOfCell_vertexEmbedding σ)]
  rw [hcTop σ, hw]

private theorem sum_filter_mem_cell {M : Type*} [AddCommMonoid M] {k : ℕ}
    (σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k) (f : ι → M) :
    ∑ v ∈ Finset.univ.filter (fun v : ι ↦ v ∈ σ.1.1), f v =
      ∑ s : Fin (k + 1), f (σ.vertexEmbedding s) := by
  classical
  rw [show Finset.univ.filter (fun v : ι ↦ v ∈ σ.1.1) = σ.1.1 from by ext; simp,
    ← σ.image_vertexEmbedding, Finset.sum_image fun _ _ _ _ h ↦ σ.vertexEmbedding.injective h]

private theorem top_compl_wedge_cancel {k : ℕ} (b : AffineBasis ι ℝ E)
    (σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k) (x : E) :
    (∑ p ∈ Finset.univ.filter (fun p :
        (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) × Fin (k + 2) ↦
        p.1.face p.2 = σ),
      (baryCoord b (p.1.vertexEmbedding p.2) x •
        wedgeOneForms (fun m : Fin (k + 1) ↦ baryDiffOneForm b (σ.vertexEmbedding m) x) -
      ∑ r : Fin (k + 1), baryCoord b (σ.vertexEmbedding r) x • wedgeOneForms (Function.update
        (fun m : Fin (k + 1) ↦ baryDiffOneForm b (σ.vertexEmbedding m) x) r
        (baryDiffOneForm b (p.1.vertexEmbedding p.2) x)))) =
      wedgeOneForms (fun m : Fin (k + 1) ↦ baryDiffOneForm b (σ.vertexEmbedding m) x) := by
  classical
  let dlam : ι → (E [⋀^Fin 1]→L[ℝ] ℝ) := fun u ↦ baryDiffOneForm b u x
  let wσ : E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
    wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (σ.vertexEmbedding m))
  let term : ι → E [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun v ↦
    baryCoord b v x • wσ - ∑ r : Fin (k + 1), baryCoord b (σ.vertexEmbedding r) x •
      wedgeOneForms (Function.update (fun m ↦ dlam (σ.vertexEmbedding m)) r (dlam v))
  change (∑ p ∈ Finset.univ.filter (fun p :
      (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) × Fin (k + 2) ↦ p.1.face p.2 = σ),
      term (p.1.vertexEmbedding p.2)) = wσ
  have hbij : (∑ p ∈ Finset.univ.filter (fun p :
      (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) × Fin (k + 2) ↦ p.1.face p.2 = σ),
      term (p.1.vertexEmbedding p.2)) =
      ∑ v ∈ Finset.univ.filter (fun v : ι ↦ v ∉ σ.1.1), term v := by
    refine Finset.sum_bij (fun p _ ↦ p.1.vertexEmbedding p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p hp; rw [Finset.mem_filter] at hp ⊢; refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hp.2, AbstractSimplicialComplex.RealizationCell.face_val]; exact Finset.notMem_erase _ _
    · intro ⟨τ₁, j₁⟩ hp₁ ⟨τ₂, j₂⟩ hp₂ hpeq; rw [Finset.mem_filter] at hp₁ hp₂
      have hset : τ₁.1.1 = τ₂.1.1 := by
        have h1 {τ : (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1)} {j : Fin (k + 2)}
            (hf : τ.face j = σ) : τ.1.1 = insert (τ.vertexEmbedding j) σ.1.1 := by
          rw [← hf, AbstractSimplicialComplex.RealizationCell.face_val,
            Finset.insert_erase (τ.vertexEmbedding_mem j)]
        rw [h1 hp₁.2, h1 hp₂.2, hpeq]
      have hcell : τ₁ = τ₂ := AbstractSimplicialComplex.RealizationCell.ext hset
      subst hcell; exact Prod.ext rfl (τ₁.vertexEmbedding.injective hpeq)
    · intro v hv; rw [Finset.mem_filter] at hv
      obtain ⟨j, hjv, hjface⟩ := topCellAdjoin_face σ v hv.2
      exact ⟨(topCellAdjoin σ v hv.2, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjface⟩, hjv⟩
  rw [hbij]; simp only [term, Finset.sum_sub_distrib, ← Finset.sum_smul]; rw [Finset.sum_comm]
  have hcompl : (∑ v ∈ Finset.univ.filter (fun v : ι ↦ v ∉ σ.1.1), dlam v) =
      - ∑ s : Fin (k + 1), dlam (σ.vertexEmbedding s) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun v : ι ↦ v ∈ σ.1.1) (f := dlam)
    rw [sum_baryDiffOneForm_eq_zero b x, sum_filter_mem_cell] at hsplit
    exact eq_neg_of_add_eq_zero_right hsplit
  have hr_sum (r : Fin (k + 1)) :
      (∑ v ∈ Finset.univ.filter (fun v : ι ↦ v ∉ σ.1.1), baryCoord b (σ.vertexEmbedding r) x •
        wedgeOneForms (Function.update (fun m ↦ dlam (σ.vertexEmbedding m)) r (dlam v))) =
      - (baryCoord b (σ.vertexEmbedding r) x • wσ) := by
    rw [← Finset.smul_sum, wedgeOneForms_linear_update, hcompl, wedgeOneForms_update_neg_sum,
      smul_neg]
  simp_rw [hr_sum, Finset.sum_neg_distrib, sub_neg_eq_add, ← Finset.sum_smul, ← add_smul]
  have hsum_lam : (∑ v ∈ Finset.univ.filter (fun v : ι ↦ v ∉ σ.1.1), baryCoord b v x) +
      ∑ r : Fin (k + 1), baryCoord b (σ.vertexEmbedding r) x = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun v : ι ↦ v ∈ σ.1.1) (f := fun v ↦ baryCoord b v x)
    rw [sum_filter_mem_cell, add_comm] at hsplit
    exact hsplit.trans (sum_baryCoord_eq_one b x)
  rw [hsum_lam, one_smul]

/-- **Coboundary / exterior derivative intertwining on `⊤`**: `d(W c) = W(δ c)` globally on `E`. -/
theorem mextDeriv_whitneyFormMap_eq_of_top (b : AffineBasis ι ℝ E) (k : ℕ)
    (c : SimplicialCochain (⊤ : AbstractSimplicialComplex ι) ℝ k) :
    mextDerivₗ 𝓘(ℝ, E) k (whitneyFormMap ⊤ b k c) =
      whitneyFormMap ⊤ b (k + 1)
        (PaperLib.AbstractSimplicialComplex.extDeriv (⊤ : AbstractSimplicialComplex ι) ℝ k c) := by
  classical
  apply smoothFormToDiffForm_injective; funext x
  let dlam : ι → (E [⋀^Fin 1]→L[ℝ] ℝ) := fun u ↦ baryDiffOneForm b u x
  let cellSum : (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) →
      E [⋀^Fin (k + 1)]→L[ℝ] ℝ := fun τ ↦ ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) •
    (baryCoord b (τ.vertexEmbedding i) x •
      wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (τ.vertexEmbedding (i.succAbove m))))
  let faceTerm (p : (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) × Fin (k + 2)) :
      E [⋀^Fin (k + 1)]→L[ℝ] ℝ := ∑ i : Fin (k + 2), (-1 : ℝ) ^ ((p.2 : ℕ) + (i : ℕ)) •
    (baryCoord b (p.1.vertexEmbedding i) x •
      wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (p.1.vertexEmbedding (i.succAbove m))))
  have hL : smoothFormToDiffForm
      (mextDerivₗ 𝓘(ℝ, E) k (whitneyFormMap ⊤ b k c)) x =
      ((k + 1).factorial : ℝ) • ∑ σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k,
        c σ • wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (σ.vertexEmbedding m)) := by
    rw [smoothFormToDiffForm_mextDerivₗ]
    have hform : smoothFormToDiffForm
        (whitneyFormMap ⊤ b k c) = ∑ σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k,
          c σ • whitneyCellForm ⊤ b k σ := by
      rw [whitneyFormMap_apply, smoothFormToDiffForm_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        rw [smoothFormToDiffForm_smul,
          smoothFormToDiffForm_whitneyCellSmoothForm]
    rw [hform, extDeriv_finsetSum Finset.univ _ x fun σ _ ↦
      ((contDiff_whitneyCellForm ⊤ b k σ (n := 1)).differentiable one_ne_zero x).const_smul (c σ)]
    have hterm (σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k) :
        extDeriv (c σ • whitneyCellForm ⊤ b k σ) x = c σ • (((k + 1).factorial : ℝ) •
          wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (σ.vertexEmbedding m))) := by
      rw [extDeriv_smul, extDeriv_whitneyCellForm]
    simp_rw [hterm, smul_comm (c _) ((k + 1).factorial : ℝ), ← Finset.smul_sum]
  have hR : smoothFormToDiffForm
      (whitneyFormMap ⊤ b (k + 1)
        (PaperLib.AbstractSimplicialComplex.extDeriv
          (⊤ : AbstractSimplicialComplex ι) ℝ k c)) x =
      ((k + 1).factorial : ℝ) • ∑ τ : (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1),
        ∑ j : Fin (k + 2), c (τ.face j) • ((-1 : ℝ) ^ (j : ℕ) • cellSum τ) := by
    rw [whitneyFormMap_apply, smoothFormToDiffForm_sum, Finset.sum_apply]
    simp_rw [smoothFormToDiffForm_smul, Pi.smul_apply,
      smoothFormToDiffForm_whitneyCellSmoothForm, whitneyCellForm_def]
    have hpull (τ : (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1)) :
        (PaperLib.AbstractSimplicialComplex.extDeriv
            (⊤ : AbstractSimplicialComplex ι) ℝ k c τ •
          ((k + 1).factorial : ℝ) • cellSum τ) =
          ((k + 1).factorial : ℝ) • ∑ j : Fin (k + 2),
            c (τ.face j) • ((-1 : ℝ) ^ (j : ℕ) • cellSum τ) := by
      rw [smul_comm _ ((k + 1).factorial : ℝ),
        PaperLib.AbstractSimplicialComplex.extDeriv_apply, Finset.sum_smul]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_eq_mul, mul_comm, smul_smul]
    change ∑ τ, (PaperLib.AbstractSimplicialComplex.extDeriv
      (⊤ : AbstractSimplicialComplex ι) ℝ k c τ • ((k + 1).factorial : ℝ) • cellSum τ) = _
    simp_rw [hpull, ← Finset.smul_sum]
  rw [hL, hR]; congr 1
  have hsplit (p : (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) × Fin (k + 2)) :
      c (p.1.face p.2) • ((-1 : ℝ) ^ (p.2 : ℕ) • cellSum p.1) =
        ∑ σ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k,
          if p.1.face p.2 = σ then c σ • faceTerm p else 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, cellSum, faceTerm, Finset.smul_sum,
      smul_smul, pow_add, mul_assoc]
  rw [← Fintype.sum_prod_type']; simp_rw [hsplit]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_; rw [← Finset.sum_filter, ← Finset.smul_sum]
  have hface : ∀ p ∈ Finset.univ.filter (fun p :
      (⊤ : AbstractSimplicialComplex ι).RealizationCell (k + 1) × Fin (k + 2) ↦ p.1.face p.2 = σ),
      faceTerm p = baryCoord b (p.1.vertexEmbedding p.2) x •
        wedgeOneForms (fun m : Fin (k + 1) ↦ dlam (σ.vertexEmbedding m)) -
      ∑ r : Fin (k + 1), baryCoord b (σ.vertexEmbedding r) x • wedgeOneForms (Function.update
        (fun m : Fin (k + 1) ↦ dlam (σ.vertexEmbedding m)) r (dlam (p.1.vertexEmbedding p.2))) :=
    fun p hp ↦ whitney_top_face_sum_eq b σ p.1 p.2 (Finset.mem_filter.mp hp).2 x
  rw [Finset.sum_congr rfl hface, top_compl_wedge_cancel b σ x]

private theorem mpullback_whitneySum_eq_single (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → E)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) (⊤ : ℕ∞) f)
    (τ : K.RealizationCell m) (hfτ : f = cellAffineMap b m τ)
    (d : SimplicialCochain K ℝ m) :
    ∑ ρ : K.RealizationCell m, SmoothForm.mpullback f hf (d ρ • whitneyCellSmoothForm K b m ρ) =
      d τ • SmoothForm.mpullback f hf (whitneyCellSmoothForm K b m τ) := by
  classical
  subst hfτ
  have hterm (ρ : K.RealizationCell m) : SmoothForm.mpullback (cellAffineMap b m τ)
      (contDiff_cellAffineMap b m τ).contMDiff (d ρ • whitneyCellSmoothForm K b m ρ) =
      if ρ = τ then d τ • SmoothForm.mpullback (cellAffineMap b m τ)
        (contDiff_cellAffineMap b m τ).contMDiff (whitneyCellSmoothForm K b m τ) else 0 := by
    rw [map_smul]; by_cases hρ : ρ = τ
    · subst hρ; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hρ h).elim),
        mpullback_whitneyCellSmoothForm_eq_zero_of_ne K b m hρ, smul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Pullback equality `f* d(W c) = f* W(δ c)` along any `(k + 1)`-cell of a general complex `K`. -/
theorem mpullback_mextDeriv_whitneyFormMap_eq (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (c : SimplicialCochain K ℝ k)
    (τ : K.RealizationCell (k + 1)) :
    SmoothForm.mpullback (cellAffineMap b (k + 1) τ)
        (contDiff_cellAffineMap b (k + 1) τ).contMDiff
        (mextDerivₗ 𝓘(ℝ, E) k (whitneyFormMap K b k c)) =
      SmoothForm.mpullback (cellAffineMap b (k + 1) τ)
        (contDiff_cellAffineMap b (k + 1) τ).contMDiff
        (whitneyFormMap K b (k + 1) (PaperLib.AbstractSimplicialComplex.extDeriv K ℝ k c)) := by
  classical
  let cTop : SimplicialCochain (⊤ : AbstractSimplicialComplex ι) ℝ k :=
    fun ρ ↦ if h : ρ.1.1 ∈ K then c ⟨⟨ρ.1.1, h⟩, ρ.2⟩ else 0
  have hcTop_cell : ∀ σ : K.RealizationCell k, cTop (topCellOfCell σ) = c σ := fun σ ↦ by
    simp [cTop, topCellOfCell, σ.1.2]
  have hcTop_zero : ∀ ρ : (⊤ : AbstractSimplicialComplex ι).RealizationCell k,
      ρ ∉ Set.range (topCellOfCell (K := K) (k := k)) → cTop ρ = 0 := fun ρ hρ ↦ by
    have hnot : ρ.1.1 ∉ K := fun hm ↦
      hρ ⟨⟨⟨ρ.1.1, hm⟩, ρ.2⟩, AbstractSimplicialComplex.RealizationCell.ext rfl⟩
    simp [cTop, hnot]
  rw [top_extend_cochain_eq b c cTop hcTop_cell hcTop_zero, mextDeriv_whitneyFormMap_eq_of_top,
    whitneyFormMap_apply, whitneyFormMap_apply, map_sum, map_sum]
  have hcell_eq : cellAffineMap b (k + 1) τ = cellAffineMap b (k + 1) (topCellOfCell τ) := by
    ext x; simp only [cellAffineMap_apply]; simp_rw [congrFun (topCellOfCell_vertexEmbedding τ)]
  have hw_eq : whitneyCellSmoothForm ⊤ b (k + 1) (topCellOfCell τ) =
      whitneyCellSmoothForm K b (k + 1) τ := by
    apply SmoothBundleForm.ext; intro x v
    simp only [whitneyCellSmoothForm_apply, whitneyCellForm_apply,
      congrFun (topCellOfCell_vertexEmbedding τ)]
  rw [mpullback_whitneySum_eq_single ⊤ b (k + 1) (cellAffineMap b (k + 1) τ) _ (topCellOfCell τ)
    hcell_eq, mpullback_whitneySum_eq_single K b (k + 1) (cellAffineMap b (k + 1) τ) _ τ rfl,
    hw_eq]
  congr 1
  rw [PaperLib.AbstractSimplicialComplex.extDeriv_apply,
    PaperLib.AbstractSimplicialComplex.extDeriv_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [topCellOfCell_face, hcTop_cell]

/-- General-complex cell integral equality for `d(W c)` and `W(δ c)` on every `(k + 1)`-cell. -/
theorem integral_mextDeriv_whitneyFormMap_eq (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) (c : SimplicialCochain K ℝ k)
    (τ : K.RealizationCell (k + 1)) :
    (smoothSimplexOfCell b (k + 1) τ).integral
        (mextDerivₗ 𝓘(ℝ, E) k (whitneyFormMap K b k c)).1 =
      (smoothSimplexOfCell b (k + 1) τ).integral
        (whitneyFormMap K b (k + 1) (PaperLib.AbstractSimplicialComplex.extDeriv K ℝ k c)).1 := by
  rw [← simplicialDeRhamPeriod_apply, simplicialDeRhamPeriod_mextDeriv,
    simplicialDeRhamPeriod_whitneyFormMap, ← simplicialDeRhamPeriod_apply,
    simplicialDeRhamPeriod_whitneyFormMap]

/-- **Headline Whitney De Rham Cochain Isomorphism**: biorthogonality, intertwining, injectivity. -/
theorem whitneyElementForm_deRhamCochainIso (K : AbstractSimplicialComplex ι)
    (b : AffineBasis ι ℝ E) (k : ℕ) :
    (∀ σ τ : K.RealizationCell k,
      (smoothSimplexOfCell b k τ).integral (whitneyCellSmoothForm K b k σ).1 =
        if σ = τ then 1 else 0) ∧
    (∀ (c : SimplicialCochain (⊤ : AbstractSimplicialComplex ι) ℝ k),
      mextDerivₗ 𝓘(ℝ, E) k (whitneyFormMap ⊤ b k c) =
        whitneyFormMap ⊤ b (k + 1)
          (PaperLib.AbstractSimplicialComplex.extDeriv
            (⊤ : AbstractSimplicialComplex ι) ℝ k c)) ∧
    (∀ φ : SmoothForm 𝓘(ℝ, E) E ℝ k,
      simplicialDeRhamPeriod K b (k + 1) (mextDerivₗ 𝓘(ℝ, E) k φ) =
        PaperLib.AbstractSimplicialComplex.extDeriv K ℝ k (simplicialDeRhamPeriod K b k φ)) ∧
    (∀ c : SimplicialCochain K ℝ k,
      simplicialDeRhamPeriod K b k (whitneyFormMap K b k c) = c) ∧
    Function.Injective (whitneyFormMap K b k) ∧
    ∃ e : SimplicialCochain K ℝ k ≃ₗ[ℝ] LinearMap.range (whitneyFormMap K b k),
      (∀ c, (e c : SmoothForm 𝓘(ℝ, E) E ℝ k) = whitneyFormMap K b k c) ∧
      (∀ φ, e.symm φ = simplicialDeRhamPeriod K b k φ.1) :=
  ⟨whitneyCellForm_integral_eq K b k, mextDeriv_whitneyFormMap_eq_of_top b k,
    simplicialDeRhamPeriod_mextDeriv K b k, simplicialDeRhamPeriod_whitneyFormMap K b k,
    whitneyFormMap_injective K b k, whitneyFormEquivRange K b k,
    whitneyFormEquivRange_apply K b k, whitneyFormEquivRange_symm_apply K b k⟩

end FiniteCochains

end DeRhamCochainIntertwining

/-! ### 5. Concrete positive and negative sharpness witnesses -/

private theorem eq_affineCombination_coordBarycentric (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x = Finset.univ.affineCombination ℝ (Affine.Simplex.stdEuclideanSimplex d).points
      (fun i ↦ Affine.Simplex.coordBarycentric x i) := by
  rw [Finset.univ.affineCombination_eq_linear_combination _ _
    (Affine.Simplex.sum_coordBarycentric x)]
  exact (Affine.Simplex.stdEuclideanSimplex_coordMap_apply x).symm.trans
    ((Affine.Simplex.stdEuclideanSimplex d).coordMap_eq_sum_coordBarycentric x)

/-- Canonical affine basis on `EuclideanSpace ℝ (Fin d)` from `stdEuclideanSimplex d`. -/
noncomputable def stdEuclideanAffineBasis (d : ℕ) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) where
  toFun := (Affine.Simplex.stdEuclideanSimplex d).points
  ind' := (Affine.Simplex.stdEuclideanSimplex d).independent
  tot' := by
    rw [eq_top_iff]; intro x _
    rw [eq_affineCombination_coordBarycentric d x]
    exact affineCombination_mem_affineSpan (Affine.Simplex.sum_coordBarycentric x) _

/-- Vertex evaluation of `stdEuclideanAffineBasis d`. -/
@[simp, grind =]
theorem stdEuclideanAffineBasis_apply (d : ℕ) (i : Fin (d + 1)) :
    stdEuclideanAffineBasis d i = (Affine.Simplex.stdEuclideanSimplex d).points i := by rfl

/-- Barycentric coordinates of `stdEuclideanAffineBasis d` equal
`Affine.Simplex.coordBarycentric`. -/
@[simp, grind =]
theorem baryCoord_stdEuclideanAffineBasis (d : ℕ) (i : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    baryCoord (stdEuclideanAffineBasis d) i x = Affine.Simplex.coordBarycentric x i := by
  rw [baryCoord_apply]; conv_lhs => rw [eq_affineCombination_coordBarycentric d x]
  exact (stdEuclideanAffineBasis d).coord_apply_combination_of_mem (Finset.mem_univ i)
    (Affine.Simplex.sum_coordBarycentric x)

/-- Barycentric `1`-forms of `stdEuclideanAffineBasis d` equal `stdBaryDiffOneForm d`. -/
@[simp, grind =]
theorem baryDiffOneForm_stdEuclideanAffineBasis (d : ℕ) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin d)) :
    baryDiffOneForm (stdEuclideanAffineBasis d) i x = stdBaryDiffOneForm d i x := by
  have hfn : (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin d)) (Fin 0)
      (baryCoord (stdEuclideanAffineBasis d) i y)) = fun y ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin d)) (Fin 0)
        (Affine.Simplex.coordBarycentric y i) := by
    ext y w; rw [baryCoord_stdEuclideanAffineBasis]
  rw [baryDiffOneForm_def, stdBaryDiffOneForm_def, hfn]

/-- Positive witness on `⊤ : AbstractSimplicialComplex (Fin 3)` and `stdEuclideanAffineBasis 2`. -/
theorem positive_witness_whitneyForm_top_fin_three :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤; let b := stdEuclideanAffineBasis 2
    ∃ (e01 e02 : K.RealizationCell 1) (t012 : K.RealizationCell 2) (c : SimplicialCochain K ℝ 1),
      e01 ≠ e02 ∧
      (smoothSimplexOfCell b 1 e01).integral (whitneyCellSmoothForm K b 1 e01).1 = 1 ∧
      (smoothSimplexOfCell b 1 e02).integral (whitneyCellSmoothForm K b 1 e01).1 = 0 ∧
      whitneyFormMap K b 1 c ≠ 0 ∧
      mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (whitneyFormMap K b 1 c) =
        whitneyFormMap K b 2 (PaperLib.AbstractSimplicialComplex.extDeriv K ℝ 1 c) ∧
      (smoothSimplexOfCell b 2 t012).integral
        (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (whitneyFormMap K b 1 c)).1 = 1 := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤; let b := stdEuclideanAffineBasis 2
  let e01 : K.RealizationCell 1 := ⟨⟨({0, 1} : Finset (Fin 3)),
    (AbstractSimplicialComplex.mem_top_iff).mpr (by decide)⟩, by decide⟩
  let e02 : K.RealizationCell 1 := ⟨⟨({0, 2} : Finset (Fin 3)),
    (AbstractSimplicialComplex.mem_top_iff).mpr (by decide)⟩, by decide⟩
  let t012 : K.RealizationCell 2 := ⟨⟨Finset.univ,
    (AbstractSimplicialComplex.mem_top_iff).mpr Finset.univ_nonempty⟩, by decide⟩
  let c : SimplicialCochain K ℝ 1 := Pi.single e01 (1 : ℝ)
  have hne : e01 ≠ e02 := fun h ↦
    (by decide : ({0, 1} : Finset (Fin 3)) ≠ {0, 2}) (congrArg (fun σ ↦ σ.1.1) h)
  have h11 : (smoothSimplexOfCell b 1 e01).integral (whitneyCellSmoothForm K b 1 e01).1 = 1 := by
    rw [whitneyCellForm_integral_eq, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have h01 : (smoothSimplexOfCell b 1 e02).integral (whitneyCellSmoothForm K b 1 e01).1 = 0 := by
    rw [whitneyCellForm_integral_eq, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  have hwc_ne : whitneyFormMap K b 1 c ≠ 0 := fun h0 ↦ by
    have hp := congrArg (fun φ ↦ simplicialDeRhamPeriod K b 1 φ e01) h0
    rw [simplicialDeRhamPeriod_whitneyFormMap, map_zero, Pi.zero_apply] at hp
    simp only [c, Pi.single_eq_same] at hp; norm_num at hp
  have hd : mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (whitneyFormMap K b 1 c) =
      whitneyFormMap K b 2 (PaperLib.AbstractSimplicialComplex.extDeriv K ℝ 1 c) :=
    mextDeriv_whitneyFormMap_eq_of_top b 1 c
  have ht012_emb : ⇑t012.vertexEmbedding = id := by
    refine (StrictMono.range_inj_of_wellFoundedLT t012.strictMono_vertexEmbedding
      strictMono_id).mp ?_
    ext v; have h1 : v ∈ Set.range t012.vertexEmbedding ↔ v ∈ t012.1.1 := by
      rw [← t012.image_vertexEmbedding, Finset.mem_image]; simp
    rw [h1]; simp [t012]
  have hface_val (j : Fin 3) : (t012.face j).1.1 = Finset.univ.erase j := by
    rw [AbstractSimplicialComplex.RealizationCell.face_val, congrFun ht012_emb j]; rfl
  have hf0 : t012.face 0 ≠ e01 := fun h ↦ (by decide : (Finset.univ.erase (0 : Fin 3)) ≠ {0, 1})
    ((hface_val 0).symm.trans (congrArg (fun σ ↦ σ.1.1) h))
  have hf1 : t012.face 1 ≠ e01 := fun h ↦ (by decide : (Finset.univ.erase (1 : Fin 3)) ≠ {0, 1})
    ((hface_val 1).symm.trans (congrArg (fun σ ↦ σ.1.1) h))
  have hf2 : t012.face 2 = e01 :=
    AbstractSimplicialComplex.RealizationCell.ext (by rw [hface_val 2]; decide)
  have hint_top : (smoothSimplexOfCell b 2 t012).integral
      (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1 (whitneyFormMap K b 1 c)).1 = 1 := by
    rw [hd, ← simplicialDeRhamPeriod_apply, simplicialDeRhamPeriod_whitneyFormMap,
      PaperLib.AbstractSimplicialComplex.extDeriv_apply, Fin.sum_univ_three]
    simp only [c, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      Pi.single_eq_of_ne hf0, Pi.single_eq_of_ne hf1, hf2, Pi.single_eq_same]; norm_num
  exact ⟨e01, e02, t012, c, hne, h11, h01, hwc_ne, hd, hint_top⟩

/-- Negative sharpness witness: `d(λ₀ λ₁)` is nonzero yet has zero period on every edge. -/
theorem exists_sharpness_deRhamPeriod_kernel_witness_top_fin_three :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤; let b := stdEuclideanAffineBasis 2
    ∃ (f : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 0),
      (∀ x : EuclideanSpace ℝ (Fin 2), f.1 x 0 = baryCoord b 0 x * baryCoord b 1 x) ∧
      mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f ≠ 0 ∧
      (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f).1
          (WithLp.toLp 2 ![1 / 2, 1 / 2]) ![EuclideanSpace.single 0 (1 : ℝ)] = -(1 / 2 : ℝ) ∧
      (∀ e : K.RealizationCell 1,
        simplicialDeRhamPeriod K b 1 (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f) e = 0) ∧
      mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f ∉ LinearMap.range (whitneyFormMap K b 1) := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤; let b := stdEuclideanAffineBasis 2
  let f : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 0 :=
    SmoothForm.ofFunction ⟨fun x ↦ baryCoord b 0 x * baryCoord b 1 x,
      ((contDiff_baryCoord b 0).mul (contDiff_baryCoord b 1)).contMDiff⟩
  have hf_val (x : EuclideanSpace ℝ (Fin 2)) : f.1 x 0 = baryCoord b 0 x * baryCoord b 1 x :=
    congrFun (SmoothForm.ofFunction_apply_zero _) x
  let pMid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hp_eval : (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f).1 pMid
      ![EuclideanSpace.single 0 (1 : ℝ)] = -(1 / 2 : ℝ) := by
    rw [mextDerivₗ_zero_apply f pMid (EuclideanSpace.single 0 (1 : ℝ))]
    let μ0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Affine.Simplex.coordBarycentric y 0
    let μ1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Affine.Simplex.coordBarycentric y 1
    have hfn : (fun y ↦ f.1 y 0) = μ0 * μ1 := by
      ext y; change f.1 y 0 = μ0 y * μ1 y
      rw [hf_val, baryCoord_stdEuclideanAffineBasis, baryCoord_stdEuclideanAffineBasis]
    rw [hfn, show mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (μ0 * μ1)
        pMid (EuclideanSpace.single 0 (1 : ℝ)) =
        fderiv ℝ (μ0 * μ1) pMid (EuclideanSpace.single 0 (1 : ℝ)) from
      mvfderiv_eq_fderiv_apply _ pMid (EuclideanSpace.single 0 (1 : ℝ))]
    have hd0 := (differentiable_coordBarycentric 2 0 pMid).hasFDerivAt
    have hd1 := (differentiable_coordBarycentric 2 1 pMid).hasFDerivAt
    rw [(hd0.mul hd1).fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
    have hs0 : Affine.Simplex.coordBarycentric pMid 0 = 0 := by
      simp [pMid, Fin.sum_univ_two]; norm_num
    have hs1 : Affine.Simplex.coordBarycentric pMid 1 = 1 / 2 := by
      change Affine.Simplex.coordBarycentric pMid (Fin.succ 0) = 1 / 2
      rw [Affine.Simplex.coordBarycentric_succ]; simp [pMid]
    have hd0_val : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Affine.Simplex.coordBarycentric y 0) pMid (EuclideanSpace.single 0 (1 : ℝ)) = -1 := by
      have h := stdBaryDiffOneForm_apply_single 2 0 0 pMid
      rw [stdBaryDiffOneForm_def, extDeriv_constOfIsEmpty,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply] at h; simpa using h
    rw [hs0, hs1, zero_mul, zero_add, hd0_val]; norm_num
  have hne : mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun φ : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) ℝ 1 ↦ φ.1 pMid ![EuclideanSpace.single 0 (1 : ℝ)]) h0
    rw [hp_eval] at hv; exact absurd hv (by norm_num)
  have hper_zero : ∀ e : K.RealizationCell 1,
      simplicialDeRhamPeriod K b 1 (mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f) e = 0 := by
    intro e
    have hv (v : Fin 3) : simplicialDeRhamPeriod K b 0 f
        (AbstractSimplicialComplex.RealizationCell.vertex K v) = 0 := by
      set v0 := AbstractSimplicialComplex.RealizationCell.vertex K v
      rw [simplicialDeRhamPeriod_apply, smoothSimplexOfCell_def, SmoothSimplex.integral_ofContMDiff]
      have hconst (x : EuclideanSpace ℝ (Fin 0)) :
          mpullback 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            (cellAffineMap b 0 v0) f.1 x (fun m ↦ EuclideanSpace.single m (1 : ℝ)) = 0 := by
        have hp := SmoothForm.mpullback_apply (cellAffineMap b 0 v0)
          (contDiff_cellAffineMap b 0 _).contMDiff f x (fun m ↦ EuclideanSpace.single m (1 : ℝ))
        rw [SmoothForm.coe_mpullback] at hp; rw [hp]
        rw [show (fun m : Fin 0 ↦ _) = (0 : Fin 0 → _) from Subsingleton.elim _ _]
        change f.1 (cellAffineMap b 0 v0 x) 0 = 0
        have hpt : cellAffineMap b 0 v0 x = b v := by
          rw [cellAffineMap_apply, Fin.sum_univ_one]; simp [v0]
        rw [hf_val, hpt, baryCoord_apply, baryCoord_apply, b.coord_apply, b.coord_apply]
        fin_cases v <;> norm_num
      simp [hconst]
    have hstokes := congrFun (simplicialDeRhamPeriod_mextDeriv K b 0 f) e
    rw [hstokes, PaperLib.AbstractSimplicialComplex.extDeriv_zero_apply,
      hv (e.vertexEmbedding 1), hv (e.vertexEmbedding 0), sub_self]
  have hnot_range :
      mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 f ∉ LinearMap.range (whitneyFormMap K b 1) := by
    rintro ⟨c, hc⟩
    have hc0 : c = 0 := by
      ext e; have hp := congrFun (congrArg (simplicialDeRhamPeriod K b 1) hc) e
      rw [simplicialDeRhamPeriod_whitneyFormMap, hper_zero e] at hp; exact hp
    rw [hc0, map_zero] at hc; exact hne hc.symm
  exact ⟨f, hf_val, hne, hp_eval, hper_zero, hnot_range⟩

end PaperLib.Combinatorics.ZaslavskyWhitneyEdmonds
