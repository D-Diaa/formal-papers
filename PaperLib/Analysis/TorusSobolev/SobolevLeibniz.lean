module

public import PaperLib.Analysis.TorusSobolev.SmoothCalculus

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Complex Periodic Sobolev Spaces on Scaled Tori: Smooth Embeddings and Leibniz Calculus

This module develops the inductive Sobolev Hilbert structure on
`UnitAddTorus.TorusSobolev d L m` ($H^m(\mathbb{T}^d_L; \mathbb{C})$), smooth embeddings from
`ContDiffTorus d L m ℂ`, smooth-coefficient multiplication `mulSmooth`, higher-order Leibniz
identities, integration-by-parts transport commutator estimates, and density of real and complex
smooth periodic functions.

## Main declarations

* `UnitAddTorus.TorusSobolev.inner_succ_eq_toLower_add_sum_partialDerivL`,
  `UnitAddTorus.TorusSobolev.norm_sq_succ_eq_toLower_add_sum_partialDerivL`,
  `UnitAddTorus.TorusSobolev.liftOfPartialDeriv`, `UnitAddTorus.partialDerivL_comm`,
  `UnitAddTorus.re_inner_laplacianL_eq_neg_sum`,
  `UnitAddTorus.re_inner_smul_laplacianL_nonpos`,
  `UnitAddTorus.TorusSobolev.denseRange_toLower`: inductive $H^{m+1}$ inner-product and norm
  splitting, Sobolev lifting, symmetry of mixed partials, dissipativity of `z • laplacianL`,
  and density of regular inclusions.
* `UnitAddTorus.TorusSobolev.ofContDiff`, `UnitAddTorus.TorusSobolev.coeFn_ofContDiff`,
  `UnitAddTorus.TorusSobolev.toCont_ofContDiff`, `UnitAddTorus.TorusSobolev.toLower_ofContDiff`,
  `UnitAddTorus.TorusSobolev.partialDerivL_ofContDiff`,
  `UnitAddTorus.TorusSobolev.laplacianL_ofContDiff`, `UnitAddTorus.TorusSobolev.ofContDiff_const`,
  `UnitAddTorus.TorusSobolev.ofContDiff_fourierMode`, `UnitAddTorus.TorusSobolev.ofContDiff_mul`,
  `UnitAddTorus.TorusSobolev.ofContDiff_exp`, `UnitAddTorus.TorusSobolev.norm_ofContDiff_le`,
  `UnitAddTorus.TorusSobolev.denseRange_ofContDiff_comp_toLower`,
  `UnitAddTorus.TorusSobolev.exists_ofContDiff_ofReal_near`: continuous embeddings from
  $C^m(\mathbb{T}^d_L; \mathbb{C})$ into $H^m(\mathbb{T}^d_L; \mathbb{C})$ and smooth real and
  complex approximation.
* `UnitAddTorus.TorusSobolev.mulSmoothConst`, `UnitAddTorus.TorusSobolev.mulSmooth`,
  `UnitAddTorus.TorusSobolev.coeFn_mulSmooth`, `UnitAddTorus.TorusSobolev.mulSmooth_eq_mul`,
  `UnitAddTorus.TorusSobolev.norm_mulSmooth_le`,
  `UnitAddTorus.TorusSobolev.partialDerivL_mulSmooth`,
  `UnitAddTorus.TorusSobolev.laplacianL_mulSmooth`,
  `UnitAddTorus.TorusSobolev.two_re_inner_mulSmooth_partialDerivL_zero`,
  `UnitAddTorus.TorusSobolev.transportCommConst`,
  `UnitAddTorus.TorusSobolev.abs_re_inner_mulSmooth_partialDerivL_le`: smooth-coefficient
  multiplication at all orders, Leibniz rules for `partialDerivL` and `laplacianL`, and
  integration-by-parts transport commutator estimates.
* `UnitAddTorus.witness_sobolevLeibniz_two_pi_dim1`: concrete spectral and Leibniz witness on
  $\mathbb{T}^1_{2\pi}$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Inductive $H^{m+1}$ Structure, Lifting, and Laplacian Dissipativity -/

section InductiveSobolevCalculus

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

namespace TorusSobolev

/-- On `TorusSobolev d L 0`, the Hilbert inner product coincides with the `L²` inner product. -/
theorem inner_zero_eq_inner_val (u v : TorusSobolev d L 0) : ⟪u, v⟫_ℂ = ⟪u.val, v.val⟫_ℂ :=
  (hasSum_inner u v).unique
    ((hasSum_inner_complex_periodicBoxMeasure hL.out u.val v.val).congr_fun fun _ ↦ by ring)

/-- Inductive inner-product decomposition on `TorusSobolev d L (m + 1)`:
`⟪u, v⟫_ℂ = ⟪toLower (Nat.le_succ m) u, toLower (Nat.le_succ m) v⟫_ℂ + ∑ i, ⟪∂_i u, ∂_i v⟫_ℂ`. -/
theorem inner_succ_eq_toLower_add_sum_partialDerivL {m : ℕ} (u v : TorusSobolev d L (m + 1)) :
    ⟪u, v⟫_ℂ = ⟪toLower (Nat.le_succ m) u, toLower (Nat.le_succ m) v⟫_ℂ +
      ∑ i : Fin d, ⟪partialDerivL d L m i u, partialDerivL d L m i v⟫_ℂ := by
  have hlow := hasSum_inner (toLower (Nat.le_succ m) u) (toLower (Nat.le_succ m) v)
  have hdsum := hasSum_sum fun (i : Fin d) (_ : i ∈ Finset.univ) ↦
    hasSum_inner (partialDerivL d L m i u) (partialDerivL d L m i v)
  refine (hasSum_inner u v).unique ((hlow.add hdsum).congr_fun fun k ↦ ?_)
  have hs (i : Fin d) : (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m *
        ⟪mFourierCoeff (partialDerivL d L m i u).val k,
          mFourierCoeff (partialDerivL d L m i v).val k⟫_ℂ =
      (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m *
        ((‖modeFreqL d L i k‖ ^ 2 : ℝ) : ℂ) *
        ⟪mFourierCoeff u.val k, mFourierCoeff v.val k⟫_ℂ := by
    have hz : modeFreqL d L i k * conj (modeFreqL d L i k) =
        ((‖modeFreqL d L i k‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; rfl
    rw [mFourierCoeff_partialDerivL, mFourierCoeff_partialDerivL, RCLike.inner_apply,
      RCLike.inner_apply, map_mul]
    calc
      _ = (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m *
            (modeFreqL d L i k * conj (modeFreqL d L i k)) *
            (mFourierCoeff v.val k * conj (mFourierCoeff u.val k)) := by ring
      _ = _ := by rw [hz]
  have hterm : ∑ i : Fin d, (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m *
        ⟪mFourierCoeff (partialDerivL d L m i u).val k,
          mFourierCoeff (partialDerivL d L m i v).val k⟫_ℂ =
      (L ^ d : ℂ) * (1 + (periodicFreqSq L k : ℂ)) ^ m * (periodicFreqSq L k : ℂ) *
        ⟪mFourierCoeff u.val k, mFourierCoeff v.val k⟫_ℂ := by
    simp_rw [hs, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, sum_norm_sq_modeFreqL]
  simp only [val_toLower]
  rw [hterm, _root_.pow_succ]; ring

/-- Inductive squared-norm decomposition on `TorusSobolev d L (m + 1)`:
`‖u‖^2 = ‖toLower (Nat.le_succ m) u‖^2 + ∑ i, ‖∂_i u‖^2`. -/
theorem norm_sq_succ_eq_toLower_add_sum_partialDerivL {m : ℕ} (u : TorusSobolev d L (m + 1)) :
    ‖u‖ ^ 2 = ‖toLower (Nat.le_succ m) u‖ ^ 2 + ∑ i : Fin d, ‖partialDerivL d L m i u‖ ^ 2 := by
  have h := congrArg Complex.re (inner_succ_eq_toLower_add_sum_partialDerivL u u)
  have hre : Complex.re (⟪toLower (Nat.le_succ m) u, toLower (Nat.le_succ m) u⟫_ℂ +
      ∑ i : Fin d, ⟪partialDerivL d L m i u, partialDerivL d L m i u⟫_ℂ) =
      ‖toLower (Nat.le_succ m) u‖ ^ 2 + ∑ i : Fin d, ‖partialDerivL d L m i u‖ ^ 2 := by
    rw [Complex.add_re, Complex.re_sum, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ inner_self_eq_norm_sq _
  change (RCLike.re ⟪u, u⟫_ℂ) = Complex.re _ at h
  rw [inner_self_eq_norm_sq] at h
  exact h.trans hre

omit hL in
private theorem memTorusSobolev_succ_of_partialDeriv {m : ℕ} (u : TorusSobolev d L m)
    (v : Fin d → TorusSobolev d L m)
    (h : ∀ i k, mFourierCoeff (v i).val k = modeFreqL d L i k * mFourierCoeff u.val k) :
    MemTorusSobolev L (m + 1) u.val := by
  have hsu := (memTorusSobolev_iff L m u.val).1 u.mem
  have hsv : Summable fun k : Fin d → ℤ ↦
      ∑ i : Fin d, (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (v i).val k‖ ^ 2 :=
    summable_sum fun i _ ↦ (memTorusSobolev_iff L m (v i).val).1 (v i).mem
  rw [memTorusSobolev_iff]
  refine (hsu.add hsv).congr fun k ↦ ?_
  have hsum : ∑ i : Fin d, (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (v i).val k‖ ^ 2 =
      (1 + periodicFreqSq L k) ^ m * periodicFreqSq L k * ‖mFourierCoeff u.val k‖ ^ 2 := by
    have hterm (i : Fin d) : (1 + periodicFreqSq L k) ^ m * ‖mFourierCoeff (v i).val k‖ ^ 2 =
        (1 + periodicFreqSq L k) ^ m * ‖modeFreqL d L i k‖ ^ 2 * ‖mFourierCoeff u.val k‖ ^ 2 := by
      rw [h i k, norm_mul, mul_pow]; ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, sum_norm_sq_modeFreqL]
  rw [hsum, _root_.pow_succ]; ring

/-- Lift `u : TorusSobolev d L m` to `TorusSobolev d L (m + 1)` given elements `v i` in
`TorusSobolev d L m` realizing the spectral coordinate derivatives `∂_i u`. -/
def liftOfPartialDeriv {m : ℕ} (u : TorusSobolev d L m) (v : Fin d → TorusSobolev d L m)
    (h : ∀ i k, mFourierCoeff (v i).val k = modeFreqL d L i k * mFourierCoeff u.val k) :
    TorusSobolev d L (m + 1) :=
  ⟨u.val, memTorusSobolev_succ_of_partialDeriv u v h⟩

omit hL in
/-- Underlying `L²` value of `liftOfPartialDeriv u v h` equals `u.val`. -/
theorem val_liftOfPartialDeriv {m : ℕ} (u : TorusSobolev d L m)
    (v : Fin d → TorusSobolev d L m)
    (h : ∀ i k, mFourierCoeff (v i).val k = modeFreqL d L i k * mFourierCoeff u.val k) :
    (liftOfPartialDeriv u v h).val = u.val := by rfl

omit hL in
/-- Complex Fourier coefficients of `liftOfPartialDeriv u v h` coincide with those of `u`. -/
@[simp] theorem mFourierCoeff_liftOfPartialDeriv {m : ℕ} (u : TorusSobolev d L m)
    (v : Fin d → TorusSobolev d L m)
    (h : ∀ i k, mFourierCoeff (v i).val k = modeFreqL d L i k * mFourierCoeff u.val k)
    (k : Fin d → ℤ) :
    mFourierCoeff (liftOfPartialDeriv u v h).val k = mFourierCoeff u.val k := by rfl

/-- Order-lowering of `liftOfPartialDeriv u v h` recovers `u`. -/
@[simp] theorem toLower_liftOfPartialDeriv {m : ℕ} (u : TorusSobolev d L m)
    (v : Fin d → TorusSobolev d L m)
    (h : ∀ i k, mFourierCoeff (v i).val k = modeFreqL d L i k * mFourierCoeff u.val k) :
    toLower (Nat.le_succ m) (liftOfPartialDeriv u v h) = u := by
  apply TorusSobolev.ext; rw [val_toLower, val_liftOfPartialDeriv]

/-- Applying `partialDerivL d L m i` to `liftOfPartialDeriv u v h` returns `v i`. -/
@[simp] theorem partialDerivL_liftOfPartialDeriv {m : ℕ} (u : TorusSobolev d L m)
    (v : Fin d → TorusSobolev d L m)
    (h : ∀ i k, mFourierCoeff (v i).val k = modeFreqL d L i k * mFourierCoeff u.val k)
    (i : Fin d) :
    partialDerivL d L m i (liftOfPartialDeriv u v h) = v i := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  rw [mFourierCoeff_partialDerivL, mFourierCoeff_liftOfPartialDeriv, h i k]

/-- The inclusion `toLower h : TorusSobolev d L m₂ →L[ℂ] TorusSobolev d L m₁` has dense range. -/
theorem denseRange_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    DenseRange (toLower (d := d) (L := L) h) :=
  dense_range_toLower h

end TorusSobolev

/-- `TorusSobolev.toLower` commutes with `partialDerivL`. -/
@[simp] theorem toLower_partialDerivL {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (i : Fin d)
    (u : TorusSobolev d L (m₂ + 1)) :
    TorusSobolev.toLower h (partialDerivL d L m₂ i u) =
      partialDerivL d L m₁ i (TorusSobolev.toLower (Nat.succ_le_succ h) u) := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  simp only [TorusSobolev.val_toLower, mFourierCoeff_partialDerivL]

/-- `TorusSobolev.toLower` commutes with `laplacianL`. -/
@[simp] theorem toLower_laplacianL {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (u : TorusSobolev d L (m₂ + 2)) :
    TorusSobolev.toLower h (laplacianL d L m₂ u) =
      laplacianL d L m₁ (TorusSobolev.toLower (Nat.add_le_add_right h 2) u) := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  simp only [TorusSobolev.val_toLower, mFourierCoeff_laplacianL]

/-- Coordinate partial derivatives commute on `TorusSobolev d L (m + 2)`. -/
theorem partialDerivL_comm {m : ℕ} (i j : Fin d) (u : TorusSobolev d L (m + 2)) :
    partialDerivL d L m i (partialDerivL d L (m + 1) j u) =
      partialDerivL d L m j (partialDerivL d L (m + 1) i u) := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  simp only [mFourierCoeff_partialDerivL]; ring

private theorem inner_laplacianL_eq_neg_sum {m : ℕ} (u : TorusSobolev d L (m + 2))
    (v : TorusSobolev d L (m + 1)) :
    ⟪laplacianL d L m u, TorusSobolev.toLower (Nat.le_succ m) v⟫_ℂ =
      -∑ i : Fin d, ⟪partialDerivL d L m i (TorusSobolev.toLower (Nat.le_succ (m + 1)) u),
        partialDerivL d L m i v⟫_ℂ := by
  rw [laplacianL_eq_sum_partialDerivL, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := TorusSobolev.hasSum_inner (partialDerivL d L m i (partialDerivL d L (m + 1) i u))
    (TorusSobolev.toLower (Nat.le_succ m) v)
  have h2 := (TorusSobolev.hasSum_inner
    (partialDerivL d L m i (TorusSobolev.toLower (Nat.le_succ (m + 1)) u))
    (partialDerivL d L m i v)).neg
  refine (h1.congr_fun fun k ↦ ?_).unique h2
  simp only [mFourierCoeff_partialDerivL, TorusSobolev.val_toLower, RCLike.inner_apply, map_mul,
    conj_modeFreqL]; ring

/-- Integration-by-parts energy identity for the periodic Laplacian in $H^m(\mathbb{T}^d_L)$:
`Re ⟪Δ_L u, u⟫_{H^m} = -∑ i, ‖∂_i u‖_{H^m}^2`. -/
theorem re_inner_laplacianL_eq_neg_sum {m : ℕ} (u : TorusSobolev d L (m + 2)) :
    (⟪laplacianL d L m u, TorusSobolev.toLower (by omega) u⟫_ℂ).re = -∑ i : Fin d,
      ‖partialDerivL d L m i (TorusSobolev.toLower (Nat.le_succ (m + 1)) u)‖ ^ 2 := by
  have h := congrArg Complex.re
    (inner_laplacianL_eq_neg_sum u (TorusSobolev.toLower (Nat.le_succ (m + 1)) u))
  rw [TorusSobolev.toLower_toLower] at h
  change (⟪laplacianL d L m u, TorusSobolev.toLower (by omega) u⟫_ℂ).re =
    Complex.re (-∑ i : Fin d, _) at h
  rw [h, Complex.neg_re, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]

/-- Dissipativity of `z • laplacianL d L m` in $H^m(\mathbb{T}^d_L)$ whenever `0 ≤ z.re`. -/
theorem re_inner_smul_laplacianL_nonpos {m : ℕ} {z : ℂ} (hz : 0 ≤ z.re)
    (u : TorusSobolev d L (m + 2)) :
    (⟪z • laplacianL d L m u, TorusSobolev.toLower (by omega) u⟫_ℂ).re ≤ 0 := by
  let S : ℝ :=
    ∑ i : Fin d, ‖partialDerivL d L m i (TorusSobolev.toLower (Nat.le_succ (m + 1)) u)‖ ^ 2
  have hin : ⟪laplacianL d L m u, TorusSobolev.toLower (by omega) u⟫_ℂ = ((-S : ℝ) : ℂ) := by
    have h0 := inner_laplacianL_eq_neg_sum u (TorusSobolev.toLower (Nat.le_succ (m + 1)) u)
    rw [TorusSobolev.toLower_toLower] at h0
    change ⟪laplacianL d L m u, TorusSobolev.toLower (by omega) u⟫_ℂ = -∑ i : Fin d, _ at h0
    have hsum : ∑ i : Fin d,
        ⟪partialDerivL d L m i (TorusSobolev.toLower (Nat.le_succ (m + 1)) u),
          partialDerivL d L m i (TorusSobolev.toLower (Nat.le_succ (m + 1)) u)⟫_ℂ =
        ((S : ℝ) : ℂ) := by
      simp only [S, Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i _ ↦ inner_self_eq_norm_sq_to_K _
    rw [h0, hsum]; push_cast; rfl
  rw [inner_smul_left, hin]
  change (starRingEnd ℂ z * ((-S : ℝ) : ℂ)).re ≤ 0
  rw [Complex.mul_re, Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hz (neg_nonpos.2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

end InductiveSobolevCalculus

/-! ### 2. Continuous Embedding `ofContDiff : ContDiffTorus d L m ℂ →L[ℂ] TorusSobolev d L m` -/

section SmoothEmbedding

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

namespace TorusSobolev

private theorem toLp_contDiff_add {m : ℕ} (f g : ContDiffTorus d L m ℂ) :
    ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨⇑(f + g), (f + g).continuous⟩ =
      ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩ +
        ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨g, g.continuous⟩ := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L)
      ⟨⇑(f + g), (f + g).continuous⟩,
    Lp.coeFn_add (ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩)
      (ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨g, g.continuous⟩),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨f, f.continuous⟩,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨g, g.continuous⟩]
    with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.add_apply, hx3, hx4]; rfl

private theorem toLp_contDiff_smul {m : ℕ} (c : ℂ) (f : ContDiffTorus d L m ℂ) :
    ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨⇑(c • f), (c • f).continuous⟩ =
      c • ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩ := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L)
      ⟨⇑(c • f), (c • f).continuous⟩,
    Lp.coeFn_smul c (ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨f, f.continuous⟩]
    with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3]; rfl

private theorem toLp_contDiff_toLower {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : ContDiffTorus d L m₂ ℂ) :
    ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ
        ⟨ContDiffTorus.toLower h f, (ContDiffTorus.toLower h f).continuous⟩ =
      ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩ := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L)
      ⟨ContDiffTorus.toLower h f, (ContDiffTorus.toLower h f).continuous⟩,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨f, f.continuous⟩]
    with z hz1 hz2
  rw [hz1, hz2, ContinuousMap.coe_mk, ContinuousMap.coe_mk, ContDiffTorus.toLower_apply]

private theorem norm_toLp_contDiff_le (f : ContDiffTorus d L 0 ℂ) :
    ‖ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩‖ ≤
      Real.sqrt (L ^ d) * ‖f‖ := by
  let fLp : Lp ℂ 2 (periodicBoxMeasure d L) :=
    ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩
  have hsq : ‖fLp‖ ^ 2 ≤ (Real.sqrt (L ^ d) * ‖f‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hL.out.le d)]
    have hre : ‖fLp‖ ^ 2 = (⟪fLp, fLp⟫_ℂ).re := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [hre, L2.inner_def, integral_periodicBoxMeasure hL.out.le, Complex.real_smul,
      Complex.re_ofReal_mul]
    have hae : (fun x : UnitAddTorus (Fin d) ↦ ⟪fLp x, fLp x⟫_ℂ) =ᵐ[volume]
        fun x ↦ ⟪f x, f x⟫_ℂ := by
      filter_upwards [(ae_periodicBoxMeasure_iff hL.out).1
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨f, f.continuous⟩)]
        with x hx
      have hx' : fLp x = f x := hx; rw [hx']
    have hint : Integrable (fun x : UnitAddTorus (Fin d) ↦ ⟪f x, f x⟫_ℂ) :=
      (f.continuous.inner f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hre_int := (Complex.reCLM.integral_comp_comm hint).symm
    simp only [Complex.reCLM_apply] at hre_int
    have hbound : (∫ x : UnitAddTorus (Fin d), ⟪fLp x, fLp x⟫_ℂ).re ≤ ‖f‖ ^ 2 := by
      rw [integral_congr_ae hae, hre_int]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ ?_)
        (integrable_const (‖f‖ ^ 2)) (Eventually.of_forall fun x ↦ ?_)).trans_eq
        (by simp [MeasureTheory.probReal_univ])
      · rw [← RCLike.re_eq_complex_re]; exact inner_self_nonneg
      · rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (ContDiffTorus.norm_apply_le f x) 2
    exact mul_le_mul_of_nonneg_left hbound (pow_nonneg hL.out.le d)
  nlinarith [norm_nonneg fLp, mul_nonneg (Real.sqrt_nonneg (L ^ d)) (norm_nonneg f)]

private def ofContDiffAux : (m : ℕ) →
    { Lf : ContDiffTorus d L m ℂ →L[ℂ] TorusSobolev d L m //
      (∀ f, (Lf f).val =
        ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩) ∧
      (∀ f, ‖Lf f‖ ≤ Real.sqrt (L ^ d) * (d + 1 : ℝ) ^ m * ‖f‖) }
  | 0 =>
      have h0 (f : ContDiffTorus d L 0 ℂ) :
          ‖(⟨ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩,
            memTorusSobolev_zero_order hL.out _⟩ : TorusSobolev d L 0)‖ ≤
            Real.sqrt (L ^ d) * ‖f‖ := by
        rw [norm_zero_order, toL2_apply]; exact norm_toLp_contDiff_le f
      ⟨LinearMap.mkContinuous
        { toFun := fun f ↦
            ⟨ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩,
              memTorusSobolev_zero_order hL.out _⟩
          map_add' := fun f g ↦ TorusSobolev.ext (toLp_contDiff_add f g)
          map_smul' := fun c f ↦ TorusSobolev.ext (toLp_contDiff_smul c f) }
        (Real.sqrt (L ^ d)) h0, fun _ ↦ rfl, fun f ↦ by rw [_root_.pow_zero, mul_one]; exact h0 f⟩
  | m + 1 =>
      let prev := ofContDiffAux m
      have h_coeff (f : ContDiffTorus d L (m + 1) ℂ) (i : Fin d) (k : Fin d → ℤ) :
          mFourierCoeff (prev.1 (ContDiffTorus.coordDeriv i f)).val k =
            modeFreqL d L i k *
              mFourierCoeff (prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f)).val k := by
        rw [prev.2.1, prev.2.1, mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
            (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) _)) k,
          mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
            (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) _)) k]
        have hc1 : ⇑(⟨ContDiffTorus.coordDeriv i f,
            (ContDiffTorus.coordDeriv i f).continuous⟩ : C(UnitAddTorus (Fin d), ℂ)) =
            ⇑(ContDiffTorus.coordDeriv i f) := rfl
        have hc2 : ⇑(⟨ContDiffTorus.toLower (Nat.le_succ m) f,
            (ContDiffTorus.toLower (Nat.le_succ m) f).continuous⟩ : C(UnitAddTorus (Fin d), ℂ)) =
            ⇑f := ContDiffTorus.coe_toLower (Nat.le_succ m) f
        rw [hc1, hc2]
        exact mFourierCoeff_eq_modeFreqL_mul_of_hasDerivAt i f.continuous
          (ContDiffTorus.coordDeriv i f).continuous (ContDiffTorus.hasDerivAt_coordDeriv i f) k
      let fn : ContDiffTorus d L (m + 1) ℂ → TorusSobolev d L (m + 1) := fun f ↦
        liftOfPartialDeriv (prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f))
          (fun i ↦ prev.1 (ContDiffTorus.coordDeriv i f)) (h_coeff f)
      have hval (f : ContDiffTorus d L (m + 1) ℂ) :
          (fn f).val = ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ
            ⟨f, f.continuous⟩ := by
        dsimp only [fn]; rw [val_liftOfPartialDeriv, prev.2.1, toLp_contDiff_toLower]
      have hnorm (f : ContDiffTorus d L (m + 1) ℂ) :
          ‖fn f‖ ≤ Real.sqrt (L ^ d) * (d + 1 : ℝ) ^ (m + 1) * ‖f‖ := by
        let C : ℝ := Real.sqrt (L ^ d) * (d + 1 : ℝ) ^ m
        have hC0 : 0 ≤ C := by positivity
        have h0 : ‖prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f)‖ ≤ C * ‖f‖ :=
          (prev.2.2 _).trans (mul_le_mul_of_nonneg_left (ContDiffTorus.norm_toLower_le _ f) hC0)
        have hi (i : Fin d) : ‖prev.1 (ContDiffTorus.coordDeriv i f)‖ ≤ C * ‖f‖ :=
          (prev.2.2 _).trans
            (mul_le_mul_of_nonneg_left (ContDiffTorus.norm_coordDeriv_le i f) hC0)
        have hi_sq : ∑ i : Fin d, ‖prev.1 (ContDiffTorus.coordDeriv i f)‖ ^ 2 ≤
            (d : ℝ) * (C * ‖f‖) ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hi i) 2).trans_eq
            (by simp)
        have hsq : ‖fn f‖ ^ 2 ≤ ((d + 1 : ℝ) * C * ‖f‖) ^ 2 := by
          rw [norm_sq_succ_eq_toLower_add_sum_partialDerivL]
          dsimp only [fn]; rw [toLower_liftOfPartialDeriv]
          simp_rw [partialDerivL_liftOfPartialDeriv]
          have hd1 : (1 + (d : ℝ)) ≤ (d + 1 : ℝ) ^ 2 := by nlinarith
          calc
            _ ≤ (C * ‖f‖) ^ 2 + (d : ℝ) * (C * ‖f‖) ^ 2 :=
                add_le_add (pow_le_pow_left₀ (norm_nonneg _) h0 2) hi_sq
            _ = (1 + (d : ℝ)) * (C * ‖f‖) ^ 2 := by ring
            _ ≤ (d + 1 : ℝ) ^ 2 * (C * ‖f‖) ^ 2 := mul_le_mul_of_nonneg_right hd1 (sq_nonneg _)
            _ = ((d + 1 : ℝ) * C * ‖f‖) ^ 2 := by ring
        have hrhs : (d + 1 : ℝ) * C * ‖f‖ = Real.sqrt (L ^ d) * (d + 1 : ℝ) ^ (m + 1) * ‖f‖ := by
          dsimp only [C]; rw [_root_.pow_succ]; ring
        rw [← hrhs]
        nlinarith [norm_nonneg (fn f),
          mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ d + 1) hC0) (norm_nonneg f)]
      ⟨LinearMap.mkContinuous
        { toFun := fn
          map_add' := fun f g ↦ TorusSobolev.ext <| by
            rw [val_add, hval, hval, hval]; exact toLp_contDiff_add f g
          map_smul' := fun c f ↦ TorusSobolev.ext <| by
            rw [RingHom.id_apply, val_smul, hval, hval]; exact toLp_contDiff_smul c f }
        (Real.sqrt (L ^ d) * (d + 1 : ℝ) ^ (m + 1)) hnorm, hval, hnorm⟩

end TorusSobolev

end SmoothEmbedding

section SmoothEmbeddingAPI

namespace TorusSobolev

/-- Continuous complex-linear Sobolev embedding `ContDiffTorus d L m ℂ →L[ℂ] TorusSobolev d L m`
for every regularity order `m : ℕ`. -/
def ofContDiff (d : ℕ) (L : ℝ) [Fact (0 < L)] (m : ℕ) :
    ContDiffTorus d L m ℂ →L[ℂ] TorusSobolev d L m :=
  (ofContDiffAux (d := d) (L := L) m).1

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

/-- Underlying `Lp` value of `ofContDiff d L m f`. -/
theorem val_ofContDiff {m : ℕ} (f : ContDiffTorus d L m ℂ) :
    (ofContDiff d L m f).val =
      ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨f, f.continuous⟩ :=
  (ofContDiffAux (d := d) (L := L) m).2.1 f

/-- Almost-everywhere pointwise identification of `ofContDiff d L m f`. -/
theorem coeFn_ofContDiff {m : ℕ} (f : ContDiffTorus d L m ℂ) :
    ((ofContDiff d L m f).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L] ⇑f := by
  rw [val_ofContDiff]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨f, f.continuous⟩

/-- Fourier coefficients of `ofContDiff d L m f` agree with those of `f`. -/
@[simp] theorem mFourierCoeff_ofContDiff {m : ℕ} (f : ContDiffTorus d L m ℂ) (k : Fin d → ℤ) :
    mFourierCoeff (ofContDiff d L m f).val k = mFourierCoeff (⇑f) k :=
  mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 (coeFn_ofContDiff f)) k

/-- Quantitative operator norm bound for `ofContDiff d L m`:
`‖ofContDiff d L m f‖ ≤ Real.sqrt (L ^ d) * (d + 1 : ℝ) ^ m * ‖f‖`. -/
theorem norm_ofContDiff_le {m : ℕ} (f : ContDiffTorus d L m ℂ) :
    ‖ofContDiff d L m f‖ ≤ Real.sqrt (L ^ d) * (d + 1 : ℝ) ^ m * ‖f‖ :=
  (ofContDiffAux (d := d) (L := L) m).2.2 f

/-- Continuous representative of `ofContDiff d L m f` when `d < 2 * m`. -/
@[simp] theorem toCont_ofContDiff {m : ℕ} (hm : d < 2 * m) (f : ContDiffTorus d L m ℂ) :
    toCont hm (ofContDiff d L m f) = ⟨f, f.continuous⟩ := by
  have hae : ((toCont hm (ofContDiff d L m f) : C(UnitAddTorus (Fin d), ℂ)) :
      UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] ⇑f :=
    (ae_periodicBoxMeasure_iff hL.out).1
      ((coeFn_toCont hm (ofContDiff d L m f)).symm.trans (coeFn_ofContDiff f))
  have hfun : (toCont hm (ofContDiff d L m f) : UnitAddTorus (Fin d) → ℂ) = ⇑f :=
    Measure.eq_of_ae_eq hae (toCont hm (ofContDiff d L m f)).continuous f.continuous
  ext z; exact congrFun hfun z

/-- Pointwise evaluation of `toCont hm (ofContDiff d L m f)`. -/
theorem toCont_ofContDiff_apply {m : ℕ} (hm : d < 2 * m) (f : ContDiffTorus d L m ℂ)
    (z : UnitAddTorus (Fin d)) : toCont hm (ofContDiff d L m f) z = f z := by simp

/-- `ofContDiff` commutes with order-lowering `toLower`. -/
@[simp] theorem toLower_ofContDiff {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : ContDiffTorus d L m₂ ℂ) :
    toLower h (ofContDiff d L m₂ f) = ofContDiff d L m₁ (ContDiffTorus.toLower h f) := by
  apply TorusSobolev.ext; rw [val_toLower, val_ofContDiff, val_ofContDiff, toLp_contDiff_toLower]

/-- `ofContDiff` intertwines `ContDiffTorus.coordDeriv` with `partialDerivL`. -/
@[simp] theorem partialDerivL_ofContDiff {m : ℕ} (i : Fin d) (f : ContDiffTorus d L (m + 1) ℂ) :
    partialDerivL d L m i (ofContDiff d L (m + 1) f) =
      ofContDiff d L m (ContDiffTorus.coordDeriv i f) := by
  apply TorusSobolev.ext; refine eq_of_mFourierCoeff_eq_periodic hL.out fun k ↦ ?_
  rw [mFourierCoeff_partialDerivL, mFourierCoeff_ofContDiff, mFourierCoeff_ofContDiff]
  exact (mFourierCoeff_eq_modeFreqL_mul_of_hasDerivAt i f.continuous
    (ContDiffTorus.coordDeriv i f).continuous (ContDiffTorus.hasDerivAt_coordDeriv i f) k).symm

/-- `ofContDiff` intertwines `ContDiffTorus.laplacian` with `laplacianL`. -/
@[simp] theorem laplacianL_ofContDiff {m : ℕ} (f : ContDiffTorus d L (m + 2) ℂ) :
    laplacianL d L m (ofContDiff d L (m + 2) f) =
      ofContDiff d L m (ContDiffTorus.laplacian f) := by
  rw [laplacianL_eq_sum_partialDerivL, ContDiffTorus.laplacian_apply_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDerivL_ofContDiff, partialDerivL_ofContDiff]

/-- `ofContDiff` maps smooth constants to Sobolev constants. -/
@[simp] theorem ofContDiff_const {m : ℕ} (c : ℂ) :
    ofContDiff d L m (ContDiffTorus.const c) = const d L m c := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_ofContDiff (ContDiffTorus.const (d := d) (L := L) (r := m) c),
    coeFn_const d L m c] with z hz1 hz2
  rw [hz1, hz2, ContDiffTorus.const_apply]

/-- `ofContDiff` maps `ContDiffTorus.fourierMode k` to `TorusSobolev.monomial d L m k`. -/
@[simp] theorem ofContDiff_fourierMode {m : ℕ} (k : Fin d → ℤ) :
    ofContDiff d L m (ContDiffTorus.fourierMode k) = monomial d L m k := by
  apply TorusSobolev.ext; rw [val_ofContDiff, val_monomial]
  congr 1; ext z; exact ContDiffTorus.fourierMode_apply k z

/-- `ofContDiff` is a complex algebra homomorphism when `d < 2 * m`. -/
@[simp] theorem ofContDiff_mul {m : ℕ} (hm : d < 2 * m) (f g : ContDiffTorus d L m ℂ) :
    ofContDiff d L m (ContDiffTorus.mul f g) =
      mul hm (ofContDiff d L m f) (ofContDiff d L m g) := by
  apply toCont_injective hm; ext z
  simp only [toCont_ofContDiff, ContinuousMap.coe_mk, ContDiffTorus.mul_apply, toCont_mul]

/-- `ofContDiff` intertwines `ContDiffTorus.exp` with `TorusSobolev.exp` when `d < 2 * m`. -/
@[simp] theorem ofContDiff_exp {m : ℕ} (hm : d < 2 * m) (φ : ContDiffTorus d L m ℂ) :
    ofContDiff d L m (ContDiffTorus.exp φ) = exp hm (ofContDiff d L m φ) := by
  apply toCont_injective hm; ext z
  simp only [toCont_ofContDiff, ContinuousMap.coe_mk, ContDiffTorus.exp_apply, toCont_exp]

/-- Smooth functions of any higher order `r ≥ m` embed densely into `TorusSobolev d L m`. -/
theorem denseRange_ofContDiff_comp_toLower {m r : ℕ} (hmr : m ≤ r) :
    DenseRange (((ofContDiff d L m).restrictScalars ℝ).comp (ContDiffTorus.toLower hmr)) := by
  refine dense_iff_closure_eq.2 (Set.eq_univ_iff_forall.2 fun u ↦ ?_)
  rw [mem_closure_iff_nhds]; intro U hU
  obtain ⟨S, hS⟩ := ((tendsto_freqTrunc u).eventually hU).exists
  refine ⟨freqTrunc S u, hS, ∑ k ∈ S, mFourierCoeff u.val k • ContDiffTorus.fourierMode k, ?_⟩
  change ofContDiff d L m (ContDiffTorus.toLower hmr
    (∑ k ∈ S, mFourierCoeff u.val k • ContDiffTorus.fourierMode k)) = freqTrunc S u
  have hlow : ContDiffTorus.toLower hmr
      (∑ k ∈ S, mFourierCoeff u.val k • ContDiffTorus.fourierMode (d := d) (L := L) (r := r) k) =
      ∑ k ∈ S, mFourierCoeff u.val k •
        ContDiffTorus.fourierMode (d := d) (L := L) (r := m) k := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContDiffTorus.toLower_smul_complex, ContDiffTorus.toLower_fourierMode]
  rw [hlow, map_sum]; simp only [map_smul, ofContDiff_fourierMode]
  exact (freqTrunc_eq_sum_monomial S u).symm

/-- `ofContDiff d L m` has dense range in `TorusSobolev d L m`. -/
theorem denseRange_ofContDiff (m : ℕ) : DenseRange (ofContDiff d L m) := by
  rw [show ⇑(ofContDiff d L m) =
      ⇑(((ofContDiff d L m).restrictScalars ℝ).comp (ContDiffTorus.toLower (le_refl m))) from
    funext fun f ↦ by
      change ofContDiff d L m f = ofContDiff d L m (ContDiffTorus.toLower (le_refl m) f)
      rw [ContDiffTorus.toLower_refl]]
  exact denseRange_ofContDiff_comp_toLower (d := d) (L := L) (m := m) (r := m) le_rfl

/-- Every conjugation-invariant element `u : TorusSobolev d L m` (`TorusSobolev.conj u = u`) is
arbitrarily well approximated in $H^m$ by the embedding of a real-valued `ContDiffTorus d L r ℝ`
function for any `r ≥ m`. -/
theorem exists_ofContDiff_ofReal_near {m r : ℕ} (hmr : m ≤ r)
    {u : TorusSobolev d L m} (hu : TorusSobolev.conj u = u) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ContDiffTorus d L r ℝ,
      ‖ofContDiff d L m (ContDiffTorus.ofReal (ContDiffTorus.toLower hmr f)) - u‖ < ε := by
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.1 (tendsto_freqTrunc u) ε hε
  let S : Finset (Fin d → ℤ) := S₀ ∪ S₀.image (-·)
  have hS_dist : ‖freqTrunc S u - u‖ < ε := by
    simpa only [dist_eq_norm] using hS₀ S Finset.subset_union_left
  have hS_neg : ∀ k ∈ S, -k ∈ S := by
    intro k hk; rcases Finset.mem_union.1 hk with hk0 | hk1
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, hk0, rfl⟩)
    · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hk1
      rw [neg_neg]; exact Finset.mem_union_left _ hk'
  have hcoeff_conj (k : Fin d → ℤ) :
      starRingEnd ℂ (mFourierCoeff u.val k) = mFourierCoeff u.val (-k) := by
    have hc := mFourierCoeff_conj u (-k); rw [hu, neg_neg] at hc; exact hc.symm
  let f : ContDiffTorus d L r ℝ :=
    ∑ k ∈ S, ((mFourierCoeff u.val k).re • ContDiffTorus.cosMode k -
      (mFourierCoeff u.val k).im • ContDiffTorus.sinMode k)
  refine ⟨f, ?_⟩
  have hofReal : ContDiffTorus.ofReal (ContDiffTorus.toLower hmr f) =
      ∑ k ∈ S, mFourierCoeff u.val k • ContDiffTorus.fourierMode k := by
    ext z
    let w : ℂ := ∑ k ∈ S, mFourierCoeff u.val k * mFourier k z
    have hw_real : starRingEnd ℂ w = w := by
      dsimp only [w]; rw [map_sum]
      refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hS_neg k hk)
        (fun _ _ _ _ h ↦ neg_inj.1 h) (fun k hk ↦ ⟨-k, hS_neg k hk, neg_neg k⟩) fun k _ ↦ ?_
      rw [map_mul, hcoeff_conj, ← mFourier_neg]
    have hw_im : w.im = 0 := by
      have him := congrArg Complex.im hw_real; simp only [Complex.conj_im] at him; linarith
    have hre_sum : w.re = (ContDiffTorus.toLower hmr f) z := by
      dsimp only [w, f]; rw [ContDiffTorus.toLower_apply, Complex.re_sum, ContDiffTorus.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContDiffTorus.sub_apply, ContDiffTorus.smul_apply, ContDiffTorus.smul_apply,
        ContDiffTorus.cosMode_apply, ContDiffTorus.sinMode_apply, smul_eq_mul, smul_eq_mul,
        Complex.mul_re]
    have hw_eq : (w.re : ℂ) = w := Complex.ext rfl hw_im.symm
    rw [ContDiffTorus.ofReal_apply, ← hre_sum, hw_eq]
    dsimp only [w]; rw [ContDiffTorus.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContDiffTorus.smul_complex_apply, smul_eq_mul, ContDiffTorus.fourierMode_apply]
  rw [hofReal, map_sum]; simp only [map_smul, ofContDiff_fourierMode, ← freqTrunc_eq_sum_monomial]
  exact hS_dist

end TorusSobolev

end SmoothEmbeddingAPI

/-! ### 3. Smooth-Coefficient Multiplication `mulSmooth`, Leibniz Rules, and Transport Estimate -/

section SmoothMultiplicationAndLeibniz

variable {d : ℕ} {L : ℝ} [hL : Fact (0 < L)]

namespace TorusSobolev

/-- Multiplicative operator-norm constant `(2 * d + 2) ^ m` for `mulSmooth` on
`TorusSobolev d L m`. -/
def mulSmoothConst (d m : ℕ) : ℝ := (2 * d + 2 : ℝ) ^ m

/-- Definitional unfolding of `mulSmoothConst`. -/
theorem mulSmoothConst_def (d m : ℕ) : mulSmoothConst d m = (2 * d + 2 : ℝ) ^ m := by rfl

/-- `mulSmoothConst d m` is nonnegative. -/
theorem mulSmoothConst_nonneg (d m : ℕ) : 0 ≤ mulSmoothConst d m := by
  rw [mulSmoothConst_def]; positivity

/-- `mulSmoothConst d m` is strictly positive for all `d, m : ℕ`. -/
theorem mulSmoothConst_pos (d m : ℕ) : 0 < mulSmoothConst d m := by
  rw [mulSmoothConst_def]; positivity

private theorem memLp_mul_contDiff (f : ContDiffTorus d L 0 ℂ)
    (h : Lp ℂ 2 (periodicBoxMeasure d L)) :
    MemLp (fun z ↦ f z * h z) 2 (periodicBoxMeasure d L) :=
  MemLp.of_le_mul (Lp.memLp h)
    (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h))
    (Eventually.of_forall fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (ContDiffTorus.norm_apply_le f z) (norm_nonneg _))

private def mulL2Smooth (f : ContDiffTorus d L 0 ℂ) :
    Lp ℂ 2 (periodicBoxMeasure d L) →L[ℂ] Lp ℂ 2 (periodicBoxMeasure d L) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (memLp_mul_contDiff f h).toLp (fun z ↦ f z * h z)
      map_add' := fun h₁ h₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_contDiff f (h₁ + h₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_contDiff f h₁).toLp _)
            ((memLp_mul_contDiff f h₂).toLp _),
          (memLp_mul_contDiff f h₁).coeFn_toLp, (memLp_mul_contDiff f h₂).coeFn_toLp,
          Lp.coeFn_add h₁ h₂] with z hz0 hadd hz1 hz2 hadd'
        rw [hz0, hadd, Pi.add_apply, hz1, hz2, hadd', Pi.add_apply]; ring
      map_smul' := fun c h ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_contDiff f (c • h)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_contDiff f h).toLp _),
          (memLp_mul_contDiff f h).coeFn_toLp, Lp.coeFn_smul c h] with z hz0 hsm hz1 hsm'
        simp only [RingHom.id_apply] at hsm ⊢
        rw [hz0, hsm, Pi.smul_apply, hz1, hsm', Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    ‖f‖ fun h ↦ by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [(memLp_mul_contDiff f h).coeFn_toLp] with z hz
      change ‖((memLp_mul_contDiff f h).toLp (fun z ↦ f z * h z)) z‖ ≤ ‖f‖ * ‖h z‖
      rw [hz, norm_mul]
      exact mul_le_mul_of_nonneg_right (ContDiffTorus.norm_apply_le f z) (norm_nonneg _)

private theorem coeFn_mulL2Smooth (f : ContDiffTorus d L 0 ℂ)
    (h : Lp ℂ 2 (periodicBoxMeasure d L)) :
    ((mulL2Smooth f h : Lp ℂ 2 (periodicBoxMeasure d L)) : UnitAddTorus (Fin d) → ℂ) =ᵐ[
        periodicBoxMeasure d L] fun z ↦ f z * h z :=
  (memLp_mul_contDiff f h).coeFn_toLp

private theorem norm_mulL2Smooth_le (f : ContDiffTorus d L 0 ℂ)
    (h : Lp ℂ 2 (periodicBoxMeasure d L)) : ‖mulL2Smooth f h‖ ≤ ‖f‖ * ‖h‖ :=
  ((mulL2Smooth f).le_opNorm h).trans
    (mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _)
      (norm_nonneg h))

private theorem mulL2Smooth_toLp {r : ℕ} (f : ContDiffTorus d L 0 ℂ) (g : ContDiffTorus d L r ℂ) :
    mulL2Smooth f (ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ ⟨g, g.continuous⟩) =
      ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ
        ⟨ContDiffTorus.mul f (ContDiffTorus.toLower (Nat.zero_le r) g),
          (ContDiffTorus.mul f (ContDiffTorus.toLower (Nat.zero_le r) g)).continuous⟩ := by
  apply Lp.ext
  filter_upwards [coeFn_mulL2Smooth f _,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨g, g.continuous⟩,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L)
      ⟨ContDiffTorus.mul f (ContDiffTorus.toLower (Nat.zero_le r) g),
        (ContDiffTorus.mul f (ContDiffTorus.toLower (Nat.zero_le r) g)).continuous⟩] with
    z hz1 hz2 hz3
  rw [hz1, hz2, hz3, ContinuousMap.coe_mk, ContinuousMap.coe_mk, ContDiffTorus.mul_apply,
    ContDiffTorus.toLower_apply]

private abbrev MulSmoothBundle (m : ℕ) :=
  { op : ContDiffTorus d L m ℂ → TorusSobolev d L m →L[ℂ] TorusSobolev d L m //
    (∀ f u, (op f u).val = mulL2Smooth (ContDiffTorus.toLower (Nat.zero_le m) f) u.val) ∧
    (∀ f u, ‖op f u‖ ≤ mulSmoothConst d m * ‖f‖ * ‖u‖) }

private def mulSmoothZero : MulSmoothBundle (d := d) (L := L) 0 :=
  have h0 (f : ContDiffTorus d L 0 ℂ) (u : TorusSobolev d L 0) :
      ‖(⟨mulL2Smooth f u.val, memTorusSobolev_zero_order hL.out _⟩ :
        TorusSobolev d L 0)‖ ≤ ‖f‖ * ‖u‖ := by
    rw [norm_zero_order, toL2_apply]
    exact (norm_mulL2Smooth_le f u.val).trans
      (mul_le_mul_of_nonneg_left (norm_val_le u) (norm_nonneg f))
  ⟨fun f ↦ LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨mulL2Smooth f u.val, memTorusSobolev_zero_order hL.out _⟩
      map_add' := fun u v ↦ TorusSobolev.ext (map_add (mulL2Smooth f) u.val v.val)
      map_smul' := fun c u ↦ TorusSobolev.ext (map_smul (mulL2Smooth f) c u.val) }
    ‖f‖ (h0 f),
  fun _ _ ↦ by dsimp only; rw [ContDiffTorus.toLower_refl]; rfl,
  fun f u ↦ by rw [mulSmoothConst_def, _root_.pow_zero, one_mul]; exact h0 f u⟩

private theorem mulSmoothSucc_coeff {m : ℕ} (prev : MulSmoothBundle (d := d) (L := L) m)
    (f : ContDiffTorus d L (m + 1) ℂ) (u : TorusSobolev d L (m + 1)) (i : Fin d) (k : Fin d → ℤ) :
    mFourierCoeff (prev.1 (ContDiffTorus.coordDeriv i f) (toLower (Nat.le_succ m) u) +
        prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f) (partialDerivL d L m i u)).val k =
      modeFreqL d L i k * mFourierCoeff (prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f)
        (toLower (Nat.le_succ m) u)).val k := by
  let L1 : TorusSobolev d L (m + 1) →L[ℂ] ℂ := (coeffCLM k).comp
    ((prev.1 (ContDiffTorus.coordDeriv i f)).comp (toLower (Nat.le_succ m)) +
      (prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f)).comp (partialDerivL d L m i))
  let L2 : TorusSobolev d L (m + 1) →L[ℂ] ℂ := (modeFreqL d L i k • (coeffCLM k)).comp
    ((prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f)).comp (toLower (Nat.le_succ m)))
  have h_contDiff (p : ContDiffTorus d L (m + 1) ℂ) :
      L1 (ofContDiff d L (m + 1) p) = L2 (ofContDiff d L (m + 1) p) := by
    simp only [L1, L2, ContinuousLinearMap.comp_apply, add_apply, smul_apply, coeffCLM_apply,
      smul_eq_mul]
    rw [val_add, prev.2.1, prev.2.1, prev.2.1, toLower_ofContDiff, partialDerivL_ofContDiff,
      val_ofContDiff, val_ofContDiff, mulL2Smooth_toLp, mulL2Smooth_toLp, mulL2Smooth_toLp,
      mFourierCoeff_add_periodic hL.out]
    have htoLp_coeff (q : ContDiffTorus d L 0 ℂ) :
        mFourierCoeff (ContinuousMap.toLp (E := ℂ) 2 (periodicBoxMeasure d L) ℂ
          ⟨q, q.continuous⟩) k = mFourierCoeff (⇑q) k :=
      mFourierCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (periodicBoxMeasure d L) ⟨q, q.continuous⟩)) k
    rw [htoLp_coeff, htoLp_coeff, htoLp_coeff]
    let fg : ContDiffTorus d L (m + 1) ℂ := ContDiffTorus.mul f p
    let A := ContDiffTorus.mul
      (ContDiffTorus.toLower (Nat.zero_le m) (ContDiffTorus.coordDeriv i f))
      (ContDiffTorus.toLower (Nat.zero_le m) (ContDiffTorus.toLower (Nat.le_succ m) p))
    let B := ContDiffTorus.mul
      (ContDiffTorus.toLower (Nat.zero_le m) (ContDiffTorus.toLower (Nat.le_succ m) f))
      (ContDiffTorus.toLower (Nat.zero_le m) (ContDiffTorus.coordDeriv i p))
    have hadd_fn : (⇑A + ⇑B) = ⇑(ContDiffTorus.coordDeriv i fg) := by
      ext z; simp only [A, B, fg, Pi.add_apply, ContDiffTorus.coordDeriv_mul,
        ContDiffTorus.add_apply, ContDiffTorus.mul_apply, ContDiffTorus.toLower_apply]
    have hbase_fn : ⇑(ContDiffTorus.mul
          (ContDiffTorus.toLower (Nat.zero_le m) (ContDiffTorus.toLower (Nat.le_succ m) f))
          (ContDiffTorus.toLower (Nat.zero_le m) (ContDiffTorus.toLower (Nat.le_succ m) p))) =
        ⇑fg := by ext z; simp only [fg, ContDiffTorus.mul_apply, ContDiffTorus.toLower_apply]
    have hadd_coeff : mFourierCoeff (⇑A) k + mFourierCoeff (⇑B) k =
        mFourierCoeff (⇑(ContDiffTorus.coordDeriv i fg)) k := by
      rw [← hadd_fn]
      simp only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, Pi.add_apply, smul_add]
      exact (integral_add
        (((mFourier (-k)).continuous.smul A.continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _))
        (((mFourier (-k)).continuous.smul B.continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _))).symm
    rw [hadd_coeff, hbase_fn]
    exact mFourierCoeff_eq_modeFreqL_mul_of_hasDerivAt i fg.continuous
      (ContDiffTorus.coordDeriv i fg).continuous (ContDiffTorus.hasDerivAt_coordDeriv i fg) k
  have htrunc (S : Finset (Fin d → ℤ)) : L1 (freqTrunc S u) = L2 (freqTrunc S u) := by
    let pS : ContDiffTorus d L (m + 1) ℂ :=
      ∑ n ∈ S, mFourierCoeff u.val n • ContDiffTorus.fourierMode n
    have hpS : ofContDiff d L (m + 1) pS = freqTrunc S u := by
      rw [map_sum]; simp only [map_smul, ofContDiff_fourierMode]
      exact (freqTrunc_eq_sum_monomial S u).symm
    rw [← hpS]; exact h_contDiff pS
  have hL1 : L1 u = mFourierCoeff
      (prev.1 (ContDiffTorus.coordDeriv i f) (toLower (Nat.le_succ m) u) +
        prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f) (partialDerivL d L m i u)).val k := by
    simp only [L1, ContinuousLinearMap.comp_apply, add_apply, coeffCLM_apply]
  have hL2 : L2 u = modeFreqL d L i k * mFourierCoeff
      (prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f) (toLower (Nat.le_succ m) u)).val k := by
    simp only [L2, ContinuousLinearMap.comp_apply, smul_apply, coeffCLM_apply, smul_eq_mul]
  rw [← hL1, ← hL2]
  exact tendsto_nhds_unique ((L1.continuous.tendsto u).comp (tendsto_freqTrunc u))
    (((L2.continuous.tendsto u).comp (tendsto_freqTrunc u)).congr fun S ↦ (htrunc S).symm)

private def mulSmoothSuccFun {m : ℕ} (prev : MulSmoothBundle (d := d) (L := L) m)
    (f : ContDiffTorus d L (m + 1) ℂ) (u : TorusSobolev d L (m + 1)) : TorusSobolev d L (m + 1) :=
  liftOfPartialDeriv
    (prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f) (toLower (Nat.le_succ m) u))
    (fun i ↦ prev.1 (ContDiffTorus.coordDeriv i f) (toLower (Nat.le_succ m) u) +
      prev.1 (ContDiffTorus.toLower (Nat.le_succ m) f) (partialDerivL d L m i u))
    (mulSmoothSucc_coeff prev f u)

private theorem norm_mulSmoothSuccFun_le {m : ℕ} (prev : MulSmoothBundle (d := d) (L := L) m)
    (f : ContDiffTorus d L (m + 1) ℂ) (u : TorusSobolev d L (m + 1)) :
    ‖mulSmoothSuccFun prev f u‖ ≤ mulSmoothConst d (m + 1) * ‖f‖ * ‖u‖ := by
  let C : ℝ := mulSmoothConst d m
  have hC0 : 0 ≤ C := mulSmoothConst_nonneg d m
  let u₀ : TorusSobolev d L m := toLower (Nat.le_succ m) u
  let f₀ : ContDiffTorus d L m ℂ := ContDiffTorus.toLower (Nat.le_succ m) f
  have hf0 : ‖f₀‖ ≤ ‖f‖ := ContDiffTorus.norm_toLower_le _ f
  have h0 : ‖prev.1 f₀ u₀‖ ≤ C * ‖f‖ * ‖u₀‖ :=
    (prev.2.2 f₀ u₀).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf0 hC0) (norm_nonneg u₀))
  have h0_sq : ‖prev.1 f₀ u₀‖ ^ 2 ≤ (C * ‖f‖) ^ 2 * ‖u₀‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans_eq (by ring)
  have hi_sq (i : Fin d) :
      ‖prev.1 (ContDiffTorus.coordDeriv i f) u₀ + prev.1 f₀ (partialDerivL d L m i u)‖ ^ 2 ≤
        2 * (C * ‖f‖) ^ 2 * (‖u₀‖ ^ 2 + ‖partialDerivL d L m i u‖ ^ 2) := by
    have h1 : ‖prev.1 (ContDiffTorus.coordDeriv i f) u₀‖ ≤ C * ‖f‖ * ‖u₀‖ :=
      (prev.2.2 _ u₀).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ContDiffTorus.norm_coordDeriv_le i f) hC0) (norm_nonneg u₀))
    have h2 : ‖prev.1 f₀ (partialDerivL d L m i u)‖ ≤ C * ‖f‖ * ‖partialDerivL d L m i u‖ :=
      (prev.2.2 f₀ _).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf0 hC0) (norm_nonneg _))
    have hnorm := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hsq1 : ‖prev.1 (ContDiffTorus.coordDeriv i f) u₀ +
        prev.1 f₀ (partialDerivL d L m i u)‖ ^ 2 ≤
        (C * ‖f‖ * ‖u₀‖ + C * ‖f‖ * ‖partialDerivL d L m i u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (C * ‖f‖ * ‖u₀‖ - C * ‖f‖ * ‖partialDerivL d L m i u‖)]
  have hsum_i : ∑ i : Fin d, ‖prev.1 (ContDiffTorus.coordDeriv i f) u₀ +
        prev.1 f₀ (partialDerivL d L m i u)‖ ^ 2 ≤
      2 * (C * ‖f‖) ^ 2 * ((d : ℝ) * ‖u₀‖ ^ 2 + ∑ i : Fin d, ‖partialDerivL d L m i u‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ ↦ hi_sq i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  let A : ℝ := (C * ‖f‖) ^ 2
  let B : ℝ := ‖u₀‖ ^ 2
  let S : ℝ := ∑ i : Fin d, ‖partialDerivL d L m i u‖ ^ 2
  have hu_norm : B + S = ‖u‖ ^ 2 := (norm_sq_succ_eq_toLower_add_sum_partialDerivL u).symm
  have hsq : ‖mulSmoothSuccFun prev f u‖ ^ 2 ≤ ((2 * (d : ℝ) + 2) * C * ‖f‖ * ‖u‖) ^ 2 := by
    rw [norm_sq_succ_eq_toLower_add_sum_partialDerivL]
    dsimp only [mulSmoothSuccFun]; rw [toLower_liftOfPartialDeriv]
    simp_rw [partialDerivL_liftOfPartialDeriv]
    have hcomb : ‖prev.1 f₀ u₀‖ ^ 2 + ∑ i : Fin d,
        ‖prev.1 (ContDiffTorus.coordDeriv i f) u₀ + prev.1 f₀ (partialDerivL d L m i u)‖ ^ 2 ≤
        (2 * (d : ℝ) + 2) * A * (B + S) := by
      have hA0 : 0 ≤ A := sq_nonneg _
      have hB0 : 0 ≤ B := sq_nonneg _
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hA0) hS0]
    rw [hu_norm] at hcomb
    have h2d : (2 * (d : ℝ) + 2) ≤ (2 * (d : ℝ) + 2) ^ 2 := by
      have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith
    have hcomb2 : (2 * (d : ℝ) + 2) * A * ‖u‖ ^ 2 ≤ (2 * (d : ℝ) + 2) ^ 2 * A * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2d (sq_nonneg _)) (sq_nonneg _)
    exact (hcomb.trans hcomb2).trans_eq (by dsimp only [A]; ring)
  have hrhs : (2 * (d : ℝ) + 2) * C * ‖f‖ * ‖u‖ = mulSmoothConst d (m + 1) * ‖f‖ * ‖u‖ := by
    dsimp only [C]; rw [mulSmoothConst_def, mulSmoothConst_def, _root_.pow_succ]; ring
  rw [← hrhs]
  nlinarith [norm_nonneg (mulSmoothSuccFun prev f u),
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ) + 2) hC0)
      (norm_nonneg f)) (norm_nonneg u)]

private def mulSmoothSucc {m : ℕ} (prev : MulSmoothBundle (d := d) (L := L) m) :
    MulSmoothBundle (d := d) (L := L) (m + 1) :=
  have hval (f : ContDiffTorus d L (m + 1) ℂ) (u : TorusSobolev d L (m + 1)) :
      (mulSmoothSuccFun prev f u).val =
        mulL2Smooth (ContDiffTorus.toLower (Nat.zero_le (m + 1)) f) u.val := by
    dsimp only [mulSmoothSuccFun]
    rw [val_liftOfPartialDeriv, prev.2.1, ContDiffTorus.toLower_toLower, val_toLower]
  ⟨fun f ↦ LinearMap.mkContinuous
    { toFun := mulSmoothSuccFun prev f
      map_add' := fun u v ↦ TorusSobolev.ext <| by
        rw [val_add, hval, hval, hval, val_add, map_add]
      map_smul' := fun c u ↦ TorusSobolev.ext <| by
        rw [RingHom.id_apply, val_smul, hval, hval, val_smul, map_smul] }
    (mulSmoothConst d (m + 1) * ‖f‖) (norm_mulSmoothSuccFun_le prev f),
  hval, norm_mulSmoothSuccFun_le prev⟩

private def mulSmoothAux : (m : ℕ) → MulSmoothBundle (d := d) (L := L) m
  | 0 => mulSmoothZero
  | m + 1 => mulSmoothSucc (mulSmoothAux m)

/-- Continuous complex-linear multiplication by a smooth function `f : ContDiffTorus d L m ℂ`
on `TorusSobolev d L m` for every regularity order `m : ℕ`. -/
def mulSmooth {m : ℕ} (f : ContDiffTorus d L m ℂ) :
    TorusSobolev d L m →L[ℂ] TorusSobolev d L m :=
  (mulSmoothAux (d := d) (L := L) m).1 f

private theorem val_mulSmooth {m : ℕ} (f : ContDiffTorus d L m ℂ) (u : TorusSobolev d L m) :
    (mulSmooth f u).val = mulL2Smooth (ContDiffTorus.toLower (Nat.zero_le m) f) u.val :=
  (mulSmoothAux (d := d) (L := L) m).2.1 f u

/-- Almost-everywhere pointwise characterization of `mulSmooth f u`. -/
theorem coeFn_mulSmooth {m : ℕ} (f : ContDiffTorus d L m ℂ) (u : TorusSobolev d L m) :
    ((mulSmooth f u).val : UnitAddTorus (Fin d) → ℂ) =ᵐ[periodicBoxMeasure d L]
      fun z ↦ f z * u.val z := by
  rw [val_mulSmooth]
  filter_upwards [coeFn_mulL2Smooth (ContDiffTorus.toLower (Nat.zero_le m) f) u.val] with z hz
  rw [hz, ContDiffTorus.toLower_apply]

/-- Quantitative operator-norm estimate for `mulSmooth`:
`‖mulSmooth f u‖ ≤ mulSmoothConst d m * ‖f‖ * ‖u‖`. -/
theorem norm_mulSmooth_le {m : ℕ} (f : ContDiffTorus d L m ℂ) (u : TorusSobolev d L m) :
    ‖mulSmooth f u‖ ≤ mulSmoothConst d m * ‖f‖ * ‖u‖ :=
  (mulSmoothAux (d := d) (L := L) m).2.2 f u

/-- When `d < 2 * m`, `mulSmooth f u` agrees with Banach-algebra multiplication
`mul hm (ofContDiff d L m f) u`. -/
theorem mulSmooth_eq_mul {m : ℕ} (hm : d < 2 * m) (f : ContDiffTorus d L m ℂ)
    (u : TorusSobolev d L m) : mulSmooth f u = mul hm (ofContDiff d L m f) u := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_mulSmooth f u, coeFn_mul hm (ofContDiff d L m f) u,
    coeFn_ofContDiff f] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3]

/-- Multiplication by a smooth constant reduces to complex scalar multiplication. -/
@[simp] theorem mulSmooth_const {m : ℕ} (c : ℂ) (u : TorusSobolev d L m) :
    mulSmooth (ContDiffTorus.const (d := d) (L := L) (r := m) c) u = c • u := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_mulSmooth (ContDiffTorus.const (d := d) (L := L) (r := m) c) u,
    Lp.coeFn_smul c u.val] with z hz1 hz2
  rw [val_smul, hz1, hz2, ContDiffTorus.const_apply, Pi.smul_apply, smul_eq_mul]

/-- Multiplication by `ContDiffTorus.const 1` is the identity. -/
theorem mulSmooth_one {m : ℕ} (u : TorusSobolev d L m) :
    mulSmooth (ContDiffTorus.const (d := d) (L := L) (r := m) (1 : ℂ)) u = u := by simp

/-- Multiplication by `0` gives `0`. -/
@[simp] theorem mulSmooth_zero_left {m : ℕ} (u : TorusSobolev d L m) :
    mulSmooth (0 : ContDiffTorus d L m ℂ) u = 0 := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_mulSmooth (0 : ContDiffTorus d L m ℂ) u,
    Lp.coeFn_zero ℂ 2 (periodicBoxMeasure d L)] with z hz1 hz2
  rw [val_zero, hz1, hz2, ContDiffTorus.zero_apply, MulZeroClass.zero_mul, Pi.zero_apply]

/-- Additivity of `mulSmooth` in the smooth coefficient. -/
theorem mulSmooth_add_left {m : ℕ} (f g : ContDiffTorus d L m ℂ) (u : TorusSobolev d L m) :
    mulSmooth (f + g) u = mulSmooth f u + mulSmooth g u := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_mulSmooth (f + g) u, coeFn_mulSmooth f u, coeFn_mulSmooth g u,
    Lp.coeFn_add (mulSmooth f u).val (mulSmooth g u).val] with z hz0 hz1 hz2 hadd
  rw [val_add, hadd, hz0, Pi.add_apply, hz1, hz2, ContDiffTorus.add_apply]; ring

/-- Complex-scalar homogeneity of `mulSmooth` in the smooth coefficient. -/
theorem mulSmooth_smul_left {m : ℕ} (c : ℂ) (f : ContDiffTorus d L m ℂ) (u : TorusSobolev d L m) :
    mulSmooth (c • f) u = c • mulSmooth f u := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_mulSmooth (c • f) u, coeFn_mulSmooth f u,
    Lp.coeFn_smul c (mulSmooth f u).val] with z hz0 hz1 hsm
  rw [val_smul, hsm, hz0, Pi.smul_apply, hz1, ContDiffTorus.smul_complex_apply, smul_eq_mul,
    smul_eq_mul]; ring

/-- Finite-sum distributivity of `mulSmooth` in the smooth coefficient. -/
theorem mulSmooth_sum_left {ι : Type*} {m : ℕ} (s : Finset ι) (f : ι → ContDiffTorus d L m ℂ)
    (u : TorusSobolev d L m) : mulSmooth (∑ i ∈ s, f i) u = ∑ i ∈ s, mulSmooth (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, mulSmooth_add_left, ih, Finset.sum_insert ha]

/-- Composition of `mulSmooth` multiplies the smooth coefficients. -/
theorem mulSmooth_mulSmooth {m : ℕ} (f g : ContDiffTorus d L m ℂ) (u : TorusSobolev d L m) :
    mulSmooth f (mulSmooth g u) = mulSmooth (ContDiffTorus.mul f g) u := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_mulSmooth f (mulSmooth g u), coeFn_mulSmooth g u,
    coeFn_mulSmooth (ContDiffTorus.mul f g) u] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, ContDiffTorus.mul_apply]; ring

/-- `mulSmooth f` maps `ofContDiff d L m g` to `ofContDiff d L m (ContDiffTorus.mul f g)`. -/
theorem mulSmooth_ofContDiff {m : ℕ} (f g : ContDiffTorus d L m ℂ) :
    mulSmooth f (ofContDiff d L m g) = ofContDiff d L m (ContDiffTorus.mul f g) := by
  apply TorusSobolev.ext; apply Lp.ext
  filter_upwards [coeFn_mulSmooth f (ofContDiff d L m g), coeFn_ofContDiff g,
    coeFn_ofContDiff (ContDiffTorus.mul f g)] with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, ContDiffTorus.mul_apply]

/-- `toLower` commutes with `mulSmooth`. -/
@[simp] theorem toLower_mulSmooth {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : ContDiffTorus d L m₂ ℂ)
    (u : TorusSobolev d L m₂) :
    toLower h (mulSmooth f u) = mulSmooth (ContDiffTorus.toLower h f) (toLower h u) := by
  apply TorusSobolev.ext
  rw [val_toLower, val_mulSmooth, val_mulSmooth, ContDiffTorus.toLower_toLower, val_toLower]

private theorem mulSmooth_succ_eq {m : ℕ} (f : ContDiffTorus d L (m + 1) ℂ)
    (u : TorusSobolev d L (m + 1)) : mulSmooth f u = mulSmoothSuccFun (mulSmoothAux m) f u := rfl

/-- First-order Sobolev Leibniz rule for `partialDerivL d L m i (mulSmooth f u)`. -/
theorem partialDerivL_mulSmooth {m : ℕ} (i : Fin d) (f : ContDiffTorus d L (m + 1) ℂ)
    (u : TorusSobolev d L (m + 1)) :
    partialDerivL d L m i (mulSmooth f u) =
      mulSmooth (ContDiffTorus.coordDeriv i f) (toLower (Nat.le_succ m) u) +
        mulSmooth (ContDiffTorus.toLower (Nat.le_succ m) f) (partialDerivL d L m i u) := by
  rw [mulSmooth_succ_eq]; dsimp only [mulSmoothSuccFun]
  exact partialDerivL_liftOfPartialDeriv _ _ _ i

/-- Second-order Sobolev Leibniz rule for `laplacianL d L m (mulSmooth f u)`. -/
theorem laplacianL_mulSmooth {m : ℕ} (f : ContDiffTorus d L (m + 2) ℂ)
    (u : TorusSobolev d L (m + 2)) :
    laplacianL d L m (mulSmooth f u) =
      mulSmooth (ContDiffTorus.laplacian f) (toLower (by omega) u) +
        (2 : ℂ) • (∑ i : Fin d,
          mulSmooth (ContDiffTorus.toLower (Nat.le_succ m) (ContDiffTorus.coordDeriv i f))
            (partialDerivL d L m i (toLower (Nat.le_succ (m + 1)) u))) +
        mulSmooth (ContDiffTorus.toLower (by omega) f) (laplacianL d L m u) := by
  rw [laplacianL_eq_sum_partialDerivL]
  have hterm (i : Fin d) :
      partialDerivL d L m i (partialDerivL d L (m + 1) i (mulSmooth f u)) =
        mulSmooth (ContDiffTorus.coordDeriv i (ContDiffTorus.coordDeriv i f))
            (toLower (by omega) u) +
          (2 : ℂ) • mulSmooth
            (ContDiffTorus.toLower (Nat.le_succ m) (ContDiffTorus.coordDeriv i f))
            (partialDerivL d L m i (toLower (Nat.le_succ (m + 1)) u)) +
          mulSmooth (ContDiffTorus.toLower (by omega) f)
            (partialDerivL d L m i (partialDerivL d L (m + 1) i u)) := by
    rw [partialDerivL_mulSmooth, map_add, partialDerivL_mulSmooth, partialDerivL_mulSmooth]
    have hlow_u : toLower (Nat.le_succ m) (toLower (Nat.le_succ (m + 1)) u) =
        toLower (by omega) u := toLower_toLower _ _ _
    have hlow_f : ContDiffTorus.toLower (Nat.le_succ m)
          (ContDiffTorus.toLower (Nat.le_succ (m + 1)) f) =
        ContDiffTorus.toLower (by omega) f := ContDiffTorus.toLower_toLower _ _ _
    have hcross :
        mulSmooth (ContDiffTorus.coordDeriv i (ContDiffTorus.toLower (Nat.le_succ (m + 1)) f))
          (toLower (Nat.le_succ m) (partialDerivL d L (m + 1) i u)) =
        mulSmooth (ContDiffTorus.toLower (Nat.le_succ m) (ContDiffTorus.coordDeriv i f))
          (partialDerivL d L m i (toLower (Nat.le_succ (m + 1)) u)) := by
      rw [← ContDiffTorus.toLower_coordDeriv (Nat.le_succ m) i f, toLower_partialDerivL]
    rw [hlow_u, hlow_f, hcross, two_smul]; abel
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, ← mulSmooth_sum_left,
    ← ContDiffTorus.laplacian_apply_eq_sum, ← map_sum, ← laplacianL_eq_sum_partialDerivL]

private theorem integral_coordDeriv_eq_zero (i : Fin d) (h : ContDiffTorus d L 1 ℂ) :
    ∫ z : UnitAddTorus (Fin d), ContDiffTorus.coordDeriv i h z = 0 := by
  have hm := mFourierCoeff_eq_modeFreqL_mul_of_hasDerivAt i h.continuous
    (ContDiffTorus.coordDeriv i h).continuous (ContDiffTorus.hasDerivAt_coordDeriv i h) 0
  have hfreq : modeFreqL d L i 0 = 0 := by simp [modeFreqL_def]
  rw [hfreq, MulZeroClass.zero_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] at hm
  simpa only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_smul] using hm

private theorem inner_ofContDiff_zero_eq (h₁ h₂ : ContDiffTorus d L 0 ℂ) :
    ⟪ofContDiff d L 0 h₁, ofContDiff d L 0 h₂⟫_ℂ =
      (L ^ d : ℂ) * ∫ z : UnitAddTorus (Fin d), conj (h₁ z) * h₂ z := by
  rw [inner_zero_eq_inner_val, L2.inner_def, integral_periodicBoxMeasure hL.out.le,
    Complex.real_smul, ← Complex.ofReal_pow]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [(ae_periodicBoxMeasure_iff hL.out).1 (coeFn_ofContDiff h₁),
    (ae_periodicBoxMeasure_iff hL.out).1 (coeFn_ofContDiff h₂)] with z hz1 hz2
  rw [hz1, hz2, RCLike.inner_apply]; ring

/-- Integration-by-parts cancellation at order `m = 0` for real smooth transport fields
`g : ContDiffTorus d L 1 ℝ`. -/
theorem two_re_inner_mulSmooth_partialDerivL_zero (i : Fin d) (g : ContDiffTorus d L 1 ℝ)
    (u : TorusSobolev d L 1) :
    2 * (⟪mulSmooth (ContDiffTorus.ofReal (ContDiffTorus.toLower (Nat.zero_le 1) g))
          (partialDerivL d L 0 i u),
        toLower (Nat.zero_le 1) u⟫_ℂ).re =
      -(⟪mulSmooth (ContDiffTorus.ofReal (ContDiffTorus.coordDeriv i g))
          (toLower (Nat.zero_le 1) u),
        toLower (Nat.zero_le 1) u⟫_ℂ).re := by
  let g₀ : ContDiffTorus d L 0 ℂ := ContDiffTorus.ofReal (ContDiffTorus.toLower (Nat.zero_le 1) g)
  let dg₀ : ContDiffTorus d L 0 ℂ := ContDiffTorus.ofReal (ContDiffTorus.coordDeriv i g)
  let F : TorusSobolev d L 1 → ℝ := fun v ↦
    2 * (⟪mulSmooth g₀ (partialDerivL d L 0 i v), toLower (Nat.zero_le 1) v⟫_ℂ).re +
      (⟪mulSmooth dg₀ (toLower (Nat.zero_le 1) v), toLower (Nat.zero_le 1) v⟫_ℂ).re
  have hF_cont : Continuous F := by
    let T1 := (mulSmooth g₀).comp (partialDerivL d L 0 i)
    let T2 : TorusSobolev d L 1 →L[ℂ] TorusSobolev d L 0 := toLower (Nat.zero_le 1)
    let T3 := (mulSmooth dg₀).comp (toLower (Nat.zero_le 1))
    exact (continuous_const.mul (Complex.continuous_re.comp
      (continuous_inner.comp (T1.continuous.prodMk T2.continuous)))).add
      (Complex.continuous_re.comp (continuous_inner.comp (T3.continuous.prodMk T2.continuous)))
  have hF_smooth (p : ContDiffTorus d L 1 ℂ) : F (ofContDiff d L 1 p) = 0 := by
    have hconj_lift : torusLift L (fun z ↦ conj (p z)) = Complex.conjCLE ∘ torusLift L p := by
      ext x; rw [torusLift_apply, Function.comp_apply, torusLift_apply]; rfl
    let pConj : ContDiffTorus d L 1 ℂ :=
      ⟨fun z ↦ conj (p z), hconj_lift ▸ Complex.conjCLE.contDiff.comp p.contDiff_torusLift⟩
    have hpConj_deriv (z : UnitAddTorus (Fin d)) :
        ContDiffTorus.coordDeriv i pConj z = conj (ContDiffTorus.coordDeriv i p z) := by
      obtain ⟨x, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
      have hl1 := (torusLift_one_apply (ContDiffTorus.coordDeriv i pConj) x).symm.trans
        (torusLift_one_eq_torusLift_smul hL.out.ne' (ContDiffTorus.coordDeriv i pConj) x)
      have hl2 := (torusLift_one_apply (ContDiffTorus.coordDeriv i p) x).symm.trans
        (torusLift_one_eq_torusLift_smul hL.out.ne' (ContDiffTorus.coordDeriv i p) x)
      rw [hl1, hl2, ContDiffTorus.torusLift_coordDeriv, ContDiffTorus.torusLift_coordDeriv]
      have hd := ((p.contDiff_torusLift.differentiable (by norm_num)) (L • x)).hasFDerivAt
      rw [show torusLift L ⇑pConj = Complex.conjCLE ∘ torusLift L p from hconj_lift,
        (Complex.conjCLE.hasFDerivAt.comp (L • x) hd).fderiv]; rfl
    let H : ContDiffTorus d L 1 ℂ :=
      ContDiffTorus.mul (ContDiffTorus.ofReal g) (ContDiffTorus.mul p pConj)
    have h_int_zero : ∫ z : UnitAddTorus (Fin d), (ContDiffTorus.coordDeriv i H z).re = 0 := by
      have hint : Integrable (fun z : UnitAddTorus (Fin d) ↦ ContDiffTorus.coordDeriv i H z) :=
        (ContDiffTorus.coordDeriv i H).continuous.integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hre := Complex.reCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply] at hre
      rw [integral_coordDeriv_eq_zero i H, Complex.zero_re] at hre; exact hre
    have h_pt (z : UnitAddTorus (Fin d)) :
        (ContDiffTorus.coordDeriv i H z).re =
          (conj (dg₀ z * p z) * p z).re +
            2 * (conj (g₀ z * ContDiffTorus.coordDeriv i p z) * p z).re := by
      have hdH : ContDiffTorus.coordDeriv i H =
          ContDiffTorus.mul (ContDiffTorus.coordDeriv i (ContDiffTorus.ofReal g))
              (ContDiffTorus.toLower (Nat.le_succ 0) (ContDiffTorus.mul p pConj)) +
            ContDiffTorus.mul (ContDiffTorus.toLower (Nat.le_succ 0) (ContDiffTorus.ofReal g))
              (ContDiffTorus.mul (ContDiffTorus.coordDeriv i p)
                  (ContDiffTorus.toLower (Nat.le_succ 0) pConj) +
                ContDiffTorus.mul (ContDiffTorus.toLower (Nat.le_succ 0) p)
                  (ContDiffTorus.coordDeriv i pConj)) := by
        rw [ContDiffTorus.coordDeriv_mul, ContDiffTorus.coordDeriv_mul]
      have hg0z : g₀ z = (g z : ℂ) := by
        dsimp only [g₀]; rw [ContDiffTorus.ofReal_apply, ContDiffTorus.toLower_apply]
      have hdg0z : dg₀ z = (ContDiffTorus.coordDeriv i g z : ℂ) := by
        dsimp only [dg₀]; rw [ContDiffTorus.ofReal_apply]
      rw [hdH]
      simp only [ContDiffTorus.add_apply, ContDiffTorus.mul_apply, ContDiffTorus.toLower_apply,
        ← ContDiffTorus.ofReal_coordDeriv, ContDiffTorus.ofReal_apply, hpConj_deriv]
      rw [hg0z, hdg0z]
      simp only [pConj, ContDiffTorus.mk_apply, map_mul, Complex.conj_ofReal, Complex.add_re,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have h_int_split :
        (∫ z : UnitAddTorus (Fin d), (conj (dg₀ z * p z) * p z).re) +
          2 * (∫ z : UnitAddTorus (Fin d),
            (conj (g₀ z * ContDiffTorus.coordDeriv i p z) * p z).re) = 0 := by
      have h1 : Integrable (fun z : UnitAddTorus (Fin d) ↦ (conj (dg₀ z * p z) * p z).re) :=
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp
          (dg₀.continuous.mul p.continuous)).mul p.continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have h2 : Integrable (fun z : UnitAddTorus (Fin d) ↦
          (conj (g₀ z * ContDiffTorus.coordDeriv i p z) * p z).re) :=
        (Complex.continuous_re.comp ((Complex.continuous_conj.comp
          (g₀.continuous.mul (ContDiffTorus.coordDeriv i p).continuous)).mul
          p.continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [← integral_const_mul, ← integral_add h1 (h2.const_mul 2)]
      simp_rw [← h_pt]; exact h_int_zero
    have hF_eval : F (ofContDiff d L 1 p) =
        L ^ d * (2 * (∫ z : UnitAddTorus (Fin d),
            (conj (g₀ z * ContDiffTorus.coordDeriv i p z) * p z).re) +
          (∫ z : UnitAddTorus (Fin d), (conj (dg₀ z * p z) * p z).re)) := by
      dsimp only [F]
      rw [partialDerivL_ofContDiff, toLower_ofContDiff, mulSmooth_ofContDiff,
        mulSmooth_ofContDiff, inner_ofContDiff_zero_eq, inner_ofContDiff_zero_eq]
      have hintA : Integrable (fun z : UnitAddTorus (Fin d) ↦
          conj (ContDiffTorus.mul g₀ (ContDiffTorus.coordDeriv i p) z) *
            ContDiffTorus.toLower (Nat.zero_le 1) p z) :=
        ((Complex.continuous_conj.comp (ContDiffTorus.mul _ _).continuous).mul
          (ContDiffTorus.toLower _ p).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hintB : Integrable (fun z : UnitAddTorus (Fin d) ↦
          conj (ContDiffTorus.mul dg₀ (ContDiffTorus.toLower (Nat.zero_le 1) p) z) *
            ContDiffTorus.toLower (Nat.zero_le 1) p z) :=
        ((Complex.continuous_conj.comp (ContDiffTorus.mul _ _).continuous).mul
          (ContDiffTorus.toLower _ p).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have hreA := (Complex.reCLM.integral_comp_comm hintA).symm
      have hreB := (Complex.reCLM.integral_comp_comm hintB).symm
      simp only [Complex.reCLM_apply] at hreA hreB
      rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hreA, hreB]
      simp only [ContDiffTorus.mul_apply, ContDiffTorus.toLower_apply, MulZeroClass.zero_mul]
      ring
    rw [hF_eval, show 2 * (∫ z : UnitAddTorus (Fin d),
        (conj (g₀ z * ContDiffTorus.coordDeriv i p z) * p z).re) +
      (∫ z : UnitAddTorus (Fin d), (conj (dg₀ z * p z) * p z).re) = 0 by linarith [h_int_split],
      MulZeroClass.mul_zero]
  have hF_trunc (S : Finset (Fin d → ℤ)) : F (freqTrunc S u) = 0 := by
    let pS : ContDiffTorus d L 1 ℂ := ∑ k ∈ S, mFourierCoeff u.val k • ContDiffTorus.fourierMode k
    have hpS : ofContDiff d L 1 pS = freqTrunc S u := by
      rw [map_sum]; simp only [map_smul, ofContDiff_fourierMode]
      exact (freqTrunc_eq_sum_monomial S u).symm
    rw [← hpS]; exact hF_smooth pS
  have hF_zero : F u = 0 := tendsto_nhds_unique ((hF_cont.tendsto u).comp (tendsto_freqTrunc u))
    (tendsto_const_nhds.congr fun S ↦ (hF_trunc S).symm)
  dsimp only [F] at hF_zero; linarith

/-- Strictly positive transport commutator constant at dimension `d` and Sobolev order `m`. -/
def transportCommConst (d : ℕ) : ℕ → ℝ
  | 0 => 1 / 2
  | m + 1 => transportCommConst d m + (d : ℝ) * mulSmoothConst d m

/-- Base value `transportCommConst d 0 = 1 / 2`. -/
@[simp] theorem transportCommConst_zero (d : ℕ) : transportCommConst d 0 = 1 / 2 := by rfl

/-- Recursive step
`transportCommConst d (m + 1) = transportCommConst d m + d * mulSmoothConst d m`. -/
@[simp] theorem transportCommConst_succ (d m : ℕ) :
    transportCommConst d (m + 1) = transportCommConst d m + (d : ℝ) * mulSmoothConst d m := by rfl

/-- `transportCommConst d m` is strictly positive for all `d, m : ℕ`. -/
theorem transportCommConst_pos (d m : ℕ) : 0 < transportCommConst d m := by
  induction m with
  | zero => rw [transportCommConst_zero]; positivity
  | succ m ih =>
      rw [transportCommConst_succ]
      exact add_pos_of_pos_of_nonneg ih
        (mul_nonneg (Nat.cast_nonneg d) (mulSmoothConst_nonneg d m))

/-- `transportCommConst d m` is nonnegative for all `d, m : ℕ`. -/
theorem transportCommConst_nonneg (d m : ℕ) : 0 ≤ transportCommConst d m :=
  (transportCommConst_pos d m).le

private theorem norm_ofReal_le {r : ℕ} (g : ContDiffTorus d L r ℝ) :
    ‖ContDiffTorus.ofReal g‖ ≤ ‖g‖ := by
  rw [ContDiffTorus.norm_def, ContDiffTorus.norm_def]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩; dsimp only
  have heq : torusLift L ⇑(ContDiffTorus.ofReal g) = Complex.ofRealLI ∘ torusLift L g := by
    ext y
    rw [torusLift_apply, Function.comp_apply, torusLift_apply, ContDiffTorus.ofReal_apply]; rfl
  rw [heq, Complex.ofRealLI.norm_iteratedFDeriv_comp_left g.contDiff_torusLift.contDiffAt
    (mod_cast hj')]
  exact le_csSup (by
    refine ⟨‖g‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact ContDiffTorus.norm_iteratedFDeriv_torusLift_le g hj' y) ⟨x, rfl⟩

/-- Higher-order integration-by-parts transport commutator bound: for every `m : ℕ`,
`g : ContDiffTorus d L (m + 1) ℝ`, and `u : TorusSobolev d L (m + 1)`,
`|Re ⟪mulSmooth (ofReal (toLower _ g)) (∂_i u), toLower _ u⟫_ℂ| ≤
  transportCommConst d m * ‖g‖ * ‖toLower _ u‖^2`. -/
theorem abs_re_inner_mulSmooth_partialDerivL_le :
    ∀ {m : ℕ} (i : Fin d) (g : ContDiffTorus d L (m + 1) ℝ) (u : TorusSobolev d L (m + 1)),
      |(⟪mulSmooth (ContDiffTorus.ofReal (ContDiffTorus.toLower (Nat.le_succ m) g))
            (partialDerivL d L m i u),
          toLower (Nat.le_succ m) u⟫_ℂ).re| ≤
        transportCommConst d m * ‖g‖ * ‖toLower (Nat.le_succ m) u‖ ^ 2
  | 0, i, g, u => by
      have h2 := two_re_inner_mulSmooth_partialDerivL_zero i g u
      have hm := norm_mulSmooth_le
        (ContDiffTorus.ofReal (ContDiffTorus.coordDeriv i g)) (toLower (Nat.zero_le 1) u)
      rw [mulSmoothConst_def, _root_.pow_zero, one_mul] at hm
      have hdg : ‖ContDiffTorus.ofReal (ContDiffTorus.coordDeriv i g)‖ ≤ ‖g‖ :=
        (norm_ofReal_le _).trans (ContDiffTorus.norm_coordDeriv_le i g)
      have hbd : |(⟪mulSmooth (ContDiffTorus.ofReal (ContDiffTorus.coordDeriv i g))
            (toLower (Nat.zero_le 1) u), toLower (Nat.zero_le 1) u⟫_ℂ).re| ≤
          ‖g‖ * ‖toLower (Nat.zero_le 1) u‖ ^ 2 := by
        refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        nlinarith [norm_nonneg (toLower (Nat.zero_le 1) u),
          mul_le_mul_of_nonneg_right hdg (norm_nonneg (toLower (Nat.zero_le 1) u))]
      have habs : 2 * |(⟪mulSmooth (ContDiffTorus.ofReal
            (ContDiffTorus.toLower (Nat.zero_le 1) g))
            (partialDerivL d L 0 i u), toLower (Nat.zero_le 1) u⟫_ℂ).re| =
          |(⟪mulSmooth (ContDiffTorus.ofReal (ContDiffTorus.coordDeriv i g))
            (toLower (Nat.zero_le 1) u), toLower (Nat.zero_le 1) u⟫_ℂ).re| := by
        rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, h2, abs_neg]
      rw [transportCommConst_zero]; linarith
  | m + 1, i, g, u => by
      let g₁ : ContDiffTorus d L (m + 1) ℝ := ContDiffTorus.toLower (Nat.le_succ (m + 1)) g
      let u₁ : TorusSobolev d L (m + 1) := toLower (Nat.le_succ (m + 1)) u
      have hg₁ : ‖g₁‖ ≤ ‖g‖ := ContDiffTorus.norm_toLower_le _ g
      rw [inner_succ_eq_toLower_add_sum_partialDerivL, Complex.add_re, Complex.re_sum]
      have hlow :
          |(⟪toLower (Nat.le_succ m)
                (mulSmooth (ContDiffTorus.ofReal g₁) (partialDerivL d L (m + 1) i u)),
              toLower (Nat.le_succ m) u₁⟫_ℂ).re| ≤
            transportCommConst d m * ‖g‖ * ‖toLower (Nat.le_succ m) u₁‖ ^ 2 := by
        rw [toLower_mulSmooth, ContDiffTorus.toLower_ofReal, toLower_partialDerivL]
        exact (abs_re_inner_mulSmooth_partialDerivL_le (m := m) i g₁ u₁).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg₁ (transportCommConst_nonneg d m)) (sq_nonneg _))
      have hsum_j :
          ∑ j : Fin d, |(⟪partialDerivL d L m j (mulSmooth (ContDiffTorus.ofReal g₁)
              (partialDerivL d L (m + 1) i u)), partialDerivL d L m j u₁⟫_ℂ).re| ≤
            ∑ j : Fin d, (mulSmoothConst d m * ‖g‖ * ‖u₁‖ ^ 2 +
              transportCommConst d m * ‖g‖ * ‖partialDerivL d L m j u₁‖ ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [partialDerivL_mulSmooth, inner_add_left, Complex.add_re]
        have hB1 :
            |(⟪mulSmooth (ContDiffTorus.coordDeriv j (ContDiffTorus.ofReal g₁))
                  (toLower (Nat.le_succ m) (partialDerivL d L (m + 1) i u)),
                partialDerivL d L m j u₁⟫_ℂ).re| ≤ mulSmoothConst d m * ‖g‖ * ‖u₁‖ ^ 2 := by
          rw [toLower_partialDerivL]
          refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
          have hm := norm_mulSmooth_le (ContDiffTorus.coordDeriv j (ContDiffTorus.ofReal g₁))
            (partialDerivL d L m i u₁)
          have hcg : ‖ContDiffTorus.coordDeriv j (ContDiffTorus.ofReal g₁)‖ ≤ ‖g‖ := by
            rw [← ContDiffTorus.ofReal_coordDeriv]
            exact (norm_ofReal_le _).trans ((ContDiffTorus.norm_coordDeriv_le j g₁).trans hg₁)
          have hC0 : 0 ≤ mulSmoothConst d m := mulSmoothConst_nonneg d m
          calc
            _ ≤ (mulSmoothConst d m * ‖ContDiffTorus.coordDeriv j (ContDiffTorus.ofReal g₁)‖ *
                    ‖partialDerivL d L m i u₁‖) * ‖partialDerivL d L m j u₁‖ :=
                  mul_le_mul_of_nonneg_right hm (norm_nonneg _)
            _ ≤ (mulSmoothConst d m * ‖g‖ * ‖u₁‖) * ‖u₁‖ :=
                  mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hcg hC0)
                    (norm_partialDerivL_le i u₁) (norm_nonneg _) (by positivity))
                    (norm_partialDerivL_le j u₁) (norm_nonneg _) (by positivity)
            _ = mulSmoothConst d m * ‖g‖ * ‖u₁‖ ^ 2 := by ring
        have hB2 :
            |(⟪mulSmooth (ContDiffTorus.toLower (Nat.le_succ m) (ContDiffTorus.ofReal g₁))
                  (partialDerivL d L m j (partialDerivL d L (m + 1) i u)),
                partialDerivL d L m j u₁⟫_ℂ).re| ≤
              transportCommConst d m * ‖g‖ * ‖partialDerivL d L m j u₁‖ ^ 2 := by
          rw [ContDiffTorus.toLower_ofReal, partialDerivL_comm j i u,
            show partialDerivL d L m j u₁ = toLower (Nat.le_succ m)
              (partialDerivL d L (m + 1) j u) by rw [toLower_partialDerivL]]
          exact (abs_re_inner_mulSmooth_partialDerivL_le (m := m) i g₁
            (partialDerivL d L (m + 1) j u)).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg₁ (transportCommConst_nonneg d m)) (sq_nonneg _))
        exact (abs_add_le _ _).trans (add_le_add hB1 hB2)
      have hsum_abs :
          |∑ j : Fin d, (⟪partialDerivL d L m j (mulSmooth (ContDiffTorus.ofReal g₁)
              (partialDerivL d L (m + 1) i u)), partialDerivL d L m j u₁⟫_ℂ).re| ≤
            (d : ℝ) * mulSmoothConst d m * ‖g‖ * ‖u₁‖ ^ 2 +
              transportCommConst d m * ‖g‖ * ∑ j : Fin d, ‖partialDerivL d L m j u₁‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_j.trans_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]; ring
      have hu1_sq := (norm_sq_succ_eq_toLower_add_sum_partialDerivL u₁).symm
      refine (abs_add_le _ _).trans ((add_le_add hlow hsum_abs).trans_eq ?_)
      have hmul_sum : transportCommConst d m * ‖g‖ * ‖toLower (Nat.le_succ m) u₁‖ ^ 2 +
          ((d : ℝ) * mulSmoothConst d m * ‖g‖ * ‖u₁‖ ^ 2 +
            transportCommConst d m * ‖g‖ * ∑ j : Fin d, ‖partialDerivL d L m j u₁‖ ^ 2) =
          transportCommConst d m * ‖g‖ * (‖toLower (Nat.le_succ m) u₁‖ ^ 2 +
            ∑ j : Fin d, ‖partialDerivL d L m j u₁‖ ^ 2) +
            (d : ℝ) * mulSmoothConst d m * ‖g‖ * ‖u₁‖ ^ 2 := by ring
      rw [hmul_sum, hu1_sq, transportCommConst_succ]; ring

end TorusSobolev

end SmoothMultiplicationAndLeibniz

/-! ### 4. Concrete Non-Vacuity Witness on $\mathbb{T}^1_{2\pi}$ -/

section Witnesses

/-- Concrete evaluation of `ofContDiff`, `partialDerivL_mulSmooth`, and
`re_inner_laplacianL_eq_neg_sum` on `d = 1, L = 2 * Real.pi`. -/
theorem witness_sobolevLeibniz_two_pi_dim1 :
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let e₁ : ContDiffTorus 1 (2 * Real.pi) 1 ℂ := ContDiffTorus.fourierMode ![1]
    let e₂ : ContDiffTorus 1 (2 * Real.pi) 2 ℂ := ContDiffTorus.fourierMode ![1]
    TorusSobolev.ofContDiff 1 (2 * Real.pi) 1 e₁ =
        TorusSobolev.monomial 1 (2 * Real.pi) 1 ![1] ∧
      partialDerivL 1 (2 * Real.pi) 0 0
          (TorusSobolev.mulSmooth e₁ (TorusSobolev.ofContDiff 1 (2 * Real.pi) 1 e₁)) =
        (2 * Complex.I) • TorusSobolev.monomial 1 (2 * Real.pi) 0 ![2] ∧
      (⟪laplacianL 1 (2 * Real.pi) 0 (TorusSobolev.ofContDiff 1 (2 * Real.pi) 2 e₂),
        TorusSobolev.toLower (by omega)
          (TorusSobolev.ofContDiff 1 (2 * Real.pi) 2 e₂)⟫_ℂ).re = -(2 * Real.pi) := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let e₁ : ContDiffTorus 1 (2 * Real.pi) 1 ℂ := ContDiffTorus.fourierMode ![1]
  let e₂ : ContDiffTorus 1 (2 * Real.pi) 2 ℂ := ContDiffTorus.fourierMode ![1]
  have hmode : modeFreqL 1 (2 * Real.pi) 0 (![1] : Fin 1 → ℤ) = Complex.I := by
    rw [modeFreqL_def]; simp
  have hfreq : periodicFreqSq (2 * Real.pi) (![1] : Fin 1 → ℤ) = 1 := by
    rw [periodicFreqSq_def, Fin.sum_univ_one]; simp
  refine ⟨TorusSobolev.ofContDiff_fourierMode _, ?_, ?_⟩
  · have hω : (2 * Real.pi * ((![1] : Fin 1 → ℤ) 0 : ℝ) / (2 * Real.pi) : ℝ) = 1 := by
      simp [Real.pi_ne_zero]
    have hmul0 : ContDiffTorus.mul
        (ContDiffTorus.fourierMode (d := 1) (L := 2 * Real.pi) (r := 0) ![1])
        (ContDiffTorus.fourierMode ![1]) = ContDiffTorus.fourierMode ![2] := by
      rw [← ContDiffTorus.fourierMode_add]; congr 1; ext i; fin_cases i; norm_num
    rw [TorusSobolev.partialDerivL_mulSmooth, ContDiffTorus.coordDeriv_fourierMode,
      TorusSobolev.toLower_ofContDiff, ContDiffTorus.toLower_fourierMode,
      TorusSobolev.partialDerivL_ofContDiff, ContDiffTorus.coordDeriv_fourierMode, hω,
      Complex.ofReal_one, mul_one, TorusSobolev.mulSmooth_smul_left, map_smul, map_smul,
      TorusSobolev.mulSmooth_ofContDiff, hmul0, TorusSobolev.ofContDiff_fourierMode,
      ← two_smul ℂ, smul_smul]
  · rw [re_inner_laplacianL_eq_neg_sum, Fin.sum_univ_one, TorusSobolev.toLower_ofContDiff,
      ContDiffTorus.toLower_fourierMode, TorusSobolev.ofContDiff_fourierMode,
      partialDerivL_monomial, hmode, norm_smul, Complex.norm_I, one_mul,
      TorusSobolev.norm_sq_monomial, hfreq, pow_zero, mul_one, pow_one]

end Witnesses

end UnitAddTorus
