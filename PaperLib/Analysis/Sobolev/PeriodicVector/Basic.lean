module

public import PaperLib.Analysis.Fourier.TorusMultiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
import Mathlib.Analysis.PSeries

/-!
# Vector-Valued Fractional Periodic Sobolev Spaces: Basic Hilbert Theory

This module constructs the real-exponent fractional periodic Sobolev spaces
`UnitAddTorus.PeriodicVectorSobolev d s E` ($H^s(\mathbb{T}^d; E)$) of vector-valued functions on
the $d$-dimensional unit torus `UnitAddTorus (Fin d) = (ℝ / ℤ)^d` equipped with normalized Haar
probability measure `volume`, taking values in a real normed or finite-dimensional real Hilbert
space `E` (specializing via `UnitAddTorus.PeriodicEuclideanSobolev d s m` to Euclidean vector fields
$E = \mathbb{R}^m$).

Working directly with real cosine and sine Bochner Fourier coefficients (`torusCosCoeff`,
`torusSinCoeff`), we equip `PeriodicVectorSobolev d s E` unconditionally for all real exponents
`s : ℝ` with a real inner-product space structure via the weighted $\ell^2$ sequence embedding
`PeriodicVectorSobolev.toSeq`, establish Hilbert completeness for `0 ≤ s`, construct contractive
regularity inclusions and the isometric identification $H^0(\mathbb{T}^d; E) \cong
L^2(\mathbb{T}^d; E)$, build vector real Fourier synthesis from parity-compatible coefficient
sequences, and prove strict Sobolev scale separation $H^{s_2}(\mathbb{T}^d; E) \subsetneq
H^{s_1}(\mathbb{T}^d; E)$ whenever `0 < d`, `Nontrivial E`, and `0 ≤ s₁ < s₂`.

## Main declarations

* `UnitAddTorus.torusFreqSq`, `UnitAddTorus.one_le_one_add_torusFreqSq`,
  `UnitAddTorus.one_add_torusFreqSq_pos`, `UnitAddTorus.one_add_torusFreqSq_rpow_pos`,
  `UnitAddTorus.one_le_one_add_torusFreqSq_rpow`, `UnitAddTorus.one_add_torusFreqSq_rpow_mono`:
  squared wavevector norm $|k|^2 = \sum_{i=1}^d k_i^2$ and real-exponent Japanese bracket weights
  $(1 + |k|^2)^s$.
* `UnitAddTorus.TorusVectorL2`, `UnitAddTorus.TorusEuclideanL2`,
  `UnitAddTorus.torusCosCoeff_lp_add`, `UnitAddTorus.torusSinCoeff_lp_add`,
  `UnitAddTorus.torusCosCoeff_lp_smul`, `UnitAddTorus.torusSinCoeff_lp_smul`,
  `UnitAddTorus.torusCosCoeff_lp_zero`, `UnitAddTorus.torusSinCoeff_lp_zero`,
  `UnitAddTorus.torusCosCoeff_lp_sub`, `UnitAddTorus.torusSinCoeff_lp_sub`,
  `UnitAddTorus.torusCosCoeffL2CLM`, `UnitAddTorus.torusSinCoeffL2CLM`: vector-valued torus $L^2$
  spaces and continuous real Fourier coefficient maps.
* `UnitAddTorus.ofVectorFourierCoeffsL2`, `UnitAddTorus.torusCosCoeff_ofVectorFourierCoeffsL2`,
  `UnitAddTorus.torusSinCoeff_ofVectorFourierCoeffsL2`: vector real Fourier synthesis on
  $L^2(\mathbb{T}^d; E)$ from square-summable even cosine and odd sine coefficient sequences.
* `UnitAddTorus.MemPeriodicVectorSobolev`, `UnitAddTorus.PeriodicVectorSobolev`,
  `UnitAddTorus.PeriodicEuclideanSobolev`: fractional periodic vector Sobolev membership predicate
  and carrier type $H^s(\mathbb{T}^d; E)$.
* `UnitAddTorus.PeriodicVectorSobolev.toSeq`, `UnitAddTorus.PeriodicVectorSobolev.hasSum_inner`,
  `UnitAddTorus.PeriodicVectorSobolev.inner_eq_tsum`,
  `UnitAddTorus.PeriodicVectorSobolev.hasSum_norm_sq`,
  `UnitAddTorus.PeriodicVectorSobolev.norm_sq_eq_tsum`,
  `UnitAddTorus.PeriodicVectorSobolev.toLower`, `UnitAddTorus.PeriodicVectorSobolev.toL2`,
  `UnitAddTorus.PeriodicVectorSobolev.equivL2Zero`,
  `UnitAddTorus.PeriodicVectorSobolev.completeSpace_of_nonneg`,
  `UnitAddTorus.PeriodicVectorSobolev.instCompleteSpace`,
  `UnitAddTorus.PeriodicVectorSobolev.cosCoeffCLM`,
  `UnitAddTorus.PeriodicVectorSobolev.sinCoeffCLM`,
  `UnitAddTorus.PeriodicVectorSobolev.ofVectorFourierCoeffs`,
  `UnitAddTorus.PeriodicVectorSobolev.exists_mem_not_mem_of_lt`: real inner-product structure for
  all `s : ℝ`, Hilbert completeness for `0 ≤ s`, contractive embeddings, isometric $L^2$
  identification at `s = 0`, bounded Fourier functionals, Sobolev Fourier synthesis, and strict
  scale separation under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. Squared Wavevector Norm and Fractional Sobolev Weights -/

section WavevectorWeights

/-- Squared Euclidean norm `∑ i, (k i)^2` of an integer wavevector `k : Fin d → ℤ` on the
$d$-dimensional unit torus. -/
def torusFreqSq {d : ℕ} (k : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (k i : ℝ) ^ 2

/-- Definitional unfolding of `torusFreqSq`. -/
theorem torusFreqSq_def {d : ℕ} (k : Fin d → ℤ) :
    torusFreqSq k = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  rfl

/-- `torusFreqSq k` is nonnegative for every wavevector `k`. -/
theorem torusFreqSq_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ torusFreqSq k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The zero wavevector has squared norm `0`. -/
@[simp, grind =]
theorem torusFreqSq_zero {d : ℕ} : torusFreqSq (0 : Fin d → ℤ) = 0 := by
  simp [torusFreqSq_def]

/-- `torusFreqSq` is even under wavevector negation. -/
@[simp, grind =]
theorem torusFreqSq_neg {d : ℕ} (k : Fin d → ℤ) :
    torusFreqSq (-k) = torusFreqSq k := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.neg_apply, Int.cast_neg, even_two.neg_pow]

/-- Every nonzero integer wavevector has squared norm at least `1`. -/
theorem one_le_torusFreqSq_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ torusFreqSq k := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hsq : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith
  rw [torusFreqSq_def]
  exact hsq.trans
    (Finset.single_le_sum (f := fun j : Fin d ↦ (k j : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

/-- `torusFreqSq k` is strictly positive whenever `k ≠ 0`. -/
theorem torusFreqSq_pos_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < torusFreqSq k :=
  lt_of_lt_of_le zero_lt_one (one_le_torusFreqSq_of_ne_zero hk)

/-- `torusFreqSq k = 0` if and only if `k = 0`. -/
@[simp, grind =]
theorem torusFreqSq_eq_zero_iff {d : ℕ} {k : Fin d → ℤ} :
    torusFreqSq k = 0 ↔ k = 0 :=
  ⟨fun h ↦ by
    by_contra hk
    exact (torusFreqSq_pos_of_ne_zero hk).ne' h,
   fun h ↦ h ▸ torusFreqSq_zero⟩

/-- The inhomogeneous base weight `1 + torusFreqSq k` is bounded below by `1`. -/
theorem one_le_one_add_torusFreqSq {d : ℕ} (k : Fin d → ℤ) :
    1 ≤ 1 + torusFreqSq k :=
  le_add_of_nonneg_right (torusFreqSq_nonneg k)

/-- The inhomogeneous base weight `1 + torusFreqSq k` is strictly positive. -/
theorem one_add_torusFreqSq_pos {d : ℕ} (k : Fin d → ℤ) :
    0 < 1 + torusFreqSq k :=
  lt_of_lt_of_le zero_lt_one (one_le_one_add_torusFreqSq k)

/-- The fractional Sobolev weight `(1 + torusFreqSq k) ^ s` is strictly positive for all `s : ℝ`. -/
theorem one_add_torusFreqSq_rpow_pos {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    0 < (1 + torusFreqSq k) ^ s :=
  Real.rpow_pos_of_pos (one_add_torusFreqSq_pos k) s

/-- For `0 ≤ s`, the fractional Sobolev weight `(1 + torusFreqSq k) ^ s` is at least `1`. -/
theorem one_le_one_add_torusFreqSq_rpow {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    1 ≤ (1 + torusFreqSq k) ^ s :=
  Real.one_le_rpow (one_le_one_add_torusFreqSq k) hs

/-- For `s ≤ 0`, the fractional Sobolev weight `(1 + torusFreqSq k) ^ s` is at most `1`. -/
theorem one_add_torusFreqSq_rpow_le_one_of_nonpos {d : ℕ} {s : ℝ} (hs : s ≤ 0)
    (k : Fin d → ℤ) :
    (1 + torusFreqSq k) ^ s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_torusFreqSq k) hs

/-- Monotonicity of the fractional Sobolev weight `(1 + torusFreqSq k) ^ s` in the exponent `s`. -/
theorem one_add_torusFreqSq_rpow_mono {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (k : Fin d → ℤ) :
    (1 + torusFreqSq k) ^ s₁ ≤ (1 + torusFreqSq k) ^ s₂ :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_torusFreqSq k) h

/-- Squaring the half-exponent weight `(1 + torusFreqSq k) ^ (s / 2)` recovers
`(1 + torusFreqSq k) ^ s`. -/
theorem one_add_torusFreqSq_rpow_half_sq {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    ((1 + torusFreqSq k) ^ (s / 2)) ^ 2 = (1 + torusFreqSq k) ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_torusFreqSq_pos k).le]
  norm_num

end WavevectorWeights

/-! ### 2. Vector-Valued Torus `L²` Spaces and Real Fourier Coefficient Linearity -/

section VectorL2

/-- Bochner $L^2$ space $L^2(\mathbb{T}^d; E)$ on the $d$-dimensional unit torus with normalized
Haar probability measure `volume` and values in a normed group `E`. -/
abbrev TorusVectorL2 (d : ℕ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (volume : Measure (UnitAddTorus (Fin d)))

/-- Euclidean $L^2$ vector-field space $L^2(\mathbb{T}^d; \mathbb{R}^m)$ on the $d$-dimensional
unit torus. -/
abbrev TorusEuclideanL2 (d m : ℕ) :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin d)))

section NormedSpaceCoeffs

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Additivity of `torusCosCoeff` on `TorusVectorL2 d E`. -/
theorem torusCosCoeff_lp_add (u v : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusCosCoeff (u + v) k = torusCosCoeff u k + torusCosCoeff v k := by
  rw [torusCosCoeff_congr_ae (Lp.coeFn_add u v),
    torusCosCoeff_add ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two)]

/-- Additivity of `torusSinCoeff` on `TorusVectorL2 d E`. -/
theorem torusSinCoeff_lp_add (u v : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusSinCoeff (u + v) k = torusSinCoeff u k + torusSinCoeff v k := by
  rw [torusSinCoeff_congr_ae (Lp.coeFn_add u v),
    torusSinCoeff_add ((Lp.memLp u).integrable one_le_two) ((Lp.memLp v).integrable one_le_two)]

/-- Real scalar homogeneity of `torusCosCoeff` on `TorusVectorL2 d E`. -/
theorem torusCosCoeff_lp_smul (c : ℝ) (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusCosCoeff (c • u) k = c • torusCosCoeff u k := by
  rw [torusCosCoeff_congr_ae (Lp.coeFn_smul c u), torusCosCoeff_smul]

/-- Real scalar homogeneity of `torusSinCoeff` on `TorusVectorL2 d E`. -/
theorem torusSinCoeff_lp_smul (c : ℝ) (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusSinCoeff (c • u) k = c • torusSinCoeff u k := by
  rw [torusSinCoeff_congr_ae (Lp.coeFn_smul c u), torusSinCoeff_smul]

/-- Cosine Fourier coefficients of `0 : TorusVectorL2 d E` vanish. -/
@[grind =]
theorem torusCosCoeff_lp_zero (k : Fin d → ℤ) :
    torusCosCoeff (0 : TorusVectorL2 d E) k = 0 := by
  rw [torusCosCoeff_congr_ae (Lp.coeFn_zero E 2 (volume : Measure (UnitAddTorus (Fin d))))]
  simp [torusCosCoeff_def]

/-- Sine Fourier coefficients of `0 : TorusVectorL2 d E` vanish. -/
@[grind =]
theorem torusSinCoeff_lp_zero (k : Fin d → ℤ) :
    torusSinCoeff (0 : TorusVectorL2 d E) k = 0 := by
  rw [torusSinCoeff_congr_ae (Lp.coeFn_zero E 2 (volume : Measure (UnitAddTorus (Fin d))))]
  simp [torusSinCoeff_def]

/-- Negation compatibility of `torusCosCoeff` on `TorusVectorL2 d E`. -/
theorem torusCosCoeff_lp_neg (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusCosCoeff (-u) k = -torusCosCoeff u k := by
  simpa only [neg_one_smul] using torusCosCoeff_lp_smul (-1 : ℝ) u k

/-- Negation compatibility of `torusSinCoeff` on `TorusVectorL2 d E`. -/
theorem torusSinCoeff_lp_neg (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusSinCoeff (-u) k = -torusSinCoeff u k := by
  simpa only [neg_one_smul] using torusSinCoeff_lp_smul (-1 : ℝ) u k

/-- Subtraction compatibility of `torusCosCoeff` on `TorusVectorL2 d E`. -/
theorem torusCosCoeff_lp_sub (u v : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusCosCoeff (u - v) k = torusCosCoeff u k - torusCosCoeff v k := by
  rw [sub_eq_add_neg, torusCosCoeff_lp_add, torusCosCoeff_lp_neg, sub_eq_add_neg]

/-- Subtraction compatibility of `torusSinCoeff` on `TorusVectorL2 d E`. -/
theorem torusSinCoeff_lp_sub (u v : TorusVectorL2 d E) (k : Fin d → ℤ) :
    torusSinCoeff (u - v) k = torusSinCoeff u k - torusSinCoeff v k := by
  rw [sub_eq_add_neg, torusSinCoeff_lp_add, torusSinCoeff_lp_neg, sub_eq_add_neg]

/-- Finite-sum linearity of `torusCosCoeff` on `TorusVectorL2 d E`. -/
theorem torusCosCoeff_lp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → TorusVectorL2 d E)
    (k : Fin d → ℤ) :
    torusCosCoeff ((∑ i ∈ s, f i : TorusVectorL2 d E) : UnitAddTorus (Fin d) → E) k =
      ∑ i ∈ s, torusCosCoeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, torusCosCoeff_lp_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, torusCosCoeff_lp_add, ih, Finset.sum_insert ha]

/-- Finite-sum linearity of `torusSinCoeff` on `TorusVectorL2 d E`. -/
theorem torusSinCoeff_lp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → TorusVectorL2 d E)
    (k : Fin d → ℤ) :
    torusSinCoeff ((∑ i ∈ s, f i : TorusVectorL2 d E) : UnitAddTorus (Fin d) → E) k =
      ∑ i ∈ s, torusSinCoeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, torusSinCoeff_lp_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, torusSinCoeff_lp_add, ih, Finset.sum_insert ha]

end NormedSpaceCoeffs

section HilbertCoeffsL2

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Single-mode Plancherel bound `‖c_k(u)‖² + ‖s_k(u)‖² ≤ ‖u‖²` on `TorusVectorL2 d E`. -/
theorem norm_sq_torusCoeff_le_norm_sq (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    ‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hsum := hasSum_norm_sq_torusCoeff u
  rw [← hsum.tsum_eq]
  exact hsum.summable.le_tsum k fun _ _ ↦ by positivity

/-- Norm bound `‖torusCosCoeff u k‖ ≤ ‖u‖` on `TorusVectorL2 d E`. -/
theorem norm_torusCosCoeff_lp_le (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    ‖torusCosCoeff u k‖ ≤ ‖u‖ := by
  have hle := norm_sq_torusCoeff_le_norm_sq u k
  nlinarith [sq_nonneg ‖torusSinCoeff u k‖, norm_nonneg (torusCosCoeff u k), norm_nonneg u]

/-- Norm bound `‖torusSinCoeff u k‖ ≤ ‖u‖` on `TorusVectorL2 d E`. -/
theorem norm_torusSinCoeff_lp_le (u : TorusVectorL2 d E) (k : Fin d → ℤ) :
    ‖torusSinCoeff u k‖ ≤ ‖u‖ := by
  have hle := norm_sq_torusCoeff_le_norm_sq u k
  nlinarith [sq_nonneg ‖torusCosCoeff u k‖, norm_nonneg (torusSinCoeff u k), norm_nonneg u]

/-- Continuous real-linear map extracting the `k`-th cosine Fourier coefficient on
`TorusVectorL2 d E`. -/
def torusCosCoeffL2CLM (k : Fin d → ℤ) : TorusVectorL2 d E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusCosCoeff u k
      map_add' := fun u v ↦ torusCosCoeff_lp_add u v k
      map_smul' := fun c u ↦ torusCosCoeff_lp_smul c u k }
    1 fun u ↦ by rw [one_mul]; exact norm_torusCosCoeff_lp_le u k

/-- Continuous real-linear map extracting the `k`-th sine Fourier coefficient on
`TorusVectorL2 d E`. -/
def torusSinCoeffL2CLM (k : Fin d → ℤ) : TorusVectorL2 d E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusSinCoeff u k
      map_add' := fun u v ↦ torusSinCoeff_lp_add u v k
      map_smul' := fun c u ↦ torusSinCoeff_lp_smul c u k }
    1 fun u ↦ by rw [one_mul]; exact norm_torusSinCoeff_lp_le u k

/-- Evaluation of `torusCosCoeffL2CLM`. -/
@[simp, grind =]
theorem torusCosCoeffL2CLM_apply (k : Fin d → ℤ) (u : TorusVectorL2 d E) :
    torusCosCoeffL2CLM k u = torusCosCoeff u k := by
  rfl

/-- Evaluation of `torusSinCoeffL2CLM`. -/
@[simp, grind =]
theorem torusSinCoeffL2CLM_apply (k : Fin d → ℤ) (u : TorusVectorL2 d E) :
    torusSinCoeffL2CLM k u = torusSinCoeff u k := by
  rfl

end HilbertCoeffsL2

end VectorL2

/-! ### 3. Vector Real Fourier Synthesis on `TorusVectorL2 d E` -/

section VectorFourierSynthesis

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem summable_coord_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {c s : (Fin d → ℤ) → E} (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2)
    (i : ι) :
    Summable fun k : Fin d → ℤ ↦ ⟪b i, c k⟫_ℝ ^ 2 + ⟪b i, s k⟫_ℝ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
  have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
  have hc_le : ⟪b i, c k⟫_ℝ ^ 2 ≤ ‖c k‖ ^ 2 := by
    rw [← sq_abs]
    have h := abs_real_inner_le_norm (b i) (c k)
    rw [hbi, one_mul] at h
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hs_le : ⟪b i, s k⟫_ℝ ^ 2 ≤ ‖s k‖ ^ 2 := by
    rw [← sq_abs]
    have h := abs_real_inner_le_norm (b i) (s k)
    rw [hbi, one_mul] at h
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact add_le_add hc_le hs_le

variable [FiniteDimensional ℝ E]

/-- Synthesize an element of `TorusVectorL2 d E` from square-summable cosine and sine coefficient
sequences `c, s : (Fin d → ℤ) → E` by orthonormal-coordinate real Fourier synthesis. -/
def ofVectorFourierCoeffsL2 (c s : (Fin d → ℤ) → E)
    (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2) :
    TorusVectorL2 d E :=
  let b := stdOrthonormalBasis ℝ E
  ∑ i : Fin (Module.finrank ℝ E),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).compLpL 2 volume
      (periodicL2ToVolCLE d zero_lt_one
        (UnitAddTorus.ofRealFourierCoeffs zero_lt_one
          (fun k ↦ ⟪b i, c k⟫_ℝ) (fun k ↦ ⟪b i, s k⟫_ℝ) (summable_coord_sq b hsum i)))

/-- Cosine Fourier coefficients of `ofVectorFourierCoeffsL2` when `c` is even and `s` is odd. -/
theorem torusCosCoeff_ofVectorFourierCoeffsL2 (c s : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2) (k : Fin d → ℤ) :
    torusCosCoeff (ofVectorFourierCoeffsL2 c s hsum) k = c k := by
  let b := stdOrthonormalBasis ℝ E
  rw [ofVectorFourierCoeffsL2, torusCosCoeff_lp_finset_sum]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      torusCosCoeff (((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).compLpL 2 volume
        (periodicL2ToVolCLE d zero_lt_one
          (UnitAddTorus.ofRealFourierCoeffs zero_lt_one
            (fun n ↦ ⟪b i, c n⟫_ℝ) (fun n ↦ ⟪b i, s n⟫_ℝ) (summable_coord_sq b hsum i)))) k =
        ⟪b i, c k⟫_ℝ • b i := by
    let ui := periodicL2ToVolCLE d zero_lt_one
      (UnitAddTorus.ofRealFourierCoeffs zero_lt_one
        (fun n ↦ ⟪b i, c n⟫_ℝ) (fun n ↦ ⟪b i, s n⟫_ℝ) (summable_coord_sq b hsum i))
    let A : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
    rw [torusCosCoeff_congr_ae (A.coeFn_compLpL ui),
      torusCosCoeff_comp_clm A ((Lp.memLp ui).integrable one_le_two) k]
    change (torusCosCoeff ui k) • b i = ⟪b i, c k⟫_ℝ • b i
    congr 1
    rw [torusCosCoeff_periodicL2ToVolCLE zero_lt_one,
      UnitAddTorus.torusCosCoeff_ofRealFourierCoeffs zero_lt_one
        (fun n ↦ ⟪b i, c n⟫_ℝ) (fun n ↦ ⟪b i, s n⟫_ℝ)
        (fun n ↦ by rw [hc n]) (fun n ↦ by rw [hs n, inner_neg_right])
        (summable_coord_sq b hsum i) k]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact b.sum_repr' (c k)

/-- Sine Fourier coefficients of `ofVectorFourierCoeffsL2` when `c` is even and `s` is odd. -/
theorem torusSinCoeff_ofVectorFourierCoeffsL2 (c s : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2) (k : Fin d → ℤ) :
    torusSinCoeff (ofVectorFourierCoeffsL2 c s hsum) k = s k := by
  let b := stdOrthonormalBasis ℝ E
  rw [ofVectorFourierCoeffsL2, torusSinCoeff_lp_finset_sum]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      torusSinCoeff (((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).compLpL 2 volume
        (periodicL2ToVolCLE d zero_lt_one
          (UnitAddTorus.ofRealFourierCoeffs zero_lt_one
            (fun n ↦ ⟪b i, c n⟫_ℝ) (fun n ↦ ⟪b i, s n⟫_ℝ) (summable_coord_sq b hsum i)))) k =
        ⟪b i, s k⟫_ℝ • b i := by
    let ui := periodicL2ToVolCLE d zero_lt_one
      (UnitAddTorus.ofRealFourierCoeffs zero_lt_one
        (fun n ↦ ⟪b i, c n⟫_ℝ) (fun n ↦ ⟪b i, s n⟫_ℝ) (summable_coord_sq b hsum i))
    let A : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (b i)
    rw [torusSinCoeff_congr_ae (A.coeFn_compLpL ui),
      torusSinCoeff_comp_clm A ((Lp.memLp ui).integrable one_le_two) k]
    change (torusSinCoeff ui k) • b i = ⟪b i, s k⟫_ℝ • b i
    congr 1
    rw [torusSinCoeff_periodicL2ToVolCLE zero_lt_one,
      UnitAddTorus.torusSinCoeff_ofRealFourierCoeffs zero_lt_one
        (fun n ↦ ⟪b i, c n⟫_ℝ) (fun n ↦ ⟪b i, s n⟫_ℝ)
        (fun n ↦ by rw [hc n]) (fun n ↦ by rw [hs n, inner_neg_right])
        (summable_coord_sq b hsum i) k]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  exact b.sum_repr' (s k)

/-- Plancherel series formula for `ofVectorFourierCoeffsL2` on parity-compatible sequences. -/
theorem hasSum_norm_sq_ofVectorFourierCoeffsL2 (c s : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2) :
    HasSum (fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2)
      (‖ofVectorFourierCoeffsL2 c s hsum‖ ^ 2) := by
  refine (hasSum_norm_sq_torusCoeff (ofVectorFourierCoeffsL2 c s hsum)).congr_fun fun k ↦ ?_
  rw [torusCosCoeff_ofVectorFourierCoeffsL2 c s hc hs hsum k,
    torusSinCoeff_ofVectorFourierCoeffsL2 c s hc hs hsum k]

/-- Squared `L²` norm of `ofVectorFourierCoeffsL2` on parity-compatible sequences. -/
theorem norm_sq_ofVectorFourierCoeffsL2 (c s : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hs : ∀ k, s (-k) = -s k)
    (hsum : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖s k‖ ^ 2) :
    ‖ofVectorFourierCoeffsL2 c s hsum‖ ^ 2 = ∑' k : Fin d → ℤ, (‖c k‖ ^ 2 + ‖s k‖ ^ 2) :=
  (hasSum_norm_sq_ofVectorFourierCoeffsL2 c s hc hs hsum).tsum_eq.symm

end VectorFourierSynthesis

/-! ### 4. Periodic Vector Sobolev Membership Predicate -/

section MembershipPredicate

/-- Membership predicate for the real-exponent fractional periodic vector Sobolev space
$H^s(\mathbb{T}^d; E)$: an element `u : TorusVectorL2 d E` belongs to $H^s(\mathbb{T}^d; E)$ iff
`(1 + torusFreqSq k) ^ s * (‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2)` is summable over
`k : Fin d → ℤ`. -/
def MemPeriodicVectorSobolev {d : ℕ} (s : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : TorusVectorL2 d E) : Prop :=
  Summable fun k : Fin d → ℤ ↦
    (1 + torusFreqSq k) ^ s * (‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2)

/-- Definitional unfolding of `MemPeriodicVectorSobolev`. -/
theorem memPeriodicVectorSobolev_def {d : ℕ} (s : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : TorusVectorL2 d E) :
    MemPeriodicVectorSobolev s u ↔
      Summable fun k : Fin d → ℤ ↦
        (1 + torusFreqSq k) ^ s * (‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2) := by
  rfl

/-- Simp characterization of `MemPeriodicVectorSobolev`. -/
@[simp, grind =]
theorem memPeriodicVectorSobolev_iff {d : ℕ} (s : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (u : TorusVectorL2 d E) :
    MemPeriodicVectorSobolev s u ↔
      Summable fun k : Fin d → ℤ ↦
        (1 + torusFreqSq k) ^ s * (‖torusCosCoeff u k‖ ^ 2 + ‖torusSinCoeff u k‖ ^ 2) := by
  rfl

/-- The zero `L²` vector field belongs to $H^s(\mathbb{T}^d; E)$ for every `s : ℝ`. -/
theorem memPeriodicVectorSobolev_zero_elem {d : ℕ} (s : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    MemPeriodicVectorSobolev s (0 : TorusVectorL2 d E) := by
  rw [memPeriodicVectorSobolev_iff]
  refine (summable_zero : Summable fun _ : Fin d → ℤ ↦ (0 : ℝ)).congr fun k ↦ ?_
  rw [torusCosCoeff_lp_zero, torusSinCoeff_lp_zero]
  simp

/-- `MemPeriodicVectorSobolev s` is closed under addition. -/
theorem MemPeriodicVectorSobolev.add {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : TorusVectorL2 d E}
    (hu : MemPeriodicVectorSobolev s u) (hv : MemPeriodicVectorSobolev s v) :
    MemPeriodicVectorSobolev s (u + v) := by
  rw [memPeriodicVectorSobolev_iff] at hu hv ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_torusFreqSq_rpow_pos s k).le (by positivity))
    (fun k ↦ ?_) ((hu.add hv).mul_left 2)
  rw [torusCosCoeff_lp_add, torusSinCoeff_lp_add]
  have hw : 0 ≤ (1 + torusFreqSq k) ^ s := (one_add_torusFreqSq_rpow_pos s k).le
  have htri_sq (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hc := htri_sq (torusCosCoeff u k) (torusCosCoeff v k)
  have hs := htri_sq (torusSinCoeff u k) (torusSinCoeff v k)
  nlinarith

/-- `MemPeriodicVectorSobolev s` is closed under real scalar multiplication. -/
theorem MemPeriodicVectorSobolev.smul {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {u : TorusVectorL2 d E} (hu : MemPeriodicVectorSobolev s u) :
    MemPeriodicVectorSobolev s (c • u) := by
  rw [memPeriodicVectorSobolev_iff] at hu ⊢
  refine (hu.mul_left (c ^ 2)).congr fun k ↦ ?_
  rw [torusCosCoeff_lp_smul, torusSinCoeff_lp_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs]
  ring

/-- `MemPeriodicVectorSobolev s` is closed under negation. -/
theorem MemPeriodicVectorSobolev.neg {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : TorusVectorL2 d E} (hu : MemPeriodicVectorSobolev s u) :
    MemPeriodicVectorSobolev s (-u) := by
  simpa only [neg_one_smul] using hu.smul (-1 : ℝ)

/-- `MemPeriodicVectorSobolev s` is closed under subtraction. -/
theorem MemPeriodicVectorSobolev.sub {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : TorusVectorL2 d E}
    (hu : MemPeriodicVectorSobolev s u) (hv : MemPeriodicVectorSobolev s v) :
    MemPeriodicVectorSobolev s (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

/-- Monotonicity in regularity: `s₁ ≤ s₂` implies
`MemPeriodicVectorSobolev s₂ u → MemPeriodicVectorSobolev s₁ u`. -/
theorem MemPeriodicVectorSobolev.of_le {d : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : TorusVectorL2 d E}
    (hu : MemPeriodicVectorSobolev s₂ u) :
    MemPeriodicVectorSobolev s₁ u := by
  rw [memPeriodicVectorSobolev_iff] at hu ⊢
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_torusFreqSq_rpow_pos s₁ k).le (by positivity))
    (fun k ↦ mul_le_mul_of_nonneg_right (one_add_torusFreqSq_rpow_mono h k) (by positivity))
    hu

/-- Every `u : TorusVectorL2 d E` (for a finite-dimensional real Hilbert space `E`) satisfies
`MemPeriodicVectorSobolev 0 u` by the real vector Plancherel identity. -/
theorem memPeriodicVectorSobolev_zero_order {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (u : TorusVectorL2 d E) :
    MemPeriodicVectorSobolev 0 u := by
  rw [memPeriodicVectorSobolev_iff]
  refine (hasSum_norm_sq_torusCoeff u).summable.congr fun k ↦ ?_
  simp

/-- For nonpositive regularity `s ≤ 0`, every `u : TorusVectorL2 d E` belongs to
$H^s(\mathbb{T}^d; E)$. -/
theorem memPeriodicVectorSobolev_of_nonpos {d : ℕ} {s : ℝ} (hs : s ≤ 0) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : TorusVectorL2 d E) :
    MemPeriodicVectorSobolev s u :=
  (memPeriodicVectorSobolev_zero_order u).of_le hs

/-- Every constant `L²` vector field belongs to $H^s(\mathbb{T}^d; E)$ for all `s : ℝ`. -/
theorem memPeriodicVectorSobolev_const {d : ℕ} (s : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (c : E) :
    MemPeriodicVectorSobolev s (Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) c) := by
  rw [memPeriodicVectorSobolev_iff]
  refine summable_of_ne_finset_zero (s := {(0 : Fin d → ℤ)}) fun k hk ↦ ?_
  have hk0 : k ≠ 0 := by simpa using hk
  have hc0 : torusCosCoeff (Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) c) k = 0 := by
    rw [torusCosCoeff_congr_ae (Lp.coeFn_const 2 volume c),
      show Function.const (UnitAddTorus (Fin d)) c = fun _ ↦ c from rfl,
      torusCosCoeff_const]
    split_ifs with h
    · exact absurd h hk0
    · rfl
  have hs0 : torusSinCoeff (Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) c) k = 0 := by
    rw [torusSinCoeff_congr_ae (Lp.coeFn_const 2 volume c),
      show Function.const (UnitAddTorus (Fin d)) c = fun _ ↦ c from rfl,
      torusSinCoeff_const]
  rw [hc0, hs0]
  simp

end MembershipPredicate

/-! ### 5. Carrier Structure and Real Hilbert Space Instances -/

/-- **Fractional periodic vector Sobolev space** $H^s(\mathbb{T}^d; E)$ of regularity order
`s : ℝ` on the $d$-dimensional unit torus with values in `E`, realized as elements of
`TorusVectorL2 d E` with finite weighted Fourier energy. -/
@[ext]
structure PeriodicVectorSobolev (d : ℕ) (s : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Underlying `L²(𝕋^d; E)` equivalence class. -/
  val : TorusVectorL2 d E
  /-- Summability of the order-`s` weighted cosine/sine Fourier energy series. -/
  mem : MemPeriodicVectorSobolev s val

/-- **Fractional periodic Euclidean Sobolev space** $H^s(\mathbb{T}^d; \mathbb{R}^m)$ of
$\mathbb{R}^m$-valued periodic fields of regularity `s : ℝ` on the $d$-dimensional unit torus. -/
abbrev PeriodicEuclideanSobolev (d : ℕ) (s : ℝ) (m : ℕ) :=
  PeriodicVectorSobolev d s (EuclideanSpace ℝ (Fin m))

namespace PeriodicVectorSobolev

section AlgebraicInstances

variable {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Injectivity of the forgetful projection `PeriodicVectorSobolev.val`. -/
theorem val_injective :
    Function.Injective
      (PeriodicVectorSobolev.val : PeriodicVectorSobolev d s E → TorusVectorL2 d E) :=
  fun _ _ h ↦ PeriodicVectorSobolev.ext h

instance instZero : Zero (PeriodicVectorSobolev d s E) :=
  ⟨⟨0, memPeriodicVectorSobolev_zero_elem s⟩⟩

instance instAdd : Add (PeriodicVectorSobolev d s E) :=
  ⟨fun u v ↦ ⟨u.val + v.val, u.mem.add v.mem⟩⟩

instance instNeg : Neg (PeriodicVectorSobolev d s E) :=
  ⟨fun u ↦ ⟨-u.val, u.mem.neg⟩⟩

instance instSub : Sub (PeriodicVectorSobolev d s E) :=
  ⟨fun u v ↦ ⟨u.val - v.val, u.mem.sub v.mem⟩⟩

instance instSMulReal : SMul ℝ (PeriodicVectorSobolev d s E) :=
  ⟨fun c u ↦ ⟨c • u.val, u.mem.smul c⟩⟩

instance instSMulNat : SMul ℕ (PeriodicVectorSobolev d s E) :=
  ⟨fun n u ↦ (n : ℝ) • u⟩

instance instSMulInt : SMul ℤ (PeriodicVectorSobolev d s E) :=
  ⟨fun n u ↦ (n : ℝ) • u⟩

/-- Underlying `L²` element of `0` in `PeriodicVectorSobolev d s E`. -/
@[simp, grind =]
theorem val_zero : (0 : PeriodicVectorSobolev d s E).val = 0 := by rfl

/-- Underlying `L²` element of `u + v` in `PeriodicVectorSobolev d s E`. -/
@[simp, grind =]
theorem val_add (u v : PeriodicVectorSobolev d s E) : (u + v).val = u.val + v.val := by rfl

/-- Underlying `L²` element of `-u` in `PeriodicVectorSobolev d s E`. -/
@[simp, grind =]
theorem val_neg (u : PeriodicVectorSobolev d s E) : (-u).val = -u.val := by rfl

/-- Underlying `L²` element of `u - v` in `PeriodicVectorSobolev d s E`. -/
@[simp, grind =]
theorem val_sub (u v : PeriodicVectorSobolev d s E) : (u - v).val = u.val - v.val := by rfl

/-- Underlying `L²` element of `c • u` in `PeriodicVectorSobolev d s E`. -/
@[simp, grind =]
theorem val_smul (c : ℝ) (u : PeriodicVectorSobolev d s E) : (c • u).val = c • u.val := by rfl

instance instAddCommGroup : AddCommGroup (PeriodicVectorSobolev d s E) :=
  val_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Nat.cast_smul_eq_nsmul ℝ n u.val)
    (fun u n ↦ by change (n : ℝ) • u.val = n • u.val; exact Int.cast_smul_eq_zsmul ℝ n u.val)

instance instModuleReal : Module ℝ (PeriodicVectorSobolev d s E) :=
  val_injective.module ℝ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

end AlgebraicInstances

section HilbertStructure

variable {d : ℕ} {s : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem memℓp_weightedPair (u : PeriodicVectorSobolev d s E) :
    Memℓp (fun k : Fin d → ℤ ↦
      (WithLp.toLp 2
        ((1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff u.val k,
         (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff u.val k) : WithLp 2 (E × E))) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine u.mem.congr fun k ↦ ?_
  have hpos : 0 ≤ (1 + torusFreqSq k) ^ (s / 2) :=
    (one_add_torusFreqSq_rpow_pos (s / 2) k).le
  have hsq : ‖(WithLp.toLp 2
      ((1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff u.val k,
       (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff u.val k) : WithLp 2 (E × E))‖ ^ 2 =
      (1 + torusFreqSq k) ^ s * (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg hpos, mul_pow,
      one_add_torusFreqSq_rpow_half_sq]
    ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsq.symm

/-- Linear embedding of `PeriodicVectorSobolev d s E` into the $\ell^2$ sequence space of weighted
cosine/sine Fourier coefficient pairs in `WithLp 2 (E × E)`. -/
def toSeq : PeriodicVectorSobolev d s E →ₗ[ℝ] lp (fun _ : Fin d → ℤ ↦ WithLp 2 (E × E)) 2 where
  toFun u := ⟨fun k ↦ WithLp.toLp 2
      ((1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff u.val k,
       (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff u.val k),
    memℓp_weightedPair u⟩
  map_add' u v := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff (u + v).val k =
        (1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff u.val k +
          (1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff v.val k
      rw [val_add, torusCosCoeff_lp_add, smul_add]
    · change (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff (u + v).val k =
        (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff u.val k +
          (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff v.val k
      rw [val_add, torusSinCoeff_lp_add, smul_add]
  map_smul' c u := by
    ext k
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff (c • u).val k =
        c • ((1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff u.val k)
      rw [val_smul, torusCosCoeff_lp_smul, smul_comm]
    · change (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff (c • u).val k =
        c • ((1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff u.val k)
      rw [val_smul, torusSinCoeff_lp_smul, smul_comm]

/-- Coordinate evaluation of `toSeq`. -/
@[simp, grind =]
theorem toSeq_apply (u : PeriodicVectorSobolev d s E) (k : Fin d → ℤ) :
    toSeq u k = WithLp.toLp 2
      ((1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff u.val k,
       (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff u.val k) := by
  rfl

variable [FiniteDimensional ℝ E]

/-- `toSeq` is injective for every regularity exponent `s : ℝ`. -/
theorem toSeq_injective : Function.Injective (toSeq (d := d) (s := s) (E := E)) := by
  intro u v huv
  apply PeriodicVectorSobolev.ext
  refine eq_of_torusCoeff_eq (fun k ↦ ?_) (fun k ↦ ?_)
  · have hk := congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (E × E)) 2 ↦
      (WithLp.ofLp (x k)).1) huv
    exact smul_right_injective E (one_add_torusFreqSq_rpow_pos (s / 2) k).ne' hk
  · have hk := congrArg (fun x : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (E × E)) 2 ↦
      (WithLp.ofLp (x k)).2) huv
    exact smul_right_injective E (one_add_torusFreqSq_rpow_pos (s / 2) k).ne' hk

/-- Two elements of `PeriodicVectorSobolev d s E` with identical cosine and sine Fourier
coefficients are equal. -/
theorem eq_of_torusCoeff_eq {u v : PeriodicVectorSobolev d s E}
    (hcos : ∀ k : Fin d → ℤ, torusCosCoeff u.val k = torusCosCoeff v.val k)
    (hsin : ∀ k : Fin d → ℤ, torusSinCoeff u.val k = torusSinCoeff v.val k) : u = v :=
  PeriodicVectorSobolev.ext (UnitAddTorus.eq_of_torusCoeff_eq hcos hsin)

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicVectorSobolev d s E) :=
  fast_instance% NormedAddCommGroup.induced _ _ toSeq toSeq_injective

instance instNormedSpace : NormedSpace ℝ (PeriodicVectorSobolev d s E) :=
  fast_instance% NormedSpace.induced ℝ _ _ toSeq

instance instInnerProductSpace : InnerProductSpace ℝ (PeriodicVectorSobolev d s E) :=
  fast_instance% InnerProductSpace.induced (toSeq (d := d) (s := s) (E := E))

/-- Unconditional series formula for the inner product on `PeriodicVectorSobolev d s E`. -/
theorem hasSum_inner (u v : PeriodicVectorSobolev d s E) :
    HasSum (fun k : Fin d → ℤ ↦
        (1 + torusFreqSq k) ^ s *
          (⟪torusCosCoeff u.val k, torusCosCoeff v.val k⟫_ℝ +
            ⟪torusSinCoeff u.val k, torusSinCoeff v.val k⟫_ℝ))
      ⟪u, v⟫_ℝ := by
  refine (lp.hasSum_inner (𝕜 := ℝ) (toSeq u) (toSeq v)).congr_fun fun k ↦ ?_
  symm
  change ⟪toSeq u k, toSeq v k⟫_ℝ = _
  rw [toSeq_apply, toSeq_apply, WithLp.prod_inner_apply]
  simp only [real_inner_smul_left, real_inner_smul_right]
  calc
    (1 + torusFreqSq k) ^ (s / 2) *
        ((1 + torusFreqSq k) ^ (s / 2) * ⟪torusCosCoeff u.val k, torusCosCoeff v.val k⟫_ℝ) +
      (1 + torusFreqSq k) ^ (s / 2) *
        ((1 + torusFreqSq k) ^ (s / 2) * ⟪torusSinCoeff u.val k, torusSinCoeff v.val k⟫_ℝ)
      = ((1 + torusFreqSq k) ^ (s / 2)) ^ 2 *
          (⟪torusCosCoeff u.val k, torusCosCoeff v.val k⟫_ℝ +
            ⟪torusSinCoeff u.val k, torusSinCoeff v.val k⟫_ℝ) := by ring
    _ = (1 + torusFreqSq k) ^ s *
          (⟪torusCosCoeff u.val k, torusCosCoeff v.val k⟫_ℝ +
            ⟪torusSinCoeff u.val k, torusSinCoeff v.val k⟫_ℝ) := by
          rw [one_add_torusFreqSq_rpow_half_sq]

/-- Inner product on `PeriodicVectorSobolev d s E` as a `tsum` over wavevectors. -/
theorem inner_eq_tsum (u v : PeriodicVectorSobolev d s E) :
    ⟪u, v⟫_ℝ = ∑' k : Fin d → ℤ,
      (1 + torusFreqSq k) ^ s *
        (⟪torusCosCoeff u.val k, torusCosCoeff v.val k⟫_ℝ +
          ⟪torusSinCoeff u.val k, torusSinCoeff v.val k⟫_ℝ) :=
  (hasSum_inner u v).tsum_eq.symm

/-- Unconditional Plancherel series formula for `‖u‖ ^ 2` on `PeriodicVectorSobolev d s E`. -/
theorem hasSum_norm_sq (u : PeriodicVectorSobolev d s E) :
    HasSum (fun k : Fin d → ℤ ↦
        (1 + torusFreqSq k) ^ s *
          (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2))
      (‖u‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using hasSum_inner u u

/-- Squared Sobolev norm on `PeriodicVectorSobolev d s E` as a `tsum` over wavevectors. -/
theorem norm_sq_eq_tsum (u : PeriodicVectorSobolev d s E) :
    ‖u‖ ^ 2 = ∑' k : Fin d → ℤ,
      (1 + torusFreqSq k) ^ s *
        (‖torusCosCoeff u.val k‖ ^ 2 + ‖torusSinCoeff u.val k‖ ^ 2) :=
  (hasSum_norm_sq u).tsum_eq.symm

/-- Constant vector field in `PeriodicVectorSobolev d s E`. -/
def const (c : E) : PeriodicVectorSobolev d s E :=
  ⟨Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) c, memPeriodicVectorSobolev_const s c⟩

/-- Underlying `L²` value of `PeriodicVectorSobolev.const c`. -/
@[simp, grind =]
theorem val_const (c : E) :
    (const (d := d) (s := s) c).val = Lp.const 2 (volume : Measure (UnitAddTorus (Fin d))) c := by
  rfl

/-- For every regularity order `s : ℝ`, the Sobolev norm of a constant field `const c` equals
`‖c‖`. -/
@[simp, grind =]
theorem norm_const (c : E) : ‖const (d := d) (s := s) c‖ = ‖c‖ := by
  have hsq : ‖const (d := d) (s := s) c‖ ^ 2 = ‖c‖ ^ 2 := by
    refine (hasSum_norm_sq (const (d := d) (s := s) c)).unique ?_
    refine (hasSum_ite_eq (0 : Fin d → ℤ) (‖c‖ ^ 2)).congr_fun fun k ↦ ?_
    symm
    rw [val_const, torusCosCoeff_congr_ae (Lp.coeFn_const 2 volume c),
      torusSinCoeff_congr_ae (Lp.coeFn_const 2 volume c),
      show Function.const (UnitAddTorus (Fin d)) c = fun _ ↦ c from rfl,
      torusCosCoeff_const, torusSinCoeff_const]
    by_cases hk : k = 0 <;> simp [hk]
  nlinarith [norm_nonneg (const (d := d) (s := s) c), norm_nonneg c]

end HilbertStructure

/-! ### 6. Embeddings, Completeness, Coefficient Functionals, Synthesis, and Scale Separation -/

section EmbeddingsAndCompleteness

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Contractive continuous linear inclusion $H^{s_2}(\mathbb{T}^d; E) \hookrightarrow
H^{s_1}(\mathbb{T}^d; E)$ for `s₁ ≤ s₂`. -/
def toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    PeriodicVectorSobolev d s₂ E →L[ℝ] PeriodicVectorSobolev d s₁ E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.val, u.mem.of_le h⟩
      map_add' := fun _ _ ↦ PeriodicVectorSobolev.ext rfl
      map_smul' := fun _ _ ↦ PeriodicVectorSobolev.ext rfl }
    1 fun u ↦ by
      rw [one_mul]
      let u' : PeriodicVectorSobolev d s₁ E := ⟨u.val, u.mem.of_le h⟩
      have hsq : ‖u'‖ ^ 2 ≤ ‖u‖ ^ 2 :=
        hasSum_le
          (fun k ↦ mul_le_mul_of_nonneg_right (one_add_torusFreqSq_rpow_mono h k) (by positivity))
          (hasSum_norm_sq u') (hasSum_norm_sq u)
      change ‖u'‖ ≤ ‖u‖
      nlinarith [norm_nonneg u', norm_nonneg u]

/-- `toLower` preserves the underlying `L²` vector field. -/
@[simp, grind =]
theorem val_toLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicVectorSobolev d s₂ E) :
    (toLower h u).val = u.val := by
  rfl

/-- `toLower` is norm-contractive: `‖toLower h u‖ ≤ ‖u‖`. -/
theorem norm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : PeriodicVectorSobolev d s₂ E) :
    ‖toLower h u‖ ≤ ‖u‖ := by
  have hsq : ‖toLower h u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    hasSum_le
      (fun k ↦ mul_le_mul_of_nonneg_right (one_add_torusFreqSq_rpow_mono h k) (by positivity))
      (hasSum_norm_sq (toLower h u)) (hasSum_norm_sq u)
  nlinarith [norm_nonneg (toLower h u), norm_nonneg u]

/-- Operator norm bound `‖toLower h‖ ≤ 1`. -/
theorem opNorm_toLower_le {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    ‖toLower (d := d) (E := E) h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_toLower_le h u

/-- `toLower` is injective. -/
theorem toLower_injective {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) :
    Function.Injective (toLower (d := d) (E := E) h) := by
  intro u v huv
  exact PeriodicVectorSobolev.ext (congrArg (fun w : PeriodicVectorSobolev d s₁ E ↦ w.val) huv)

/-- `toLower le_rfl` is the identity map. -/
@[simp, grind =]
theorem toLower_refl {s : ℝ} (u : PeriodicVectorSobolev d s E) :
    toLower le_rfl u = u := by
  rfl

/-- Functoriality of `toLower` under composition. -/
@[simp, grind =]
theorem toLower_toLower {s₁ s₂ s₃ : ℝ} (h₁ : s₁ ≤ s₂) (h₂ : s₂ ≤ s₃)
    (u : PeriodicVectorSobolev d s₃ E) :
    toLower h₁ (toLower h₂ u) = toLower (h₁.trans h₂) u := by
  rfl

/-- Contractive continuous linear inclusion $H^s(\mathbb{T}^d; E) \hookrightarrow
L^2(\mathbb{T}^d; E)$ for `0 ≤ s`. -/
def toL2 {s : ℝ} (hs : 0 ≤ s) :
    PeriodicVectorSobolev d s E →L[ℝ] TorusVectorL2 d E :=
  LinearMap.mkContinuous
    { toFun := PeriodicVectorSobolev.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ by
      rw [one_mul]
      have hsq : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq_torusCoeff u.val) (hasSum_norm_sq u)
        exact le_mul_of_one_le_left (by positivity) (one_le_one_add_torusFreqSq_rpow hs k)
      change ‖u.val‖ ≤ ‖u‖
      nlinarith [norm_nonneg u.val, norm_nonneg u]

/-- Evaluation of `toL2` returns `u.val`. -/
@[simp, grind =]
theorem toL2_apply {s : ℝ} (hs : 0 ≤ s) (u : PeriodicVectorSobolev d s E) :
    toL2 hs u = u.val := by
  rfl

/-- `toL2` is norm-contractive: `‖toL2 hs u‖ ≤ ‖u‖`. -/
theorem norm_toL2_le {s : ℝ} (hs : 0 ≤ s) (u : PeriodicVectorSobolev d s E) :
    ‖toL2 hs u‖ ≤ ‖u‖ := by
  rw [toL2_apply]
  have hsq : ‖u.val‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (hasSum_norm_sq_torusCoeff u.val) (hasSum_norm_sq u)
    exact le_mul_of_one_le_left (by positivity) (one_le_one_add_torusFreqSq_rpow hs k)
  nlinarith [norm_nonneg u.val, norm_nonneg u]

/-- Operator norm bound `‖toL2 hs‖ ≤ 1`. -/
theorem opNorm_toL2_le {s : ℝ} (hs : 0 ≤ s) :
    ‖toL2 (d := d) (E := E) hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_toL2_le hs u

/-- `toL2` is injective. -/
theorem toL2_injective {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (toL2 (d := d) (E := E) hs) :=
  val_injective

/-- Compatibility between `toL2` and `toLower`. -/
@[grind =]
theorem toL2_toLower {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h : s₁ ≤ s₂)
    (u : PeriodicVectorSobolev d s₂ E) :
    toL2 hs₁ (toLower h u) = toL2 (hs₁.trans h) u := by
  rfl

/-- Canonical linear isometry equivalence $H^0(\mathbb{T}^d; E) \simeq_{\mathbb{R}}
L^2(\mathbb{T}^d; E)$. -/
def equivL2Zero : PeriodicVectorSobolev d 0 E ≃ₗᵢ[ℝ] TorusVectorL2 d E where
  toFun := PeriodicVectorSobolev.val
  invFun v := ⟨v, memPeriodicVectorSobolev_zero_order v⟩
  left_inv _ := PeriodicVectorSobolev.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    change ‖u.val‖ = ‖u‖
    have hsq : ‖u.val‖ ^ 2 = ‖u‖ ^ 2 := by
      refine (hasSum_norm_sq_torusCoeff u.val).unique ?_
      refine (hasSum_norm_sq u).congr_fun fun k ↦ ?_
      simp
    nlinarith [norm_nonneg u.val, norm_nonneg u]

/-- Forward evaluation of `equivL2Zero`. -/
@[simp, grind =]
theorem equivL2Zero_apply (u : PeriodicVectorSobolev d 0 E) :
    equivL2Zero u = u.val := by
  rfl

/-- Inverse evaluation of `equivL2Zero` on `.val`. -/
@[simp, grind =]
theorem val_equivL2Zero_symm (v : TorusVectorL2 d E) :
    (equivL2Zero.symm v).val = v := by
  rfl

/-- For `0 ≤ s`, `PeriodicVectorSobolev d s E` is a complete real Hilbert space. -/
theorem completeSpace_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    CompleteSpace (PeriodicVectorSobolev d s E) := by
  have hiso : Isometry (toSeq (d := d) (s := s) (E := E)) :=
    AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  refine (completeSpace_iff_isComplete_range hiso.isUniformInducing).2 ?_
  refine IsClosed.isComplete (IsSeqClosed.isClosed fun f y hf hfy ↦ ?_)
  choose u hu using hf
  have hucauchy : CauchySeq u := by
    have hfcauchy : CauchySeq f := hfy.cauchySeq
    rw [Metric.cauchySeq_iff] at hfcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hfcauchy ε hε
    refine ⟨N, fun a ha b hb ↦ ?_⟩
    rw [← hiso.dist_eq, hu a, hu b]
    exact hN a ha b hb
  have hL2cauchy : CauchySeq (fun n ↦ (u n).val) :=
    (toL2 (d := d) (E := E) hs).uniformContinuous.comp_cauchySeq hucauchy
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hL2cauchy
  have hy_eq (k : Fin d → ℤ) : y k =
      WithLp.toLp 2
        ((1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff v k,
         (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff v k) := by
    have h1 : Tendsto (fun n ↦ toSeq (u n) k) atTop (𝓝 (y k)) := by
      have heval : Continuous (fun z : lp (fun _ : Fin d → ℤ ↦ WithLp 2 (E × E)) 2 ↦ z k) :=
        continuous_iff_continuousAt.2 fun z ↦ Metric.continuousAt_iff.2 fun ε hε ↦
          ⟨ε, hε, fun {w} hw ↦ by
            rw [dist_eq_norm] at hw ⊢
            exact (lp.norm_apply_le_norm (by norm_num) (w - z) k).trans_lt hw⟩
      simpa only [Function.comp_def, hu] using (heval.tendsto y).comp hfy
    have hcos : Tendsto (fun n ↦ torusCosCoeff (u n).val k) atTop (𝓝 (torusCosCoeff v k)) :=
      ((torusCosCoeffL2CLM k).continuous.tendsto v).comp hv
    have hsin : Tendsto (fun n ↦ torusSinCoeff (u n).val k) atTop (𝓝 (torusSinCoeff v k)) :=
      ((torusSinCoeffL2CLM k).continuous.tendsto v).comp hv
    have hpair := (hcos.const_smul ((1 + torusFreqSq k) ^ (s / 2))).prodMk_nhds
      (hsin.const_smul ((1 + torusFreqSq k) ^ (s / 2)))
    have h2 : Tendsto (fun n ↦ toSeq (u n) k) atTop
        (𝓝 (WithLp.toLp 2
          ((1 + torusFreqSq k) ^ (s / 2) • torusCosCoeff v k,
           (1 + torusFreqSq k) ^ (s / 2) • torusSinCoeff v k))) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.tendsto _).comp hpair
    exact tendsto_nhds_unique h1 h2
  have hv_mem : MemPeriodicVectorSobolev s v := by
    rw [memPeriodicVectorSobolev_iff]
    have hy_sum := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 y.2
    refine hy_sum.congr fun k ↦ ?_
    have hpos : 0 ≤ (1 + torusFreqSq k) ^ (s / 2) :=
      (one_add_torusFreqSq_rpow_pos (s / 2) k).le
    rw [hy_eq k, ENNReal.toReal_ofNat, Real.rpow_two, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, Real.norm_of_nonneg hpos, mul_pow,
      one_add_torusFreqSq_rpow_half_sq]
    ring
  refine ⟨⟨v, hv_mem⟩, ?_⟩
  ext k
  exact (hy_eq k).symm

/-- Typeclass instance for Hilbert completeness of `PeriodicVectorSobolev d s E` when
`[Fact (0 ≤ s)]` is available. -/
instance instCompleteSpace {s : ℝ} [h : Fact (0 ≤ s)] :
    CompleteSpace (PeriodicVectorSobolev d s E) :=
  completeSpace_of_nonneg h.out

/-- Single-mode cosine coefficient bound
`‖torusCosCoeff u.val k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2) * ‖u‖` on
`PeriodicVectorSobolev d s E`. -/
theorem norm_torusCosCoeff_le_of_sobolev {s : ℝ} (u : PeriodicVectorSobolev d s E)
    (k : Fin d → ℤ) :
    ‖torusCosCoeff u.val k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2) * ‖u‖ := by
  have hw_pos : 0 < (1 + torusFreqSq k) ^ (s / 2) := one_add_torusFreqSq_rpow_pos (s / 2) k
  have hts := hasSum_norm_sq u
  have hterm : ((1 + torusFreqSq k) ^ (s / 2) * ‖torusCosCoeff u.val k‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, one_add_torusFreqSq_rpow_half_sq]
    have h1 := hts.summable.le_tsum k fun j _ ↦
      mul_nonneg (one_add_torusFreqSq_rpow_pos s j).le (by positivity)
    rw [hts.tsum_eq] at h1
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (one_add_torusFreqSq_rpow_pos s k).le).trans h1
  have hmul : (1 + torusFreqSq k) ^ (s / 2) * ‖torusCosCoeff u.val k‖ ≤ ‖u‖ := by
    nlinarith [norm_nonneg u, mul_nonneg hw_pos.le (norm_nonneg (torusCosCoeff u.val k))]
  have hinv : (1 + torusFreqSq k) ^ (-s / 2) = ((1 + torusFreqSq k) ^ (s / 2))⁻¹ := by
    rw [show -s / 2 = -(s / 2) by ring, Real.rpow_neg (one_add_torusFreqSq_pos k).le]
  rw [hinv]
  exact (le_inv_mul_iff₀ hw_pos).2 hmul

/-- Single-mode sine coefficient bound
`‖torusSinCoeff u.val k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2) * ‖u‖` on
`PeriodicVectorSobolev d s E`. -/
theorem norm_torusSinCoeff_le_of_sobolev {s : ℝ} (u : PeriodicVectorSobolev d s E)
    (k : Fin d → ℤ) :
    ‖torusSinCoeff u.val k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2) * ‖u‖ := by
  have hw_pos : 0 < (1 + torusFreqSq k) ^ (s / 2) := one_add_torusFreqSq_rpow_pos (s / 2) k
  have hts := hasSum_norm_sq u
  have hterm : ((1 + torusFreqSq k) ^ (s / 2) * ‖torusSinCoeff u.val k‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mul_pow, one_add_torusFreqSq_rpow_half_sq]
    have h1 := hts.summable.le_tsum k fun j _ ↦
      mul_nonneg (one_add_torusFreqSq_rpow_pos s j).le (by positivity)
    rw [hts.tsum_eq] at h1
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
      (one_add_torusFreqSq_rpow_pos s k).le).trans h1
  have hmul : (1 + torusFreqSq k) ^ (s / 2) * ‖torusSinCoeff u.val k‖ ≤ ‖u‖ := by
    nlinarith [norm_nonneg u, mul_nonneg hw_pos.le (norm_nonneg (torusSinCoeff u.val k))]
  have hinv : (1 + torusFreqSq k) ^ (-s / 2) = ((1 + torusFreqSq k) ^ (s / 2))⁻¹ := by
    rw [show -s / 2 = -(s / 2) by ring, Real.rpow_neg (one_add_torusFreqSq_pos k).le]
  rw [hinv]
  exact (le_inv_mul_iff₀ hw_pos).2 hmul

/-- Continuous linear map extracting the `k`-th cosine Fourier coefficient on
`PeriodicVectorSobolev d s E` for any `s : ℝ`. -/
def cosCoeffCLM {s : ℝ} (k : Fin d → ℤ) : PeriodicVectorSobolev d s E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusCosCoeff u.val k
      map_add' := fun u v ↦ torusCosCoeff_lp_add u.val v.val k
      map_smul' := fun c u ↦ torusCosCoeff_lp_smul c u.val k }
    ((1 + torusFreqSq k) ^ (-s / 2)) fun u ↦ norm_torusCosCoeff_le_of_sobolev u k

/-- Continuous linear map extracting the `k`-th sine Fourier coefficient on
`PeriodicVectorSobolev d s E` for any `s : ℝ`. -/
def sinCoeffCLM {s : ℝ} (k : Fin d → ℤ) : PeriodicVectorSobolev d s E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ torusSinCoeff u.val k
      map_add' := fun u v ↦ torusSinCoeff_lp_add u.val v.val k
      map_smul' := fun c u ↦ torusSinCoeff_lp_smul c u.val k }
    ((1 + torusFreqSq k) ^ (-s / 2)) fun u ↦ norm_torusSinCoeff_le_of_sobolev u k

/-- Evaluation of `cosCoeffCLM`. -/
@[simp, grind =]
theorem cosCoeffCLM_apply {s : ℝ} (k : Fin d → ℤ) (u : PeriodicVectorSobolev d s E) :
    cosCoeffCLM k u = torusCosCoeff u.val k := by
  rfl

/-- Evaluation of `sinCoeffCLM`. -/
@[simp, grind =]
theorem sinCoeffCLM_apply {s : ℝ} (k : Fin d → ℤ) (u : PeriodicVectorSobolev d s E) :
    sinCoeffCLM k u = torusSinCoeff u.val k := by
  rfl

/-- Operator norm bound `‖cosCoeffCLM k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2)`. -/
theorem norm_cosCoeffCLM_le {s : ℝ} (k : Fin d → ℤ) :
    ‖cosCoeffCLM (d := d) (s := s) (E := E) k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (one_add_torusFreqSq_rpow_pos (-s / 2) k).le
    fun u ↦ norm_torusCosCoeff_le_of_sobolev u k

/-- Operator norm bound `‖sinCoeffCLM k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2)`. -/
theorem norm_sinCoeffCLM_le {s : ℝ} (k : Fin d → ℤ) :
    ‖sinCoeffCLM (d := d) (s := s) (E := E) k‖ ≤ (1 + torusFreqSq k) ^ (-s / 2) :=
  ContinuousLinearMap.opNorm_le_bound _ (one_add_torusFreqSq_rpow_pos (-s / 2) k).le
    fun u ↦ norm_torusSinCoeff_le_of_sobolev u k

/-- Synthesize an element of `PeriodicVectorSobolev d s E` for arbitrary `s : ℝ` from even cosine
coefficients `c` and odd sine coefficients `σ` that are both square-summable and order-`s`
weighted-summable. -/
def ofVectorFourierCoeffsOfL2 {s : ℝ} (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hσ : ∀ k, σ (-k) = -σ k)
    (hsum0 : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖σ k‖ ^ 2)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2)) :
    PeriodicVectorSobolev d s E :=
  ⟨ofVectorFourierCoeffsL2 c σ hsum0, by
    rw [memPeriodicVectorSobolev_iff]
    refine hsum.congr fun k ↦ ?_
    rw [torusCosCoeff_ofVectorFourierCoeffsL2 c σ hc hσ hsum0 k,
      torusSinCoeff_ofVectorFourierCoeffsL2 c σ hc hσ hsum0 k]⟩

/-- Synthesize an element of `PeriodicVectorSobolev d s E` (`0 ≤ s`) from even cosine coefficients
`c` and odd sine coefficients `σ` with finite order-`s` Sobolev energy. -/
def ofVectorFourierCoeffs {s : ℝ} (hs : 0 ≤ s) (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hσ : ∀ k, σ (-k) = -σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2)) :
    PeriodicVectorSobolev d s E :=
  ofVectorFourierCoeffsOfL2 c σ hc hσ
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ le_mul_of_one_le_left (by positivity) (one_le_one_add_torusFreqSq_rpow hs k))
      hsum)
    hsum

/-- Cosine Fourier coefficients of `ofVectorFourierCoeffsOfL2`. -/
@[simp, grind =]
theorem torusCosCoeff_ofVectorFourierCoeffsOfL2 {s : ℝ} (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hσ : ∀ k, σ (-k) = -σ k)
    (hsum0 : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖σ k‖ ^ 2)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2))
    (k : Fin d → ℤ) :
    torusCosCoeff (ofVectorFourierCoeffsOfL2 c σ hc hσ hsum0 hsum).val k = c k :=
  torusCosCoeff_ofVectorFourierCoeffsL2 c σ hc hσ hsum0 k

/-- Sine Fourier coefficients of `ofVectorFourierCoeffsOfL2`. -/
@[simp, grind =]
theorem torusSinCoeff_ofVectorFourierCoeffsOfL2 {s : ℝ} (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hσ : ∀ k, σ (-k) = -σ k)
    (hsum0 : Summable fun k : Fin d → ℤ ↦ ‖c k‖ ^ 2 + ‖σ k‖ ^ 2)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2))
    (k : Fin d → ℤ) :
    torusSinCoeff (ofVectorFourierCoeffsOfL2 c σ hc hσ hsum0 hsum).val k = σ k :=
  torusSinCoeff_ofVectorFourierCoeffsL2 c σ hc hσ hsum0 k

/-- Cosine Fourier coefficients of `PeriodicVectorSobolev.ofVectorFourierCoeffs`. -/
@[simp, grind =]
theorem torusCosCoeff_ofVectorFourierCoeffs {s : ℝ} (hs : 0 ≤ s) (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hσ : ∀ k, σ (-k) = -σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2))
    (k : Fin d → ℤ) :
    torusCosCoeff (ofVectorFourierCoeffs hs c σ hc hσ hsum).val k = c k :=
  torusCosCoeff_ofVectorFourierCoeffsOfL2 c σ hc hσ _ hsum k

/-- Sine Fourier coefficients of `PeriodicVectorSobolev.ofVectorFourierCoeffs`. -/
@[simp, grind =]
theorem torusSinCoeff_ofVectorFourierCoeffs {s : ℝ} (hs : 0 ≤ s) (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hσ : ∀ k, σ (-k) = -σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2))
    (k : Fin d → ℤ) :
    torusSinCoeff (ofVectorFourierCoeffs hs c σ hc hσ hsum).val k = σ k :=
  torusSinCoeff_ofVectorFourierCoeffsOfL2 c σ hc hσ _ hsum k

/-- Squared Sobolev norm of `PeriodicVectorSobolev.ofVectorFourierCoeffs`. -/
theorem norm_sq_ofVectorFourierCoeffs {s : ℝ} (hs : 0 ≤ s) (c σ : (Fin d → ℤ) → E)
    (hc : ∀ k, c (-k) = c k) (hσ : ∀ k, σ (-k) = -σ k)
    (hsum : Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2)) :
    ‖ofVectorFourierCoeffs hs c σ hc hσ hsum‖ ^ 2 =
      ∑' k : Fin d → ℤ, (1 + torusFreqSq k) ^ s * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2) := by
  rw [norm_sq_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [torusCosCoeff_ofVectorFourierCoeffs, torusSinCoeff_ofVectorFourierCoeffs]

private theorem summable_int_one_add_sq_neg_rpow {p : ℝ} (hp : 1 / 2 < p) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (-p) := by
  have hnat : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-p) := by
    have hshift : Summable fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-p) := by
      have hrpow : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 * p) :=
        (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
      refine Summable.of_nonneg_of_le (fun n ↦ (Real.rpow_pos_of_pos (by positivity) _).le)
        (fun n ↦ ?_) hrpow
      have hle : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
      have hpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      calc
        (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-p)
            ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^ (-p) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hpos) p)
                (Real.rpow_le_rpow (by positivity) hle (by linarith))
        _ = ((n + 1 : ℕ) : ℝ) ^ (-2 * p) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
              ring_nf
    exact (summable_nat_add_iff 1).1 hshift
  refine summable_int_iff_summable_nat_and_neg.2 ⟨hnat, ?_⟩
  refine hnat.congr fun n ↦ ?_
  simp

private theorem not_summable_int_one_add_sq_inv_sqrt :
    ¬ Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  intro hsum
  have hnat0 : Summable fun n : ℕ ↦ (1 + (n : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
    simpa only [Int.cast_natCast] using (summable_int_iff_summable_nat_and_neg.1 hsum).1
  have hnat : Summable fun n : ℕ ↦ (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) :=
    (summable_nat_add_iff 1).2 hnat0
  have hharm : Summable fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hnat
    have hpos : 0 < ((n + 2 : ℕ) : ℝ) := by positivity
    have hsq_le : 1 + ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      nlinarith
    calc
      ((n + 2 : ℕ) : ℝ)⁻¹
          = (((n + 2 : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
            norm_num [Real.rpow_neg_one]
      _ ≤ (1 + ((n + 1 : ℕ) : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
            exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
              (Real.rpow_le_rpow (by positivity) hsq_le (by norm_num))
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).1 hharm)

/-- **Strict Sobolev scale separation**: when `0 < d`, `Nontrivial E`, and `0 ≤ s₁ < s₂`, there
exists an element `u : TorusVectorL2 d E` satisfying `MemPeriodicVectorSobolev s₁ u` while failing
`MemPeriodicVectorSobolev s₂ u`. -/
theorem exists_mem_not_mem_of_lt (hd : 0 < d) [Nontrivial E] {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    ∃ u : TorusVectorL2 d E,
      MemPeriodicVectorSobolev s₁ u ∧ ¬ MemPeriodicVectorSobolev s₂ u := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  let i₀ : Fin d := ⟨0, hd⟩
  let axis : ℤ → (Fin d → ℤ) := fun n ↦ Pi.single (M := fun _ : Fin d ↦ ℤ) i₀ n
  have haxis_inj : Function.Injective axis := Pi.single_injective (M := fun _ : Fin d ↦ ℤ) i₀
  have hfreq_axis (n : ℤ) : torusFreqSq (axis n) = (n : ℝ) ^ 2 := by
    rw [torusFreqSq_def, Finset.sum_eq_single i₀]
    · simp [axis]
    · intro j _ hji; simp [axis, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  let w : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (-(2 * s₂ + 1) / 4)
  have hw_nonneg (n : ℤ) : 0 ≤ w n := (Real.rpow_pos_of_pos (by positivity) _).le
  have hw_sq (n : ℤ) : w n ^ 2 = (1 + (n : ℝ) ^ 2) ^ (-(s₂ + 1 / 2)) := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  let c : (Fin d → ℤ) → E := fun k ↦ if k = axis (k i₀) then w (k i₀) • e₀ else 0
  let σ : (Fin d → ℤ) → E := 0
  have hc_even (k : Fin d → ℤ) : c (-k) = c k := by
    have hcond : (-k = axis ((-k) i₀)) ↔ (k = axis (k i₀)) := by
      simp only [axis, Pi.neg_apply, Pi.single_neg]
      exact ⟨fun h ↦ neg_inj.1 h, fun h ↦ congrArg Neg.neg h⟩
    have hw_neg : w ((-k) i₀) = w (k i₀) := by simp [w]
    dsimp only [c]
    split_ifs with h1 h2 h2
    · rw [hw_neg]
    · exact absurd (hcond.1 h1) h2
    · exact absurd (hcond.2 h2) h1
    · rfl
  have hσ_odd (k : Fin d → ℤ) : σ (-k) = -σ k := by simp [σ]
  have hc_axis (n : ℤ) : c (axis n) = w n • e₀ := by
    have h1 : (axis n) i₀ = n := Pi.single_eq_same (M := fun _ : Fin d ↦ ℤ) i₀ n
    dsimp only [c]
    split_ifs with h2
    · rw [h1]
    · exact absurd (congrArg axis h1.symm) h2
  have hsum_s₁ :
      Summable fun k : Fin d → ℤ ↦ (1 + torusFreqSq k) ^ s₁ * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2) := by
    rw [← haxis_inj.summable_iff]
    · refine (summable_int_one_add_sq_neg_rpow (p := 1 / 2 + (s₂ - s₁)) (by linarith)).congr
        fun n ↦ ?_
      dsimp only [Function.comp_apply, σ, Pi.zero_apply]
      rw [hfreq_axis n, hc_axis n, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul, he₀,
        mul_one, Real.norm_of_nonneg (hw_nonneg n), hw_sq n,
        ← Real.rpow_add (by positivity : 0 < 1 + (n : ℝ) ^ 2)]
      congr 1
      ring
    · intro k hk
      have hne : k ≠ axis (k i₀) := fun heq ↦ hk ⟨k i₀, heq.symm⟩
      have hc0 : c k = 0 := by
        dsimp only [c]
        split_ifs with h
        · exact absurd h hne
        · rfl
      simp [hc0, σ]
  let uSob := ofVectorFourierCoeffs hs₁ c σ hc_even hσ_odd hsum_s₁
  refine ⟨uSob.val, uSob.mem, fun hmem₂ ↦ ?_⟩
  rw [memPeriodicVectorSobolev_iff] at hmem₂
  apply not_summable_int_one_add_sq_inv_sqrt
  refine (hmem₂.comp_injective haxis_inj).congr fun n ↦ ?_
  dsimp only [Function.comp_apply, uSob]
  rw [torusCosCoeff_ofVectorFourierCoeffs, torusSinCoeff_ofVectorFourierCoeffs, hfreq_axis n,
    hc_axis n, norm_smul, he₀, mul_one, Real.norm_of_nonneg (hw_nonneg n), hw_sq n]
  simp only [σ, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero]
  rw [← Real.rpow_add (by positivity : 0 < 1 + (n : ℝ) ^ 2)]
  congr 1
  ring

/-- Strict non-surjectivity of the regularity inclusion `toLower` when `0 < d`, `Nontrivial E`,
and `0 ≤ s₁ < s₂`. -/
theorem exists_not_mem_range_toLower (hd : 0 < d) [Nontrivial E] {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hlt : s₁ < s₂) :
    ∃ u : PeriodicVectorSobolev d s₁ E,
      u ∉ Set.range (toLower (d := d) (E := E) hlt.le) := by
  obtain ⟨v, hv₁, hv₂⟩ := exists_mem_not_mem_of_lt (d := d) (E := E) hd hs₁ hlt
  refine ⟨⟨v, hv₁⟩, ?_⟩
  rintro ⟨w, hw⟩
  have hval : w.val = v := congrArg PeriodicVectorSobolev.val hw
  exact hv₂ (hval ▸ w.mem)

end EmbeddingsAndCompleteness

end PeriodicVectorSobolev

end UnitAddTorus
