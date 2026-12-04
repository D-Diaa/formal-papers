module

public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import CslibFrontier.Foundations.Probability.Gaussian.HermiteExpansion
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Analysis.OperatorIdeal.GrothendieckOptima

import CslibFrontier.Foundations.Probability.Gaussian.Hermite
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Matrix.Grothendieck

/-!
# Grothendieck's Inequality, the Real Grothendieck Constant, and Krivine Rounding

This module constructs the real Grothendieck constant `grothendieckConstant` (`K_G`) under
standard Lean axioms atop the discrete sign optimum `signOpt` and Hilbert-space relaxation
`hilbertOpt` from `PaperLib.Analysis.OperatorIdeal.GrothendieckOptima`. It establishes the
universal optimality and characterization of `grothendieckConstant`, proves Krivine's pure and
mixed Gaussian rounding theorems together with Krivine's classical hyperplane upper bound
`grothendieckConstant ≤ π / (2 * log (1 + √2))`, derives the qualitative Gaussian-truncation
bound `grothendieckConstant ≤ 8`, Grothendieck's inequality over arbitrary real inner product
spaces, and the classical `1 < √2 ≤ K_G` (CHSH) lower bounds.

## Main definitions

* `PaperLib.Grothendieck.IsGrothendieckBound`: universal upper-bound predicate for Grothendieck's
  inequality across all finite real matrices.
* `PaperLib.Grothendieck.grothendieckConstant`: the real Grothendieck constant `K_G`, defined as
  the infimum of all valid Grothendieck bounds.
* `PaperLib.Grothendieck.IsOddSignFun`: odd measurable Gaussian sign partition `ℝ^k → ℝ` taking
  values in `{-1, 1}` almost everywhere with respect to standard Gaussian measure.
* `PaperLib.Grothendieck.gaussianCorr`: arcsine-normalized Gaussian correlation function
  `H_{f,g}(t) = (π / 2) * 𝔼[f(X) g(Y)]` for `t`-correlated standard Gaussian vectors `(X, Y)`.
* `PaperLib.Grothendieck.IsInverseMajorantAdmissible`: inverse-majorant admissibility of a
  parameter `γ > 0` for a correlation function `H` via a power series `∑ r, a r * z ^ r`.
* `PaperLib.Grothendieck.realSign`, `PaperLib.Grothendieck.hyperplaneSign`: odd sign function on
  `ℝ` and the associated one-dimensional hyperplane rounding partition.
* `PaperLib.Grothendieck.krivineRadius`, `PaperLib.Grothendieck.krivineBound`: classical hyperplane
  admissibility radius `log (1 + √2) = arsinh 1` and Krivine bound `π / (2 * log (1 + √2))`.

## Main results

* `PaperLib.Grothendieck.gaussianCorr_eq_tsum_hermiteCoeff`: Mehler–Hermite series representation
  of `gaussianCorr f g t` on `[-1, 1]`.
* `PaperLib.Grothendieck.grothendieckConstant_le_of_mixed_krivine`: mixed Krivine tensor-power
  preprocessing and Gaussian projection theorem (`K_G ≤ π / (2 * γ)`).
* `PaperLib.Grothendieck.grothendieckConstant_le_of_krivine`: pure Krivine rounding theorem.
* `PaperLib.Grothendieck.gaussianCorr_hyperplaneSign`: Grothendieck's arcsine identity
  `H_{sgn, sgn}(t) = arcsin t` for `|t| ≤ 1`.
* `PaperLib.Grothendieck.grothendieckConstant_le_krivineBound`: Krivine's classical upper bound
  `grothendieckConstant ≤ π / (2 * log (1 + √2))`.
* `PaperLib.Grothendieck.grothendieckConstant_le_eight`: Gaussian-truncation upper bound
  `grothendieckConstant ≤ 8`.
* `PaperLib.Grothendieck.hilbertOpt_le_grothendieckConstant_mul_signOpt` and
  `PaperLib.Grothendieck.abs_sum_inner_le_grothendieckConstant_mul_signOpt`: Grothendieck's
  inequality with sharp constant `grothendieckConstant`.
* `PaperLib.Grothendieck.grothendieckConstant_le_iff_fin` and
  `PaperLib.Grothendieck.grothendieckConstant_le_iff_univ`: universal characterizations of
  upper bounds on `grothendieckConstant`.
* `PaperLib.Grothendieck.sqrt_two_le_grothendieckConstant` and
  `PaperLib.Grothendieck.one_lt_grothendieckConstant`: CHSH lower bound `1 < √2 ≤ K_G`.

## References

* A. Grothendieck, *Résumé de la théorie métrique des produits tensoriels topologiques*,
  Bol. Soc. Mat. São Paulo 8 (1953), 1–79.
* J. Lindenstrauss and A. Pełczyński, *Absolutely summing operators in `L_p`-spaces and their
  applications*, Studia Math. 29 (1968), 275–326.
* J.-L. Krivine, *Sur la constante de Grothendieck*, C. R. Acad. Sci. Paris Sér. A-B 284 (1977),
  no. 8, A445–A446.
* J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les sphères*,
  Adv. Math. 31 (1979), no. 1, 16–30.
* G. Pisier, *Similarity Problems and Completely Bounded Maps*, 2nd ed., Lecture Notes in
  Mathematics 1618, Springer, 2001.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Studies in Advanced
  Mathematics 78, Cambridge University Press, 2003.
* G. Pisier, *Grothendieck's Theorem, past and present*, Bull. Amer. Math. Soc. (N.S.) 49 (2012),
  no. 2, 237–323 (published electronically 2011).
* M. Braverman, K. Makarychev, Y. Makarychev, and A. Naor, *The Grothendieck constant is strictly
  smaller than Krivine's bound*, Proc. 52nd IEEE FOCS (2011), 453–462; Forum Math. Pi 1 (2013), e4.

## Tags

Grothendieck inequality, Grothendieck constant, Krivine rounding, semidefinite relaxation,
Gaussian correlation, Hermite expansion
-/

public section

namespace PaperLib.Grothendieck

open MeasureTheory ProbabilityTheory Real Filter
open scoped Real InnerProductSpace Topology NNReal

/-! ### The real Grothendieck constant -/

/-! ### The real Grothendieck constant -/

/-- A real number `K ≥ 0` is a Grothendieck bound if `hilbertOpt A ≤ K * signOpt A` for every
finite real matrix `A`. -/
@[expose] def IsGrothendieckBound (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), hilbertOpt A ≤ K * signOpt A

/-- A Grothendieck bound applies to matrices indexed by arbitrary finite types. -/
theorem IsGrothendieckBound.hilbertOpt_le {K : ℝ} (hK : IsGrothendieckBound K)
    {μ ν : Type*} [Fintype μ] [Fintype ν] (A : Matrix μ ν ℝ) :
    hilbertOpt A ≤ K * signOpt A := by
  let e₁ := Fintype.equivFin μ
  let e₂ := Fintype.equivFin ν
  rw [← hilbertOpt_reindex e₁ e₂ A, ← signOpt_reindex e₁ e₂ A]
  exact hK.2 _ _ _

/-- Every valid Grothendieck bound is at least `1`. -/
theorem IsGrothendieckBound.one_le {K : ℝ} (hK : IsGrothendieckBound K) : 1 ≤ K := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hsign : signOpt A = 1 := by
    apply le_antisymm
    · rw [signOpt_le_iff]
      intro x y hx hy
      simp [A, abs_mul, hx.abs_eq_one 0, hy.abs_eq_one 0]
    · exact (abs_entry_le_signOpt A 0 0).trans' (by simp [A])
  have hle : 1 ≤ K * signOpt A := (hsign ▸ signOpt_le_hilbertOpt A).trans (hK.2 1 1 A)
  rw [hsign, mul_one] at hle
  exact hle

/-- Every valid Grothendieck bound is at least `√2` (witnessed by the `2 × 2` CHSH matrix). -/
theorem IsGrothendieckBound.sqrt_two_le {K : ℝ} (hK : IsGrothendieckBound K) : √2 ≤ K := by
  have h := hK.2 2 2 !![(1 : ℝ), 1; 1, -1]
  rw [hilbertOpt_hadamardTwo, signOpt_hadamardTwo] at h
  linarith

/-- The real Grothendieck constant `K_G`, defined as the infimum of all valid constants `K ≥ 0`
in Grothendieck's inequality `SDP(A) ≤ K * OPT(A)`. -/
noncomputable def grothendieckConstant : ℝ :=
  sInf {K : ℝ | IsGrothendieckBound K}

/-- Definitional expansion of `grothendieckConstant`. -/
theorem grothendieckConstant_def :
    grothendieckConstant = sInf {K : ℝ | IsGrothendieckBound K} := by
  rfl

private lemma bddBelow_grothendieckBounds : BddBelow {K : ℝ | IsGrothendieckBound K} :=
  ⟨0, fun _ hK ↦ hK.1⟩

/-- Every valid Grothendieck bound is an upper bound on `grothendieckConstant`. -/
theorem grothendieckConstant_le {K : ℝ} (hK : IsGrothendieckBound K) :
    grothendieckConstant ≤ K :=
  csInf_le bddBelow_grothendieckBounds hK

/-- Gaussian-truncation upper bound `grothendieckConstant ≤ 8`. -/
theorem grothendieckConstant_le_eight : grothendieckConstant ≤ 8 := by
  refine grothendieckConstant_le ⟨by norm_num, fun m n A ↦ ?_⟩
  rw [hilbertOpt_eq_innerProductSup]
  refine A.innerProductSup_le_eight_mul fun s t hs ht ↦ ?_
  simpa [mul_assoc] using abs_sum_le_signOpt_of_abs_le_one A hs ht

/-! ### Classical Krivine schemes and Gaussian correlation functions -/

/-- Standard product Gaussian measure `N(0, I_k)` on `Fin k → ℝ`. -/
noncomputable abbrev stdGaussianPi (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ gaussianReal 0 1

/-- An odd measurable Gaussian sign partition `f : ℝ^k → ℝ`: measurable, strictly odd everywhere,
and `{-1, 1}`-valued almost everywhere under `N(0, I_k)`. -/
structure IsOddSignFun {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop where
  /-- `f` is Borel measurable. -/
  measurable : Measurable f
  /-- `f` is odd: `f (-x) = -f x` for every `x ∈ ℝ^k`. -/
  odd : ∀ x, f (-x) = -f x
  /-- `f` takes values in `{-1, 1}` almost everywhere under standard Gaussian measure. -/
  ae_sign : ∀ᵐ x ∂stdGaussianPi k, f x = 1 ∨ f x = -1

/-- An odd sign function satisfies `|f x| = 1` almost everywhere. -/
theorem IsOddSignFun.ae_abs_eq_one {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsOddSignFun f) :
    ∀ᵐ x ∂stdGaussianPi k, |f x| = 1 :=
  hf.ae_sign.mono fun _ hx ↦ by rcases hx with h | h <;> simp [h]

/-- An odd sign function satisfies `f x ^ 2 = 1` almost everywhere. -/
theorem IsOddSignFun.ae_sq_eq_one {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsOddSignFun f) :
    ∀ᵐ x ∂stdGaussianPi k, f x ^ 2 = 1 :=
  hf.ae_sign.mono fun _ hx ↦ by rcases hx with h | h <;> simp [h]

/-- An odd sign function lies in `L²(N(0, I_k))`. -/
theorem IsOddSignFun.memLp_two {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsOddSignFun f) :
    MemLp f 2 (stdGaussianPi k) :=
  MemLp.of_bound hf.measurable.aestronglyMeasurable 1
    (hf.ae_abs_eq_one.mono fun _ hx ↦ by simp [Real.norm_eq_abs, hx])

/-- An odd sign function has unit `L²` square integral. -/
theorem IsOddSignFun.integral_sq {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsOddSignFun f) :
    ∫ x, f x ^ 2 ∂stdGaussianPi k = 1 := by
  rw [integral_congr_ae hf.ae_sq_eq_one]
  simp

/-- The negation of an odd sign function is an odd sign function. -/
theorem IsOddSignFun.neg {k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsOddSignFun f) :
    IsOddSignFun (-f) where
  measurable := hf.measurable.neg
  odd x := by simp [hf.odd x]
  ae_sign := hf.ae_sign.mono fun _ hx ↦ by
    rcases hx with h | h
    · exact Or.inr (by simp [h])
    · exact Or.inl (by simp [h])

/-- Standard Gaussian measure on `ℝ^k` is invariant under negation `x ↦ -x`. -/
theorem stdGaussianPi_map_neg (k : ℕ) :
    (stdGaussianPi k).map (fun x : Fin k → ℝ ↦ -x) = stdGaussianPi k := by
  simpa [stdGaussianPi, Pi.neg_def, gaussianReal_zero_map_neg 1] using
    Measure.pi_map_pi (μ := fun _ : Fin k ↦ gaussianReal 0 1)
      (f := fun _ (x : ℝ) ↦ -x) (fun _ ↦ measurable_neg.aemeasurable)

/-- Parity of the one-dimensional orthonormal probabilist Hermite polynomial. -/
theorem normalizedHermite_neg (n : ℕ) (x : ℝ) :
    normalizedHermite n (-x) = (-1 : ℝ) ^ n * normalizedHermite n x := by
  rw [normalizedHermite_def, normalizedHermite_def]
  have hpoly : Polynomial.aeval (-x) (Polynomial.hermite n) =
      (-1 : ℝ) ^ n * Polynomial.aeval x (Polynomial.hermite n) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hpar : Odd (n + j)
    · simp [Polynomial.coeff_hermite_of_odd_add hpar]
    · have hev : Even (n + j) := Nat.not_odd_iff_even.mp hpar
      have hsign : (-x) ^ j = (-1 : ℝ) ^ j * x ^ j := by rw [neg_eq_neg_one_mul, mul_pow]
      have hpow : (-1 : ℝ) ^ j = (-1 : ℝ) ^ n := by
        have h1 : (-1 : ℝ) ^ (n + j) = 1 := Even.neg_one_pow hev
        rw [pow_add] at h1
        rcases neg_one_pow_eq_or ℝ n with hn | hn <;>
          rcases neg_one_pow_eq_or ℝ j with hj' | hj' <;>
          nlinarith
      rw [hsign, hpow]
      ring
  rw [hpoly, mul_div_assoc]

/-- Every even-degree Hermite coefficient of an odd sign function vanishes. -/
theorem IsOddSignFun.hermiteCoeff_eq_zero_of_even {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) {α : Fin k → ℕ} (hα : Even (∑ i, α i)) :
    hermiteCoeff f α = 0 := by
  have hmulti : ∀ x : Fin k → ℝ,
      multiHermite α (-x) = (-1 : ℝ) ^ (∑ i, α i) * multiHermite α x := fun x ↦ by
    simp only [multiHermite_def, Pi.neg_apply, normalizedHermite_neg, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  have hev1 : (-1 : ℝ) ^ (∑ i, α i) = 1 := Even.neg_one_pow hα
  have hmp : MeasurePreserving (fun x : Fin k → ℝ ↦ -x) (stdGaussianPi k) (stdGaussianPi k) :=
    ⟨measurable_neg, stdGaussianPi_map_neg k⟩
  have hself : hermiteCoeff f α = -hermiteCoeff f α := by
    calc hermiteCoeff f α
        = ∫ x, f x * multiHermite α x ∂stdGaussianPi k := hermiteCoeff_def f α
      _ = ∫ x, f (-x) * multiHermite α (-x) ∂stdGaussianPi k :=
          (hmp.integral_comp (Homeomorph.neg (Fin k → ℝ)).isClosedEmbedding.measurableEmbedding
            (fun x ↦ f x * multiHermite α x)).symm
      _ = -hermiteCoeff f α := by
          simp only [hf.odd, hmulti, hev1, one_mul, neg_mul, integral_neg, ← hermiteCoeff_def]
  linarith

/-- The arcsine-normalized Gaussian correlation function
`H_{f,g}(t) = (π / 2) * 𝔼[f(X) g(Y)]` for `(X, Y) ~ correlatedGaussianPi (Fin k) t`. -/
@[expose] noncomputable def gaussianCorr {k : ℕ} (f g : (Fin k → ℝ) → ℝ) (t : ℝ) : ℝ :=
  (Real.pi / 2) * ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi (Fin k) t

/-- Integral formula for the arcsine-normalized Gaussian correlation profile `gaussianCorr`. -/
theorem gaussianCorr_eq_integral {k : ℕ} (f g : (Fin k → ℝ) → ℝ) (t : ℝ) :
    gaussianCorr f g t = (Real.pi / 2) * ∫ p, f p.1 * g p.2 ∂correlatedGaussianPi (Fin k) t :=
  rfl

/-- `|H_{f,g}(t)| ≤ π / 2` for every pair of odd sign functions and every `t ∈ [-1, 1]`. -/
theorem abs_gaussianCorr_le {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) (hg : IsOddSignFun g) {t : ℝ} (ht : |t| ≤ 1) :
    |gaussianCorr f g t| ≤ Real.pi / 2 := by
  have hfst : ∀ᵐ p ∂correlatedGaussianPi (Fin k) t, |f p.1| = 1 :=
    (measurePreserving_fst_correlatedGaussianPi (ι := Fin k) t).quasiMeasurePreserving.tendsto_ae
      |>.eventually hf.ae_abs_eq_one
  have hsnd : ∀ᵐ p ∂correlatedGaussianPi (Fin k) t, |g p.2| = 1 :=
    (measurePreserving_snd_correlatedGaussianPi (ι := Fin k) ht).quasiMeasurePreserving.tendsto_ae
      |>.eventually hg.ae_abs_eq_one
  have hprod : ∀ᵐ p ∂correlatedGaussianPi (Fin k) t, ‖f p.1 * g p.2‖ ≤ 1 := by
    filter_upwards [hfst, hsnd] with p hp1 hp2
    change |f p.1 * g p.2| ≤ 1
    rw [abs_mul, hp1, hp2, mul_one]
  rw [gaussianCorr, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_of_le_one_right (by positivity) ?_
  calc |∫ p, f p.1 * g p.2 ∂correlatedGaussianPi (Fin k) t|
      ≤ 1 * (correlatedGaussianPi (Fin k) t).real Set.univ :=
        norm_integral_le_of_norm_le_const hprod
    _ = 1 := by simp

/-- Summability of `|hermiteCoeff f α * hermiteCoeff g α|` for any `L²` Gaussian functions. -/
theorem summable_abs_hermiteCoeff_mul {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : MemLp f 2 (stdGaussianPi k)) (hg : MemLp g 2 (stdGaussianPi k)) :
    Summable fun α : Fin k → ℕ ↦ |hermiteCoeff f α * hermiteCoeff g α| := by
  have hsf := (hasSum_hermiteCoeff_sq hf).summable
  have hsg := (hasSum_hermiteCoeff_sq hg).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun α ↦ ?_)
    ((hsf.add hsg).mul_left (1 / 2))
  have hsq : 0 ≤ (|hermiteCoeff f α| - |hermiteCoeff g α|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  have hf2 : |hermiteCoeff f α| ^ 2 = hermiteCoeff f α ^ 2 := sq_abs _
  have hg2 : |hermiteCoeff g α| ^ 2 = hermiteCoeff g α ^ 2 := sq_abs _
  linarith

/-- Mehler–Hermite expansion of the Gaussian correlation function on `[-1, 1]`:
`H_{f,g}(t) = (π / 2) * ∑' α, t ^ (∑ i, α i) * (hermiteCoeff f α * hermiteCoeff g α)`. -/
theorem gaussianCorr_eq_tsum_hermiteCoeff {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : MemLp f 2 (stdGaussianPi k)) (hg : MemLp g 2 (stdGaussianPi k))
    {t : ℝ} (ht : |t| ≤ 1) :
    gaussianCorr f g t =
      (Real.pi / 2) * ∑' α : Fin k → ℕ,
        t ^ (∑ i, α i) * (hermiteCoeff f α * hermiteCoeff g α) := by
  rw [gaussianCorr]
  congr 1
  rw [← integral_mul_gaussianNoiseOp ht hf hg,
    integral_mul_eq_tsum_hermiteCoeff_mul_hermiteCoeff hf (hg.gaussianNoiseOp ht one_le_two)]
  refine tsum_congr fun α ↦ ?_
  rw [hermiteCoeff_gaussianNoiseOp ht hg α]
  ring

/-- The Gaussian correlation function `H_{f,g}` is odd on `[-1, 1]` when `f, g` are odd sign
functions. -/
theorem gaussianCorr_neg {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) (hg : IsOddSignFun g) {t : ℝ} (ht : |t| ≤ 1) :
    gaussianCorr f g (-t) = -gaussianCorr f g t := by
  have hnt : |-t| ≤ 1 := by simpa using ht
  rw [gaussianCorr_eq_tsum_hermiteCoeff hf.memLp_two hg.memLp_two hnt,
    gaussianCorr_eq_tsum_hermiteCoeff hf.memLp_two hg.memLp_two ht, ← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun α ↦ ?_
  by_cases hev : Even (∑ i, α i)
  · simp [hf.hermiteCoeff_eq_zero_of_even hev]
  · have hodd : Odd (∑ i, α i) := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_pow, neg_mul]

/-- `H_{f,g}(0) = 0` for any odd sign functions `f, g`. -/
@[simp]
theorem gaussianCorr_zero {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) (hg : IsOddSignFun g) :
    gaussianCorr f g 0 = 0 := by
  have h := gaussianCorr_neg hf hg (t := 0) (by norm_num)
  simp only [neg_zero] at h
  linarith

/-- The Gaussian correlation function `H_{f,g}` is continuous on `[-1, 1]`. -/
theorem continuousOn_gaussianCorr {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : MemLp f 2 (stdGaussianPi k)) (hg : MemLp g 2 (stdGaussianPi k)) :
    ContinuousOn (gaussianCorr f g) (Set.Icc (-1) 1) := by
  let S : Set ℝ := Set.Icc (-1) 1
  have hsub : Continuous fun t : S ↦
      (Real.pi / 2) * ∑' α : Fin k → ℕ,
        (t : ℝ) ^ (∑ i, α i) * (hermiteCoeff f α * hermiteCoeff g α) := by
    refine continuous_const.mul ?_
    refine continuous_tsum (fun α ↦ (continuous_subtype_val.pow _).mul continuous_const)
      (summable_abs_hermiteCoeff_mul hf hg) fun α t ↦ ?_
    have ht : |(t : ℝ)| ≤ 1 := abs_le.mpr t.2
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hsub.congr fun t ↦ (gaussianCorr_eq_tsum_hermiteCoeff hf hg (abs_le.mpr t.2)).symm

/-! ### Krivine preprocessing and mixed Gaussian rounding -/

/-- A parameter `γ > 0` is inverse-majorant admissible for `H : ℝ → ℝ` with inverse series
coefficients `a : ℕ → ℝ` if `a 0 = 0`, `∑' r, |a r| * γ ^ r ≤ 1`, and `H (∑' r, a r * z ^ r) = z`
for all `z ∈ (-γ, γ)`. -/
structure IsInverseMajorantAdmissible (H : ℝ → ℝ) (a : ℕ → ℝ) (γ : ℝ) : Prop where
  /-- The admissibility threshold `γ` is strictly positive. -/
  gamma_pos : 0 < γ
  /-- The constant term of the inverse power series vanishes. -/
  coeff_zero : a 0 = 0
  /-- The inverse-majorant series converges at `γ`. -/
  summable_majorant : Summable fun r ↦ |a r| * γ ^ r
  /-- The inverse majorant at `γ` is at most `1`. -/
  tsum_le_one : ∑' r, |a r| * γ ^ r ≤ 1
  /-- The power series is a right inverse of `H` on `(-γ, γ)`. -/
  comp_eq : ∀ z, |z| < γ → H (∑' r, a r * z ^ r) = z

private lemma sum_prod_mul_prod_eq_inner_pow {d : ℕ} (r : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∑ α : Fin r → Fin d, (∏ s : Fin r, x (α s)) * (∏ s : Fin r, y (α s)) =
      ⟪x, y⟫_ℝ ^ r := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin r) (j : Fin d) ↦ x j * y j), Finset.prod_const,
    Finset.card_fin, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma pi_stdGaussian_map_inner_eq_correlatedGaussianPi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (k : ℕ) {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (Measure.pi fun _ : Fin k ↦ stdGaussian E).map
      (fun Γ : Fin k → E ↦ (fun s ↦ ⟪p, Γ s⟫_ℝ, fun s ↦ ⟪q, Γ s⟫_ℝ)) =
      correlatedGaussianPi (Fin k) ⟪p, q⟫_ℝ := by
  let pair : E → ℝ × ℝ := fun z ↦ (⟪p, z⟫_ℝ, ⟪q, z⟫_ℝ)
  let unzip : (Fin k → ℝ × ℝ) → (Fin k → ℝ) × (Fin k → ℝ) :=
    fun h ↦ (fun s ↦ (h s).1, fun s ↦ (h s).2)
  have hpair_meas : Measurable pair :=
    ((continuous_const.inner continuous_id).prodMk
      (continuous_const.inner continuous_id)).measurable
  have hunzip_meas : Measurable unzip :=
    (Measurable.of_eval fun s ↦ (measurable_pi_apply s).fst).prodMk
      (Measurable.of_eval fun s ↦ (measurable_pi_apply s).snd)
  have hpi_map : (Measure.pi fun _ : Fin k ↦ stdGaussian E).map (fun Γ s ↦ pair (Γ s)) =
      Measure.pi fun _ : Fin k ↦ correlatedGaussian ⟪p, q⟫_ℝ :=
    (Measure.pi_map_pi fun _ ↦ hpair_meas.aemeasurable).trans
      (by simp_rw [pair, stdGaussian_map_inner_prod_eq_correlatedGaussian hp hq])
  have hpm_meas : Measurable (fun Γ : Fin k → E ↦ fun s ↦ pair (Γ s)) :=
    Measurable.of_eval fun s ↦ hpair_meas.comp (measurable_pi_apply s)
  rw [correlatedGaussianPi_eq_map_pi, ← hpi_map, Measure.map_map hunzip_meas hpm_meas]
  rfl

private lemma tsum_majorant_lt_one_of_lt {H : ℝ → ℝ} {a : ℕ → ℝ} {γ γ' : ℝ}
    (hadm : IsInverseMajorantAdmissible H a γ) (hH0 : H 0 = 0)
    (hγ'0 : 0 < γ') (hγ' : γ' < γ) :
    Summable (fun r ↦ |a r| * γ' ^ r) ∧ ∑' r, |a r| * γ' ^ r < 1 := by
  rcases hadm with ⟨-, ha0, hsum, hle, hinv⟩
  have hterm_le : ∀ r, |a r| * γ' ^ r ≤ |a r| * γ ^ r := fun r ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ'0.le hγ'.le r) (abs_nonneg _)
  have hsum' : Summable (fun r ↦ |a r| * γ' ^ r) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hsum
  have hex : ∃ r ≥ 1, a r ≠ 0 := by
    by_contra hall
    push Not at hall
    have ha_zero : ∀ r, a r = 0 := fun r ↦ by
      rcases r with _ | r
      · exact ha0
      · exact hall (r + 1) (Nat.succ_pos r)
    have hz := hinv (γ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    simp only [ha_zero, zero_mul, tsum_zero, hH0] at hz
    linarith
  rcases hex with ⟨r₀, hr₀, har₀⟩
  have hlt : |a r₀| * γ' ^ r₀ < |a r₀| * γ ^ r₀ :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hγ' hγ'0.le (by omega)) (abs_pos.mpr har₀)
  exact ⟨hsum', (Summable.tsum_lt_tsum hterm_le hlt hsum' hsum).trans_le hle⟩

private lemma exists_tensorPower_embedding (d R : ℕ) (a : ℕ → ℝ) {γ' : ℝ} (hγ'0 : 0 ≤ γ')
    (hMR_one : ∑ r ∈ Finset.range R, |a r| * γ' ^ r ≤ 1) :
    ∃ (N : ℕ) (IR JR : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N)),
      (∀ x, ‖x‖ = 1 → ‖IR x‖ = 1) ∧
      (∀ y, ‖y‖ = 1 → ‖JR y‖ = 1) ∧
      (∀ x y, ⟪IR x, JR y⟫_ℝ = ∑ r ∈ Finset.range R, a r * (γ' * ⟪x, y⟫_ℝ) ^ r) := by
  let MR : ℝ := ∑ r ∈ Finset.range R, |a r| * γ' ^ r
  let ιR := (Σ r : Fin R, (Fin r.val → Fin d)) ⊕ Bool
  let rawT : (ℕ → ℝ) → Bool → EuclideanSpace ℝ (Fin d) → ιR → ℝ := fun s b₀ x idx ↦
    match idx with
    | Sum.inl ⟨r, α⟩ => s r.val * √(|a r.val| * γ' ^ r.val) * ∏ t : Fin r.val, x (α t)
    | Sum.inr b => if b = b₀ then √(1 - MR) else 0
  have hnorm : ∀ (s : ℕ → ℝ), (∀ r, s r ^ 2 = 1) → ∀ (b₀ : Bool)
      (x : EuclideanSpace ℝ (Fin d)), ‖x‖ = 1 → ‖WithLp.toLp 2 (rawT s b₀ x)‖ = 1 := by
    intro s hs b₀ x hx
    have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
    have hsq : ‖WithLp.toLp 2 (rawT s b₀ x)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; change ∑ idx : ιR, ‖rawT s b₀ x idx‖ ^ 2 = 1
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
      have htail : ‖rawT s b₀ x (Sum.inr true)‖ ^ 2 +
          ‖rawT s b₀ x (Sum.inr false)‖ ^ 2 = 1 - MR := by
        have hsq' : √(1 - MR) ^ 2 = 1 - MR := Real.sq_sqrt (sub_nonneg.mpr hMR_one)
        cases b₀ <;> simp [rawT, hsq']
      have hmain : ∑ r : Fin R, ∑ α : Fin r.val → Fin d,
          ‖rawT s b₀ x (Sum.inl ⟨r, α⟩)‖ ^ 2 = MR := by
        dsimp only [MR]
        rw [← Fin.sum_univ_eq_sum_range (fun r ↦ |a r| * γ' ^ r) R]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hterm : ∀ α : Fin r.val → Fin d, ‖rawT s b₀ x (Sum.inl ⟨r, α⟩)‖ ^ 2 =
            (|a r.val| * γ' ^ r.val) * ((∏ t, x (α t)) * (∏ t, x (α t))) := fun α ↦ by
          dsimp only [rawT]
          rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, hs, one_mul,
            Real.sq_sqrt (by positivity), sq]
        simp_rw [hterm, ← Finset.mul_sum, sum_prod_mul_prod_eq_inner_pow, hxx, one_pow, mul_one]
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (rawT s b₀ x))]
  let sgnA : ℕ → ℝ := fun r ↦ if 0 ≤ a r then 1 else -1
  let e : EuclideanSpace ℝ ιR ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ιR)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ιR)
  refine ⟨Fintype.card ιR, fun x ↦ e (WithLp.toLp 2 (rawT (fun _ ↦ 1) false x)),
    fun y ↦ e (WithLp.toLp 2 (rawT sgnA true y)),
    fun x hx ↦ (e.norm_map _).trans (hnorm (fun _ ↦ 1) (fun _ ↦ one_pow 2) false x hx),
    fun y hy ↦ (e.norm_map _).trans
      (hnorm sgnA (fun r ↦ by dsimp [sgnA]; split_ifs <;> norm_num) true y hy),
    fun x y ↦ ?_⟩
  rw [e.inner_map_map, PiLp.inner_apply,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ a r * (γ' * ⟪x, y⟫_ℝ) ^ r) R]
  change ∑ idx : ιR, rawT sgnA true y idx * rawT (fun _ ↦ 1) false x idx = _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
  simp only [rawT, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
    mul_zero, zero_mul, add_zero, one_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq := Real.mul_self_sqrt (show 0 ≤ |a r.val| * γ' ^ r.val by positivity)
  have hsgn : sgnA r.val * |a r.val| = a r.val := by
    dsimp [sgnA]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
  have hstep : ∀ α : Fin r.val → Fin d,
      (sgnA r.val * √(|a r.val| * γ' ^ r.val) * ∏ t, y (α t)) *
        (√(|a r.val| * γ' ^ r.val) * ∏ t, x (α t)) =
        (a r.val * γ' ^ r.val) * ((∏ t, x (α t)) * (∏ t, y (α t))) := fun α ↦ by
    linear_combination (sgnA r.val * ((∏ t, x (α t)) * (∏ t, y (α t)))) * hsq +
      (γ' ^ r.val * ((∏ t, x (α t)) * (∏ t, y (α t)))) * hsgn
  simp_rw [hstep, ← Finset.mul_sum, sum_prod_mul_prod_eq_inner_pow, mul_pow, mul_assoc]

/-- **Mixed Krivine preprocessing and projection theorem**: if a convex combination
`H_w(t) = ∑ ℓ, w ℓ * H_{f_ℓ, g_ℓ}(t)` of finite-dimensional odd Gaussian sign schemes admits an
inverse-majorant admissible parameter `γ > 0`, then `hilbertOpt A ≤ (π / (2 * γ)) * signOpt A`
for every finite real matrix `A`. -/
theorem hilbertOpt_le_of_mixed_krivine {L : ℕ} {k : Fin L → ℕ}
    (f g : (ℓ : Fin L) → (Fin (k ℓ) → ℝ) → ℝ)
    (hf : ∀ ℓ, IsOddSignFun (f ℓ)) (hg : ∀ ℓ, IsOddSignFun (g ℓ))
    {w : Fin L → ℝ} (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_sum : ∑ ℓ, w ℓ = 1)
    {a : ℕ → ℝ} {γ : ℝ}
    (hadm : IsInverseMajorantAdmissible (fun t ↦ ∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) a γ)
    {μ ν : Type*} [Fintype μ] [Fintype ν] (A : Matrix μ ν ℝ) :
    hilbertOpt A ≤ (Real.pi / (2 * γ)) * signOpt A := by
  let Hw : ℝ → ℝ := fun t ↦ ∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t
  have hHw0 : Hw 0 = 0 := by simp [Hw, fun ℓ ↦ gaussianCorr_zero (hf ℓ) (hg ℓ)]
  have hHw_cont : ContinuousOn Hw (Set.Icc (-1) 1) :=
    continuousOn_finsetSum Finset.univ fun ℓ _ ↦
      continuousOn_const.mul (continuousOn_gaussianCorr (hf ℓ).memLp_two (hg ℓ).memLp_two)
  have hγpos : 0 < γ := hadm.gamma_pos
  rw [hilbertOpt_le_iff]
  intro d u v hu hv
  have hsigned : ∀ (v' : ν → EuclideanSpace ℝ (Fin d)), (∀ j, ‖v' j‖ = 1) →
      ∀ γ', 0 < γ' → γ' < γ →
        (2 * γ' / Real.pi) * (∑ i, ∑ j, A i j * ⟪u i, v' j⟫_ℝ) ≤ signOpt A := by
    intro v' hv' γ' hγ'0 hγ'lt
    obtain ⟨hsum', hMlt⟩ := tsum_majorant_lt_one_of_lt hadm hHw0 hγ'0 hγ'lt
    let signFix : ℝ → ℝ := fun z ↦ if z = -1 then -1 else 1
    have hsignFix_is : ∀ z, signFix z = 1 ∨ signFix z = -1 := fun z ↦ by
      by_cases h : z = -1 <;> simp [signFix, h]
    have hsignFix_meas : Measurable signFix :=
      Measurable.ite (measurableSet_singleton (-1)) measurable_const measurable_const
    have hsignFix_eq : ∀ z, z = 1 ∨ z = -1 → signFix z = z := by
      rintro z (rfl | rfl) <;> norm_num [signFix]
    -- Step 1: Finite degree-`R` tensor-power preprocessing.
    have hR_bound : ∀ R : ℕ,
        (2 / Real.pi) * (∑ i, ∑ j, A i j *
          Hw (∑ r ∈ Finset.range R, a r * (γ' * ⟪u i, v' j⟫_ℝ) ^ r)) ≤ signOpt A := by
      intro R
      have hMR_one : ∑ r ∈ Finset.range R, |a r| * γ' ^ r ≤ 1 :=
        (hsum'.sum_le_tsum (Finset.range R) fun _ _ ↦ by positivity).trans hMlt.le
      obtain ⟨N, IR, JR, hIR_norm, hJR_norm, hIJ_inner⟩ :=
        exists_tensorPower_embedding d R a hγ'0.le hMR_one
      -- Step 2: Gaussian projection for each component scheme `ℓ`.
      have hℓ_bound : ∀ ℓ : Fin L,
          (2 / Real.pi) * (∑ i, ∑ j, A i j *
            gaussianCorr (f ℓ) (g ℓ) ⟪IR (u i), JR (v' j)⟫_ℝ) ≤ signOpt A := by
        intro ℓ
        let Pℓ : Measure (Fin (k ℓ) → EuclideanSpace ℝ (Fin N)) :=
          Measure.pi fun _ : Fin (k ℓ) ↦ stdGaussian (EuclideanSpace ℝ (Fin N))
        let proj : EuclideanSpace ℝ (Fin N) → (Fin (k ℓ) → EuclideanSpace ℝ (Fin N)) →
            Fin (k ℓ) → ℝ :=
          fun p Γ s ↦ ⟪p, Γ s⟫_ℝ
        have hproj : ∀ p, Measurable (proj p) := fun p ↦
          Measurable.of_eval fun s ↦ (continuous_const.inner (continuous_apply s)).measurable
        let ε : (Fin (k ℓ) → EuclideanSpace ℝ (Fin N)) → μ → ℝ :=
          fun Γ i ↦ signFix (f ℓ (proj (IR (u i)) Γ))
        let δ : (Fin (k ℓ) → EuclideanSpace ℝ (Fin N)) → ν → ℝ :=
          fun Γ j ↦ signFix (g ℓ (proj (JR (v' j)) Γ))
        have hε_meas : ∀ i, Measurable (fun Γ ↦ ε Γ i) :=
          fun i ↦ hsignFix_meas.comp ((hf ℓ).measurable.comp (hproj _))
        have hδ_meas : ∀ j, Measurable (fun Γ ↦ δ Γ j) :=
          fun j ↦ hsignFix_meas.comp ((hg ℓ).measurable.comp (hproj _))
        have hint_ij : ∀ i j, Integrable (fun Γ ↦ A i j * (ε Γ i * δ Γ j)) Pℓ := fun i j ↦
          Integrable.of_bound
            (measurable_const.mul ((hε_meas i).mul (hδ_meas j))).aestronglyMeasurable
            |A i j| (Eventually.of_forall fun Γ ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul]
              have h1 : |ε Γ i| = 1 := by
                rcases hsignFix_is (f ℓ (proj (IR (u i)) Γ)) with h | h <;>
                  simp only [ε, h] <;> norm_num
              have h2 : |δ Γ j| = 1 := by
                rcases hsignFix_is (g ℓ (proj (JR (v' j)) Γ)) with h | h <;>
                  simp only [δ, h] <;> norm_num
              simp [h1, h2])
        have hpair_exp : ∀ i j,
            ∫ Γ, ε Γ i * δ Γ j ∂Pℓ =
              (2 / Real.pi) * gaussianCorr (f ℓ) (g ℓ) ⟪IR (u i), JR (v' j)⟫_ℝ := by
          intro i j
          let ρ := ⟪IR (u i), JR (v' j)⟫_ℝ
          have hlaw : Pℓ.map (fun Γ ↦ (proj (IR (u i)) Γ, proj (JR (v' j)) Γ)) =
              correlatedGaussianPi (Fin (k ℓ)) ρ :=
            pi_stdGaussian_map_inner_eq_correlatedGaussianPi (k ℓ)
              (hIR_norm (u i) (hu i)) (hJR_norm (v' j) (hv' j))
          have hρ : |ρ| ≤ 1 := by
            calc |ρ| ≤ ‖IR (u i)‖ * ‖JR (v' j)‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [hIR_norm _ (hu i), hJR_norm _ (hv' j), mul_one]
          have hF_meas : AEStronglyMeasurable
              (fun p : (Fin (k ℓ) → ℝ) × (Fin (k ℓ) → ℝ) ↦
                signFix (f ℓ p.1) * signFix (g ℓ p.2))
              (correlatedGaussianPi (Fin (k ℓ)) ρ) :=
            ((hsignFix_meas.comp ((hf ℓ).measurable.comp measurable_fst)).mul
              (hsignFix_meas.comp ((hg ℓ).measurable.comp measurable_snd))).aestronglyMeasurable
          have hpull : ∫ Γ, ε Γ i * δ Γ j ∂Pℓ =
              ∫ p, signFix (f ℓ p.1) * signFix (g ℓ p.2)
                ∂correlatedGaussianPi (Fin (k ℓ)) ρ := by
            rw [← hlaw, integral_map ((hproj _).prodMk (hproj _)).aemeasurable (hlaw ▸ hF_meas)]
          rw [hpull]
          have hae1 : ∀ᵐ p ∂correlatedGaussianPi (Fin (k ℓ)) ρ,
              f ℓ p.1 = 1 ∨ f ℓ p.1 = -1 :=
            (measurePreserving_fst_correlatedGaussianPi (ι := Fin (k ℓ))
              ρ).quasiMeasurePreserving.tendsto_ae.eventually (hf ℓ).ae_sign
          have hae2 : ∀ᵐ p ∂correlatedGaussianPi (Fin (k ℓ)) ρ,
              g ℓ p.2 = 1 ∨ g ℓ p.2 = -1 :=
            (measurePreserving_snd_correlatedGaussianPi (ι := Fin (k ℓ))
              hρ).quasiMeasurePreserving.tendsto_ae.eventually (hg ℓ).ae_sign
          have hae : ∀ᵐ p ∂correlatedGaussianPi (Fin (k ℓ)) ρ,
              signFix (f ℓ p.1) * signFix (g ℓ p.2) = f ℓ p.1 * g ℓ p.2 := by
            filter_upwards [hae1, hae2] with p hp1 hp2
            rw [hsignFix_eq _ hp1, hsignFix_eq _ hp2]
          rw [integral_congr_ae hae]
          dsimp only [ρ, gaussianCorr]
          have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
          field_simp
        have hint_tot : Integrable (fun Γ ↦ ∑ i, ∑ j, A i j * (ε Γ i * δ Γ j)) Pℓ :=
          integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j
        have hle_int : ∫ Γ, (∑ i, ∑ j, A i j * (ε Γ i * δ Γ j)) ∂Pℓ ≤ signOpt A := by
          calc ∫ Γ, (∑ i, ∑ j, A i j * (ε Γ i * δ Γ j)) ∂Pℓ
              ≤ ∫ _, signOpt A ∂Pℓ := integral_mono_ae hint_tot (integrable_const _)
                  (Eventually.of_forall fun Γ ↦
                    sum_le_signOpt A (fun _ ↦ hsignFix_is _) (fun _ ↦ hsignFix_is _))
            _ = signOpt A := by simp
        refine hle_int.trans' (le_of_eq ?_)
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, hpair_exp i j]
        ring
      -- Average over `ℓ : Fin L`.
      have hmix_eq : (2 / Real.pi) * (∑ i, ∑ j, A i j *
          Hw (∑ r ∈ Finset.range R, a r * (γ' * ⟪u i, v' j⟫_ℝ) ^ r)) =
          ∑ ℓ, w ℓ * ((2 / Real.pi) * ∑ i, ∑ j, A i j *
            gaussianCorr (f ℓ) (g ℓ) ⟪IR (u i), JR (v' j)⟫_ℝ) := by
        simp_rw [← hIJ_inner, Hw, Finset.mul_sum]
        calc ∑ i, ∑ j, ∑ ℓ,
              (2 / Real.pi) * (A i j * (w ℓ * gaussianCorr (f ℓ) (g ℓ) ⟪IR (u i), JR (v' j)⟫_ℝ))
            = ∑ i, ∑ ℓ, ∑ j,
              (2 / Real.pi) * (A i j * (w ℓ * gaussianCorr (f ℓ) (g ℓ) ⟪IR (u i), JR (v' j)⟫_ℝ)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ ℓ, ∑ i, ∑ j,
              (2 / Real.pi) * (A i j * (w ℓ * gaussianCorr (f ℓ) (g ℓ) ⟪IR (u i), JR (v' j)⟫_ℝ)) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmix_eq]
      calc ∑ ℓ, w ℓ * ((2 / Real.pi) * ∑ i, ∑ j, A i j *
              gaussianCorr (f ℓ) (g ℓ) ⟪IR (u i), JR (v' j)⟫_ℝ)
          ≤ ∑ ℓ, w ℓ * signOpt A :=
            Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hℓ_bound ℓ) (hw_nn ℓ)
        _ = signOpt A := by rw [← Finset.sum_mul, hw_sum, one_mul]
    -- Step 3: Let `R → ∞`.
    have htend : Tendsto (fun R : ℕ ↦ (2 / Real.pi) * ∑ i, ∑ j, A i j *
        Hw (∑ r ∈ Finset.range R, a r * (γ' * ⟪u i, v' j⟫_ℝ) ^ r))
        atTop (𝓝 ((2 * γ' / Real.pi) * ∑ i, ∑ j, A i j * ⟪u i, v' j⟫_ℝ)) := by
      have hrew : (2 * γ' / Real.pi) * (∑ i, ∑ j, A i j * ⟪u i, v' j⟫_ℝ) =
          (2 / Real.pi) * ∑ i, ∑ j, A i j * (γ' * ⟪u i, v' j⟫_ℝ) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hrew]
      have htend_ij : ∀ i j, Tendsto
          (fun R : ℕ ↦ A i j * Hw (∑ r ∈ Finset.range R, a r * (γ' * ⟪u i, v' j⟫_ℝ) ^ r))
          atTop (𝓝 (A i j * (γ' * ⟪u i, v' j⟫_ℝ))) := fun i j ↦ by
        refine tendsto_const_nhds.mul ?_
        let z := γ' * ⟪u i, v' j⟫_ℝ
        have hc : |⟪u i, v' j⟫_ℝ| ≤ 1 :=
          (abs_real_inner_le_norm _ _).trans (by rw [hu i, hv' j, mul_one])
        have hz_le : |z| ≤ γ' := by
          rw [abs_mul, abs_of_pos hγ'0]; exact mul_le_of_le_one_right hγ'0.le hc
        have hsum_z : Summable (fun r ↦ a r * z ^ r) :=
          Summable.of_norm_bounded hsum' fun r ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz_le r) (abs_nonneg _)
        have hpart_mem : ∀ R : ℕ, (∑ r ∈ Finset.range R, a r * z ^ r) ∈ Set.Icc (-1 : ℝ) 1 := by
          intro R; rw [Set.mem_Icc, ← abs_le]
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun r _ ↦ ?_).trans
              ((hsum'.sum_le_tsum _ fun _ _ ↦ by positivity).trans hMlt.le))
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz_le r) (abs_nonneg _)
        have hlim_mem : (∑' r, a r * z ^ r) ∈ Set.Icc (-1 : ℝ) 1 :=
          isClosed_Icc.mem_of_tendsto hsum_z.hasSum.tendsto_sum_nat
            (Eventually.of_forall hpart_mem)
        have hHw_lim := (hHw_cont.continuousWithinAt hlim_mem).tendsto.comp
          (tendsto_inf.mpr ⟨hsum_z.hasSum.tendsto_sum_nat,
            tendsto_principal.mpr (Eventually.of_forall hpart_mem)⟩)
        have hHz : Hw (∑' r, a r * z ^ r) = z := hadm.comp_eq z (hz_le.trans_lt hγ'lt)
        rwa [hHz] at hHw_lim
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
        tendsto_finsetSum Finset.univ fun j _ ↦ htend_ij i j)
    exact le_of_tendsto htend (Eventually.of_forall hR_bound)
  have habs : ∀ γ', 0 < γ' → γ' < γ →
      (2 * γ' / Real.pi) * |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ signOpt A := by
    intro γ' h0 hlt
    rcases le_total 0 (∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact hsigned v hv γ' h0 hlt
    · rw [abs_of_nonpos hneg]
      have h := hsigned (-v) (fun j ↦ by simp [hv j]) γ' h0 hlt
      simpa [inner_neg_right, mul_neg, Finset.sum_neg_distrib] using h
  have hlim : (2 * γ / Real.pi) * |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ| ≤ signOpt A := by
    let seq : ℕ → ℝ := fun n ↦ γ * (1 - 1 / ((n + 1 : ℝ) + 1))
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h0.comp (tendsto_add_atTop_nat 1)
    have hseq_tend : Tendsto seq atTop (𝓝 γ) := by
      have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n + 1 : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      simpa [seq] using (tendsto_const_nhds (x := γ)).mul hsub
    refine le_of_tendsto (((tendsto_const_nhds.mul hseq_tend).div_const Real.pi).mul
      tendsto_const_nhds) (Eventually.of_forall fun n ↦ ?_)
    have hfrac_pos : 0 < 1 - (1 : ℝ) / ((n + 1 : ℝ) + 1) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hfrac_lt : 1 - (1 : ℝ) / ((n + 1 : ℝ) + 1) < 1 :=
      sub_lt_self 1 (by positivity)
    exact habs (seq n) (mul_pos hγpos hfrac_pos) (mul_lt_of_lt_one_right hγpos hfrac_lt)
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hγne : γ ≠ 0 := hγpos.ne'
  calc |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ|
      = (Real.pi / (2 * γ)) * ((2 * γ / Real.pi) * |∑ i, ∑ j, A i j * ⟪u i, v j⟫_ℝ|) := by
        field_simp
    _ ≤ (Real.pi / (2 * γ)) * signOpt A :=
        mul_le_mul_of_nonneg_left hlim (by have := Real.pi_pos; positivity)

/-- **Mixed Krivine upper bound**: an inverse-majorant admissible parameter `γ > 0` for a convex
mixture of finite-dimensional Krivine schemes implies `IsGrothendieckBound (π / (2 * γ))`. -/
theorem isGrothendieckBound_of_mixed_krivine {L : ℕ} {k : Fin L → ℕ}
    (f g : (ℓ : Fin L) → (Fin (k ℓ) → ℝ) → ℝ)
    (hf : ∀ ℓ, IsOddSignFun (f ℓ)) (hg : ∀ ℓ, IsOddSignFun (g ℓ))
    {w : Fin L → ℝ} (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_sum : ∑ ℓ, w ℓ = 1)
    {a : ℕ → ℝ} {γ : ℝ}
    (hadm : IsInverseMajorantAdmissible (fun t ↦ ∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) a γ) :
    IsGrothendieckBound (Real.pi / (2 * γ)) :=
  ⟨by have := hadm.gamma_pos; have := Real.pi_pos; positivity,
    fun _ _ A ↦ hilbertOpt_le_of_mixed_krivine f g hf hg hw_nn hw_sum hadm A⟩

/-- **Mixed Krivine upper bound on `grothendieckConstant`**: `K_G ≤ π / (2 * γ)`. -/
theorem grothendieckConstant_le_of_mixed_krivine {L : ℕ} {k : Fin L → ℕ}
    (f g : (ℓ : Fin L) → (Fin (k ℓ) → ℝ) → ℝ)
    (hf : ∀ ℓ, IsOddSignFun (f ℓ)) (hg : ∀ ℓ, IsOddSignFun (g ℓ))
    {w : Fin L → ℝ} (hw_nn : ∀ ℓ, 0 ≤ w ℓ) (hw_sum : ∑ ℓ, w ℓ = 1)
    {a : ℕ → ℝ} {γ : ℝ}
    (hadm : IsInverseMajorantAdmissible (fun t ↦ ∑ ℓ, w ℓ * gaussianCorr (f ℓ) (g ℓ) t) a γ) :
    grothendieckConstant ≤ Real.pi / (2 * γ) :=
  grothendieckConstant_le (isGrothendieckBound_of_mixed_krivine f g hf hg hw_nn hw_sum hadm)

/-- **Pure Krivine preprocessing and projection theorem**: if a single finite-dimensional odd
Gaussian sign scheme `(f, g)` on `ℝ^k` has an inverse-majorant admissible parameter `γ > 0`, then
`IsGrothendieckBound (π / (2 * γ))`. -/
theorem isGrothendieckBound_of_krivine {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) (hg : IsOddSignFun g) {a : ℕ → ℝ} {γ : ℝ}
    (hadm : IsInverseMajorantAdmissible (gaussianCorr f g) a γ) :
    IsGrothendieckBound (Real.pi / (2 * γ)) := by
  refine isGrothendieckBound_of_mixed_krivine (L := 1) (k := fun _ ↦ k)
    (fun _ ↦ f) (fun _ ↦ g) (fun _ ↦ hf) (fun _ ↦ hg)
    (w := fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simp) (a := a)
    ⟨hadm.gamma_pos, hadm.coeff_zero, hadm.summable_majorant, hadm.tsum_le_one,
      fun z hz ↦ by simpa using hadm.comp_eq z hz⟩

/-- **Pure Krivine upper bound on the Grothendieck constant**: `K_G ≤ π / (2 * γ)`. -/
theorem grothendieckConstant_le_of_krivine {k : ℕ} {f g : (Fin k → ℝ) → ℝ}
    (hf : IsOddSignFun f) (hg : IsOddSignFun g) {a : ℕ → ℝ} {γ : ℝ}
    (hadm : IsInverseMajorantAdmissible (gaussianCorr f g) a γ) :
    grothendieckConstant ≤ Real.pi / (2 * γ) :=
  grothendieckConstant_le (isGrothendieckBound_of_krivine hf hg hadm)

/-! ### Classical hyperplane rounding, Krivine's bound, and Grothendieck's inequality -/

/-- The odd real sign function taking `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- `realSign` is strictly odd on `ℝ`. -/
@[simp]
theorem realSign_neg (x : ℝ) : realSign (-x) = -realSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    simp [realSign, hx, hpos, not_lt.mpr hx.le]
  · simp [realSign]
  · have hneg : -x < 0 := neg_lt_zero.mpr hx
    simp [realSign, hx, hneg, not_lt.mpr hneg.le]

/-- `realSign 0 = 0`. -/
@[simp]
theorem realSign_zero : realSign 0 = 0 := by simp [realSign]

/-- `realSign x = 1` for `x > 0`. -/
theorem realSign_of_pos {x : ℝ} (hx : 0 < x) : realSign x = 1 := by simp [realSign, hx]

/-- `realSign x = -1` for `x < 0`. -/
theorem realSign_of_neg {x : ℝ} (hx : x < 0) : realSign x = -1 := by
  simp [realSign, not_lt.mpr hx.le, hx]

/-- `realSign x ∈ {-1, 1}` for every `x ≠ 0`. -/
theorem realSign_eq_one_or_neg_one {x : ℝ} (hx : x ≠ 0) : realSign x = 1 ∨ realSign x = -1 := by
  rcases hx.lt_or_gt with h | h
  · exact Or.inr (realSign_of_neg h)
  · exact Or.inl (realSign_of_pos h)

/-- `|realSign x| ≤ 1` for every `x : ℝ`. -/
theorem abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  dsimp [realSign]; split_ifs <;> norm_num

/-- `realSign` is Borel measurable. -/
@[fun_prop]
theorem measurable_realSign : Measurable realSign :=
  Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

/-- The one-dimensional hyperplane sign function `x ↦ realSign (x 0)` on `ℝ¹`. -/
@[expose] noncomputable def hyperplaneSign (x : Fin 1 → ℝ) : ℝ := realSign (x 0)

/-- Pointwise evaluation of `hyperplaneSign`. -/
theorem hyperplaneSign_apply (x : Fin 1 → ℝ) : hyperplaneSign x = realSign (x 0) := rfl

/-- Standard Gaussian measure on `ℝ` assigns measure zero to every singleton. -/
theorem gaussianReal_singleton_zero (c : ℝ) : gaussianReal 0 1 {c} = 0 := by
  refine le_antisymm ?_ bot_le
  calc gaussianReal 0 1 {c}
      ≤ ENNReal.ofReal (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * volume ({c} : Set ℝ) :=
        gaussianReal_le_ofReal_mul_volume 0 one_ne_zero {c}
    _ = 0 := by simp

/-- The hyperplane sign function is a valid odd Gaussian sign function. -/
theorem isOddSignFun_hyperplaneSign : IsOddSignFun hyperplaneSign where
  measurable := measurable_realSign.comp (measurable_pi_apply 0)
  odd x := by simp [hyperplaneSign]
  ae_sign := by
    have h0 : (stdGaussianPi 1) {x : Fin 1 → ℝ | x 0 = 0} = 0 := by
      have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0
      have hpre : {x : Fin 1 → ℝ | x 0 = 0} = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' {0} := rfl
      rw [hpre, hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet,
        gaussianReal_singleton_zero]
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) h0
    by_contra hne
    exact hx (realSign_eq_one_or_neg_one hne)

/-- **Grothendieck's arcsine identity**: the arcsine-normalized Gaussian correlation of the
hyperplane rounding scheme equals `Real.arcsin t` for every `t ∈ [-1, 1]`. -/
theorem gaussianCorr_hyperplaneSign {t : ℝ} (ht : |t| ≤ 1) :
    gaussianCorr hyperplaneSign hyperplaneSign t = Real.arcsin t := by
  have heval := gaussianNoiseStability_comp_eval (ι := Fin 1) t 0 measurable_realSign
  have hcorr : gaussianCorr hyperplaneSign hyperplaneSign t =
      (Real.pi / 2) * ∫ p, realSign p.1 * realSign p.2 ∂correlatedGaussian t := by
    rw [gaussianCorr, ← heval]; rfl
  rw [hcorr]
  have hnull1 : correlatedGaussian t {p : ℝ × ℝ | p.1 = 0} = 0 := by
    change correlatedGaussian t (Prod.fst ⁻¹' ({0} : Set ℝ)) = 0
    rw [← Measure.map_apply measurable_fst (measurableSet_singleton 0),
      correlatedGaussian_map_fst, gaussianReal_singleton_zero]
  have hnull2 : correlatedGaussian t {p : ℝ × ℝ | p.2 = 0} = 0 := by
    change correlatedGaussian t (Prod.snd ⁻¹' ({0} : Set ℝ)) = 0
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton 0),
      correlatedGaussian_map_snd ht, gaussianReal_singleton_zero]
  have h1 : ∀ᵐ p ∂correlatedGaussian t, p.1 ≠ 0 := by
    rw [ae_iff]; exact measure_mono_null (fun _ h ↦ not_not.mp h) hnull1
  have h2 : ∀ᵐ p ∂correlatedGaussian t, p.2 ≠ 0 := by
    rw [ae_iff]; exact measure_mono_null (fun _ h ↦ not_not.mp h) hnull2
  have hae : ∀ᵐ p ∂correlatedGaussian t,
      realSign p.1 * realSign p.2 =
        (if 0 < p.1 then (1 : ℝ) else -1) * (if 0 < p.2 then 1 else -1) := by
    filter_upwards [h1, h2] with p hp1 hp2
    have hs : ∀ z : ℝ, z ≠ 0 → realSign z = if 0 < z then 1 else -1 := fun z hz ↦ by
      rcases hz.lt_or_gt with h | h
      · simp [realSign_of_neg h, not_lt.mpr h.le]
      · simp [realSign_of_pos h, h]
    rw [hs p.1 hp1, hs p.2 hp2]
  rw [integral_congr_ae hae, integral_correlatedGaussian_ite_pos_mul_ite_pos ht,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Krivine's hyperplane admissibility radius `ρ_* = log (1 + √2)`. -/
noncomputable def krivineRadius : ℝ := Real.log (1 + √2)

/-- `sinh (log (1 + √2)) = 1`. -/
@[simp] theorem sinh_krivineRadius : Real.sinh krivineRadius = 1 := by
  have hpos : 0 < 1 + √2 := by positivity
  rw [krivineRadius, Real.sinh_eq, Real.exp_neg, Real.exp_log hpos]
  have hinv : (1 + √2)⁻¹ = √2 - 1 := by
    rw [inv_eq_of_mul_eq_one_right]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [hinv]; ring

/-- Krivine's hyperplane admissibility radius equals `Real.arsinh 1`. -/
theorem krivineRadius_eq_arsinh_one : krivineRadius = Real.arsinh 1 := by
  rw [← sinh_krivineRadius, Real.arsinh_sinh]

/-- `0 < krivineRadius`. -/
theorem krivineRadius_pos : 0 < krivineRadius := by
  rw [krivineRadius_eq_arsinh_one]; exact Real.arsinh_pos_iff.mpr zero_lt_one

/-- `krivineRadius < π / 2` (in fact `krivineRadius < 1 < π / 2`). -/
theorem krivineRadius_lt_pi_div_two : krivineRadius < Real.pi / 2 := by
  have h1 : krivineRadius < 1 := by
    rw [krivineRadius]
    have hsq : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hexp : (5 : ℝ) / 2 < Real.exp 1 := by
      have h4 := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h4
      norm_num at h4; linarith
    exact (Real.log_lt_log (by positivity) (by linarith)).trans_eq (Real.log_exp 1)
  linarith [Real.pi_gt_three]

/-- Krivine's classical upper bound `π / (2 * log (1 + √2))` on the real Grothendieck constant. -/
noncomputable def krivineBound : ℝ := Real.pi / (2 * Real.log (1 + √2))

/-- Definitional expansion of `krivineBound`. -/
theorem krivineBound_def : krivineBound = Real.pi / (2 * Real.log (1 + √2)) := by
  rfl

private noncomputable def sinSeriesCoeff (r : ℕ) : ℝ :=
  if r % 2 = 1 then (-1 : ℝ) ^ (r / 2) / (r.factorial : ℝ) else 0

private lemma hasSum_abs_sinSeriesCoeff (x : ℝ) :
    HasSum (fun r ↦ |sinSeriesCoeff r| * x ^ r) (Real.sinh x) := by
  have h1 : HasSum (fun r : ℕ ↦ x ^ r / (r.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun r : ℕ ↦ (-x) ^ r / (r.factorial : ℝ)) (Real.exp (-x)) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-x)
  have hsub : HasSum (fun r : ℕ ↦ (x ^ r - (-x) ^ r) / (2 * (r.factorial : ℝ)))
      (Real.sinh x) := by
    rw [Real.sinh_eq]
    convert (h1.sub h2).div_const 2 using 1
    ext r; ring
  refine hsub.congr_fun fun r ↦ ?_
  rcases Nat.even_or_odd r with hev | hodd
  · have hmod : r % 2 ≠ 1 := by rcases hev with ⟨q, rfl⟩; omega
    simp [sinSeriesCoeff, hmod, hev.neg_pow]
  · have hmod : r % 2 = 1 := by rcases hodd with ⟨q, rfl⟩; omega
    simp only [sinSeriesCoeff, hmod, ↓reduceIte, hodd.neg_pow, sub_neg_eq_add, abs_div,
      abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    rw [← two_mul, mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div, one_mul]

private lemma hasSum_sinSeriesCoeff (z : ℝ) :
    HasSum (fun r ↦ sinSeriesCoeff r * z ^ r) (Real.sin z) := by
  have hsin := Real.hasSum_sin z
  have hinj : Function.Injective (fun q : ℕ ↦ 2 * q + 1) := fun a b (h : 2 * a + 1 = 2 * b + 1) ↦
    by omega
  rw [← hinj.hasSum_iff]
  · refine hsin.congr_fun fun q ↦ ?_
    have hmod : (2 * q + 1) % 2 = 1 := by omega
    have hdiv : (2 * q + 1) / 2 = q := by omega
    simp only [Function.comp_apply, sinSeriesCoeff, hmod, ↓reduceIte, hdiv]
    ring
  · intro r hr
    have hmod : r % 2 ≠ 1 := fun h ↦ hr ⟨r / 2, show 2 * (r / 2) + 1 = r by omega⟩
    simp [sinSeriesCoeff, hmod]

/-- `krivineRadius = log (1 + √2)` is inverse-majorant admissible for the hyperplane scheme. -/
theorem hyperplane_inverseMajorantAdmissible :
    IsInverseMajorantAdmissible (gaussianCorr hyperplaneSign hyperplaneSign)
      (fun r ↦ if r % 2 = 1 then (-1 : ℝ) ^ (r / 2) / (r.factorial : ℝ) else 0)
      krivineRadius := by
  have hsum := hasSum_abs_sinSeriesCoeff krivineRadius
  rw [sinh_krivineRadius] at hsum
  refine ⟨krivineRadius_pos, by simp, hsum.summable, hsum.tsum_eq.le, fun z hz ↦ ?_⟩
  change gaussianCorr hyperplaneSign hyperplaneSign (∑' r, sinSeriesCoeff r * z ^ r) = z
  rw [(hasSum_sinSeriesCoeff z).tsum_eq, gaussianCorr_hyperplaneSign (Real.abs_sin_le_one z)]
  have hlt := abs_lt.mp (hz.trans krivineRadius_lt_pi_div_two)
  exact Real.arcsin_sin hlt.1.le hlt.2.le

/-- **Krivine's classical bound (1977)**: `π / (2 * log (1 + √2))` is a valid Grothendieck bound. -/
theorem isGrothendieckBound_krivineBound : IsGrothendieckBound krivineBound :=
  isGrothendieckBound_of_krivine isOddSignFun_hyperplaneSign isOddSignFun_hyperplaneSign
    hyperplane_inverseMajorantAdmissible

/-- **Krivine's classical upper bound (1977)**:
`grothendieckConstant ≤ π / (2 * log (1 + √2))`. -/
theorem grothendieckConstant_le_krivineBound :
    grothendieckConstant ≤ Real.pi / (2 * Real.log (1 + √2)) :=
  grothendieckConstant_le isGrothendieckBound_krivineBound

/-- **Grothendieck's inequality (1953)** with sharp constant: `grothendieckConstant` is itself a
valid Grothendieck bound. -/
theorem isGrothendieckBound_grothendieckConstant : IsGrothendieckBound grothendieckConstant := by
  have hclosed : IsClosed {K : ℝ | IsGrothendieckBound K} := by
    have heq : {K : ℝ | IsGrothendieckBound K} =
        Set.Ici 0 ∩ ⋂ (m : ℕ) (n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
          {K : ℝ | hilbertOpt A ≤ K * signOpt A} := by
      ext K; simp [IsGrothendieckBound]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact hclosed.csInf_mem ⟨krivineBound, isGrothendieckBound_krivineBound⟩
    bddBelow_grothendieckBounds

/-- **Grothendieck's inequality**: for every finite real matrix `A`,
`hilbertOpt A ≤ grothendieckConstant * signOpt A`. -/
theorem hilbertOpt_le_grothendieckConstant_mul_signOpt {μ ν : Type*} [Fintype μ] [Fintype ν]
    (A : Matrix μ ν ℝ) :
    hilbertOpt A ≤ grothendieckConstant * signOpt A :=
  isGrothendieckBound_grothendieckConstant.hilbertOpt_le A

/-- **Grothendieck's inequality (arbitrary real inner product space)**: for unit-ball families
`u : μ → E` and `w : ν → E` in any real inner product space `E`,
`|∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| ≤ grothendieckConstant * signOpt A`. -/
theorem abs_sum_inner_le_grothendieckConstant_mul_signOpt
    {μ ν E : Type*} [Fintype μ] [Fintype ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Matrix μ ν ℝ) {u : μ → E} {w : ν → E} (hu : ∀ i, ‖u i‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    |∑ i, ∑ j, A i j * ⟪u i, w j⟫_ℝ| ≤ grothendieckConstant * signOpt A :=
  (abs_sum_inner_le_hilbertOpt A hu hw).trans
    (hilbertOpt_le_grothendieckConstant_mul_signOpt A)

/-- Characterization: `grothendieckConstant ≤ K` iff `IsGrothendieckBound K`. -/
theorem grothendieckConstant_le_iff {K : ℝ} :
    grothendieckConstant ≤ K ↔ IsGrothendieckBound K := by
  refine ⟨fun h ↦ ⟨isGrothendieckBound_grothendieckConstant.1.trans h, fun _ _ A ↦ ?_⟩,
    grothendieckConstant_le⟩
  exact (hilbertOpt_le_grothendieckConstant_mul_signOpt A).trans
    (mul_le_mul_of_nonneg_right h (signOpt_nonneg A))

/-- Characterization of `grothendieckConstant ≤ K` in terms of `Fin m × Fin n` matrices. -/
theorem grothendieckConstant_le_iff_fin {K : ℝ} :
    grothendieckConstant ≤ K ↔
      ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), hilbertOpt A ≤ K * signOpt A := by
  refine ⟨fun h ↦ (grothendieckConstant_le_iff.mp h).2, fun h ↦ grothendieckConstant_le ⟨?_, h⟩⟩
  have h2 := h 2 2 !![(1 : ℝ), 1; 1, -1]
  rw [hilbertOpt_hadamardTwo, signOpt_hadamardTwo] at h2
  have hpos : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  linarith

/-- Universal characterization of `grothendieckConstant ≤ K` across arbitrary finite index
types `[Fintype μ] [Fintype ν]` in any pair of universes. -/
theorem grothendieckConstant_le_iff_univ.{u, v} {K : ℝ} :
    grothendieckConstant ≤ K ↔
      ∀ (μ : Type u) (ν : Type v) [Fintype μ] [Fintype ν] (A : Matrix μ ν ℝ),
        hilbertOpt A ≤ K * signOpt A := by
  rw [grothendieckConstant_le_iff_fin]
  refine ⟨fun h μ ν _ _ A ↦ ?_, fun h m n A ↦ ?_⟩
  · let e₁ : Fin (Fintype.card μ) ≃ μ := (Fintype.equivFin μ).symm
    let e₂ : Fin (Fintype.card ν) ≃ ν := (Fintype.equivFin ν).symm
    have hre := h (Fintype.card μ) (Fintype.card ν) (A.submatrix e₁ e₂)
    rwa [hilbertOpt_submatrix_equiv A e₁ e₂, signOpt_submatrix_equiv A e₁ e₂] at hre
  · let e₁ : ULift.{u} (Fin m) ≃ Fin m := Equiv.ulift
    let e₂ : ULift.{v} (Fin n) ≃ Fin n := Equiv.ulift
    have hre := h (ULift.{u} (Fin m)) (ULift.{v} (Fin n)) (A.submatrix e₁ e₂)
    rwa [hilbertOpt_submatrix_equiv A e₁ e₂, signOpt_submatrix_equiv A e₁ e₂] at hre

/-- `√2 ≤ grothendieckConstant` (CHSH lower bound). -/
theorem sqrt_two_le_grothendieckConstant : √2 ≤ grothendieckConstant :=
  isGrothendieckBound_grothendieckConstant.sqrt_two_le

/-- `1 ≤ grothendieckConstant`. -/
theorem one_le_grothendieckConstant : 1 ≤ grothendieckConstant :=
  isGrothendieckBound_grothendieckConstant.one_le

/-- `1 < grothendieckConstant`. -/
theorem one_lt_grothendieckConstant : 1 < grothendieckConstant := by
  have h1 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  exact h1.trans_le sqrt_two_le_grothendieckConstant

/-- `0 < grothendieckConstant`. -/
theorem grothendieckConstant_pos : 0 < grothendieckConstant :=
  zero_lt_one.trans_le one_le_grothendieckConstant

-- Non-vacuity check: the 2 × 2 CHSH matrix strictly separates `signOpt` and `hilbertOpt`.
example : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < signOpt A ∧ signOpt A < hilbertOpt A := by
  refine ⟨!![(1 : ℝ), 1; 1, -1], ?_, ?_⟩
  · rw [signOpt_hadamardTwo]
    norm_num
  · rw [signOpt_hadamardTwo, hilbertOpt_hadamardTwo]
    have h1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith

end PaperLib.Grothendieck
