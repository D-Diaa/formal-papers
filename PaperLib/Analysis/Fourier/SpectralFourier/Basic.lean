/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Elliptic Spectral Fourier Analysis: Sobolev Scales, Smooth Functions, and Distributions

This module develops the discrete elliptic spectral Fourier framework modeled on the eigenspace
decomposition of a nonnegative self-adjoint elliptic pseudodifferential operator $E$ of order
$\nu > 0$ on a closed smooth $d$-dimensional manifold. Given a
`PaperLib.SpectralFourier.EllipticSpectrum`, each eigenspace $H_k \cong \mathbb{C}^{d_k}$ is
realized as the canonical Euclidean complex Hilbert space `EuclideanSpace ℂ (Fin (E.mult k))`,
under standard Lean axioms.

## Main declarations

- `PaperLib.SpectralFourier.EllipticSpectrum`: discrete elliptic spectral decomposition with
  dimension `dim`, order `order > 0`, strictly increasing diverging eigenvalues `eigval : ℕ → ℝ`
  starting at `0`, positive finite multiplicities `mult : ℕ → ℕ`, Weyl summability, and
  polynomial multiplicity growth.
- `PaperLib.SpectralFourier.EllipticSpectrum.Mode`,
  `PaperLib.SpectralFourier.EllipticSpectrum.CoeffSeq`: the `k`-th finite-dimensional complex
  Euclidean eigenspace and Fourier-coefficient sequences.
- `PaperLib.SpectralFourier.EllipticSpectrum.MemSobolev`,
  `PaperLib.SpectralFourier.EllipticSpectrum.sobolevNorm`: fractional Sobolev membership and
  $H^s$ norm with full algebraic, monotonicity, triangle inequality, single-mode, and domination
  APIs.
- `PaperLib.SpectralFourier.SmoothFn`: the space of smooth functions $\mathcal{C}^\infty$ defined
  by membership in all Sobolev spaces $H^s$, equipped with `AddCommGroup`, `Module ℂ`, `Module ℝ`,
  `IsScalarTower ℝ ℂ`, `single`, and the rapid-decay equivalence
  `PaperLib.SpectralFourier.memSmooth_iff_rapidDecay`.
- `PaperLib.SpectralFourier.Distrib`: the space of distributions $\mathcal{D}'$ defined by
  membership in some Sobolev space $H^s$, with canonical embedding
  `PaperLib.SpectralFourier.SmoothFn.toDistrib`, smoothness predicate
  `PaperLib.SpectralFourier.Distrib.IsSmooth`, slow-growth characterization
  `PaperLib.SpectralFourier.memDistrib_iff_slowGrowth`, Sobolev membership/norm,
  `PaperLib.SpectralFourier.Distrib.single`, and sesquilinear duality pairing
  `PaperLib.SpectralFourier.Distrib.pairing`.

## References

- L. Hörmander, *Estimates for translation invariant operators in $L^p$ spaces*, Acta Math. 104
  (1960), 93–140, DOI `10.1007/bf02547187`.
- H. Bahouri, J.-Y. Chemin, and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, Berlin, 2011,
  DOI `10.1007/978-3-642-16830-7`.
- E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Princeton
  Mathematical Series 32, Princeton University Press, Princeton, NJ, 1971,
  DOI `10.1515/9781400883899`.
-/

public section

open Filter Set Topology
open scoped BigOperators ComplexInnerProductSpace

namespace PaperLib.SpectralFourier

/-! ### Elliptic spectral decompositions -/

/-- A discrete elliptic spectral decomposition modeled on a nonnegative self-adjoint elliptic
operator of order `order > 0` on a closed manifold of dimension `dim`, recording its distinct
eigenvalues `eigval`, finite eigenspace multiplicities `mult`, Weyl summability, and polynomial
multiplicity growth. -/
structure EllipticSpectrum where
  /-- Ambient manifold dimension $d \in \mathbb{N}$. -/
  dim : ℕ
  /-- Elliptic order $\nu > 0$ of the reference operator. -/
  order : ℝ
  /-- Positivity of the elliptic order $\nu$. -/
  order_pos : 0 < order
  /-- Strictly increasing sequence of distinct nonnegative eigenvalues $\lambda_k$. -/
  eigval : ℕ → ℝ
  /-- Lowest eigenvalue normalization $\lambda_0 = 0$. -/
  eigval_zero : eigval 0 = 0
  /-- Strict monotonicity of the eigenvalue sequence. -/
  strictMono_eigval : StrictMono eigval
  /-- Divergence of the eigenvalues to $+\infty$. -/
  tendsto_eigval : Tendsto eigval atTop atTop
  /-- Finite multiplicity $d_k = \dim H_k$ of the $k$-th eigenspace. -/
  mult : ℕ → ℕ
  /-- Every eigenspace is nontrivial: $d_k \ge 1$. -/
  mult_pos : ∀ k, 0 < mult k
  /-- Weyl-law summability: $\sum_k d_k (1 + \lambda_k)^{-q} < \infty$ for all $q > d / \nu$. -/
  summable_weyl : ∀ q : ℝ, (dim : ℝ) / order < q →
    Summable (fun k : ℕ ↦ (mult k : ℝ) * (1 + eigval k) ^ (-q))
  /-- Polynomial growth bound $d_k \le C (1 + \lambda_k)^{d / \nu}$ for multiplicities. -/
  exists_mult_le : ∃ C > 0, ∀ k, (mult k : ℝ) ≤ C * (1 + eigval k) ^ ((dim : ℝ) / order)

namespace EllipticSpectrum

variable (E : EllipticSpectrum)

/-- Every eigenvalue of an `EllipticSpectrum` is nonnegative. -/
theorem eigval_nonneg (k : ℕ) : 0 ≤ E.eigval k := by
  rw [← E.eigval_zero]
  exact E.strictMono_eigval.monotone (Nat.zero_le k)

/-- The shifted spectral weight satisfies $1 \le 1 + \lambda_k$. -/
theorem one_le_one_add_eigval (k : ℕ) : 1 ≤ 1 + E.eigval k := by
  linarith [E.eigval_nonneg k]

/-- The shifted spectral weight satisfies $0 < 1 + \lambda_k$. -/
theorem one_add_eigval_pos (k : ℕ) : 0 < 1 + E.eigval k := by
  linarith [E.eigval_nonneg k]

/-- The shifted spectral weights $1 + \lambda_k$ diverge to $+\infty$. -/
theorem one_add_eigval_tendsto : Tendsto (fun k : ℕ ↦ 1 + E.eigval k) atTop atTop :=
  tendsto_atTop_add_const_left atTop 1 E.tendsto_eigval

/-- Weyl summability implies $\sum_k (1 + \lambda_k)^{-q} < \infty$ for every
$q > d / \nu$. -/
theorem summable_one_add_eigval_neg {q : ℝ} (hq : (E.dim : ℝ) / E.order < q) :
    Summable (fun k : ℕ ↦ (1 + E.eigval k) ^ (-q)) := by
  refine (E.summable_weyl q hq).of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (E.one_add_eigval_pos k).le _) fun k ↦ ?_
  have h1 : (1 : ℝ) ≤ (E.mult k : ℝ) := by exact_mod_cast E.mult_pos k
  calc (1 + E.eigval k) ^ (-q)
      = 1 * (1 + E.eigval k) ^ (-q) := (one_mul _).symm
    _ ≤ (E.mult k : ℝ) * (1 + E.eigval k) ^ (-q) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (E.one_add_eigval_pos k).le _)

/-- The `k`-th finite-dimensional complex eigenspace $H_k = \mathbb{C}^{d_k}$ equipped with its
canonical Euclidean inner product. -/
abbrev Mode (k : ℕ) : Type := EuclideanSpace ℂ (Fin (E.mult k))

/-- Fourier-coefficient sequences $u = (u_k)_{k \in \mathbb{N}}$ with $u_k \in H_k$. -/
abbrev CoeffSeq : Type := ∀ k : ℕ, E.Mode k

/-! ### Fractional Sobolev membership and norms -/

/-- Membership of a Fourier-coefficient sequence `u` in the fractional Sobolev space $H^s$:
$\sum_{k=0}^\infty (1 + \lambda_k)^{2 s / \nu} \|u_k\|^2 < \infty$. -/
@[expose]
def MemSobolev (s : ℝ) (u : E.CoeffSeq) : Prop :=
  Summable (fun k : ℕ ↦ (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2)

/-- Definitional unfolding of `EllipticSpectrum.MemSobolev`. -/
theorem memSobolev_def (s : ℝ) (u : E.CoeffSeq) :
    E.MemSobolev s u =
      Summable (fun k : ℕ ↦ (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2) := rfl

/-- The fractional Sobolev $H^s$ norm of a Fourier-coefficient sequence `u`:
$\|u\|_{H^s} = \bigl(\sum_{k=0}^\infty (1 + \lambda_k)^{2 s / \nu} \|u_k\|^2\bigr)^{1/2}$. -/
@[expose]
noncomputable def sobolevNorm (s : ℝ) (u : E.CoeffSeq) : ℝ :=
  Real.sqrt (∑' k : ℕ, (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2)

/-- Definitional unfolding of `EllipticSpectrum.sobolevNorm`. -/
theorem sobolevNorm_def (s : ℝ) (u : E.CoeffSeq) :
    E.sobolevNorm s u =
      Real.sqrt (∑' k : ℕ, (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2) := rfl

private lemma weight_pos (s : ℝ) (k : ℕ) : 0 < (1 + E.eigval k) ^ (2 * s / E.order) :=
  Real.rpow_pos_of_pos (E.one_add_eigval_pos k) _

private lemma half_weight_sq (s : ℝ) (k : ℕ) :
    ((1 + E.eigval k) ^ (s / E.order)) ^ 2 = (1 + E.eigval k) ^ (2 * s / E.order) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (E.one_add_eigval_pos k).le]
  congr 1; push_cast; ring

private lemma term_nonneg (s : ℝ) (u : E.CoeffSeq) (k : ℕ) :
    0 ≤ (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2 :=
  mul_nonneg (E.weight_pos s k).le (sq_nonneg _)

/-- The Sobolev norm is always nonnegative. -/
theorem sobolevNorm_nonneg (s : ℝ) (u : E.CoeffSeq) : 0 ≤ E.sobolevNorm s u :=
  Real.sqrt_nonneg _

/-- The square of the Sobolev norm equals the weighted series of squared mode norms. -/
theorem sobolevNorm_sq (s : ℝ) (u : E.CoeffSeq) :
    E.sobolevNorm s u ^ 2 = ∑' k : ℕ, (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg (E.term_nonneg s u))

@[simp, grind =]
theorem sobolevNorm_zero (s : ℝ) : E.sobolevNorm s 0 = 0 := by
  simp [sobolevNorm]

@[simp]
theorem memSobolev_zero (s : ℝ) : E.MemSobolev s 0 := by
  simp [MemSobolev]

/-- Sobolev membership is closed under negation. -/
theorem memSobolev_neg {s : ℝ} {u : E.CoeffSeq} (hu : E.MemSobolev s u) :
    E.MemSobolev s (-u) := by
  simpa [MemSobolev] using hu

@[simp, grind =]
theorem sobolevNorm_neg (s : ℝ) (u : E.CoeffSeq) : E.sobolevNorm s (-u) = E.sobolevNorm s u := by
  simp [sobolevNorm]

/-- Sobolev membership is closed under complex scalar multiplication. -/
theorem memSobolev_smul {s : ℝ} (c : ℂ) {u : E.CoeffSeq} (hu : E.MemSobolev s u) :
    E.MemSobolev s (c • u) := by
  have hterm :
      (fun k : ℕ ↦ (1 + E.eigval k) ^ (2 * s / E.order) * ‖(c • u) k‖ ^ 2) =
        fun k : ℕ ↦ ‖c‖ ^ 2 * ((1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2) := by
    ext k; simp only [Pi.smul_apply, norm_smul, mul_pow]; ring
  rw [MemSobolev, hterm]
  exact hu.mul_left (‖c‖ ^ 2)

/-- Positive homogeneity of the Sobolev norm under complex scalar multiplication. -/
@[simp, grind =]
theorem sobolevNorm_smul (s : ℝ) (c : ℂ) (u : E.CoeffSeq) :
    E.sobolevNorm s (c • u) = ‖c‖ * E.sobolevNorm s u := by
  rw [sobolevNorm, sobolevNorm]
  have hterm :
      (fun k : ℕ ↦ (1 + E.eigval k) ^ (2 * s / E.order) * ‖(c • u) k‖ ^ 2) =
        fun k : ℕ ↦ ‖c‖ ^ 2 * ((1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2) := by
    ext k; simp only [Pi.smul_apply, norm_smul, mul_pow]; ring
  rw [hterm, tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- Sobolev membership is closed under addition. -/
theorem memSobolev_add {s : ℝ} {u v : E.CoeffSeq} (hu : E.MemSobolev s u) (hv : E.MemSobolev s v) :
    E.MemSobolev s (u + v) := by
  refine ((hu.mul_left 2).add (hv.mul_left 2)).of_nonneg_of_le (E.term_nonneg s (u + v)) fun k ↦ ?_
  have htri : ‖u k + v k‖ ≤ ‖u k‖ + ‖v k‖ := norm_add_le _ _
  have hsq : ‖u k + v k‖ ^ 2 ≤ 2 * ‖u k‖ ^ 2 + 2 * ‖v k‖ ^ 2 := by
    have h1 : ‖u k + v k‖ ^ 2 ≤ (‖u k‖ + ‖v k‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u k‖ - ‖v k‖)]
  have hw := (E.weight_pos s k).le
  have hmul := mul_le_mul_of_nonneg_left hsq hw
  simp only [Pi.add_apply]
  linarith

/-- Sobolev membership is closed under subtraction. -/
theorem memSobolev_sub {s : ℝ} {u v : E.CoeffSeq} (hu : E.MemSobolev s u) (hv : E.MemSobolev s v) :
    E.MemSobolev s (u - v) := by
  rw [sub_eq_add_neg]
  exact E.memSobolev_add hu (E.memSobolev_neg hv)

/-- Monotonicity of Sobolev membership: $H^{s_2} \subseteq H^{s_1}$ whenever $s_1 \le s_2$. -/
theorem memSobolev_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {u : E.CoeffSeq} (hu : E.MemSobolev s₂ u) :
    E.MemSobolev s₁ u := by
  refine hu.of_nonneg_of_le (E.term_nonneg s₁ u) fun k ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (E.one_le_one_add_eigval k)
    (div_le_div_of_nonneg_right (by linarith) E.order_pos.le)

/-- Monotonicity of Sobolev norms: $\|u\|_{H^{s_1}} \le \|u\|_{H^{s_2}}$ for $s_1 \le s_2$ and
$u \in H^{s_2}$. -/
theorem sobolevNorm_mono {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) {u : E.CoeffSeq} (hu : E.MemSobolev s₂ u) :
    E.sobolevNorm s₁ u ≤ E.sobolevNorm s₂ u := by
  refine Real.sqrt_le_sqrt ?_
  refine (E.memSobolev_mono hs hu).tsum_le_tsum (fun k ↦ ?_) hu
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (E.one_le_one_add_eigval k)
    (div_le_div_of_nonneg_right (by linarith) E.order_pos.le)

/-- **Triangle inequality** for the fractional Sobolev norm on $H^s$. -/
theorem sobolevNorm_add_le {s : ℝ} {u v : E.CoeffSeq}
    (hu : E.MemSobolev s u) (hv : E.MemSobolev s v) :
    E.sobolevNorm s (u + v) ≤ E.sobolevNorm s u + E.sobolevNorm s v := by
  have hcross_sum : Summable (fun k : ℕ ↦
      (1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖)) := by
    refine (hu.add hv).of_nonneg_of_le
      (fun k ↦ mul_nonneg (E.weight_pos s k).le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      fun k ↦ ?_
    have h2 : ‖u k‖ * ‖v k‖ ≤ ‖u k‖ ^ 2 + ‖v k‖ ^ 2 := by
      nlinarith [sq_nonneg (‖u k‖ - ‖v k‖), norm_nonneg (u k), norm_nonneg (v k)]
    have hmul := mul_le_mul_of_nonneg_left h2 (E.weight_pos s k).le
    linarith
  have hcs : ∑' k : ℕ, (1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖) ≤
      E.sobolevNorm s u * E.sobolevNorm s v := by
    let a : ℕ → ℝ := fun k ↦ (1 + E.eigval k) ^ (s / E.order) * ‖u k‖
    let b : ℕ → ℝ := fun k ↦ (1 + E.eigval k) ^ (s / E.order) * ‖v k‖
    have ha_sq : ∀ k, a k ^ 2 = (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2 := fun k ↦ by
      simp only [a, mul_pow, E.half_weight_sq]
    have hb_sq : ∀ k, b k ^ 2 = (1 + E.eigval k) ^ (2 * s / E.order) * ‖v k‖ ^ 2 := fun k ↦ by
      simp only [b, mul_pow, E.half_weight_sq]
    have hab : ∀ k, a k * b k = (1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖) :=
      fun k ↦ by
        calc a k * b k
            = ((1 + E.eigval k) ^ (s / E.order)) ^ 2 * (‖u k‖ * ‖v k‖) := by
              simp only [a, b]; ring
          _ = (1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖) := by rw [E.half_weight_sq]
    have hfin : ∀ F : Finset ℕ,
        ∑ k ∈ F, a k * b k ≤ E.sobolevNorm s u * E.sobolevNorm s v := fun F ↦ by
      have h1 : (∑ k ∈ F, a k * b k) ^ 2 ≤ (∑ k ∈ F, a k ^ 2) * (∑ k ∈ F, b k ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq F a b
      have h2 : ∑ k ∈ F, a k ^ 2 ≤ E.sobolevNorm s u ^ 2 := by
        rw [E.sobolevNorm_sq]; simp_rw [ha_sq]
        exact hu.sum_le_tsum F (fun k _ ↦ E.term_nonneg s u k)
      have h3 : ∑ k ∈ F, b k ^ 2 ≤ E.sobolevNorm s v ^ 2 := by
        rw [E.sobolevNorm_sq]; simp_rw [hb_sq]
        exact hv.sum_le_tsum F (fun k _ ↦ E.term_nonneg s v k)
      have hsq_le : (∑ k ∈ F, a k * b k) ^ 2 ≤ (E.sobolevNorm s u * E.sobolevNorm s v) ^ 2 := by
        calc (∑ k ∈ F, a k * b k) ^ 2
            ≤ (∑ k ∈ F, a k ^ 2) * (∑ k ∈ F, b k ^ 2) := h1
          _ ≤ E.sobolevNorm s u ^ 2 * E.sobolevNorm s v ^ 2 :=
              mul_le_mul h2 h3 (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (sq_nonneg _)
          _ = (E.sobolevNorm s u * E.sobolevNorm s v) ^ 2 := by ring
      have hprod_nn : 0 ≤ E.sobolevNorm s u * E.sobolevNorm s v :=
        mul_nonneg (E.sobolevNorm_nonneg s u) (E.sobolevNorm_nonneg s v)
      exact le_of_sq_le_sq hsq_le hprod_nn
    have hsum_ab : Summable (fun k ↦ a k * b k) := by simpa only [hab] using hcross_sum
    have hle := hsum_ab.tsum_le_of_sum_le hfin
    simpa only [hab] using hle
  have hsq_bound : E.sobolevNorm s (u + v) ^ 2 ≤ (E.sobolevNorm s u + E.sobolevNorm s v) ^ 2 := by
    rw [E.sobolevNorm_sq]
    have hsum_rhs : Summable (fun k : ℕ ↦
        (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2 +
        2 * ((1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖)) +
        (1 + E.eigval k) ^ (2 * s / E.order) * ‖v k‖ ^ 2) :=
      (hu.add (hcross_sum.mul_left 2)).add hv
    have hpt : ∑' k : ℕ, (1 + E.eigval k) ^ (2 * s / E.order) * ‖(u + v) k‖ ^ 2 ≤
        ∑' k : ℕ, ((1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2 +
          2 * ((1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖)) +
          (1 + E.eigval k) ^ (2 * s / E.order) * ‖v k‖ ^ 2) := by
      refine (E.memSobolev_add hu hv).tsum_le_tsum (fun k ↦ ?_) hsum_rhs
      have htri : ‖u k + v k‖ ^ 2 ≤ (‖u k‖ + ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have hmul := mul_le_mul_of_nonneg_left htri (E.weight_pos s k).le
      simp only [Pi.add_apply]; linarith
    have hexpand :
        ∑' k : ℕ, ((1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2 +
          2 * ((1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖)) +
          (1 + E.eigval k) ^ (2 * s / E.order) * ‖v k‖ ^ 2) =
        E.sobolevNorm s u ^ 2 +
          2 * (∑' k : ℕ, (1 + E.eigval k) ^ (2 * s / E.order) * (‖u k‖ * ‖v k‖)) +
          E.sobolevNorm s v ^ 2 := by
      rw [(hu.add (hcross_sum.mul_left 2)).tsum_add hv, hu.tsum_add (hcross_sum.mul_left 2),
        tsum_mul_left, E.sobolevNorm_sq, E.sobolevNorm_sq]
    linarith [hpt, hexpand, hcs]
  nlinarith [E.sobolevNorm_nonneg s (u + v), E.sobolevNorm_nonneg s u, E.sobolevNorm_nonneg s v]

/-- Single-mode coefficient sequence supported at mode `k` with vector `v : E.Mode k`. -/
@[expose]
def singleCoeff (k : ℕ) (v : E.Mode k) : E.CoeffSeq :=
  Pi.single k v

@[simp, grind =]
theorem singleCoeff_apply_self (k : ℕ) (v : E.Mode k) : E.singleCoeff k v k = v := by
  simp [singleCoeff]

/-- Off-diagonal evaluation of `singleCoeff k v` vanishes for `j ≠ k`. -/
theorem singleCoeff_apply_ne {j k : ℕ} (hjk : j ≠ k) (v : E.Mode k) :
    E.singleCoeff k v j = 0 := by
  simp [singleCoeff, Pi.single_eq_of_ne hjk]

/-- Every single-mode sequence belongs to every Sobolev space $H^s$. -/
theorem memSobolev_single (s : ℝ) (k : ℕ) (v : E.Mode k) :
    E.MemSobolev s (E.singleCoeff k v) := by
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  have hne : j ≠ k := Finset.notMem_singleton.mp hj
  simp [E.singleCoeff_apply_ne hne]

/-- Exact formula for the $H^s$ norm of a single-mode sequence:
$\|e_k(v)\|_{H^s} = (1 + \lambda_k)^{s / \nu} \|v\|$. -/
@[simp, grind =]
theorem sobolevNorm_single (s : ℝ) (k : ℕ) (v : E.Mode k) :
    E.sobolevNorm s (E.singleCoeff k v) = (1 + E.eigval k) ^ (s / E.order) * ‖v‖ := by
  rw [sobolevNorm]
  have hsum : ∑' j : ℕ, (1 + E.eigval j) ^ (2 * s / E.order) * ‖E.singleCoeff k v j‖ ^ 2 =
      (1 + E.eigval k) ^ (2 * s / E.order) * ‖v‖ ^ 2 := by
    rw [tsum_eq_single k]
    · simp [singleCoeff]
    · intro j hj; simp [E.singleCoeff_apply_ne hj]
  rw [hsum, ← E.half_weight_sq s k, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (E.one_add_eigval_pos k).le _) (norm_nonneg v))]

/-- Modewise domination by the Sobolev norm:
$(1 + \lambda_k)^{s / \nu} \|u_k\| \le \|u\|_{H^s}$ whenever $u \in H^s$. -/
theorem norm_apply_le_sobolevNorm {s : ℝ} {u : E.CoeffSeq} (hu : E.MemSobolev s u) (k : ℕ) :
    (1 + E.eigval k) ^ (s / E.order) * ‖u k‖ ≤ E.sobolevNorm s u := by
  have hle : ((1 + E.eigval k) ^ (s / E.order) * ‖u k‖) ^ 2 ≤ E.sobolevNorm s u ^ 2 := by
    rw [mul_pow, E.half_weight_sq, E.sobolevNorm_sq]
    exact hu.le_tsum k fun j _ ↦ E.term_nonneg s u j
  nlinarith [E.sobolevNorm_nonneg s u]

/-- Definiteness of the Sobolev norm on $H^s$: $\|u\|_{H^s} = 0$ if and only if $u = 0$. -/
theorem sobolevNorm_eq_zero_iff {s : ℝ} {u : E.CoeffSeq} (hu : E.MemSobolev s u) :
    E.sobolevNorm s u = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ funext fun k ↦ ?_, fun h0 ↦ by rw [h0, E.sobolevNorm_zero]⟩
  have hle := E.norm_apply_le_sobolevNorm hu k
  rw [h0] at hle
  have hwpos : 0 < (1 + E.eigval k) ^ (s / E.order) :=
    Real.rpow_pos_of_pos (E.one_add_eigval_pos k) _
  have hnorm0 : ‖u k‖ = 0 := by
    have hmul0 : (1 + E.eigval k) ^ (s / E.order) * ‖u k‖ = 0 :=
      le_antisymm hle (mul_nonneg hwpos.le (norm_nonneg _))
    exact (mul_eq_zero.mp hmul0).resolve_left hwpos.ne'
  exact norm_eq_zero.mp hnorm0

end EllipticSpectrum

/-! ### Rapid-decay and slow-growth characterizations -/

section Characterizations

variable {E : EllipticSpectrum}

/-- **Smoothness equals rapid spectral decay (real exponents)**: a Fourier-coefficient sequence
lies in $\bigcap_{s \in \mathbb{R}} H^s$ if and only if $\|u_k\| = O((1 + \lambda_k)^{-N})$ for
every $N \in \mathbb{R}$. -/
theorem memSmooth_iff_rapidDecay_real {u : E.CoeffSeq} :
    (∀ s : ℝ, E.MemSobolev s u) ↔
      ∀ N : ℝ, ∃ C > 0, ∀ k : ℕ, ‖u k‖ ≤ C * (1 + E.eigval k) ^ (-N) := by
  constructor
  · intro hsmooth N
    let s : ℝ := N * E.order
    have hmem := hsmooth s
    refine ⟨E.sobolevNorm s u + 1, by linarith [E.sobolevNorm_nonneg s u], fun k ↦ ?_⟩
    have hdom := E.norm_apply_le_sobolevNorm hmem k
    have hdiv : s / E.order = N := mul_div_cancel_right₀ N E.order_pos.ne'
    rw [hdiv] at hdom
    have hpos : 0 < (1 + E.eigval k) ^ N := Real.rpow_pos_of_pos (E.one_add_eigval_pos k) N
    have hinv : (1 + E.eigval k) ^ (-N) = ((1 + E.eigval k) ^ N)⁻¹ :=
      Real.rpow_neg (E.one_add_eigval_pos k).le N
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    linarith [hdom]
  · intro hdecay s
    let q : ℝ := (E.dim : ℝ) / E.order + 1
    have hq : (E.dim : ℝ) / E.order < q := by dsimp [q]; linarith
    let N : ℝ := s / E.order + q / 2
    obtain ⟨C, _, hbound⟩ := hdecay N
    refine ((E.summable_one_add_eigval_neg hq).mul_left (C ^ 2)).of_nonneg_of_le
      (E.term_nonneg s u) fun k ↦ ?_
    have hk_pos : 0 < 1 + E.eigval k := E.one_add_eigval_pos k
    have hsq : ‖u k‖ ^ 2 ≤ (C * (1 + E.eigval k) ^ (-N)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2
    calc (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2
        ≤ (1 + E.eigval k) ^ (2 * s / E.order) * (C * (1 + E.eigval k) ^ (-N)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (E.weight_pos s k).le
      _ = C ^ 2 * ((1 + E.eigval k) ^ (2 * s / E.order) *
            ((1 + E.eigval k) ^ (-N)) ^ 2) := by ring
      _ = C ^ 2 * (1 + E.eigval k) ^ (-q) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]
          congr 1; simp only [N]; push_cast; ring

/-- **Smoothness equals rapid spectral decay (natural exponents)**: a Fourier-coefficient sequence
lies in $\bigcap_{s \in \mathbb{R}} H^s$ if and only if $\|u_k\| = O((1 + \lambda_k)^{-N})$ for
every $N \in \mathbb{N}$. -/
theorem memSmooth_iff_rapidDecay {u : E.CoeffSeq} :
    (∀ s : ℝ, E.MemSobolev s u) ↔
      ∀ N : ℕ, ∃ C > 0, ∀ k : ℕ, ‖u k‖ ≤ C * (1 + E.eigval k) ^ (-(N : ℝ)) := by
  rw [memSmooth_iff_rapidDecay_real]
  refine ⟨fun h N ↦ h (N : ℝ), fun h N ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_ge N
  obtain ⟨C, hC, hbound⟩ := h M
  refine ⟨C, hC, fun k ↦ (hbound k).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  exact Real.rpow_le_rpow_of_exponent_le (E.one_le_one_add_eigval k) (by linarith)

/-- **Distributions equal slow spectral growth**: a Fourier-coefficient sequence belongs to some
Sobolev space $H^s$ if and only if $\|u_k\| = O((1 + \lambda_k)^N)$ for some $N \in \mathbb{N}$. -/
theorem memDistrib_iff_slowGrowth {u : E.CoeffSeq} :
    (∃ s : ℝ, E.MemSobolev s u) ↔
      ∃ N : ℕ, ∃ C > 0, ∀ k : ℕ, ‖u k‖ ≤ C * (1 + E.eigval k) ^ (N : ℝ) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (-(s / E.order))
    refine ⟨N, E.sobolevNorm s u + 1, by linarith [E.sobolevNorm_nonneg s u], fun k ↦ ?_⟩
    have hdom := E.norm_apply_le_sobolevNorm hs k
    have hk_pos : 0 < 1 + E.eigval k := E.one_add_eigval_pos k
    have hw_pos : 0 < (1 + E.eigval k) ^ (s / E.order) := Real.rpow_pos_of_pos hk_pos _
    have h1 : ‖u k‖ ≤ E.sobolevNorm s u * (1 + E.eigval k) ^ (-(s / E.order)) := by
      rw [Real.rpow_neg hk_pos.le, ← div_eq_mul_inv, le_div_iff₀ hw_pos, mul_comm]
      exact hdom
    have h2 : (1 + E.eigval k) ^ (-(s / E.order)) ≤ (1 + E.eigval k) ^ (N : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (E.one_le_one_add_eigval k) hN
    calc ‖u k‖ ≤ E.sobolevNorm s u * (1 + E.eigval k) ^ (-(s / E.order)) := h1
      _ ≤ E.sobolevNorm s u * (1 + E.eigval k) ^ (N : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (E.sobolevNorm_nonneg s u)
      _ ≤ (E.sobolevNorm s u + 1) * (1 + E.eigval k) ^ (N : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hk_pos.le _)
  · rintro ⟨N, C, _, hbound⟩
    let q : ℝ := (E.dim : ℝ) / E.order + 1
    have hq : (E.dim : ℝ) / E.order < q := by dsimp [q]; linarith
    let s : ℝ := -(((N : ℝ) + q / 2) * E.order)
    refine ⟨s, ?_⟩
    refine ((E.summable_one_add_eigval_neg hq).mul_left (C ^ 2)).of_nonneg_of_le
      (E.term_nonneg s u) fun k ↦ ?_
    have hk_pos : 0 < 1 + E.eigval k := E.one_add_eigval_pos k
    have hsq : ‖u k‖ ^ 2 ≤ (C * (1 + E.eigval k) ^ (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2
    calc (1 + E.eigval k) ^ (2 * s / E.order) * ‖u k‖ ^ 2
        ≤ (1 + E.eigval k) ^ (2 * s / E.order) * (C * (1 + E.eigval k) ^ (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (E.weight_pos s k).le
      _ = C ^ 2 * ((1 + E.eigval k) ^ (2 * s / E.order) *
            ((1 + E.eigval k) ^ (N : ℝ)) ^ 2) := by ring
      _ = C ^ 2 * (1 + E.eigval k) ^ (-q) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le, ← Real.rpow_add hk_pos]
          congr 1
          have hord : E.order ≠ 0 := E.order_pos.ne'
          simp only [s]; push_cast; field_simp [hord]; ring

end Characterizations

/-! ### Smooth functions `SmoothFn E` -/

/-- The space $\mathcal{C}^\infty(E)$ of smooth functions associated to an `EllipticSpectrum`,
realized via rapidly decaying Fourier coefficients (membership in every $H^s$). -/
@[ext]
structure SmoothFn (E : EllipticSpectrum) where
  /-- The Fourier-coefficient sequence $(f_k)_{k \in \mathbb{N}}$ with $f_k \in H_k$. -/
  coeff : E.CoeffSeq
  /-- Membership in every fractional Sobolev space $H^s$. -/
  mem : ∀ s : ℝ, E.MemSobolev s coeff

namespace SmoothFn

variable {E : EllipticSpectrum}

/-- Coordinatewise extensionality for smooth functions. -/
theorem ext_iff_coeff {f g : SmoothFn E} : f = g ↔ ∀ k : ℕ, f.coeff k = g.coeff k :=
  ⟨fun h k ↦ by rw [h], fun h ↦ SmoothFn.ext (funext h)⟩

/-- Zero smooth function. -/
instance instZero : Zero (SmoothFn E) where
  zero := ⟨0, fun s ↦ E.memSobolev_zero s⟩

/-- Inhabited instance for `SmoothFn E`. -/
instance instInhabited : Inhabited (SmoothFn E) := ⟨0⟩

@[simp, grind =] theorem coeff_zero : (0 : SmoothFn E).coeff = 0 := rfl

/-- Addition of smooth functions. -/
instance instAdd : Add (SmoothFn E) where
  add f g := ⟨f.coeff + g.coeff, fun s ↦ E.memSobolev_add (f.mem s) (g.mem s)⟩

@[simp, grind =] theorem coeff_add (f g : SmoothFn E) : (f + g).coeff = f.coeff + g.coeff := rfl

/-- Negation of smooth functions. -/
instance instNeg : Neg (SmoothFn E) where
  neg f := ⟨-f.coeff, fun s ↦ E.memSobolev_neg (f.mem s)⟩

@[simp, grind =] theorem coeff_neg (f : SmoothFn E) : (-f).coeff = -f.coeff := rfl

/-- Subtraction of smooth functions. -/
instance instSub : Sub (SmoothFn E) where
  sub f g := ⟨f.coeff - g.coeff, fun s ↦ E.memSobolev_sub (f.mem s) (g.mem s)⟩

@[simp, grind =] theorem coeff_sub (f g : SmoothFn E) : (f - g).coeff = f.coeff - g.coeff := rfl

/-- Scalar multiplication on `SmoothFn E` by any semiring `R` acting on `ℂ` (giving `ℕ`, `ℤ`, `ℝ`,
and `ℂ` actions simultaneously without diamonds). -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] :
    SMul R (SmoothFn E) where
  smul r f := ⟨(r • (1 : ℂ)) • f.coeff, fun s ↦ E.memSobolev_smul (r • (1 : ℂ)) (f.mem s)⟩

@[simp, grind =]
theorem coeff_smul {R : Type*} [Semiring R] [Module R ℂ]
    (r : R) (f : SmoothFn E) : (r • f).coeff = (r • (1 : ℂ)) • f.coeff := rfl

/-- Complex scalar multiplication acts coordinatewise on Fourier coefficients. -/
theorem coeff_smul_complex (c : ℂ) (f : SmoothFn E) : (c • f).coeff = c • f.coeff := by
  simp [coeff_smul]

/-- Additive commutative group structure on `SmoothFn E`. -/
instance instAddCommGroup : AddCommGroup (SmoothFn E) :=
  Function.Injective.addCommGroup SmoothFn.coeff (fun _ _ h ↦ SmoothFn.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun f n ↦ by
      ext k j
      change (((n • (1 : ℂ)) • f.coeff) k).ofLp j = ((n • f.coeff) k).ofLp j
      simp [Pi.smul_apply, nsmul_eq_mul])
    (fun f n ↦ by
      ext k j
      change (((n • (1 : ℂ)) • f.coeff) k).ofLp j = ((n • f.coeff) k).ofLp j
      simp [Pi.smul_apply, zsmul_eq_mul])

/-- Module structure on `SmoothFn E` over any semiring `R` acting compatibly on `ℂ` (including `ℝ`
and `ℂ`). -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (SmoothFn E) :=
  Function.Injective.module R
    { toFun := SmoothFn.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ SmoothFn.ext h)
    (fun r f ↦ by
      ext k j
      change (((r • (1 : ℂ)) • f.coeff) k).ofLp j = ((r • f.coeff) k).ofLp j
      simp [Pi.smul_apply])

/-- Compatibility of nested scalar multiplications on `SmoothFn E` (including
`IsScalarTower ℝ ℂ (SmoothFn E)`). -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] : IsScalarTower R₁ R₂ (SmoothFn E) where
  smul_assoc r₁ r₂ f := by
    apply SmoothFn.ext
    ext k j
    change (((r₁ • r₂) • (1 : ℂ)) * (f.coeff k).ofLp j) =
      (r₁ • (1 : ℂ)) * ((r₂ • (1 : ℂ)) * (f.coeff k).ofLp j)
    rw [smul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]

/-- Single-mode smooth function supported at mode `k` with vector `v : E.Mode k`. -/
@[expose]
def single (k : ℕ) (v : E.Mode k) : SmoothFn E :=
  ⟨E.singleCoeff k v, fun s ↦ E.memSobolev_single s k v⟩

@[simp, grind =]
theorem coeff_single (k : ℕ) (v : E.Mode k) : (single k v).coeff = E.singleCoeff k v := rfl

@[simp, grind =]
theorem coeff_single_self (k : ℕ) (v : E.Mode k) : (single k v).coeff k = v :=
  E.singleCoeff_apply_self k v

/-- Off-diagonal Fourier coefficient of `SmoothFn.single k v` vanishes for `j ≠ k`. -/
theorem coeff_single_ne {j k : ℕ} (hjk : j ≠ k) (v : E.Mode k) : (single k v).coeff j = 0 :=
  E.singleCoeff_apply_ne hjk v

end SmoothFn

/-! ### Distributions `Distrib E` and duality pairing -/

/-- The space $\mathcal{D}'(E)$ of distributions associated to an `EllipticSpectrum`, realized as
Fourier-coefficient sequences belonging to some fractional Sobolev space $H^s$. -/
@[ext]
structure Distrib (E : EllipticSpectrum) where
  /-- The Fourier-coefficient sequence $(u_k)_{k \in \mathbb{N}}$ with $u_k \in H_k$. -/
  coeff : E.CoeffSeq
  /-- Membership in at least one fractional Sobolev space $H^s$. -/
  mem : ∃ s : ℝ, E.MemSobolev s coeff

namespace Distrib

variable {E : EllipticSpectrum}

/-- Coordinatewise extensionality for distributions. -/
theorem ext_iff_coeff {u v : Distrib E} : u = v ↔ ∀ k : ℕ, u.coeff k = v.coeff k :=
  ⟨fun h k ↦ by rw [h], fun h ↦ Distrib.ext (funext h)⟩

/-- Zero distribution. -/
instance instZero : Zero (Distrib E) where
  zero := ⟨0, ⟨0, E.memSobolev_zero 0⟩⟩

/-- Inhabited instance for `Distrib E`. -/
instance instInhabited : Inhabited (Distrib E) := ⟨0⟩

@[simp, grind =] theorem coeff_zero : (0 : Distrib E).coeff = 0 := rfl

/-- Addition of distributions. -/
instance instAdd : Add (Distrib E) where
  add u v := ⟨u.coeff + v.coeff, by
    obtain ⟨s₁, hs₁⟩ := u.mem
    obtain ⟨s₂, hs₂⟩ := v.mem
    exact ⟨min s₁ s₂, E.memSobolev_add (E.memSobolev_mono (min_le_left s₁ s₂) hs₁)
      (E.memSobolev_mono (min_le_right s₁ s₂) hs₂)⟩⟩

@[simp, grind =] theorem coeff_add (u v : Distrib E) : (u + v).coeff = u.coeff + v.coeff := rfl

/-- Negation of distributions. -/
instance instNeg : Neg (Distrib E) where
  neg u := ⟨-u.coeff, let ⟨s, hs⟩ := u.mem; ⟨s, E.memSobolev_neg hs⟩⟩

@[simp, grind =] theorem coeff_neg (u : Distrib E) : (-u).coeff = -u.coeff := rfl

/-- Subtraction of distributions. -/
instance instSub : Sub (Distrib E) where
  sub u v := ⟨u.coeff - v.coeff, by
    obtain ⟨s₁, hs₁⟩ := u.mem
    obtain ⟨s₂, hs₂⟩ := v.mem
    exact ⟨min s₁ s₂, E.memSobolev_sub (E.memSobolev_mono (min_le_left s₁ s₂) hs₁)
      (E.memSobolev_mono (min_le_right s₁ s₂) hs₂)⟩⟩

@[simp, grind =] theorem coeff_sub (u v : Distrib E) : (u - v).coeff = u.coeff - v.coeff := rfl

/-- Scalar multiplication on `Distrib E` by any semiring `R` acting on `ℂ`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] :
    SMul R (Distrib E) where
  smul r u := ⟨(r • (1 : ℂ)) • u.coeff, let ⟨s, hs⟩ := u.mem; ⟨s, E.memSobolev_smul _ hs⟩⟩

@[simp, grind =]
theorem coeff_smul {R : Type*} [Semiring R] [Module R ℂ]
    (r : R) (u : Distrib E) : (r • u).coeff = (r • (1 : ℂ)) • u.coeff := rfl

/-- Complex scalar multiplication acts coordinatewise on distribution Fourier coefficients. -/
theorem coeff_smul_complex (c : ℂ) (u : Distrib E) : (c • u).coeff = c • u.coeff := by
  simp [coeff_smul]

/-- Additive commutative group structure on `Distrib E`. -/
instance instAddCommGroup : AddCommGroup (Distrib E) :=
  Function.Injective.addCommGroup Distrib.coeff (fun _ _ h ↦ Distrib.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun u n ↦ by
      ext k j
      change (((n • (1 : ℂ)) • u.coeff) k).ofLp j = ((n • u.coeff) k).ofLp j
      simp [Pi.smul_apply, nsmul_eq_mul])
    (fun u n ↦ by
      ext k j
      change (((n • (1 : ℂ)) • u.coeff) k).ofLp j = ((n • u.coeff) k).ofLp j
      simp [Pi.smul_apply, zsmul_eq_mul])

/-- Module structure on `Distrib E` over any semiring `R` acting compatibly on `ℂ`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (Distrib E) :=
  Function.Injective.module R
    { toFun := Distrib.coeff, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ Distrib.ext h)
    (fun r u ↦ by
      ext k j
      change (((r • (1 : ℂ)) • u.coeff) k).ofLp j = ((r • u.coeff) k).ofLp j
      simp [Pi.smul_apply])

/-- Compatibility of nested scalar multiplications on `Distrib E` (including
`IsScalarTower ℝ ℂ (Distrib E)`). -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] : IsScalarTower R₁ R₂ (Distrib E) where
  smul_assoc r₁ r₂ u := by
    apply Distrib.ext
    ext k j
    change (((r₁ • r₂) • (1 : ℂ)) * (u.coeff k).ofLp j) =
      (r₁ • (1 : ℂ)) * ((r₂ • (1 : ℂ)) * (u.coeff k).ofLp j)
    rw [smul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]

/-- Single-mode distribution supported at mode `k` with vector `v : E.Mode k`. -/
@[expose]
def single (k : ℕ) (v : E.Mode k) : Distrib E :=
  ⟨E.singleCoeff k v, ⟨0, E.memSobolev_single 0 k v⟩⟩

@[simp, grind =]
theorem coeff_single (k : ℕ) (v : E.Mode k) : (single k v).coeff = E.singleCoeff k v := rfl

/-- Membership of a distribution in the Sobolev space $H^s$. -/
@[expose]
def MemSobolev (s : ℝ) (u : Distrib E) : Prop := E.MemSobolev s u.coeff

/-- Definitional unfolding of `Distrib.MemSobolev`. -/
theorem memSobolev_def (s : ℝ) (u : Distrib E) :
    u.MemSobolev s = E.MemSobolev s u.coeff := rfl

/-- The fractional Sobolev $H^s$ norm of a distribution `u`. -/
@[expose]
noncomputable def sobolevNorm (s : ℝ) (u : Distrib E) : ℝ := E.sobolevNorm s u.coeff

/-- Definitional unfolding of `Distrib.sobolevNorm`. -/
theorem sobolevNorm_def (s : ℝ) (u : Distrib E) :
    u.sobolevNorm s = E.sobolevNorm s u.coeff := rfl

/-- Smoothness predicate for a distribution: $u \in \mathcal{C}^\infty$ iff $u \in H^s$ for all
$s \in \mathbb{R}$. -/
@[expose]
def IsSmooth (u : Distrib E) : Prop := ∀ s : ℝ, E.MemSobolev s u.coeff

/-- Definitional unfolding of `Distrib.IsSmooth`. -/
theorem isSmooth_def (u : Distrib E) : u.IsSmooth = (∀ s : ℝ, E.MemSobolev s u.coeff) := rfl

/-- Smoothness of a distribution is equivalent to rapid spectral decay of its coefficients. -/
theorem isSmooth_iff_rapidDecay (u : Distrib E) :
    u.IsSmooth ↔ ∀ N : ℕ, ∃ C > 0, ∀ k : ℕ, ‖u.coeff k‖ ≤ C * (1 + E.eigval k) ^ (-(N : ℝ)) :=
  memSmooth_iff_rapidDecay

end Distrib

/-- Canonical injective complex-linear embedding of smooth functions into distributions. -/
@[expose]
def SmoothFn.toDistrib (E : EllipticSpectrum) : SmoothFn E →ₗ[ℂ] Distrib E where
  toFun f := ⟨f.coeff, ⟨0, f.mem 0⟩⟩
  map_add' _ _ := rfl
  map_smul' c f := by apply Distrib.ext; simp

@[simp, grind =]
theorem SmoothFn.coeff_toDistrib {E : EllipticSpectrum} (f : SmoothFn E) :
    (SmoothFn.toDistrib E f).coeff = f.coeff := rfl

/-- The embedding `SmoothFn.toDistrib E` is injective. -/
theorem SmoothFn.toDistrib_injective (E : EllipticSpectrum) :
    Function.Injective (SmoothFn.toDistrib E) := fun _ _ h ↦
  SmoothFn.ext (congrArg Distrib.coeff h)

/-- A distribution is smooth if and only if it lies in the image of `SmoothFn.toDistrib E`. -/
theorem Distrib.isSmooth_iff_exists_smoothFn {E : EllipticSpectrum} (u : Distrib E) :
    u.IsSmooth ↔ ∃ f : SmoothFn E, SmoothFn.toDistrib E f = u :=
  ⟨fun h ↦ ⟨⟨u.coeff, h⟩, rfl⟩, fun ⟨f, hf⟩ s ↦ by rw [← hf]; exact f.mem s⟩

/-- The canonical sesquilinear duality pairing
$\langle \varphi, u \rangle = \sum_k \langle \varphi_k, u_k \rangle_{H_k}$ between a distribution
`u : Distrib E` and a test function `φ : SmoothFn E`. -/
@[expose]
noncomputable def Distrib.pairing {E : EllipticSpectrum} (u : Distrib E) (φ : SmoothFn E) : ℂ :=
  ∑' k : ℕ, inner ℂ (φ.coeff k) (u.coeff k)

/-- Definitional unfolding of `Distrib.pairing`. -/
theorem Distrib.pairing_def {E : EllipticSpectrum} (u : Distrib E) (φ : SmoothFn E) :
    u.pairing φ = ∑' k : ℕ, inner ℂ (φ.coeff k) (u.coeff k) := rfl

/-- Absolute summability of the Fourier series defining `Distrib.pairing u φ`. -/
theorem Distrib.summable_pairing {E : EllipticSpectrum} (u : Distrib E) (φ : SmoothFn E) :
    Summable (fun k : ℕ ↦ inner ℂ (φ.coeff k) (u.coeff k)) := by
  obtain ⟨s, hu⟩ := u.mem
  have hφ : E.MemSobolev (-s) φ.coeff := φ.mem (-s)
  refine Summable.of_norm ?_
  refine (hφ.add hu).of_nonneg_of_le (fun k ↦ norm_nonneg _) fun k ↦ ?_
  have hcs : ‖inner ℂ (φ.coeff k) (u.coeff k)‖ ≤ ‖φ.coeff k‖ * ‖u.coeff k‖ :=
    norm_inner_le_norm _ _
  have hk_pos : 0 < 1 + E.eigval k := E.one_add_eigval_pos k
  let a : ℝ := (1 + E.eigval k) ^ (-s / E.order) * ‖φ.coeff k‖
  let b : ℝ := (1 + E.eigval k) ^ (s / E.order) * ‖u.coeff k‖
  have hab : a * b = ‖φ.coeff k‖ * ‖u.coeff k‖ := by
    have hmul : (1 + E.eigval k) ^ (-s / E.order) * (1 + E.eigval k) ^ (s / E.order) = 1 := by
      rw [← Real.rpow_add hk_pos]
      have h0 : -s / E.order + s / E.order = 0 := by ring
      rw [h0, Real.rpow_zero]
    calc a * b
        = ((1 + E.eigval k) ^ (-s / E.order) * (1 + E.eigval k) ^ (s / E.order)) *
            (‖φ.coeff k‖ * ‖u.coeff k‖) := by simp only [a, b]; ring
      _ = ‖φ.coeff k‖ * ‖u.coeff k‖ := by rw [hmul, one_mul]
  have ha_sq : a ^ 2 = (1 + E.eigval k) ^ (2 * (-s) / E.order) * ‖φ.coeff k‖ ^ 2 := by
    simp only [a, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    congr 2; push_cast; ring
  have hb_sq : b ^ 2 = (1 + E.eigval k) ^ (2 * s / E.order) * ‖u.coeff k‖ ^ 2 := by
    simp only [b, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    congr 2; push_cast; ring
  have h2 : a * b ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (a - b)]
  calc ‖inner ℂ (φ.coeff k) (u.coeff k)‖ ≤ ‖φ.coeff k‖ * ‖u.coeff k‖ := hcs
    _ = a * b := hab.symm
    _ ≤ a ^ 2 + b ^ 2 := h2
    _ = (1 + E.eigval k) ^ (2 * (-s) / E.order) * ‖φ.coeff k‖ ^ 2 +
        (1 + E.eigval k) ^ (2 * s / E.order) * ‖u.coeff k‖ ^ 2 := by rw [ha_sq, hb_sq]

/-- Cauchy–Schwarz Sobolev bound for the duality pairing:
$\|\langle \varphi, u \rangle\| \le \|\varphi\|_{H^{-s}} \|u\|_{H^s}$ whenever $u \in H^s$. -/
theorem Distrib.norm_pairing_le {E : EllipticSpectrum} {s : ℝ} {u : Distrib E}
    (hu : u.MemSobolev s) (φ : SmoothFn E) :
    ‖u.pairing φ‖ ≤ E.sobolevNorm (-s) φ.coeff * u.sobolevNorm s := by
  have hφ : E.MemSobolev (-s) φ.coeff := φ.mem (-s)
  let a : ℕ → ℝ := fun k ↦ (1 + E.eigval k) ^ (-s / E.order) * ‖φ.coeff k‖
  let b : ℕ → ℝ := fun k ↦ (1 + E.eigval k) ^ (s / E.order) * ‖u.coeff k‖
  have hab : ∀ k, a k * b k = ‖φ.coeff k‖ * ‖u.coeff k‖ := fun k ↦ by
    have hk_pos : 0 < 1 + E.eigval k := E.one_add_eigval_pos k
    have hmul : (1 + E.eigval k) ^ (-s / E.order) * (1 + E.eigval k) ^ (s / E.order) = 1 := by
      rw [← Real.rpow_add hk_pos, show -s / E.order + s / E.order = 0 by ring, Real.rpow_zero]
    calc a k * b k
        = ((1 + E.eigval k) ^ (-s / E.order) * (1 + E.eigval k) ^ (s / E.order)) *
            (‖φ.coeff k‖ * ‖u.coeff k‖) := by simp only [a, b]; ring
      _ = ‖φ.coeff k‖ * ‖u.coeff k‖ := by rw [hmul, one_mul]
  have ha_sq : ∀ k, a k ^ 2 = (1 + E.eigval k) ^ (2 * (-s) / E.order) * ‖φ.coeff k‖ ^ 2 := by
    intro k
    simp only [a, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (E.one_add_eigval_pos k).le]
    congr 2; push_cast; ring
  have hb_sq : ∀ k, b k ^ 2 = (1 + E.eigval k) ^ (2 * s / E.order) * ‖u.coeff k‖ ^ 2 := fun k ↦ by
    simp only [b, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (E.one_add_eigval_pos k).le]
    congr 2; push_cast; ring
  have hsum_ab : Summable (fun k ↦ a k * b k) := by
    refine (hφ.add hu).of_nonneg_of_le
      (fun k ↦ by rw [hab]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun k ↦ ?_
    have h2 : a k * b k ≤ a k ^ 2 + b k ^ 2 := by nlinarith [sq_nonneg (a k - b k)]
    rwa [ha_sq, hb_sq] at h2
  have hcs : ∑' k : ℕ, a k * b k ≤ E.sobolevNorm (-s) φ.coeff * u.sobolevNorm s := by
    refine hsum_ab.tsum_le_of_sum_le fun F ↦ ?_
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq F a b
    have h2 : ∑ k ∈ F, a k ^ 2 ≤ E.sobolevNorm (-s) φ.coeff ^ 2 := by
      rw [E.sobolevNorm_sq]; simp_rw [ha_sq]
      exact hφ.sum_le_tsum F fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (E.one_add_eigval_pos k).le _) (sq_nonneg _)
    have h3 : ∑ k ∈ F, b k ^ 2 ≤ u.sobolevNorm s ^ 2 := by
      rw [Distrib.sobolevNorm_def, E.sobolevNorm_sq]; simp_rw [hb_sq]
      exact hu.sum_le_tsum F fun k _ ↦
        mul_nonneg (Real.rpow_nonneg (E.one_add_eigval_pos k).le _) (sq_nonneg _)
    have hsq : (∑ k ∈ F, a k * b k) ^ 2 ≤ (E.sobolevNorm (-s) φ.coeff * u.sobolevNorm s) ^ 2 := by
      calc (∑ k ∈ F, a k * b k) ^ 2
          ≤ (∑ k ∈ F, a k ^ 2) * (∑ k ∈ F, b k ^ 2) := h1
        _ ≤ E.sobolevNorm (-s) φ.coeff ^ 2 * u.sobolevNorm s ^ 2 :=
            mul_le_mul h2 h3 (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (sq_nonneg _)
        _ = (E.sobolevNorm (-s) φ.coeff * u.sobolevNorm s) ^ 2 := by ring
    have hprod_nn : 0 ≤ E.sobolevNorm (-s) φ.coeff * u.sobolevNorm s :=
      mul_nonneg (E.sobolevNorm_nonneg (-s) φ.coeff) (E.sobolevNorm_nonneg s u.coeff)
    exact le_of_sq_le_sq hsq hprod_nn
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖inner ℂ (φ.coeff k) (u.coeff k)‖) :=
    hsum_ab.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
      rw [hab]; exact norm_inner_le_norm _ _
  calc ‖u.pairing φ‖
      = ‖∑' k : ℕ, inner ℂ (φ.coeff k) (u.coeff k)‖ := rfl
    _ ≤ ∑' k : ℕ, ‖inner ℂ (φ.coeff k) (u.coeff k)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, a k * b k :=
        hnorm_sum.tsum_le_tsum (fun k ↦ by rw [hab]; exact norm_inner_le_norm _ _) hsum_ab
    _ ≤ E.sobolevNorm (-s) φ.coeff * u.sobolevNorm s := hcs

end PaperLib.SpectralFourier
