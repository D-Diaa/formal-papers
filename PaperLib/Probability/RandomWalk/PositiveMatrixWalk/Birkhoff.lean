module

public import PaperLib.Probability.RandomWalk.PositiveMatrixWalk.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Signed Walks, Birkhoff Projective Contraction, and Transpose Invariance

Signed positive-matrix walk definitions, Birkhoff's Hilbert-projective contraction inequality on
$\mathcal{S}^+(B)$, scale-norm and $L^2$ integrability estimates under (H1) and (H3), finite-prefix
product-measure identities for `iidSeqMeasure`, and transpose invariance of hypotheses (H1), (H3),
and (H4).

## Main definitions

- `PaperLib.ProbabilityTheory.signedPosMatrixWalk`,
  `PaperLib.ProbabilityTheory.signedPosMatrixSurvivalEvent`,
  `PaperLib.ProbabilityTheory.signedPosMatrixSurvivalProb`,
  `PaperLib.ProbabilityTheory.signedPosMatrixHarmonicPotential`,
  `PaperLib.ProbabilityTheory.signedPosMatrixKilledOp`,
  `PaperLib.ProbabilityTheory.hilbertProjDist`,
  `PaperLib.ProbabilityTheory.matProdFin`.

## Main results

- `PaperLib.ProbabilityTheory.signedPosMatrixWalk_one`,
  `PaperLib.ProbabilityTheory.signedPosMatrixWalk_neg_one`,
  `PaperLib.ProbabilityTheory.signedPosMatrixSurvivalEvent_one`,
  `PaperLib.ProbabilityTheory.signedPosMatrixSurvivalEvent_neg_one`,
  `PaperLib.ProbabilityTheory.signedPosMatrixSurvivalProb_one`,
  `PaperLib.ProbabilityTheory.signedPosMatrixSurvivalProb_neg_one`,
  `PaperLib.ProbabilityTheory.signedPosMatrixHarmonicPotential_one`,
  `PaperLib.ProbabilityTheory.signedPosMatrixKilledOp_one`.
- `PaperLib.ProbabilityTheory.hilbertProjDist_projActRight_le_two_log`,
  `PaperLib.ProbabilityTheory.hilbertProjDist_projActRight_le`,
  `PaperLib.ProbabilityTheory.abs_posMatrixCocycle_sub_le_hilbertProjDist`,
  `PaperLib.ProbabilityTheory.abs_posMatrixCocycle_sub_le_log`.
- `PaperLib.ProbabilityTheory.integrable_sq_posMatrixWalk_zero_of_H1_H3`,
  `PaperLib.ProbabilityTheory.hasPosMatrixLogMoment_transpose`,
  `PaperLib.ProbabilityTheory.isUniformlyBoundedPosMatrixLaw_transpose`,
  `PaperLib.ProbabilityTheory.isCriticalPosMatrixLaw_transpose`.

## References

- Y. Guivarc'h and É. Le Page, *Spectral gap properties for linear random walks and Pareto's
  asymptotics for affine stochastic recursions*, Ann. Inst. Henri Poincaré Probab. Stat. **52**
  (2016), 503–574, `doi:10.1214/15-aihp668`.
- C. Pham, *Conditioned limit theorems for products of positive random matrices*, ALEA Lat. Am. J.
  Probab. Math. Stat. **15** (2018), 67–100, `doi:10.30757/alea.v15-04`.
- E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer, New York (1981),
  `doi:10.1007/0-387-32792-4`.

## Tags

positive matrices, Birkhoff contraction, Hilbert projective metric, transpose invariance
-/

public section

open Matrix Convexity MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Signed Positive-Matrix Walks -/

section SignedWalks

variable {p : ℕ} {E : Type*}

/-- Signed right-action norm random walk
$S_n^{(s)}(x, a, \omega) = a + s \ln |x M_{0,n}(\omega)|$. -/
noncomputable def signedPosMatrixWalk (mat : E → Matrix (Fin p) (Fin p) ℝ) (s : ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) : ℝ :=
  a + s * Real.log (vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n))

theorem signedPosMatrixWalk_def (mat : E → Matrix (Fin p) (Fin p) ℝ) (s : ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) :
    signedPosMatrixWalk mat s x a n e =
      a + s * Real.log (vecL1Norm (x ᵥ* matProdRange (fun k ↦ mat (e k)) 0 n)) := by rfl

/-- Signed survival event
$\mathcal{T}_n^{(s)}(x, a) = \{\forall 1 \le k \le n,\, S_k^{(s)}(x, a) > 0\}$. -/
def signedPosMatrixSurvivalEvent (mat : E → Matrix (Fin p) (Fin p) ℝ) (s : ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) : Set (ℕ → E) :=
  {e | ∀ k, 1 ≤ k → k ≤ n → 0 < signedPosMatrixWalk mat s x a k e}

theorem mem_signedPosMatrixSurvivalEvent_iff (mat : E → Matrix (Fin p) (Fin p) ℝ) (s : ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) :
    e ∈ signedPosMatrixSurvivalEvent mat s x a n ↔
      ∀ k, 1 ≤ k → k ≤ n → 0 < signedPosMatrixWalk mat s x a k e := by rfl

@[simp] theorem signedPosMatrixWalk_one (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) (e : ℕ → E) :
    signedPosMatrixWalk mat 1 x a n e = posMatrixWalk mat x a n e := by
  simp [signedPosMatrixWalk_def, posMatrixWalk_def]

theorem signedPosMatrixWalk_neg_one (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (b : ℝ) (n : ℕ) (e : ℕ → E) :
    signedPosMatrixWalk mat (-1) x b n e = -posMatrixWalk mat x (-b) n e := by
  simp only [signedPosMatrixWalk_def, posMatrixWalk_def]; ring

@[simp] theorem signedPosMatrixSurvivalEvent_one (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    signedPosMatrixSurvivalEvent mat 1 x a n = posMatrixSurvivalEvent mat x a n := by
  ext e; simp [mem_signedPosMatrixSurvivalEvent_iff, mem_posMatrixSurvivalEvent_iff]

theorem signedPosMatrixSurvivalEvent_neg_one (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) (b : ℝ) (n : ℕ) :
    signedPosMatrixSurvivalEvent mat (-1) x b n = posMatrixDualSurvivalEvent mat x (-b) n := by
  ext e
  simp only [mem_signedPosMatrixSurvivalEvent_iff, mem_posMatrixDualSurvivalEvent_iff,
    signedPosMatrixWalk_neg_one, Left.neg_pos_iff]

variable [MeasurableSpace E]

/-- Signed survival probability
$p_n^{(s)}(x, a) = (\mathbb{P}_\nu)_{\mathbb{R}}(\mathcal{T}_n^{(s)}(x, a))$. -/
noncomputable def signedPosMatrixSurvivalProb (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (iidSeqMeasure ν).real (signedPosMatrixSurvivalEvent mat s x a n)

theorem signedPosMatrixSurvivalProb_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    signedPosMatrixSurvivalProb ν mat s x a n =
      (iidSeqMeasure ν).real (signedPosMatrixSurvivalEvent mat s x a n) := by rfl

/-- Signed harmonic potential
$V_{\nu, M}^{(s)}(x, a) = \lim_{n \to \infty}
  \int_{\mathcal{T}_n^{(s)}(x, a)} S_n^{(s)}(x, a)\,d\mathbb{P}_\nu$. -/
noncomputable def signedPosMatrixHarmonicPotential (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (x : Fin p → ℝ) (a : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦
    ∫ e in signedPosMatrixSurvivalEvent mat s x a n,
      signedPosMatrixWalk mat s x a n e ∂(iidSeqMeasure ν)

theorem signedPosMatrixHarmonicPotential_def (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (x : Fin p → ℝ) (a : ℝ) :
    signedPosMatrixHarmonicPotential ν mat s x a = Filter.limUnder Filter.atTop fun n : ℕ ↦
      ∫ e in signedPosMatrixSurvivalEvent mat s x a n,
        signedPosMatrixWalk mat s x a n e ∂(iidSeqMeasure ν) := by rfl

/-- Signed killed Markov transition operator $\widetilde{P}_+^{(s)}$. -/
noncomputable def signedPosMatrixKilledOp (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (ψ : (Fin p → ℝ) → ℝ → ℝ) (x : Fin p → ℝ) (a : ℝ) : ℝ :=
  ∫ e, (if 0 < a + s * posMatrixCocycle x (mat e) then
    ψ (projActRight x (mat e)) (a + s * posMatrixCocycle x (mat e)) else 0) ∂ν

theorem signedPosMatrixKilledOp_def (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (ψ : (Fin p → ℝ) → ℝ → ℝ) (x : Fin p → ℝ) (a : ℝ) :
    signedPosMatrixKilledOp ν mat s ψ x a =
      ∫ e, (if 0 < a + s * posMatrixCocycle x (mat e) then
        ψ (projActRight x (mat e)) (a + s * posMatrixCocycle x (mat e)) else 0) ∂ν := by rfl

@[simp] theorem signedPosMatrixSurvivalProb_one (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (a : ℝ) (n : ℕ) :
    signedPosMatrixSurvivalProb ν mat 1 x a n = posMatrixSurvivalProb ν mat x a n := by
  simp [signedPosMatrixSurvivalProb_def, posMatrixSurvivalProb_def]

theorem signedPosMatrixSurvivalProb_neg_one (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (b : ℝ) (n : ℕ) :
    signedPosMatrixSurvivalProb ν mat (-1) x b n = posMatrixDualSurvivalProb ν mat x (-b) n := by
  rw [signedPosMatrixSurvivalProb_def, posMatrixDualSurvivalProb_def,
    signedPosMatrixSurvivalEvent_neg_one]

@[simp] theorem signedPosMatrixHarmonicPotential_one (ν : Measure E)
    (mat : E → Matrix (Fin p) (Fin p) ℝ) (x : Fin p → ℝ) (a : ℝ) :
    signedPosMatrixHarmonicPotential ν mat 1 x a = posMatrixHarmonicPotential ν mat x a := by
  simp [signedPosMatrixHarmonicPotential_def, posMatrixHarmonicPotential_def,
    signedPosMatrixSurvivalEvent_one, signedPosMatrixWalk_one]

@[simp] theorem signedPosMatrixKilledOp_one (ν : Measure E) (mat : E → Matrix (Fin p) (Fin p) ℝ)
    (ψ : (Fin p → ℝ) → ℝ → ℝ) (x : Fin p → ℝ) (a : ℝ) :
    signedPosMatrixKilledOp ν mat 1 ψ x a = posMatrixKilledOp ν mat ψ x a := by
  simp [signedPosMatrixKilledOp_def, posMatrixKilledOp_def]

end SignedWalks

/-! ### 2. Birkhoff–Hilbert Projective Contraction on $\mathcal{S}^+(B)$ -/

section BirkhoffContraction

variable {p : ℕ} [NeZero p]

/-- The Hilbert projective metric $d_H(x, y) = \log \max_i (x_i / y_i) - \log \min_i (x_i / y_i)$
between two coordinatewise-positive vectors $x, y \in \mathbb{R}_{>0}^p$. -/
noncomputable def hilbertProjDist (x y : Fin p → ℝ) : ℝ :=
  Real.log (Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i)) -
    Real.log (Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i))

theorem hilbertProjDist_nonneg {x y : Fin p → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    0 ≤ hilbertProjDist x y := by
  have hinf_pos : 0 < Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ div_pos (hx i) (hy i)
  have hle : Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i) ≤
      Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i) :=
    (Finset.inf'_le _ (Finset.mem_univ (0 : Fin p))).trans
      (Finset.le_sup' (f := fun i ↦ x i / y i) (Finset.mem_univ (0 : Fin p)))
  unfold hilbertProjDist
  linarith [Real.log_le_log hinf_pos hle]

theorem hilbertProjDist_smul {x y : Fin p → ℝ} {c d : ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hc : 0 < c) (hd : 0 < d) :
    hilbertProjDist (c • x) (d • y) = hilbertProjDist x y := by
  have hratio : ∀ i : Fin p, (c • x) i / (d • y) i = (c / d) * (x i / y i) := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hcd : 0 < c / d := div_pos hc hd
  have hsup : Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ (c • x) i / (d • y) i) =
      (c / d) * Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i) := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ ↦ by
        rw [hratio]; exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun j ↦ x j / y j) (Finset.mem_univ i)) hcd.le
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ x i / y i)
      rw [hi, ← hratio]
      exact Finset.le_sup' (f := fun j ↦ (c • x) j / (d • y) j) (Finset.mem_univ i)
  have hinf : Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ (c • x) i / (d • y) i) =
      (c / d) * Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i) := by
    apply le_antisymm
    · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ x i / y i)
      rw [hi, ← hratio]
      exact Finset.inf'_le (f := fun j ↦ (c • x) j / (d • y) j) (Finset.mem_univ i)
    · exact Finset.le_inf' _ _ fun i _ ↦ by
        rw [hratio]; exact mul_le_mul_of_nonneg_left
          (Finset.inf'_le (f := fun j ↦ x j / y j) (Finset.mem_univ i)) hcd.le
  have hsup_pos : 0 < Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i) :=
    lt_of_lt_of_le (div_pos (hx 0) (hy 0))
      (Finset.le_sup' (f := fun j ↦ x j / y j) (Finset.mem_univ 0))
  have hinf_pos : 0 < Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i) :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ div_pos (hx i) (hy i)
  unfold hilbertProjDist
  rw [hsup, hinf, Real.log_mul hcd.ne' hsup_pos.ne', Real.log_mul hcd.ne' hinf_pos.ne']
  ring

omit [NeZero p] in
theorem vecMul_pos_of_mem_stdSimplex {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    ∀ j, 0 < (x ᵥ* M) j := by
  obtain ⟨_, hpos, _⟩ := isBoundedPositiveMatrix_iff.1 hM
  rcases hx with ⟨t, rfl⟩
  have hex : ∃ i : Fin p, 0 < (t.weights : Fin p → ℝ) i := by
    by_contra h; push Not at h
    have hsum : ∑ i : Fin p, (t.weights : Fin p → ℝ) i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (t.weights_nonneg i)
    linarith [t.total_of_fintype]
  rcases hex with ⟨i₀, hi₀⟩
  intro j
  simp only [Matrix.vecMul, dotProduct]
  exact lt_of_lt_of_le (mul_pos hi₀ (hpos i₀ j))
    (Finset.single_le_sum (fun i _ ↦ mul_nonneg (t.weights_nonneg i) (hpos i j).le)
      (Finset.mem_univ i₀))

omit [NeZero p] in
theorem projActRight_pos_of_mem_stdSimplex {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    ∀ j, 0 < projActRight x M j := fun j ↦ by
  have hvpos := vecMul_pos_of_mem_stdSimplex hM hx
  have hnpos : 0 < vecL1Norm (x ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun k ↦ (hvpos k).le]
    exact lt_of_lt_of_le (hvpos j)
      (Finset.single_le_sum (fun k _ ↦ (hvpos k).le) (Finset.mem_univ j))
  rw [projActRight_def, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 hnpos) (hvpos j)

omit [NeZero p] in
private theorem vecMul_ratio_le_of_nonneg {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) {v : Fin p → ℝ} (hv : ∀ i, 0 ≤ v i) (j l : Fin p) :
    (v ᵥ* M) j ≤ B * (v ᵥ* M) l := by
  obtain ⟨_, hpos, hrat⟩ := isBoundedPositiveMatrix_iff.1 hM
  simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : M i j ≤ B * M i l := (div_le_iff₀ (hpos i l)).1 (hrat i j i l).2
  nlinarith [hv i]

theorem hilbertProjDist_projActRight_le_two_log {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    hilbertProjDist (projActRight x M) (projActRight y M) ≤ 2 * Real.log B := by
  obtain ⟨hB1, _, _⟩ := isBoundedPositiveMatrix_iff.1 hM
  have hxv := vecMul_pos_of_mem_stdSimplex hM hx
  have hyv := vecMul_pos_of_mem_stdSimplex hM hy
  have hxn : 0 < vecL1Norm (x ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun k ↦ (hxv k).le]
    exact lt_of_lt_of_le (hxv 0) (Finset.single_le_sum (fun k _ ↦ (hxv k).le) (Finset.mem_univ 0))
  have hyn : 0 < vecL1Norm (y ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun k ↦ (hyv k).le]
    exact lt_of_lt_of_le (hyv 0) (Finset.single_le_sum (fun k _ ↦ (hyv k).le) (Finset.mem_univ 0))
  rw [projActRight_def, projActRight_def,
    hilbertProjDist_smul hxv hyv (inv_pos.2 hxn) (inv_pos.2 hyn)]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun k ↦ (x ᵥ* M) k / (y ᵥ* M) k)
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun k ↦ (x ᵥ* M) k / (y ᵥ* M) k)
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have h1 : (tx.weights ᵥ* M) j ≤ B * (tx.weights ᵥ* M) l :=
    vecMul_ratio_le_of_nonneg hM tx.weights_nonneg j l
  have h2 : (ty.weights ᵥ* M) l ≤ B * (ty.weights ᵥ* M) j :=
    vecMul_ratio_le_of_nonneg hM ty.weights_nonneg l j
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hratio : ((tx.weights ᵥ* M) j / (ty.weights ᵥ* M) j) /
      ((tx.weights ᵥ* M) l / (ty.weights ᵥ* M) l) ≤ B ^ 2 := by
    rw [div_le_iff₀ (div_pos (hxv l) (hyv l)), div_le_iff₀ (hyv j)]
    have hmul : (tx.weights ᵥ* M) j * (ty.weights ᵥ* M) l ≤
        (B * (tx.weights ᵥ* M) l) * (B * (ty.weights ᵥ* M) j) :=
      mul_le_mul h1 h2 (hyv l).le (mul_nonneg hBpos.le (hxv l).le)
    have hEq : B ^ 2 * ((tx.weights ᵥ* M) l / (ty.weights ᵥ* M) l) * (ty.weights ᵥ* M) j =
        ((B * (tx.weights ᵥ* M) l) * (B * (ty.weights ᵥ* M) j)) / (ty.weights ᵥ* M) l := by
      field_simp [(hyv l).ne']
    rw [hEq, le_div_iff₀ (hyv l)]
    linarith
  unfold hilbertProjDist
  rw [hj, hl, ← Real.log_div (div_pos (hxv j) (hyv j)).ne' (div_pos (hxv l) (hyv l)).ne']
  calc Real.log (((tx.weights ᵥ* M) j / (ty.weights ᵥ* M) j) /
          ((tx.weights ᵥ* M) l / (ty.weights ᵥ* M) l))
      ≤ Real.log (B ^ 2) :=
        Real.log_le_log (div_pos (div_pos (hxv j) (hyv j)) (div_pos (hxv l) (hyv l))) hratio
    _ = 2 * Real.log B := by rw [Real.log_pow]; norm_num

private theorem log_birkhoff_ratio_le {B t : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t) :
    Real.log ((B * Real.exp t + 1) / (Real.exp t + B)) ≤ ((B - 1) / (B + 1)) * t := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let φ : ℝ → ℝ := fun u ↦ ((B - 1) / (B + 1)) * u -
    Real.log ((B * Real.exp u + 1) / (Real.exp u + B))
  have hderiv : ∀ u : ℝ, HasDerivAt φ
      ((B - 1) / (B + 1) - (B ^ 2 - 1) * Real.exp u /
        ((B * Real.exp u + 1) * (Real.exp u + B))) u := fun u ↦ by
    have hnum_pos : 0 < B * Real.exp u + 1 := by positivity
    have hden_pos : 0 < Real.exp u + B := by positivity
    have h1 : HasDerivAt (fun x ↦ B * Real.exp x + 1) (B * Real.exp u) u := by
      simpa using ((Real.hasDerivAt_exp u).const_mul B).add_const (1 : ℝ)
    have h2 : HasDerivAt (fun x ↦ Real.exp x + B) (Real.exp u) u := by
      simpa using (Real.hasDerivAt_exp u).add_const B
    have hlog : HasDerivAt (fun x ↦ Real.log ((B * Real.exp x + 1) / (Real.exp x + B)))
        ((B ^ 2 - 1) * Real.exp u / ((B * Real.exp u + 1) * (Real.exp u + B))) u := by
      have hsub : (fun x ↦ Real.log ((B * Real.exp x + 1) / (Real.exp x + B))) =
          fun x ↦ Real.log (B * Real.exp x + 1) - Real.log (Real.exp x + B) :=
        funext fun x ↦ Real.log_div (by positivity) (by positivity)
      rw [hsub]
      convert (h1.log hnum_pos.ne').sub (h2.log hden_pos.ne') using 1
      field_simp [hnum_pos.ne', hden_pos.ne']
      ring
    have hlin : HasDerivAt (fun x ↦ ((B - 1) / (B + 1)) * x) ((B - 1) / (B + 1)) u := by
      simpa using (hasDerivAt_id u).const_mul ((B - 1) / (B + 1))
    exact hlin.sub hlog
  have hmono : MonotoneOn φ (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u _ ↦ (hderiv u).continuousAt.continuousWithinAt
    · exact fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt
    · intro u _
      rw [(hderiv u).deriv]
      have hnum_pos : 0 < B * Real.exp u + 1 := by positivity
      have hden_pos : 0 < Real.exp u + B := by positivity
      have hB1 : 0 < B + 1 := by linarith
      rw [sub_nonneg, div_le_div_iff₀ (mul_pos hnum_pos hden_pos) hB1]
      have hsq : 0 ≤ (B - 1) * B * (Real.exp u - 1) ^ 2 := by
        have hBm : 0 ≤ B - 1 := by linarith
        positivity
      nlinarith
  have h0 : φ 0 = 0 := by
    have hB1 : B + 1 ≠ 0 := by linarith
    dsimp only [φ]
    rw [mul_zero, zero_sub, Real.exp_zero, mul_one, add_comm 1 B, div_self hB1, Real.log_one,
      neg_zero]
  have hle := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  rw [h0] at hle
  linarith [hle]

/-- **Birkhoff projective contraction** for matrices in $\mathcal{S}^+(B)$:
$d_{\mathrm{H}}(x M, y M) \le \frac{B - 1}{B + 1} d_{\mathrm{H}}(x, y)$ for all strictly positive
$x, y \in (0, \infty)^p$. -/
private theorem hilbertProjDist_vecMul_le {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) {x y : Fin p → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertProjDist (x ᵥ* M) (y ᵥ* M) ≤ ((B - 1) / (B + 1)) * hilbertProjDist x y := by
  obtain ⟨hB1, hpos, _⟩ := isBoundedPositiveMatrix_iff.1 hM
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set m := Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i)
  set L := Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ div_pos (hx i) (hy i)
  have hm_le_L : m ≤ L :=
    (Finset.inf'_le (f := fun i ↦ x i / y i) (Finset.mem_univ 0)).trans
      (Finset.le_sup' (f := fun i ↦ x i / y i) (Finset.mem_univ 0))
  have hxM_pos : ∀ j, 0 < (x ᵥ* M) j := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact lt_of_lt_of_le (mul_pos (hx 0) (hpos 0 j))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hx i).le (hpos i j).le) (Finset.mem_univ 0))
  have hyM_pos : ∀ j, 0 < (y ᵥ* M) j := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact lt_of_lt_of_le (mul_pos (hy 0) (hpos 0 j))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hy i).le (hpos i j).le) (Finset.mem_univ 0))
  rcases hm_le_L.eq_or_lt with hEq | hmL
  · have hxy : x = m • y := by
      ext i
      have hle1 : m ≤ x i / y i := Finset.inf'_le (f := fun k ↦ x k / y k) (Finset.mem_univ i)
      have hle2 : x i / y i ≤ L := Finset.le_sup' (f := fun k ↦ x k / y k) (Finset.mem_univ i)
      have hrat : x i / y i = m := le_antisymm (hEq ▸ hle2) hle1
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (div_eq_iff (hy i).ne').1 hrat
    have h0 : hilbertProjDist (x ᵥ* M) (y ᵥ* M) = 0 := by
      rw [hxy, Matrix.smul_vecMul]
      have h1 := hilbertProjDist_smul hyM_pos hyM_pos hm_pos zero_lt_one
      rw [one_smul] at h1
      rw [h1]
      have hall : ∀ j, (y ᵥ* M) j / (y ᵥ* M) j = 1 := fun j ↦ div_self (hyM_pos j).ne'
      unfold hilbertProjDist; simp [hall]
    rw [h0]
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (hilbertProjDist_nonneg hx hy)
  · let a : Fin p → ℝ := fun i ↦ x i - m * y i
    let b : Fin p → ℝ := fun i ↦ L * y i - x i
    have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by
      have hle : m ≤ x i / y i := Finset.inf'_le (f := fun k ↦ x k / y k) (Finset.mem_univ i)
      dsimp only [a]; linarith [(le_div_iff₀ (hy i)).1 hle]
    have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ by
      have hle : x i / y i ≤ L := Finset.le_sup' (f := fun k ↦ x k / y k) (Finset.mem_univ i)
      dsimp only [b]; linarith [(div_le_iff₀ (hy i)).1 hle]
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ x i / y i)
    obtain ⟨i_min, _, hi_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i ↦ x i / y i)
    have haM_pos : ∀ j, 0 < (a ᵥ* M) j := fun j ↦ by
      have hai : 0 < a i_max := by
        have hxL : x i_max = L * y i_max := (div_eq_iff (hy i_max).ne').1 hi_max.symm
        dsimp only [a]; rw [hxL]; nlinarith [hy i_max]
      simp only [Matrix.vecMul, dotProduct]
      exact lt_of_lt_of_le (mul_pos hai (hpos i_max j))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (ha_nn i) (hpos i j).le)
          (Finset.mem_univ i_max))
    have hbM_pos : ∀ j, 0 < (b ᵥ* M) j := fun j ↦ by
      have hbi : 0 < b i_min := by
        have hxm : x i_min = m * y i_min := (div_eq_iff (hy i_min).ne').1 hi_min.symm
        dsimp only [b]; rw [hxm]; nlinarith [hy i_min]
      simp only [Matrix.vecMul, dotProduct]
      exact lt_of_lt_of_le (mul_pos hbi (hpos i_min j))
        (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hb_nn i) (hpos i j).le)
          (Finset.mem_univ i_min))
    have hsum_ab : ∀ j, (a ᵥ* M) j + (b ᵥ* M) j = (L - m) * (y ᵥ* M) j := fun j ↦ by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, a, b]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hx_split : ∀ j, (x ᵥ* M) j = m * (y ᵥ* M) j + (a ᵥ* M) j := fun j ↦ by
      simp only [Matrix.vecMul, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, a]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    let r : Fin p → ℝ := fun j ↦ (a ᵥ* M) j / (b ᵥ* M) j
    have hr_pos : ∀ j, 0 < r j := fun j ↦ div_pos (haM_pos j) (hbM_pos j)
    have hratio_eq : ∀ j, (x ᵥ* M) j / (y ᵥ* M) j = (m + L * r j) / (1 + r j) := fun j ↦ by
      have h1r : 0 < 1 + r j := by linarith [hr_pos j]
      rw [div_eq_div_iff (hyM_pos j).ne' h1r.ne']
      have hmul : (1 + r j) * (b ᵥ* M) j = (a ᵥ* M) j + (b ᵥ* M) j := by
        dsimp only [r]; field_simp [(hbM_pos j).ne']; ring
      have hmul2 : (m + L * r j) * (b ᵥ* M) j = m * (b ᵥ* M) j + L * (a ᵥ* M) j := by
        dsimp only [r]; field_simp [(hbM_pos j).ne']
      have hcomb : ((x ᵥ* M) j * (1 + r j) - (m + L * r j) * (y ᵥ* M) j) * (b ᵥ* M) j = 0 := by
        have h1 : (x ᵥ* M) j * (1 + r j) * (b ᵥ* M) j =
            (x ᵥ* M) j * ((a ᵥ* M) j + (b ᵥ* M) j) := by rw [mul_assoc, hmul]
        have h2 : (m + L * r j) * (y ᵥ* M) j * (b ᵥ* M) j =
            (m * (b ᵥ* M) j + L * (a ᵥ* M) j) * (y ᵥ* M) j := by
          rw [mul_right_comm, hmul2]
        rw [sub_mul, h1, h2, hx_split j, add_mul]
        have h3 : (a ᵥ* M) j * ((a ᵥ* M) j + (b ᵥ* M) j) =
            (a ᵥ* M) j * ((L - m) * (y ᵥ* M) j) := by rw [hsum_ab j]
        rw [h3]
        ring
      have hzero := (mul_eq_zero.1 hcomb).resolve_right (hbM_pos j).ne'
      linarith
    set u := L / m
    have hu_gt : 1 < u := (one_lt_div hm_pos).2 hmL
    set w := Real.sqrt u
    have hw_gt : 1 < w := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hu_gt
    have hw_sq : w ^ 2 = u := Real.sq_sqrt (by linarith)
    have hpair : ∀ j l : Fin p,
        ((x ᵥ* M) j / (y ᵥ* M) j) / ((x ᵥ* M) l / (y ᵥ* M) l) ≤
          ((w * B + 1) / (w + B)) ^ 2 := fun j l ↦ by
      have h1 : (a ᵥ* M) j ≤ B * (a ᵥ* M) l := vecMul_ratio_le_of_nonneg hM ha_nn j l
      have h2 : (b ᵥ* M) l ≤ B * (b ᵥ* M) j := vecMul_ratio_le_of_nonneg hM hb_nn l j
      have hr_le : r j ≤ B ^ 2 * r l := by
        dsimp only [r]
        rw [div_le_iff₀ (hbM_pos j)]
        have hmul : (a ᵥ* M) j * (b ᵥ* M) l ≤ (B * (a ᵥ* M) l) * (B * (b ᵥ* M) j) :=
          mul_le_mul h1 h2 (hbM_pos l).le (mul_nonneg hBpos.le (haM_pos l).le)
        have hEq : B ^ 2 * ((a ᵥ* M) l / (b ᵥ* M) l) * (b ᵥ* M) j =
            ((B * (a ᵥ* M) l) * (B * (b ᵥ* M) j)) / (b ᵥ* M) l := by
          field_simp [(hbM_pos l).ne']
        rw [hEq, le_div_iff₀ (hbM_pos l)]; linarith
      set s := r l
      have hs_pos : 0 < s := hr_pos l
      have hstep1 : (m + L * r j) / (1 + r j) ≤ (m + L * (B ^ 2 * s)) / (1 + B ^ 2 * s) := by
        rw [div_le_div_iff₀ (by linarith [hr_pos j]) (by positivity)]
        nlinarith [hmL, hr_le]
      have hstep2 : ((m + L * (B ^ 2 * s)) / (1 + B ^ 2 * s)) / ((m + L * s) / (1 + s)) =
          ((1 + w ^ 2 * B ^ 2 * s) * (1 + s)) / ((1 + B ^ 2 * s) * (1 + w ^ 2 * s)) := by
        have hLm : L = m * w ^ 2 := by rw [hw_sq]; dsimp only [u]; field_simp [hm_pos.ne']
        rw [hLm]
        have hd1 : 1 + B ^ 2 * s ≠ 0 := by positivity
        have hd2 : 1 + s ≠ 0 := by positivity
        have hd3 : 1 + w ^ 2 * s ≠ 0 := by positivity
        have hd4 : m + m * w ^ 2 * s ≠ 0 := by positivity
        field_simp [hd1, hd2, hd3, hd4, hm_pos.ne']
      have hstep3 : ((1 + w ^ 2 * B ^ 2 * s) * (1 + s)) /
            ((1 + B ^ 2 * s) * (1 + w ^ 2 * s)) ≤ ((w * B + 1) / (w + B)) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : (w * B + 1) ^ 2 * ((1 + B ^ 2 * s) * (1 + w ^ 2 * s)) -
            (w + B) ^ 2 * ((1 + w ^ 2 * B ^ 2 * s) * (1 + s)) =
            (w ^ 2 - 1) * (B ^ 2 - 1) * (w * B * s - 1) ^ 2 := by ring
        have hnn : 0 ≤ (w ^ 2 - 1) * (B ^ 2 - 1) * (w * B * s - 1) ^ 2 := by
          have hw1 : 0 ≤ w ^ 2 - 1 := by nlinarith
          have hB1sq : 0 ≤ B ^ 2 - 1 := by nlinarith
          positivity
        linarith
      have hden_pos : 0 < (m + L * s) / (1 + s) := div_pos (by nlinarith) (by linarith)
      rw [hratio_eq j, hratio_eq l]
      calc ((m + L * r j) / (1 + r j)) / ((m + L * s) / (1 + s))
          ≤ ((m + L * (B ^ 2 * s)) / (1 + B ^ 2 * s)) / ((m + L * s) / (1 + s)) :=
            div_le_div_of_nonneg_right hstep1 hden_pos.le
        _ = ((1 + w ^ 2 * B ^ 2 * s) * (1 + s)) / ((1 + B ^ 2 * s) * (1 + w ^ 2 * s)) := hstep2
        _ ≤ ((w * B + 1) / (w + B)) ^ 2 := hstep3
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k ↦ (x ᵥ* M) k / (y ᵥ* M) k)
    obtain ⟨l, _, hl⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun k ↦ (x ᵥ* M) k / (y ᵥ* M) k)
    have hlog_eq : hilbertProjDist x y = 2 * Real.log w := by
      unfold hilbertProjDist
      rw [← Real.log_div (lt_trans hm_pos hmL).ne' hm_pos.ne']
      change Real.log u = 2 * Real.log w
      rw [← hw_sq, Real.log_pow]; norm_num
    have htw : 0 ≤ Real.log w := Real.log_nonneg hw_gt.le
    have hexpw : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
    unfold hilbertProjDist
    rw [hj, hl, ← Real.log_div (div_pos (hxM_pos j) (hyM_pos j)).ne'
      (div_pos (hxM_pos l) (hyM_pos l)).ne']
    calc Real.log (((x ᵥ* M) j / (y ᵥ* M) j) / ((x ᵥ* M) l / (y ᵥ* M) l))
        ≤ Real.log (((w * B + 1) / (w + B)) ^ 2) :=
          Real.log_le_log (div_pos (div_pos (hxM_pos j) (hyM_pos j))
            (div_pos (hxM_pos l) (hyM_pos l))) (hpair j l)
      _ = 2 * Real.log ((B * Real.exp (Real.log w) + 1) / (Real.exp (Real.log w) + B)) := by
          rw [Real.log_pow, hexpw]; ring_nf
      _ ≤ 2 * (((B - 1) / (B + 1)) * Real.log w) :=
          mul_le_mul_of_nonneg_left (log_birkhoff_ratio_le hB1 htw) (by norm_num)
      _ = ((B - 1) / (B + 1)) * (2 * Real.log w) := by ring
      _ = ((B - 1) / (B + 1)) * hilbertProjDist x y := by rw [← hlog_eq]

theorem hilbertProjDist_projActRight_le {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) {x y : Fin p → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    hilbertProjDist (projActRight x M) (projActRight y M) ≤
      ((B - 1) / (B + 1)) * hilbertProjDist x y := by
  obtain ⟨_, hpos, _⟩ := isBoundedPositiveMatrix_iff.1 hM
  have hxM : ∀ j, 0 < (x ᵥ* M) j := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact lt_of_lt_of_le (mul_pos (hx 0) (hpos 0 j))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hx i).le (hpos i j).le) (Finset.mem_univ 0))
  have hyM : ∀ j, 0 < (y ᵥ* M) j := fun j ↦ by
    simp only [Matrix.vecMul, dotProduct]
    exact lt_of_lt_of_le (mul_pos (hy 0) (hpos 0 j))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hy i).le (hpos i j).le) (Finset.mem_univ 0))
  have hxn : 0 < vecL1Norm (x ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun j ↦ (hxM j).le]
    exact lt_of_lt_of_le (hxM 0) (Finset.single_le_sum (fun j _ ↦ (hxM j).le) (Finset.mem_univ 0))
  have hyn : 0 < vecL1Norm (y ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun j ↦ (hyM j).le]
    exact lt_of_lt_of_le (hyM 0) (Finset.single_le_sum (fun j _ ↦ (hyM j).le) (Finset.mem_univ 0))
  rw [projActRight_def, projActRight_def,
    hilbertProjDist_smul hxM hyM (inv_pos.2 hxn) (inv_pos.2 hyn)]
  exact hilbertProjDist_vecMul_le hM hx hy

theorem abs_posMatrixCocycle_sub_le_hilbertProjDist {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsAllowableMatrix M) {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i) :
    |posMatrixCocycle x M - posMatrixCocycle y M| ≤ hilbertProjDist x y := by
  have hM_nn : IsNonnegMatrix M := (isAllowableMatrix_iff.1 hM).1
  set m := Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i)
  set L := Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i)
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ div_pos (hx_pos i) (hy_pos i)
  have hL_pos : 0 < L :=
    lt_of_lt_of_le (div_pos (hx_pos 0) (hy_pos 0))
      (Finset.le_sup' (f := fun i ↦ x i / y i) (Finset.mem_univ 0))
  have hmx : ∀ i, m * y i ≤ x i := fun i ↦
    (le_div_iff₀ (hy_pos i)).1 (Finset.inf'_le (f := fun k ↦ x k / y k) (Finset.mem_univ i))
  have hxL : ∀ i, x i ≤ L * y i := fun i ↦
    (div_le_iff₀ (hy_pos i)).1 (Finset.le_sup' (f := fun k ↦ x k / y k) (Finset.mem_univ i))
  have hm_le_one : m ≤ 1 := by
    have hsum : ∑ i, m * y i ≤ ∑ i, x i := Finset.sum_le_sum fun i _ ↦ hmx i
    rw [← Finset.mul_sum, ← vecL1Norm_of_nonneg (fun i ↦ (hy_pos i).le),
      ← vecL1Norm_of_nonneg (fun i ↦ (hx_pos i).le),
      vecL1Norm_eq_one_of_mem_stdSimplex hy, vecL1Norm_eq_one_of_mem_stdSimplex hx, mul_one] at hsum
    exact hsum
  have hone_le_L : 1 ≤ L := by
    have hsum : ∑ i, x i ≤ ∑ i, L * y i := Finset.sum_le_sum fun i _ ↦ hxL i
    rw [← Finset.mul_sum, ← vecL1Norm_of_nonneg (fun i ↦ (hy_pos i).le),
      ← vecL1Norm_of_nonneg (fun i ↦ (hx_pos i).le),
      vecL1Norm_eq_one_of_mem_stdSimplex hy, vecL1Norm_eq_one_of_mem_stdSimplex hx, mul_one] at hsum
    exact hsum
  have hx_ne : x ≠ 0 := fun h0 ↦ (hx_pos 0).ne' (congrFun h0 0)
  have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos 0).ne' (congrFun h0 0)
  have hxn : 0 < vecL1Norm (x ᵥ* M) := hM.vecL1Norm_vecMul_pos (fun i ↦ (hx_pos i).le) hx_ne
  have hyn : 0 < vecL1Norm (y ᵥ* M) := hM.vecL1Norm_vecMul_pos (fun i ↦ (hy_pos i).le) hy_ne
  have hlow : m * vecL1Norm (y ᵥ* M) ≤ vecL1Norm (x ᵥ* M) := by
    rw [hM_nn.vecL1Norm_vecMul (fun i ↦ (hy_pos i).le),
      hM_nn.vecL1Norm_vecMul (fun i ↦ (hx_pos i).le), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [hmx i, isNonnegMatrix_iff.1 hM_nn i j]
  have hhigh : vecL1Norm (x ᵥ* M) ≤ L * vecL1Norm (y ᵥ* M) := by
    rw [hM_nn.vecL1Norm_vecMul (fun i ↦ (hy_pos i).le),
      hM_nn.vecL1Norm_vecMul (fun i ↦ (hx_pos i).le), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [hxL i, isNonnegMatrix_iff.1 hM_nn i j]
  rw [posMatrixCocycle_def, posMatrixCocycle_def, ← Real.log_div hxn.ne' hyn.ne', abs_le]
  have h1 : Real.log m ≤ Real.log (vecL1Norm (x ᵥ* M) / vecL1Norm (y ᵥ* M)) :=
    Real.log_le_log hm_pos ((le_div_iff₀ hyn).2 hlow)
  have h2 : Real.log (vecL1Norm (x ᵥ* M) / vecL1Norm (y ᵥ* M)) ≤ Real.log L :=
    Real.log_le_log (div_pos hxn hyn) ((div_le_iff₀ hyn).2 hhigh)
  have hlogm_le : Real.log m ≤ 0 := Real.log_nonpos hm_pos.le hm_le_one
  have h0_le_logL : 0 ≤ Real.log L := Real.log_nonneg hone_le_L
  unfold hilbertProjDist
  constructor <;> linarith

theorem abs_posMatrixCocycle_sub_le_log {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) {x y : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (hy : y ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    |posMatrixCocycle x M - posMatrixCocycle y M| ≤ Real.log B := by
  obtain ⟨hB1, hpos, hrat⟩ := isBoundedPositiveMatrix_iff.1 hM
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hrow_le : ∀ i k : Fin p, rowL1Norm M i ≤ B * rowL1Norm M k := fun i k ↦ by
    rw [hM.isNonnegMatrix.rowL1Norm_eq, hM.isNonnegMatrix.rowL1Norm_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (div_le_iff₀ (hpos k j)).1 (hrat i j k j).2
  have hvec_eq : ∀ z ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      vecL1Norm (z ᵥ* M) = ∑ i, z i * rowL1Norm M i := by
    rintro z ⟨tz, rfl⟩
    rw [hM.isNonnegMatrix.vecL1Norm_vecMul tz.weights_nonneg]
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.isNonnegMatrix.rowL1Norm_eq, Finset.mul_sum]
  have hmul : ∀ u ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
      ∀ v ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)),
        vecL1Norm (u ᵥ* M) ≤ B * vecL1Norm (v ᵥ* M) := by
    intro u hu v hv
    rw [hvec_eq u hu, hvec_eq v hv]
    rcases hu with ⟨tu, rfl⟩; rcases hv with ⟨tv, rfl⟩
    calc ∑ i, tu.weights i * rowL1Norm M i
        = ∑ i, ∑ k, tu.weights i * tv.weights k * rowL1Norm M i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : (∑ k, tu.weights i * tv.weights k * rowL1Norm M i) =
              (∑ k, tv.weights k) * (tu.weights i * rowL1Norm M i) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [h1, tv.total_of_fintype, one_mul]
      _ ≤ ∑ i, ∑ k, tu.weights i * tv.weights k * (B * rowL1Norm M k) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hrow_le i k)
              (mul_nonneg (tu.weights_nonneg i) (tv.weights_nonneg k))
      _ = B * ∑ k, tv.weights k * rowL1Norm M k := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h1 : (∑ i, tu.weights i * tv.weights k * (B * rowL1Norm M k)) =
              (∑ i, tu.weights i) * (B * (tv.weights k * rowL1Norm M k)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, tu.total_of_fintype, one_mul]
  have hxv := vecMul_pos_of_mem_stdSimplex hM hx
  have hyv := vecMul_pos_of_mem_stdSimplex hM hy
  have hxn : 0 < vecL1Norm (x ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun k ↦ (hxv k).le]
    exact lt_of_lt_of_le (hxv 0) (Finset.single_le_sum (fun k _ ↦ (hxv k).le) (Finset.mem_univ 0))
  have hyn : 0 < vecL1Norm (y ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun k ↦ (hyv k).le]
    exact lt_of_lt_of_le (hyv 0) (Finset.single_le_sum (fun k _ ↦ (hyv k).le) (Finset.mem_univ 0))
  rw [posMatrixCocycle_def, posMatrixCocycle_def, abs_le]
  constructor
  · have h := Real.log_le_log hyn (hmul y hy x hx)
    rw [Real.log_mul hBpos.ne' hxn.ne'] at h; linarith
  · have h := Real.log_le_log hxn (hmul x hx y hy)
    rw [Real.log_mul hBpos.ne' hyn.ne'] at h; linarith

end BirkhoffContraction

/-! ### 3. Integrability, Transfer Operator, and Poisson Equation -/

section PoissonEquation

variable {p : ℕ} [NeZero p]

theorem one_le_matScaleNorm {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsAllowableMatrix M) :
    1 ≤ matScaleNorm M := by
  rw [matScaleNorm_def]
  by_cases h : colSumMin M ≤ 1
  · exact (one_le_inv₀ (colSumMin_pos hM) |>.2 h).trans (le_max_left _ _)
  · push Not at h
    have hle : colSumMin M ≤ matL1Norm M :=
      calc colSumMin M ≤ ∑ i, M i 0 := colSumMin_le M 0
        _ = colL1Norm M 0 := ((isAllowableMatrix_iff.1 hM).1.colL1Norm_eq 0).symm
        _ ≤ matL1Norm M := colL1Norm_le_matL1Norm M 0
    exact (h.le.trans hle).trans (le_max_right _ _)

private theorem colSumMin_le_mul_rowL1Norm {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) (i : Fin p) :
    colSumMin M ≤ B * rowL1Norm M i := by
  obtain ⟨_, hpos, hrat⟩ := isBoundedPositiveMatrix_iff.1 hM
  have hcol : ∑ k, M k 0 ≤ B * ∑ k, M i k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (div_le_iff₀ (hpos i k)).1 (hrat k 0 i k).2
  rw [hM.isNonnegMatrix.rowL1Norm_eq]
  exact (colSumMin_le M 0).trans hcol

theorem abs_posMatrixCocycle_le_log_add_log_matScaleNorm {B : ℝ}
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : IsBoundedPositiveMatrix B M) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    |posMatrixCocycle x M| ≤ Real.log B + Real.log (matScaleNorm M) := by
  obtain ⟨hB1, _, _⟩ := isBoundedPositiveMatrix_iff.1 hM
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hAllow : IsAllowableMatrix M := hM.isAllowableMatrix
  have hxv := vecMul_pos_of_mem_stdSimplex hM hx
  have hxn : 0 < vecL1Norm (x ᵥ* M) := by
    rw [vecL1Norm_of_nonneg fun k ↦ (hxv k).le]
    exact lt_of_lt_of_le (hxv 0) (Finset.single_le_sum (fun k _ ↦ (hxv k).le) (Finset.mem_univ 0))
  have hupper : vecL1Norm (x ᵥ* M) ≤ matScaleNorm M := by
    calc vecL1Norm (x ᵥ* M)
        ≤ vecL1Norm x * matL1Norm M := vecL1Norm_vecMul_le M x
      _ = matL1Norm M := by rw [vecL1Norm_eq_one_of_mem_stdSimplex hx, one_mul]
      _ ≤ matScaleNorm M := by rw [matScaleNorm_def]; exact le_max_right _ _
  have hlower : colSumMin M ≤ B * vecL1Norm (x ᵥ* M) := by
    rcases hx with ⟨tx, rfl⟩
    have hvec : vecL1Norm (tx.weights ᵥ* M) = ∑ i, tx.weights i * rowL1Norm M i := by
      rw [hM.isNonnegMatrix.vecL1Norm_vecMul tx.weights_nonneg]
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hM.isNonnegMatrix.rowL1Norm_eq, Finset.mul_sum]
    rw [hvec, Finset.mul_sum]
    calc colSumMin M
        = (∑ i, tx.weights i) * colSumMin M := by rw [tx.total_of_fintype, one_mul]
      _ = ∑ i, tx.weights i * colSumMin M := Finset.sum_mul _ _ _
      _ ≤ ∑ i, tx.weights i * (B * rowL1Norm M i) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (colSumMin_le_mul_rowL1Norm hM i) (tx.weights_nonneg i)
      _ = ∑ i, B * (tx.weights i * rowL1Norm M i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlog_upper : posMatrixCocycle x M ≤ Real.log B + Real.log (matScaleNorm M) := by
    rw [posMatrixCocycle_def]
    linarith [Real.log_le_log hxn hupper]
  have hlog_lower : -(Real.log B + Real.log (matScaleNorm M)) ≤ posMatrixCocycle x M := by
    have h1 := Real.log_le_log (colSumMin_pos hAllow) hlower
    rw [Real.log_mul hBpos.ne' hxn.ne'] at h1
    have h2 : (colSumMin M)⁻¹ ≤ matScaleNorm M := by rw [matScaleNorm_def]; exact le_max_left _ _
    have h3 := Real.log_le_log (inv_pos.2 (colSumMin_pos hAllow)) h2
    rw [Real.log_inv] at h3
    rw [posMatrixCocycle_def]
    linarith
  exact abs_le.2 ⟨hlog_lower, hlog_upper⟩

theorem matScaleNorm_transpose_bounds {B : ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : IsBoundedPositiveMatrix B M) :
    B⁻¹ * matScaleNorm M ≤ matScaleNorm Mᵀ ∧ matScaleNorm Mᵀ ≤ B * matScaleNorm M := by
  obtain ⟨hB1, _, _⟩ := isBoundedPositiveMatrix_iff.1 hM
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hMt : IsBoundedPositiveMatrix B Mᵀ := hM.transpose
  have hL1 : matL1Norm Mᵀ = matL1Norm M := by
    rw [matL1Norm_def, matL1Norm_def, Finset.sum_comm]; rfl
  have hcol_le : ∀ {N : Matrix (Fin p) (Fin p) ℝ}, IsBoundedPositiveMatrix B N →
      colSumMin N ≤ B * colSumMin Nᵀ := fun {N} hN ↦ by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ ∑ k, Nᵀ k j)
    have hcs : colSumMin Nᵀ = rowL1Norm N i := by
      rw [colSumMin_def, hi, hN.isNonnegMatrix.rowL1Norm_eq]
      rfl
    rw [hcs]
    exact colSumMin_le_mul_rowL1Norm hN i
  have h1 : colSumMin M ≤ B * colSumMin Mᵀ := hcol_le hM
  have h2 : colSumMin Mᵀ ≤ B * colSumMin M := by
    simpa [Matrix.transpose_transpose] using hcol_le hMt
  have hcsM : 0 < colSumMin M := colSumMin_pos hM.isAllowableMatrix
  have hcsMt : 0 < colSumMin Mᵀ := colSumMin_pos hMt.isAllowableMatrix
  have hinv1 : (colSumMin Mᵀ)⁻¹ ≤ B * (colSumMin M)⁻¹ := by
    rw [inv_le_comm₀ hcsMt (mul_pos hBpos (inv_pos.2 hcsM)), mul_inv, inv_inv,
      inv_mul_eq_div, div_le_iff₀ hBpos, mul_comm]
    exact h1
  have hinv2 : B⁻¹ * (colSumMin M)⁻¹ ≤ (colSumMin Mᵀ)⁻¹ := by
    rw [← mul_inv, inv_le_inv₀ (mul_pos hBpos hcsM) hcsMt]
    exact h2
  constructor
  · rw [matScaleNorm_def, matScaleNorm_def, hL1, mul_max_of_nonneg _ _ (inv_nonneg.2 hBpos.le)]
    refine max_le_max hinv2 ?_
    have hBinv : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB1
    nlinarith [matL1Norm_nonneg M]
  · rw [matScaleNorm_def, matScaleNorm_def, hL1, mul_max_of_nonneg _ _ hBpos.le]
    refine max_le_max hinv1 ?_
    nlinarith [matL1Norm_nonneg M]

omit [NeZero p] in
theorem matProdRange_succ_left (M : ℕ → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) :
    matProdRange M 0 (n + 1) = M 0 * matProdRange (fun k ↦ M (k + 1)) 0 n := by
  induction n with
  | zero =>
    rw [matProdRange_succ_right M le_rfl, matProdRange_self, matProdRange_self, one_mul, mul_one]
  | succ n ih =>
    rw [matProdRange_succ_right M (Nat.zero_le _), ih, matProdRange_succ_right _ (Nat.zero_le _),
      Matrix.mul_assoc]

theorem log_vecL1Norm_sub_log_matL1Norm_bounds {B : ℝ} {M : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {n : ℕ} (hn : 1 ≤ n) (hM : ∀ k < n, IsBoundedPositiveMatrix B (M k)) {x : Fin p → ℝ}
    (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    -Real.log ((p : ℝ) * B) ≤
      Real.log (vecL1Norm (x ᵥ* matProdRange M 0 n)) - Real.log (matL1Norm (matProdRange M 0 n)) ∧
    Real.log (vecL1Norm (x ᵥ* matProdRange M 0 n)) - Real.log (matL1Norm (matProdRange M 0 n)) ≤
      0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hM0 : IsBoundedPositiveMatrix B (M 0) := hM 0 (by omega)
  obtain ⟨hB1, hpos0, hrat0⟩ := isBoundedPositiveMatrix_iff.1 hM0
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set K := matProdRange (fun k ↦ M (k + 1)) 0 m
  have hK_allow : IsAllowableMatrix K :=
    matProdRange_isAllowableMatrix fun k _ hkm ↦ (hM (k + 1) (by omega)).isAllowableMatrix
  have hProd_eq : matProdRange M 0 (m + 1) = M 0 * K := matProdRange_succ_left M m
  set N := matProdRange M 0 (m + 1)
  have hN_allow : IsAllowableMatrix N := hProd_eq ▸ hM0.isAllowableMatrix.mul hK_allow
  have hN_nn : IsNonnegMatrix N := (isAllowableMatrix_iff.1 hN_allow).1
  have hK_nn : IsNonnegMatrix K := (isAllowableMatrix_iff.1 hK_allow).1
  have hrow_le : ∀ i k : Fin p, rowL1Norm N i ≤ B * rowL1Norm N k := fun i k ↦ by
    have hrowN : ∀ r : Fin p, rowL1Norm N r = ∑ s, M 0 r s * rowL1Norm K s := fun r ↦ by
      rw [hN_nn.rowL1Norm_eq, hProd_eq]
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hK_nn.rowL1Norm_eq, Finset.mul_sum]
    rw [hrowN i, hrowN k, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hle : M 0 i s ≤ B * M 0 k s := (div_le_iff₀ (hpos0 k s)).1 (hrat0 i s k s).2
    nlinarith [rowL1Norm_nonneg K s]
  have hmat_le : ∀ i : Fin p, matL1Norm N ≤ (p : ℝ) * B * rowL1Norm N i := fun i ↦ by
    rw [matL1Norm_eq_sum_rowL1Norm]
    calc ∑ k : Fin p, rowL1Norm N k
        ≤ ∑ _k : Fin p, B * rowL1Norm N i := Finset.sum_le_sum fun k _ ↦ hrow_le k i
      _ = (p : ℝ) * B * rowL1Norm N i := by simp [mul_assoc]
  have hupper : vecL1Norm (x ᵥ* N) ≤ matL1Norm N := by
    calc vecL1Norm (x ᵥ* N) ≤ vecL1Norm x * matL1Norm N := vecL1Norm_vecMul_le N x
      _ = matL1Norm N := by rw [vecL1Norm_eq_one_of_mem_stdSimplex hx, one_mul]
  have hlower : matL1Norm N ≤ (p : ℝ) * B * vecL1Norm (x ᵥ* N) := by
    rcases hx with ⟨tx, rfl⟩
    have hvec : vecL1Norm (tx.weights ᵥ* N) = ∑ i, tx.weights i * rowL1Norm N i := by
      rw [hN_nn.vecL1Norm_vecMul tx.weights_nonneg]
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hN_nn.rowL1Norm_eq, Finset.mul_sum]
    rw [hvec, Finset.mul_sum]
    calc matL1Norm N
        = (∑ i, tx.weights i) * matL1Norm N := by rw [tx.total_of_fintype, one_mul]
      _ = ∑ i, tx.weights i * matL1Norm N := Finset.sum_mul _ _ _
      _ ≤ ∑ i, tx.weights i * ((p : ℝ) * B * rowL1Norm N i) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hmat_le i) (tx.weights_nonneg i)
      _ = ∑ i, (p : ℝ) * B * (tx.weights i * rowL1Norm N i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
  have hx_ne : x ≠ 0 := by
    rcases hx with ⟨tx, rfl⟩
    intro h0
    have hsum : ∑ i, tx.weights i = 0 := Finset.sum_eq_zero fun i _ ↦ congrFun h0 i
    linarith [tx.total_of_fintype]
  have hx_nn : ∀ i, 0 ≤ x i := by rcases hx with ⟨tx, rfl⟩; exact tx.weights_nonneg
  have hxn : 0 < vecL1Norm (x ᵥ* N) := hN_allow.vecL1Norm_vecMul_pos hx_nn hx_ne
  have hNn : 0 < matL1Norm N := hN_allow.matL1Norm_pos
  have hpB : 0 < (p : ℝ) * B := mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne p))) hBpos
  constructor
  · have h := Real.log_le_log hNn hlower
    rw [Real.log_mul hpB.ne' hxn.ne'] at h
    linarith
  · linarith [Real.log_le_log hxn hupper]

variable {E : Type*} [MeasurableSpace E]

omit [NeZero p] in
theorem delta_le_one_of_isUniformlyBounded {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) : δ ≤ 1 :=
  (isUniformlyBoundedPosMatrixLaw_iff.1 hH3).2.1

theorem integrable_sq_abs_log_matScaleNorm {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) :
    Integrable (fun e ↦ |Real.log (matScaleNorm (mat e))| ^ 2) ν := by
  obtain ⟨hδ, hint⟩ := hasPosMatrixLogMoment_iff.1 hH1
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hint) ?_ ?_
  · exact ((continuous_abs.measurable.comp
      ((measurable_matScaleNorm.comp hmat).log)).pow_const 2).aestronglyMeasurable
  · filter_upwards with e
    set u := |Real.log (matScaleNorm (mat e))|
    have hu : 0 ≤ u := abs_nonneg _
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
    by_cases h1 : u ≤ 1
    · have : u ^ 2 ≤ 1 := by nlinarith
      linarith [Real.rpow_nonneg hu (2 + δ)]
    · push Not at h1
      have hle : u ^ (2 : ℝ) ≤ u ^ (2 + δ) :=
        Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      rw [Real.rpow_two] at hle
      linarith

theorem integrable_abs_log_matScaleNorm {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) :
    Integrable (fun e ↦ |Real.log (matScaleNorm (mat e))|) ν := by
  refine Integrable.mono'
    ((integrable_const (1 : ℝ)).add (integrable_sq_abs_log_matScaleNorm hmat hH1)) ?_ ?_
  · exact (continuous_abs.measurable.comp
      ((measurable_matScaleNorm.comp hmat).log)).aestronglyMeasurable
  · filter_upwards with e
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_abs]
    nlinarith [sq_nonneg (|Real.log (matScaleNorm (mat e))| - 1)]

theorem integrable_sq_posMatrixCocycle {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {x : Fin p → ℝ} (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    Integrable (fun e ↦ (posMatrixCocycle x (mat e)) ^ 2) ν := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hdom : Integrable
      (fun e ↦ 2 * (Real.log δ⁻¹) ^ 2 + 2 * |Real.log (matScaleNorm (mat e))| ^ 2) ν :=
    (integrable_const _).add ((integrable_sq_abs_log_matScaleNorm hmat hH1).const_mul 2)
  have hmeas : Measurable (fun e ↦ (posMatrixCocycle x (mat e)) ^ 2) :=
    (measurable_posMatrixCocycle.comp (measurable_const.prodMk hmat)).pow_const 2
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable ?_
  filter_upwards [hae] with e he
  have hbd := abs_posMatrixCocycle_le_log_add_log_matScaleNorm he hx
  have hlog_nn : 0 ≤ Real.log (matScaleNorm (mat e)) :=
    Real.log_nonneg (one_le_matScaleNorm he.isAllowableMatrix)
  rw [← abs_of_nonneg hlog_nn] at hbd
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : (posMatrixCocycle x (mat e)) ^ 2 ≤
      (Real.log δ⁻¹ + |Real.log (matScaleNorm (mat e))|) ^ 2 := by
    rw [← sq_abs (posMatrixCocycle x (mat e))]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  nlinarith [sq_nonneg (Real.log δ⁻¹ - |Real.log (matScaleNorm (mat e))|)]

theorem integrable_posMatrixCocycle {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {x : Fin p → ℝ} (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ))) :
    Integrable (fun e ↦ posMatrixCocycle x (mat e)) ν := by
  refine Integrable.mono'
    ((integrable_const (1 : ℝ)).add (integrable_sq_posMatrixCocycle hmat hH1 hH3 hx)) ?_ ?_
  · exact (measurable_posMatrixCocycle.comp (measurable_const.prodMk hmat)).aestronglyMeasurable
  · filter_upwards with e
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|posMatrixCocycle x (mat e)| - 1), sq_abs (posMatrixCocycle x (mat e))]

omit [NeZero p] in
theorem iidSeqMeasure_ae_bounded {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) :
    ∀ᵐ e ∂(iidSeqMeasure ν), ∀ k : ℕ, IsBoundedPositiveMatrix δ⁻¹ (mat (e k)) := by
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  rw [ae_all_iff]
  intro k
  have hmap : (iidSeqMeasure ν).map (fun e : ℕ → E ↦ e k) = ν := by
    rw [iidSeqMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
  have hae' : ∀ᵐ y ∂((iidSeqMeasure ν).map (fun e : ℕ → E ↦ e k)),
      IsBoundedPositiveMatrix δ⁻¹ (mat y) := by rwa [hmap]
  exact ae_of_ae_map (measurable_pi_apply k).aemeasurable hae'

omit [NeZero p] [MeasurableSpace E] in
theorem posMatrixWalk_zero_eq_sum_cocycle {mat : E → Matrix (Fin p) (Fin p) ℝ}
    {x : Fin p → ℝ} (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (e : ℕ → E) {n : ℕ} (hAllow : ∀ k < n, IsAllowableMatrix (mat (e k))) :
    posMatrixWalk mat x 0 n e =
      ∑ k ∈ Finset.range n, posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k)) := by
  induction n with
  | zero =>
    simp [posMatrixWalk_def, matProdRange_self, vecL1Norm_eq_one_of_mem_stdSimplex hx]
  | succ n ih =>
    have hAllow_lt : ∀ k < n, IsAllowableMatrix (mat (e k)) :=
      fun k hk ↦ hAllow k (Nat.lt_succ_of_lt hk)
    have hMprod : IsAllowableMatrix (matProdRange (fun k ↦ mat (e k)) 0 n) :=
      matProdRange_isAllowableMatrix fun k _ hk ↦ hAllow_lt k hk
    have hMn : IsAllowableMatrix (mat (e n)) := hAllow n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ, ← ih hAllow_lt, posMatrixWalk_def, posMatrixWalk_def,
      matProdRange_succ_right _ (Nat.zero_le n), zero_add, zero_add]
    have hmul := posMatrixCocycle_mul hx hMprod hMn
    simp only [posMatrixCocycle_def, posMatrixProjChain_def] at hmul ⊢
    linarith

private theorem sq_sum_range_le_mul_sum_sq (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) ^ 2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, (f k) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
    set S := ∑ k ∈ Finset.range n, f k
    set Q := ∑ k ∈ Finset.range n, (f k) ^ 2
    have hcross : 2 * S * f n ≤ Q + (n : ℝ) * (f n) ^ 2 := by
      have h1 : 2 * S * f n = ∑ k ∈ Finset.range n, 2 * f k * f n := by
        dsimp only [S]
        rw [Finset.mul_sum, Finset.sum_mul]
      have h2 : Q + (n : ℝ) * (f n) ^ 2 = ∑ k ∈ Finset.range n, ((f k) ^ 2 + (f n) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [h1, h2]
      exact Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (f k - f n)]
    nlinarith [sq_nonneg (f n)]

theorem integrable_sq_posMatrixWalk_zero_of_H1_H3 {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {x : Fin p → ℝ} (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (n : ℕ) :
    Integrable (fun e ↦ (posMatrixWalk mat x 0 n e) ^ 2) (iidSeqMeasure ν) := by
  let b : E → ℝ := fun y ↦ 2 * (Real.log δ⁻¹) ^ 2 + 2 * |Real.log (matScaleNorm (mat y))| ^ 2
  have hb_int : Integrable b ν :=
    (integrable_const _).add ((integrable_sq_abs_log_matScaleNorm hmat hH1).const_mul 2)
  have hb_meas : Measurable b :=
    measurable_const.add (measurable_const.mul
      ((continuous_abs.measurable.comp ((measurable_matScaleNorm.comp hmat).log)).pow_const 2))
  have hterm_int : ∀ k : ℕ, Integrable (fun e : ℕ → E ↦ b (e k)) (iidSeqMeasure ν) := fun k ↦ by
    have hmap : (iidSeqMeasure ν).map (fun e : ℕ → E ↦ e k) = ν := by
      rw [iidSeqMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) k
    exact (integrable_map_measure hb_meas.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).1 (by rwa [hmap])
  have hsum_int : ∀ m : ℕ,
      Integrable (fun e : ℕ → E ↦ ∑ k ∈ Finset.range m, b (e k)) (iidSeqMeasure ν) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      exact ih.add (hterm_int m)
  have hdom : Integrable (fun e : ℕ → E ↦ (n : ℝ) * ∑ k ∈ Finset.range n, b (e k))
      (iidSeqMeasure ν) := (hsum_int n).const_mul (n : ℝ)
  refine Integrable.mono' hdom
    ((measurable_posMatrixWalk hmat x 0 n).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [iidSeqMeasure_ae_bounded hH3] with e he
  have hAllow : ∀ k < n, IsAllowableMatrix (mat (e k)) := fun k _ ↦ (he k).isAllowableMatrix
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), posMatrixWalk_zero_eq_sum_cocycle hx e hAllow]
  have hcs := sq_sum_range_le_mul_sum_sq
    (fun k ↦ posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k))) n
  refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Nat.cast_nonneg n))
  have hXk : posMatrixProjChain mat x k e ∈
      Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)) := by
    rw [posMatrixProjChain_def]
    exact projActRight_mem_stdSimplex hx
      (matProdRange_isAllowableMatrix fun j _ _ ↦ (he j).isAllowableMatrix)
  have hbd := abs_posMatrixCocycle_le_log_add_log_matScaleNorm (he k) hXk
  have hlog_nn : 0 ≤ Real.log (matScaleNorm (mat (e k))) :=
    Real.log_nonneg (one_le_matScaleNorm (he k).isAllowableMatrix)
  rw [← abs_of_nonneg hlog_nn] at hbd
  have hsq : (posMatrixCocycle (posMatrixProjChain mat x k e) (mat (e k))) ^ 2 ≤
      (Real.log δ⁻¹ + |Real.log (matScaleNorm (mat (e k)))|) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  dsimp only [b]
  nlinarith [sq_nonneg (Real.log δ⁻¹ - |Real.log (matScaleNorm (mat (e k)))|)]

theorem integrable_posMatrixWalk_zero_of_H1_H3 {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ)
    {x : Fin p → ℝ} (hx : x ∈ Set.range (fun t : StdSimplex ℝ (Fin p) ↦ (t.weights : Fin p → ℝ)))
    (n : ℕ) :
    Integrable (posMatrixWalk mat x 0 n) (iidSeqMeasure ν) := by
  refine Integrable.mono'
    ((integrable_const (1 : ℝ)).add (integrable_sq_posMatrixWalk_zero_of_H1_H3 hmat hH1 hH3 hx n))
    (measurable_posMatrixWalk hmat x 0 n).aestronglyMeasurable ?_
  filter_upwards with e
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|posMatrixWalk mat x 0 n e| - 1), sq_abs (posMatrixWalk mat x 0 n e)]

/-! #### Finite-prefix product-measure identities for `iidSeqMeasure` -/

/-- Finite-prefix matrix product $\prod_{k=0}^{n-1} \mathrm{mat}(u_k)$ indexed by `Fin n`,
used to express finite-horizon i.i.d. expectations over `Measure.pi`. -/
def matProdFin (mat : E → Matrix (Fin p) (Fin p) ℝ) {n : ℕ} (u : Fin n → E) :
    Matrix (Fin p) (Fin p) ℝ :=
  matProdRange (fun k ↦ if h : k < n then mat (u ⟨k, h⟩) else 1) 0 n

omit [NeZero p] [MeasurableSpace E] in
theorem matProdFin_eq_matProdRange (mat : E → Matrix (Fin p) (Fin p) ℝ) (n : ℕ)
    (e : ℕ → E) :
    matProdFin mat (fun i : Fin n ↦ e i) = matProdRange (fun k ↦ mat (e k)) 0 n := by
  unfold matProdFin
  suffices ∀ m ≤ n,
      matProdRange (fun k ↦ if h : k < n then mat (e k) else 1) 0 m =
        matProdRange (fun k ↦ mat (e k)) 0 m from this n le_rfl
  intro m hm
  induction m with
  | zero => simp [matProdRange_self]
  | succ m ih =>
    rw [matProdRange_succ_right _ (Nat.zero_le m), matProdRange_succ_right _ (Nat.zero_le m),
      ih (Nat.le_of_succ_le hm), dite_eq_left (Nat.lt_of_succ_le hm)]

omit [NeZero p] in
theorem measurable_matProdFin {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat)
    (n : ℕ) : Measurable (matProdFin mat (n := n)) := by
  unfold matProdFin
  refine (measurable_matProdRange (p := p) 0 n).comp ?_
  refine Measurable.of_eval fun k ↦ ?_
  by_cases h : k < n
  · simp only [dite_eq_left h]; exact hmat.comp (measurable_pi_apply (⟨k, h⟩ : Fin n))
  · simp only [dite_eq_right h]; exact measurable_const

theorem iidSeqMeasure_map_prefix (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (iidSeqMeasure ν).map (fun (e : ℕ → E) (i : Fin n) ↦ e i) =
      Measure.infinitePi (fun _ : Fin n ↦ ν) := by
  rw [iidSeqMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective

theorem iidSeqMeasure_map_shiftPrefix (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (iidSeqMeasure ν).map (fun (e : ℕ → E) (i : Fin n) ↦ e (i + 1)) =
      Measure.infinitePi (fun _ : Fin n ↦ ν) := by
  rw [iidSeqMeasure_def]
  exact Measure.map_infinitePi_infinitePi_of_inj fun a b h ↦ Fin.ext (Nat.succ.inj h)

theorem iidSeqMeasure_map_revPrefix (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (iidSeqMeasure ν).map (fun (e : ℕ → E) (i : Fin n) ↦ e (n - 1 - i)) =
      Measure.infinitePi (fun _ : Fin n ↦ ν) := by
  rw [iidSeqMeasure_def]
  refine Measure.map_infinitePi_infinitePi_of_inj fun a b h ↦ Fin.ext ?_
  omega

theorem iidSeqMeasure_map_prefix_snoc (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (iidSeqMeasure ν).map (fun e : ℕ → E ↦ (fun i : Fin n ↦ e i, e n)) =
      (Measure.infinitePi (fun _ : Fin n ↦ ν)).prod ν := by
  have hI : iIndepFun (fun (k : ℕ) (e : ℕ → E) ↦ e k) (iidSeqMeasure ν) := by
    rw [iidSeqMeasure_def]; exact iIndepFun_infinitePi (X := fun _ y ↦ y) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) :=
    Finset.disjoint_singleton_right.2 Finset.notMem_range_self
  have hind := hI.indepFun_finset (Finset.range n) {n} hdisj (fun k ↦ measurable_pi_apply k)
  let π₁ : (Finset.range n → E) → (Fin n → E) := fun f i ↦ f ⟨i, Finset.mem_range.2 i.2⟩
  let π₂ : (({n} : Finset ℕ) → E) → E := fun f ↦ f ⟨n, Finset.mem_singleton_self n⟩
  have hπ₁ : Measurable π₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hπ₂ : Measurable π₂ := measurable_pi_apply _
  have hind' : IndepFun (fun (e : ℕ → E) (i : Fin n) ↦ e i) (fun e : ℕ → E ↦ e n)
      (iidSeqMeasure ν) := hind.comp hπ₁ hπ₂
  have hm1 : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  rw [hind'.map_prod_eq_prod_map_map hm1.aemeasurable (measurable_pi_apply n).aemeasurable,
    iidSeqMeasure_map_prefix ν n, iidSeqMeasure_def, Measure.infinitePi_map_eval]

theorem iidSeqMeasure_map_head_shiftPrefix (ν : Measure E) [IsProbabilityMeasure ν]
    (n : ℕ) :
    (iidSeqMeasure ν).map (fun e : ℕ → E ↦ (e 0, fun i : Fin n ↦ e (i + 1))) =
      ν.prod (Measure.infinitePi (fun _ : Fin n ↦ ν)) := by
  have hI : iIndepFun (fun (k : ℕ) (e : ℕ → E) ↦ e k) (iidSeqMeasure ν) := by
    rw [iidSeqMeasure_def]; exact iIndepFun_infinitePi (X := fun _ y ↦ y) (fun _ ↦ measurable_id)
  let T : Finset ℕ := (Finset.range n).image (· + 1)
  have hdisj : Disjoint ({0} : Finset ℕ) T := by
    rw [Finset.disjoint_singleton_left]
    simp [T]
  have hind := hI.indepFun_finset {0} T hdisj (fun k ↦ measurable_pi_apply k)
  let π₁ : (({0} : Finset ℕ) → E) → E := fun f ↦ f ⟨0, Finset.mem_singleton_self 0⟩
  let π₂ : (T → E) → (Fin n → E) := fun f i ↦
    f ⟨i + 1, Finset.mem_image.2 ⟨i, Finset.mem_range.2 i.2, rfl⟩⟩
  have hπ₁ : Measurable π₁ := measurable_pi_apply _
  have hπ₂ : Measurable π₂ := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hind' : IndepFun (fun e : ℕ → E ↦ e 0) (fun (e : ℕ → E) (i : Fin n) ↦ e (i + 1))
      (iidSeqMeasure ν) := hind.comp hπ₁ hπ₂
  have hm2 : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e (i + 1)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply ((i : ℕ) + 1)
  rw [hind'.map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable hm2.aemeasurable,
    iidSeqMeasure_map_shiftPrefix ν n, iidSeqMeasure_def, Measure.infinitePi_map_eval]

theorem hilbertProjDist_def {x y : Fin p → ℝ} :
    hilbertProjDist x y =
      Real.log (Finset.sup' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i)) -
        Real.log (Finset.inf' Finset.univ Finset.univ_nonempty (fun i ↦ x i / y i)) := by rfl

omit [NeZero p] [MeasurableSpace E] in
theorem matProdFin_isAllowableMatrix {mat : E → Matrix (Fin p) (Fin p) ℝ} {n : ℕ}
    {u : Fin n → E} (hAllow : ∀ i : Fin n, IsAllowableMatrix (mat (u i))) :
    IsAllowableMatrix (matProdFin mat u) := by
  unfold matProdFin
  refine matProdRange_isAllowableMatrix fun k _ hk ↦ ?_
  simp only [dite_eq_left hk]
  exact hAllow ⟨k, hk⟩

omit [NeZero p] [MeasurableSpace E] in
theorem matProdFin_transpose_rev (mat : E → Matrix (Fin p) (Fin p) ℝ) (n : ℕ) (e : ℕ → E) :
    matProdRange (fun k ↦ (mat (e k))ᵀ) 0 n =
      (matProdFin mat (fun i : Fin n ↦ e (n - 1 - i)))ᵀ := by
  have hrev : ∀ m : ℕ,
      matProdRange (fun k ↦ (mat (e k))ᵀ) 0 m =
        (matProdRange (fun k ↦ mat (e (m - 1 - k))) 0 m)ᵀ := by
    intro m
    induction m with
    | zero => simp [matProdRange_self]
    | succ m ih =>
      rw [matProdRange_succ_right _ (Nat.zero_le m), ih, matProdRange_succ_left,
        Matrix.transpose_mul]
      congr 1
      have hfun : (fun k ↦ mat (e (m - 1 - k))) = fun k ↦ mat (e (m + 1 - 1 - (k + 1))) := by
        funext k; congr 2; omega
      rw [hfun]
  rw [hrev n]
  congr 1
  unfold matProdFin
  suffices ∀ m ≤ n,
      matProdRange (fun k ↦ mat (e (n - 1 - k))) 0 m =
        matProdRange (fun k ↦ if h : k < n then mat (e (n - 1 - k)) else 1) 0 m from
    this n le_rfl
  intro m hm
  induction m with
  | zero => simp [matProdRange_self]
  | succ m ih =>
    rw [matProdRange_succ_right _ (Nat.zero_le m), matProdRange_succ_right _ (Nat.zero_le m),
      ih (Nat.le_of_succ_le hm), dite_eq_left (Nat.lt_of_succ_le hm)]

end PoissonEquation

/-! ### 4. Transpose Invariance of (H1), (H3), and (H4) -/

section TransposeInvariance

variable {p : ℕ} [NeZero p] {E : Type*} [MeasurableSpace E]

omit [NeZero p] in
/-- Transpose invariance of the uniformly bounded positive cone condition (H3). -/
theorem isUniformlyBoundedPosMatrixLaw_transpose {ν : Measure E}
    {mat : E → Matrix (Fin p) (Fin p) ℝ} {δ : ℝ}
    (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) :
    IsUniformlyBoundedPosMatrixLaw ν (fun y ↦ (mat y)ᵀ) δ := by
  obtain ⟨hδ, hδ1, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  exact isUniformlyBoundedPosMatrixLaw_iff.2 ⟨hδ, hδ1, hae.mono fun _ h ↦ h.transpose⟩

/-- Transpose invariance of the $(2 + \delta)$-log-moment condition (H1) under (H3). -/
theorem hasPosMatrixLogMoment_transpose {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat) {δ : ℝ}
    (hH1 : HasPosMatrixLogMoment ν mat δ) (hH3 : IsUniformlyBoundedPosMatrixLaw ν mat δ) :
    HasPosMatrixLogMoment ν (fun y ↦ (mat y)ᵀ) δ := by
  obtain ⟨hδ, hint⟩ := hasPosMatrixLogMoment_iff.1 hH1
  obtain ⟨_, _, hae⟩ := isUniformlyBoundedPosMatrixLaw_iff.1 hH3
  have hmeas_t : Measurable (fun y ↦ (mat y)ᵀ) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hmat)
  have hdom : Integrable
      (fun y ↦ (2 : ℝ) ^ (2 + δ) * (Real.log δ⁻¹) ^ (2 + δ) +
        (2 : ℝ) ^ (2 + δ) * |Real.log (matScaleNorm (mat y))| ^ (2 + δ)) ν :=
    (integrable_const _).add (hint.const_mul _)
  have hmeas_rhs : Measurable (fun y ↦ |Real.log (matScaleNorm (mat y)ᵀ)| ^ (2 + δ)) :=
    (continuous_abs.measurable.comp ((measurable_matScaleNorm.comp hmeas_t).log)).pow_const _
  refine hasPosMatrixLogMoment_iff.2 ⟨hδ, Integrable.mono' hdom hmeas_rhs.aestronglyMeasurable ?_⟩
  filter_upwards [hae] with y hy
  obtain ⟨hB1, _, _⟩ := isBoundedPositiveMatrix_iff.1 hy
  have hBpos : 0 < δ⁻¹ := lt_of_lt_of_le zero_lt_one hB1
  have hbd := matScaleNorm_transpose_bounds hy
  have hposM : 0 < matScaleNorm (mat y) := matScaleNorm_pos hy.isAllowableMatrix
  have hposMt : 0 < matScaleNorm (mat y)ᵀ := matScaleNorm_pos hy.transpose.isAllowableMatrix
  have hlogM_nn : 0 ≤ Real.log (matScaleNorm (mat y)) :=
    Real.log_nonneg (one_le_matScaleNorm hy.isAllowableMatrix)
  have hlogMt_nn : 0 ≤ Real.log (matScaleNorm (mat y)ᵀ) :=
    Real.log_nonneg (one_le_matScaleNorm hy.transpose.isAllowableMatrix)
  have hlog_le : |Real.log (matScaleNorm (mat y)ᵀ)| ≤
      Real.log δ⁻¹ + |Real.log (matScaleNorm (mat y))| := by
    rw [abs_of_nonneg hlogMt_nn, abs_of_nonneg hlogM_nn]
    have h1 := Real.log_le_log hposMt hbd.2
    rw [Real.log_mul hBpos.ne' hposM.ne'] at h1
    exact h1
  set a := Real.log δ⁻¹
  set b := |Real.log (matScaleNorm (mat y))|
  have ha : 0 ≤ a := Real.log_nonneg hB1
  have hb : 0 ≤ b := abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have h1 : |Real.log (matScaleNorm (mat y)ᵀ)| ^ (2 + δ) ≤ (a + b) ^ (2 + δ) :=
    Real.rpow_le_rpow (abs_nonneg _) hlog_le (by linarith)
  have h2 : (a + b) ^ (2 + δ) ≤ (2 * max a b) ^ (2 + δ) :=
    Real.rpow_le_rpow (by linarith)
      (by linarith [le_max_left a b, le_max_right a b]) (by linarith)
  have h3 : (2 * max a b) ^ (2 + δ) = (2 : ℝ) ^ (2 + δ) * (max a b) ^ (2 + δ) :=
    Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))
  have h4 : (max a b) ^ (2 + δ) ≤ a ^ (2 + δ) + b ^ (2 + δ) := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha (2 + δ)]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb (2 + δ)]
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 + δ)]

omit [NeZero p] in
/-- Transpose invariance of criticality (H4). -/
theorem isCriticalPosMatrixLaw_transpose {ν : Measure E} [IsProbabilityMeasure ν]
    {mat : E → Matrix (Fin p) (Fin p) ℝ} (hmat : Measurable mat)
    (hH4 : IsCriticalPosMatrixLaw ν mat) :
    IsCriticalPosMatrixLaw ν (fun y ↦ (mat y)ᵀ) := by
  have hL1t : ∀ M : Matrix (Fin p) (Fin p) ℝ, matL1Norm Mᵀ = matL1Norm M := fun M ↦ by
    rw [matL1Norm_def, matL1Norm_def, Finset.sum_comm]; rfl
  have hEq : ∀ n : ℕ,
      (∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ (mat (e k))ᵀ) 0 n)) ∂(iidSeqMeasure ν)) =
        ∫ e, Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n)) ∂(iidSeqMeasure ν) := by
    intro n
    have h1 : (fun e : ℕ → E ↦ Real.log (matL1Norm (matProdRange (fun k ↦ (mat (e k))ᵀ) 0 n))) =
        fun e ↦ Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e (n - 1 - i)))) := by
      ext e; rw [matProdFin_transpose_rev, hL1t]
    have h2 : (fun e : ℕ → E ↦ Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) =
        fun e ↦ Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e i))) := by
      ext e; rw [matProdFin_eq_matProdRange]
    have hm_out : Measurable (fun u : Fin n → E ↦ Real.log (matL1Norm (matProdFin mat u))) :=
      (measurable_matL1Norm.comp (measurable_matProdFin hmat n)).log
    have hm_rev : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e (n - 1 - i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hm_pre : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e i) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    rw [h1, h2]
    have hLHS : (∫ e, Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e (n - 1 - i))))
        ∂(iidSeqMeasure ν)) =
        ∫ u, Real.log (matL1Norm (matProdFin mat u)) ∂(Measure.infinitePi (fun _ : Fin n ↦ ν)) := by
      rw [← iidSeqMeasure_map_revPrefix ν n,
        integral_map hm_rev.aemeasurable hm_out.aestronglyMeasurable]
    have hRHS : (∫ e, Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e i)))
        ∂(iidSeqMeasure ν)) =
        ∫ u, Real.log (matL1Norm (matProdFin mat u)) ∂(Measure.infinitePi (fun _ : Fin n ↦ ν)) := by
      rw [← iidSeqMeasure_map_prefix ν n,
        integral_map hm_pre.aemeasurable hm_out.aestronglyMeasurable]
    rw [hLHS, hRHS]
  rw [isCriticalPosMatrixLaw_iff] at hH4 ⊢
  refine ⟨fun n ↦ ?_, ?_⟩
  · have h1 := hH4.1 n
    have h_eq1 : (fun e : ℕ → E ↦ Real.log (matL1Norm (matProdRange (fun k ↦ (mat (e k))ᵀ) 0 n))) =
        fun e ↦ Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e (n - 1 - i)))) := by
      ext e; rw [matProdFin_transpose_rev, hL1t]
    have h_eq2 : (fun e : ℕ → E ↦ Real.log (matL1Norm (matProdRange (fun k ↦ mat (e k)) 0 n))) =
        fun e ↦ Real.log (matL1Norm (matProdFin mat (fun i : Fin n ↦ e i))) := by
      ext e; rw [matProdFin_eq_matProdRange]
    have hm_out : Measurable (fun u : Fin n → E ↦ Real.log (matL1Norm (matProdFin mat u))) :=
      (measurable_matL1Norm.comp (measurable_matProdFin hmat n)).log
    have hm_rev : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e (n - 1 - i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hm_pre : Measurable (fun (e : ℕ → E) (i : Fin n) ↦ e i) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    rw [h_eq2] at h1
    have hfin : Integrable (fun u : Fin n → E ↦ Real.log (matL1Norm (matProdFin mat u)))
        (Measure.infinitePi (fun _ : Fin n ↦ ν)) := by
      rw [← iidSeqMeasure_map_prefix ν n]
      exact (integrable_map_measure hm_out.aestronglyMeasurable hm_pre.aemeasurable).2 h1
    rw [h_eq1]
    exact (integrable_map_measure hm_out.aestronglyMeasurable hm_rev.aemeasurable).1
      (by rwa [iidSeqMeasure_map_revPrefix ν n])
  · simpa only [hEq] using hH4.2

end TransposeInvariance

end PaperLib.ProbabilityTheory
