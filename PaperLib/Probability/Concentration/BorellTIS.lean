module

public import PaperLib.Probability.LogSobolev.Gaussian
public import PaperLib.Probability.RandomMatrix.GaussianComparison

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Borell–TIS Gaussian Concentration and Drift-Shifted Sudakov–Fernique Comparison

Borell–Tsirelson–Ibragimov–Sudakov (Borell–TIS) concentration inequalities for suprema of
not-necessarily-centered Gaussian processes over finite and compact topological index sets,
together with Sudakov–Fernique Gaussian comparison with deterministic mean drifts over finite
and compact metric index sets:

- `ProbabilityTheory.affineGaussianProcess`, `ProbabilityTheory.finiteGaussianSup`,
  `ProbabilityTheory.compactGaussianSup`: linear Gaussian processes `∑ a, A i a * g a + m i`
  and their finite and compact suprema, with Lipschitz estimates in the Euclidean `ℓ²` metric.
- `ProbabilityTheory.integral_finiteGaussianSup_le_of_sq_sub_le` and
  `ProbabilityTheory.integral_compactGaussianSup_le_of_sq_sub_le`: Sudakov–Fernique comparison
  `𝔼[sup_i (X_i + m_i)] ≤ 𝔼[sup_i (Y_i + m_i)]` under increment dominance
  `𝔼[(X_i - X_j)²] ≤ 𝔼[(Y_i - Y_j)²]` for finite and compact metric index sets.
- `ProbabilityTheory.measureReal_finiteGaussianSup_sub_integral_ge_le`,
  `ProbabilityTheory.measureReal_finiteGaussianSup_sub_integral_ge_le_eight`,
  `ProbabilityTheory.measureReal_compactGaussianSup_sub_integral_ge_le`, and
  `ProbabilityTheory.measureReal_compactGaussianSup_sub_integral_ge_le_eight`: Borell–TIS tail
  concentration `ℙ(sup_i X_i - 𝔼[sup_i X_i] ≥ t) ≤ exp(-t² / (2σ²)) ≤ exp(-t² / (8σ²))`
  for finite and compact topological index sets whenever `Var(X_i) ≤ σ²` for all `i`.
- `ProbabilityTheory.exists_borellTIS_witness_and_sharpness`: concrete witness illustrating
  the Borell–TIS hypotheses and failure of the tail bound when the variance bound is violated.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Linear Gaussian processes, suprema, and Euclidean Lipschitz estimates -/

section ProcessDefs

/-- Linear Gaussian process `(A, m)` evaluated at index `i` and standard Gaussian vector `g`:
`X_i(g) = ∑ a, A i a * g a + m i`. -/
def affineGaussianProcess {ι κ : Type*} [Fintype κ] (A : ι → κ → ℝ) (m : ι → ℝ)
    (i : ι) (g : κ → ℝ) : ℝ :=
  (∑ a : κ, A i a * g a) + m i

/-- Definitional unfolding of `affineGaussianProcess`. -/
theorem affineGaussianProcess_def {ι κ : Type*} [Fintype κ] (A : ι → κ → ℝ) (m : ι → ℝ)
    (i : ι) (g : κ → ℝ) :
    affineGaussianProcess A m i g = (∑ a : κ, A i a * g a) + m i := by rfl

/-- Evaluation of `affineGaussianProcess`. -/
@[simp, grind =] theorem affineGaussianProcess_apply {ι κ : Type*} [Fintype κ]
    (A : ι → κ → ℝ) (m : ι → ℝ) (i : ι) (g : κ → ℝ) :
    affineGaussianProcess A m i g = (∑ a : κ, A i a * g a) + m i := by rfl

/-- Finite supremum `sup_{i ∈ ι} X_i(g)` of a linear Gaussian process over a nonempty finite
index set `ι`. -/
def finiteGaussianSup {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (m : ι → ℝ) (g : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ affineGaussianProcess A m i g

/-- Definitional unfolding of `finiteGaussianSup`. -/
theorem finiteGaussianSup_def {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (m : ι → ℝ) (g : κ → ℝ) :
    finiteGaussianSup A m g =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ affineGaussianProcess A m i g := by rfl

/-- Pointwise evaluation of `finiteGaussianSup`. -/
@[simp, grind =] theorem finiteGaussianSup_apply {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] (A : ι → κ → ℝ) (m : ι → ℝ) (g : κ → ℝ) :
    finiteGaussianSup A m g =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ affineGaussianProcess A m i g := by rfl

/-- Compact supremum `sup_{k ∈ K} X_k(g)` of a continuous linear Gaussian process over a
nonempty compact topological space `K`. -/
def compactGaussianSup {K κ : Type*} [Fintype κ] (A : K → κ → ℝ) (m : K → ℝ)
    (g : κ → ℝ) : ℝ :=
  sSup (Set.range fun k : K ↦ affineGaussianProcess A m k g)

/-- Definitional unfolding of `compactGaussianSup`. -/
theorem compactGaussianSup_def {K κ : Type*} [Fintype κ] (A : K → κ → ℝ) (m : K → ℝ)
    (g : κ → ℝ) :
    compactGaussianSup A m g =
      sSup (Set.range fun k : K ↦ affineGaussianProcess A m k g) := by rfl

/-- Each coordinate `g ↦ affineGaussianProcess A m i g.ofLp` is `σ`-Lipschitz on
`EuclideanSpace ℝ κ` whenever `∑ a, A i a ^ 2 ≤ σ ^ 2`. -/
theorem lipschitzWith_affineGaussianProcess {ι κ : Type*} [Fintype κ]
    (A : ι → κ → ℝ) (m : ι → ℝ) {σ : ℝ≥0} (i : ι)
    (hvar : ∑ a : κ, A i a ^ 2 ≤ (σ : ℝ) ^ 2) :
    LipschitzWith σ (fun x : EuclideanSpace ℝ κ ↦ affineGaussianProcess A m i x.ofLp) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, affineGaussianProcess_apply, affineGaussianProcess_apply,
    add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun a ↦ A i a) (fun a ↦ x.ofLp a - y.ofLp a)
  have hdist : ∑ a : κ, (x.ofLp a - y.ofLp a) ^ 2 = dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Real.dist_eq, sq_abs]
  rw [hdist] at hcs
  refine le_of_sq_le_sq ?_ (mul_nonneg σ.coe_nonneg dist_nonneg)
  rw [sq_abs, mul_pow]
  exact hcs.trans (mul_le_mul_of_nonneg_right hvar (sq_nonneg _))

private lemma lipschitzWith_sup {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {f g : E → ℝ}
    (hf : LipschitzWith K f) (hg : LipschitzWith K g) :
    LipschitzWith K (fun x ↦ f x ⊔ g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq]
  exact (abs_max_sub_max_le_max (f x) (g x) (f y) (g y)).trans <| max_le
    (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
    (by simpa [Real.dist_eq] using hg.dist_le_mul x y)

private lemma lipschitzWith_finset_sup' {α E : Type*} [PseudoMetricSpace E]
    (s : Finset α) (hs : s.Nonempty) {K : ℝ≥0} {f : α → E → ℝ}
    (hf : ∀ a ∈ s, LipschitzWith K (f a)) :
    LipschitzWith K (fun x ↦ s.sup' hs fun a ↦ f a x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact lipschitzWith_sup (hf a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- `finiteGaussianSup A m` is `σ`-Lipschitz on `EuclideanSpace ℝ κ` whenever
`∀ i, ∑ a, A i a ^ 2 ≤ σ ^ 2`. -/
theorem lipschitzWith_finiteGaussianSup {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (m : ι → ℝ) {σ : ℝ≥0}
    (hvar : ∀ i : ι, ∑ a : κ, A i a ^ 2 ≤ (σ : ℝ) ^ 2) :
    LipschitzWith σ (fun x : EuclideanSpace ℝ κ ↦ finiteGaussianSup A m x.ofLp) :=
  lipschitzWith_finset_sup' Finset.univ Finset.univ_nonempty fun i _ ↦
    lipschitzWith_affineGaussianProcess A m i (hvar i)

section CompactAttain

variable {K κ : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] [Fintype κ]

omit [CompactSpace K] [Nonempty K] in
private lemma continuous_affineGaussianProcess_index {A : K → κ → ℝ} {m : K → ℝ}
    (hA : Continuous A) (hm : Continuous m) (g : κ → ℝ) :
    Continuous fun k : K ↦ affineGaussianProcess A m k g := by
  simp_rw [affineGaussianProcess_apply]
  fun_prop

omit [Nonempty K] in
/-- For every `g` and `k`, `affineGaussianProcess A m k g ≤ compactGaussianSup A m g`. -/
theorem le_compactGaussianSup {A : K → κ → ℝ} {m : K → ℝ}
    (hA : Continuous A) (hm : Continuous m) (g : κ → ℝ) (k : K) :
    affineGaussianProcess A m k g ≤ compactGaussianSup A m g :=
  le_csSup (isCompact_range (continuous_affineGaussianProcess_index hA hm g)).bddAbove ⟨k, rfl⟩

/-- On a nonempty compact space `K`, the supremum `compactGaussianSup A m g` is attained. -/
theorem exists_eq_compactGaussianSup {A : K → κ → ℝ} {m : K → ℝ}
    (hA : Continuous A) (hm : Continuous m) (g : κ → ℝ) :
    ∃ k : K, affineGaussianProcess A m k g = compactGaussianSup A m g := by
  obtain ⟨k, _, hk⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_affineGaussianProcess_index hA hm g).continuousOn
  refine ⟨k, le_antisymm (le_compactGaussianSup hA hm g k) ?_⟩
  exact csSup_le ⟨affineGaussianProcess A m k g, ⟨k, rfl⟩⟩
    (Set.forall_mem_range.mpr fun j ↦ hk (Set.mem_univ j))

/-- `compactGaussianSup A m` is `σ`-Lipschitz on `EuclideanSpace ℝ κ` whenever
`∀ k, ∑ a, A k a ^ 2 ≤ σ ^ 2`. -/
theorem lipschitzWith_compactGaussianSup {A : K → κ → ℝ} {m : K → ℝ}
    (hA : Continuous A) (hm : Continuous m) {σ : ℝ≥0}
    (hvar : ∀ k : K, ∑ a : κ, A k a ^ 2 ≤ (σ : ℝ) ^ 2) :
    LipschitzWith σ (fun x : EuclideanSpace ℝ κ ↦ compactGaussianSup A m x.ofLp) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  obtain ⟨kx, hkx⟩ := exists_eq_compactGaussianSup hA hm x.ofLp
  obtain ⟨ky, hky⟩ := exists_eq_compactGaussianSup hA hm y.ofLp
  have h1 : compactGaussianSup A m x.ofLp - compactGaussianSup A m y.ofLp ≤
      σ * dist x y := by
    rw [← hkx]
    exact (sub_le_sub_left (le_compactGaussianSup hA hm y.ofLp kx) _).trans
      ((le_abs_self _).trans <| by
        simpa [Real.dist_eq] using
          (lipschitzWith_affineGaussianProcess A m kx (hvar kx)).dist_le_mul x y)
  have h2 : compactGaussianSup A m y.ofLp - compactGaussianSup A m x.ofLp ≤
      σ * dist x y := by
    rw [← hky]
    refine (sub_le_sub_left (le_compactGaussianSup hA hm x.ofLp ky) _).trans ?_
    refine (le_abs_self _).trans ?_
    rw [dist_comm x y]
    simpa [Real.dist_eq] using
      (lipschitzWith_affineGaussianProcess A m ky (hvar ky)).dist_le_mul y x
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, h1⟩

end CompactAttain

end ProcessDefs

/-! ### 2. Sudakov–Fernique comparison with deterministic drift -/

section SudakovFerniqueDrift

private def softmax {I : Type*} [Fintype I] (β : ℝ) (z : I → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ i : I, Real.exp (β * z i))

private def softmaxWeight {I : Type*} [Fintype I] (β : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  Real.exp (β * z i) / ∑ j : I, Real.exp (β * z j)

private lemma sum_exp_pos {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ) :
    0 < ∑ i : I, Real.exp (β * z i) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma softmaxWeight_nonneg {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i : I) : 0 ≤ softmaxWeight β z i := div_nonneg (Real.exp_pos _).le (sum_exp_pos β z).le

private lemma softmaxWeight_le_one {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i : I) : softmaxWeight β z i ≤ 1 :=
  (div_le_one (sum_exp_pos β z)).mpr (Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))

private lemma softmaxWeight_mul_le_one {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i k : I) : softmaxWeight β z i * softmaxWeight β z k ≤ 1 :=
  (mul_le_of_le_one_left (softmaxWeight_nonneg β z k) (softmaxWeight_le_one β z i)).trans
    (softmaxWeight_le_one β z k)

private lemma sum_softmaxWeight {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ) :
    ∑ i : I, softmaxWeight β z i = 1 := by
  simp only [softmaxWeight, ← Finset.sum_div]; exact div_self (sum_exp_pos β z).ne'

private lemma sup'_le_softmax {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (z : I → ℝ) : Finset.univ.sup' Finset.univ_nonempty z ≤ softmax β z := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hlog : β * z i₀ ≤ Real.log (∑ i : I, Real.exp (β * z i)) := by
    rw [← Real.log_exp (β * z i₀)]
    exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
  rw [hi₀, softmax, mul_comm β⁻¹]; exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

private lemma softmax_le_sup'_add {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (z : I → ℝ) :
    softmax β z ≤ Finset.univ.sup' Finset.univ_nonempty z + β⁻¹ * Real.log (Fintype.card I) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  have hsum : ∑ i : I, Real.exp (β * z i) ≤ (Fintype.card I : ℝ) * Real.exp (β * M) := by
    calc ∑ i : I, Real.exp (β * z i) ≤ ∑ _ : I, Real.exp (β * M) := Finset.sum_le_sum fun i _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' z (Finset.mem_univ i)) hβ.le)
      _ = (Fintype.card I : ℝ) * Real.exp (β * M) := by simp
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ i : I, Real.exp (β * z i)) ≤ Real.log (Fintype.card I) + β * M :=
    (Real.log_le_log (sum_exp_pos β z) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [softmax]
  calc β⁻¹ * Real.log (∑ i : I, Real.exp (β * z i)) ≤ β⁻¹ * (Real.log (Fintype.card I) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    _ = M + β⁻¹ * Real.log (Fintype.card I) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

private lemma hasDerivAt_softmax {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ softmax β fun i ↦ f i s)
      (∑ i : I, softmaxWeight β (fun j ↦ f j t) i * f' i) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : I, Real.exp (β * f i s))
      (∑ i : I, Real.exp (β * f i t) * (β * f' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (Real.hasDerivAt_exp _).comp t ((hf i).const_mul β)
  have hlog := (hsum.log (sum_exp_pos β (fun j ↦ f j t)).ne').const_mul β⁻¹
  have hval : β⁻¹ * ((∑ i : I, Real.exp (β * f i t) * (β * f' i)) /
        ∑ i : I, Real.exp (β * f i t)) =
      ∑ i : I, softmaxWeight β (fun j ↦ f j t) i * f' i := by
    simp only [softmaxWeight, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have hβne : β ≠ 0 := hβ.ne'; field_simp
  exact hval ▸ hlog

private lemma hasDerivAt_softmaxWeight {I : Type*} [Fintype I] [Nonempty I] (β : ℝ)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ j, HasDerivAt (f j) (f' j) t) (i : I) :
    HasDerivAt (fun s ↦ softmaxWeight β (fun j ↦ f j s) i)
      (β * softmaxWeight β (fun j ↦ f j t) i *
        (f' i - ∑ k : I, softmaxWeight β (fun j ↦ f j t) k * f' k)) t := by
  have hnum : HasDerivAt (fun s ↦ Real.exp (β * f i s)) (Real.exp (β * f i t) * (β * f' i)) t :=
    (Real.hasDerivAt_exp _).comp t ((hf i).const_mul β)
  have hden : HasDerivAt (fun s ↦ ∑ k : I, Real.exp (β * f k s))
      (∑ k : I, Real.exp (β * f k t) * (β * f' k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (Real.hasDerivAt_exp _).comp t ((hf k).const_mul β)
  have hS : ∑ k : I, Real.exp (β * f k t) ≠ 0 := (sum_exp_pos β (fun j ↦ f j t)).ne'
  have hval : (Real.exp (β * f i t) * (β * f' i) * ∑ k : I, Real.exp (β * f k t) -
        Real.exp (β * f i t) * ∑ k : I, Real.exp (β * f k t) * (β * f' k)) /
        (∑ k : I, Real.exp (β * f k t)) ^ 2 =
      β * softmaxWeight β (fun j ↦ f j t) i *
        (f' i - ∑ k : I, softmaxWeight β (fun j ↦ f j t) k * f' k) := by
    rw [show ∑ k : I, Real.exp (β * f k t) * (β * f' k) =
        β * ∑ k : I, Real.exp (β * f k t) * f' k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, sub_div]
    simp only [softmaxWeight, mul_sub]; congr 1
    · field_simp
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp
  exact hval ▸ hnum.fun_div hden hS

private lemma sum_weighted_sq_sub_identity {I ι : Type*} [Fintype I] [Fintype ι]
    (w : I → ℝ) (hw : ∑ k : I, w k = 1) (C : I → ι → ℝ) :
    ∑ i : I, ∑ a : ι, C i a * (w i * C i a - ∑ k : I, w i * w k * C k a) =
      (1 / 2) * ∑ i : I, ∑ k : I, w i * w k * ∑ a : ι, (C i a - C k a) ^ 2 := by
  have hswap : ∑ i : I, ∑ k : I, w i * w k * ∑ a : ι, (C i a - C k a) ^ 2 =
      ∑ a : ι, ∑ i : I, ∑ k : I, w i * w k * (C i a - C k a) ^ 2 := by
    trans ∑ i : I, ∑ a : ι, ∑ k : I, w i * w k * (C i a - C k a) ^ 2
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    · exact Finset.sum_comm
  rw [hswap, Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hexp (i k : I) : w i * w k * (C i a - C k a) ^ 2 =
      (w i * w k * C i a ^ 2 + w i * w k * C k a ^ 2) - 2 * (w i * w k * C i a * C k a) := by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : I, ∑ k : I, w i * w k * C i a ^ 2 = ∑ i : I, w i * C i a ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show ∑ k : I, w i * w k * C i a ^ 2 = w i * C i a ^ 2 * ∑ k : I, w k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hw, mul_one]
  have h2 : ∑ i : I, ∑ k : I, w i * w k * C k a ^ 2 = ∑ k : I, w k * C k a ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show ∑ i : I, w i * w k * C k a ^ 2 = w k * C k a ^ 2 * ∑ i : I, w i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hw, mul_one]
  rw [h1, h2, show (1 / 2 : ℝ) * (∑ i : I, w i * C i a ^ 2 + ∑ k : I, w k * C k a ^ 2 -
      2 * ∑ i : I, ∑ k : I, w i * w k * C i a * C k a) =
      ∑ i : I, w i * C i a ^ 2 - ∑ i : I, ∑ k : I, w i * w k * C i a * C k a by ring,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_sub, Finset.mul_sum]
  exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma abs_softmaxWeight_sub_sum_le {I : Type*} [Fintype I] [Nonempty I]
    (β : ℝ) (z : I → ℝ) (i : I) (c : I → ℝ) :
    |softmaxWeight β z i * c i - ∑ k : I, softmaxWeight β z i * softmaxWeight β z k * c k| ≤
      |c i| + ∑ k : I, |c k| := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (softmaxWeight_nonneg β z i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_le_one β z i)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (softmaxWeight_nonneg β z i),
      abs_of_nonneg (softmaxWeight_nonneg β z k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_mul_le_one β z i k)

private lemma abs_unit_comb_le {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma integral_softmax_ibp_factor {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (y : I → ℝ) (s β : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    ∫ g, (∑ i : I, ∑ a : ι, C i a * (g a * softmaxWeight β (Z g) i)) ∂μ =
      ∫ g, (1 / 2) * s * β * ∑ i : I, ∑ k : I,
        softmaxWeight β (Z g) i * softmaxWeight β (Z g) k *
          ∑ a : ι, (C i a - C k a) ^ 2 ∂μ := by
  classical
  intro μ Z
  have hw_cont (i : I) : Continuous (fun g : ι → ℝ ↦ softmaxWeight β (Z g) i) :=
    (by dsimp [Z]; fun_prop : Continuous fun g ↦ Real.exp (β * Z g i)).div
      (by dsimp [Z]; fun_prop) fun g ↦ (sum_exp_pos _ _).ne'
  have hfib (i : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i a * (g a * softmaxWeight β (Z g) i)) μ :=
    ((integrable_abs_eval_pi_gaussianReal a).mono'
      ((continuous_apply a).mul (hw_cont i)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeight_le_one _ _ _))).const_mul _
  have haux_cont (a : ι) (i : I) (c : ℝ) :
      Continuous (fun g : ι → ℝ ↦ c * (softmaxWeight β (Z g) i * C i a -
        ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a)) := by
    fun_prop
  have haux_int (a : ι) (i : I) (c : ℝ) :
      Integrable (fun g : ι → ℝ ↦ c * (softmaxWeight β (Z g) i * C i a -
        ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a)) μ :=
    (integrable_const (|c| * (|C i a| + ∑ k : I, |C k a|))).mono'
      (haux_cont a i c).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_softmaxWeight_sub_sum_le β (Z g) i (fun k ↦ C k a)) (abs_nonneg _))
  have hIBP (i : I) (a : ι) : ∫ g, g a * softmaxWeight β (Z g) i ∂μ =
      ∫ g, (s * β) * (softmaxWeight β (Z g) i * C i a -
        ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := 1) (B := |s * β| * (|C i a| + ∑ k : I, |C k a|))
      (hw_cont i) (haux_cont a i (s * β))
      (fun g ↦ by
        rw [abs_of_nonneg (softmaxWeight_nonneg _ _ _)]; exact softmaxWeight_le_one _ _ _)
      (fun g ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_softmaxWeight_sub_sum_le β (Z g) i (fun k ↦ C k a)) (abs_nonneg _)) (fun g t ↦ ?_)
    have hZ_der (j : I) : HasDerivAt (fun u ↦ Z (Function.update g a u) j) (s * C j a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C j a' * Function.update g a u a' =
          C j a * u + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C j a' * Function.update g a u a') (C j a) t := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id t).const_mul (C j a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
      exact (hsum.const_mul s).add_const (y j)
    convert hasDerivAt_softmaxWeight β hZ_der i using 1; simp only [mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦ hfib i a]
  calc ∑ i : I, ∫ g, ∑ a : ι, C i a * (g a * softmaxWeight β (Z g) i) ∂μ
      = ∑ i : I, ∑ a : ι, ∫ g, (s * β * C i a) * (softmaxWeight β (Z g) i * C i a -
          ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i a, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    _ = ∫ g, ∑ i : I, ∑ a : ι, (s * β * C i a) * (softmaxWeight β (Z g) i * C i a -
          ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i (s * β * C i a)]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ haux_int a i (s * β * C i a)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only
        rw [show ∑ i : I, ∑ a : ι, (s * β * C i a) * (softmaxWeight β (Z g) i * C i a -
              ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) =
            (s * β) * ∑ i : I, ∑ a : ι, C i a * (softmaxWeight β (Z g) i * C i a -
              ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) by
            simp only [Finset.mul_sum, mul_assoc],
          sum_weighted_sq_sub_identity (softmaxWeight β (Z g)) (sum_softmaxWeight _ _) C]; ring)

private lemma integral_softmax_add_le_of_sq_sub_le
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ) (m : I → ℝ)
    (hcomp : ∀ i j : I, ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ b : ι₂, (B i b - B j b) ^ 2)
    {β : ℝ} (hβ : 0 < β) :
    ∫ g, softmax β (fun i ↦ affineGaussianProcess A m i g)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, softmax β (fun i ↦ affineGaussianProcess B m i h)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → (ι₁ → ℝ) → ℝ := fun i g ↦ ∑ a : ι₁, A i a * g a
  let Y : I → (ι₂ → ℝ) → ℝ := fun i h ↦ ∑ b : ι₂, B i b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → ℝ :=
    fun θ p i ↦ Real.cos θ * X i p.1 + Real.sin θ * Y i p.2 + m i
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, softmax β (Z θ p) ∂(μ₁.prod μ₂)
  have hsoft_cont (θ : ℝ) : Continuous (fun p ↦ softmax β (Z θ p)) :=
    continuous_const.mul (Continuous.log (by dsimp [Z, X, Y]; fun_prop)
      fun p ↦ (sum_exp_pos _ _).ne')
  have hw_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ softmaxWeight β (Z θ p) i) :=
    (by dsimp [Z, X, Y]; fun_prop : Continuous fun p ↦ Real.exp (β * Z θ p i)).div
      (by dsimp [Z, X, Y]; fun_prop) fun p ↦ (sum_exp_pos _ _).ne'
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, (|X i p.1| + |Y i p.2| + |m i|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      (((integrable_abs_linear_pi_gaussianReal (A i)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal (B i)).comp_snd (μ := μ₁))).add
        (integrable_const |m i|)
  have hF_int (θ : ℝ) : Integrable (fun p ↦ softmax β (Z θ p)) (μ₁.prod μ₂) := by
    have hC : 0 ≤ β⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    refine (hbound_int.add (integrable_const (β⁻¹ * Real.log (Fintype.card I)))).mono'
      (hsoft_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p)
    have hM : |Finset.univ.sup' Finset.univ_nonempty (Z θ p)| ≤
        ∑ i : I, (|X i p.1| + |Y i p.2| + |m i|) := by
      rw [hi₀]
      have habs : |Real.cos θ * X i₀ p.1 + Real.sin θ * Y i₀ p.2 + m i₀| ≤
          |X i₀ p.1| + |Y i₀ p.2| + |m i₀| :=
        (abs_add_le _ _).trans (add_le_add
          (abs_unit_comb_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)) le_rfl)
      exact habs.trans (Finset.single_le_sum
        (f := fun i ↦ |X i p.1| + |Y i p.2| + |m i|)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i₀))
    constructor <;> linarith [sup'_le_softmax hβ (Z θ p), softmax_le_sup'_add hβ (Z θ p),
      (abs_le.mp hM).1, (abs_le.mp hM).2]
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, softmaxWeight β (Z θ p) i * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) := by
      dsimp [F', X, Y]; fun_prop
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hsoft_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_softmax hβ fun i ↦
        (((Real.hasDerivAt_cos t).mul_const (X i p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i p.2))).add_const (m i))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (softmaxWeight_nonneg β (Z t p) i)]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_le_one β (Z t p) i)).trans
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t)
        (Real.abs_cos_le_one t))).trans (le_add_of_nonneg_right (abs_nonneg (m i)))
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    have hquad_int (d : I → I → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeight β (Z θ p) i * softmaxWeight β (Z θ p) k * d i k) (μ₁.prod μ₂) := by
      refine (integrable_const (|(1 / 2) * Real.sin θ * Real.cos θ * β| *
        ∑ i : I, ∑ k : I, |d i k|)).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun k _ ↦ ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _),
        abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_mul_le_one _ _ _ _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * softmaxWeight β (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)).mono'
          (((continuous_apply b).comp continuous_snd).mul (hw_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
            exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeight_le_one _ _ _))).const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * softmaxWeight β (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        (((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)).mono'
          (((continuous_apply a).comp continuous_fst).mul (hw_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
            exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeight_le_one _ _ _))).const_mul _
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * softmaxWeight β (Z θ p) i)) -
        Real.sin θ * ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * softmaxWeight β (Z θ p) i) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ b : ι₂,
          B i b * (p.2 b * softmaxWeight β (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeight β (Z θ p) i * softmaxWeight β (Z θ p) k *
            ∑ b : ι₂, (B i b - B k b) ^ 2 ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul,
        integral_prod _ (hquad_int fun i k ↦ ∑ b : ι₂, (B i b - B k b) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_softmax_ibp_factor B (fun j ↦ Real.cos θ * X j g + m j) (Real.sin θ) β
      have hZeq (h : ι₂ → ℝ) :
          (fun j ↦ Real.sin θ * (∑ b : ι₂, B j b * h b) + (Real.cos θ * X j g + m j)) =
            Z θ (g, h) := by
        funext j; simp [Z, Y]; ring
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ a : ι₁,
          A i a * (p.1 a * softmaxWeight β (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeight β (Z θ p) i * softmaxWeight β (Z θ p) k *
            ∑ a : ι₁, (A i a - A k a) ^ 2 ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hquad_int fun i k ↦ ∑ a : ι₁, (A i a - A k a) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_softmax_ibp_factor A (fun j ↦ Real.sin θ * Y j h + m j) (Real.cos θ) β
      have hZeq (g : ι₁ → ℝ) :
          (fun j ↦ Real.cos θ * (∑ a : ι₁, A j a * g a) + (Real.sin θ * Y j h + m j)) =
            Z θ (g, h) := by
        funext j; simp [Z, X]; ring
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hquad_int fun i k ↦ ∑ b : ι₂, (B i b - B k b) ^ 2)
        (hquad_int fun i k ↦ ∑ a : ι₁, (A i a - A k a) ^ 2)]
    refine integral_nonneg fun p ↦ ?_; change 0 ≤ _ - _; rw [sub_nonneg]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hcomp i k)
        (mul_nonneg (softmaxWeight_nonneg _ _ _) (softmaxWeight_nonneg _ _ _))) (by positivity)
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, softmax β (fun i ↦ affineGaussianProcess A m i g) ∂μ₁ := by
    dsimp only [φ, Z, X, affineGaussianProcess]
    simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z, X, affineGaussianProcess] using hF_int 0)]
    simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, softmax β (fun i ↦ affineGaussianProcess B m i h) ∂μ₂ := by
    dsimp only [φ, Z, Y, affineGaussianProcess]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z, Y, affineGaussianProcess] using hF_int (Real.pi / 2))]
    simp [integral_const]
  rwa [hφ0, hφpi] at h0le

private lemma continuous_affineGaussianProcess_arg {ι κ : Type*} [Fintype κ]
    (C : ι → κ → ℝ) (m : ι → ℝ) (i : ι) :
    Continuous (affineGaussianProcess C m i) := by
  rw [funext (affineGaussianProcess_apply C m i)]
  fun_prop

private lemma integrable_finiteGaussianSup {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (m : I → ℝ) :
    Integrable (finiteGaussianSup C m) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_abs_linear_pi_gaussianReal (C i)).add (integrable_const |m i|)).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦
      continuous_affineGaussianProcess_arg C m i).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, finiteGaussianSup_apply]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ affineGaussianProcess C m i x)
  rw [hi₀, affineGaussianProcess_apply]
  exact (abs_add_le _ _).trans (Finset.single_le_sum
    (f := fun i ↦ |∑ a : ι, C i a * x a| + |m i|)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i₀))

private lemma integrable_softmax_add_linear_pi_gaussianReal
    {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (m : I → ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ softmax β fun i ↦ affineGaussianProcess C m i x)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hc : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  have hsum_cont : Continuous (fun x : ι → ℝ ↦
      ∑ i : I, Real.exp (β * affineGaussianProcess C m i x)) := by
    simp_rw [affineGaussianProcess_apply]
    fun_prop
  refine (((integrable_finiteGaussianSup C m).abs).add
      (integrable_const (β⁻¹ * Real.log (Fintype.card I)))).mono'
    (continuous_const.mul (hsum_cont.log fun _ ↦
      (sum_exp_pos _ _).ne')).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply, finiteGaussianSup_apply]
  constructor <;> linarith [sup'_le_softmax hβ (fun i ↦ affineGaussianProcess C m i x),
    softmax_le_sup'_add hβ (fun i ↦ affineGaussianProcess C m i x),
    neg_abs_le (Finset.univ.sup' Finset.univ_nonempty fun i ↦ affineGaussianProcess C m i x),
    le_abs_self (Finset.univ.sup' Finset.univ_nonempty fun i ↦ affineGaussianProcess C m i x),
    mul_nonneg (inv_nonneg.mpr hβ.le) hc]

/-- **Sudakov–Fernique Gaussian comparison with deterministic drift (finite index set).**
If `∑ a, (A i a - A j a) ^ 2 ≤ ∑ b, (B i b - B j b) ^ 2` for all `i, j`, then
`𝔼[sup_i (∑ a, A i a g_a + m_i)] ≤ 𝔼[sup_i (∑ b, B i b h_b + m_i)]`. -/
theorem integral_finiteGaussianSup_le_of_sq_sub_le
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ) (m : I → ℝ)
    (hcomp : ∀ i j : I, ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ b : ι₂, (B i b - B j b) ^ 2) :
    ∫ g, finiteGaussianSup A m g ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, finiteGaussianSup B m h ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hsupX_int := integrable_finiteGaussianSup A m
  have hsupY_int := integrable_finiteGaussianSup B m
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := Real.log (Fintype.card I)
  have hc : 0 ≤ c := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  set β : ℝ := (c + 1) / ε; have hβ : 0 < β := div_pos (by linarith) hε
  have h1 := integral_mono hsupX_int (integrable_softmax_add_linear_pi_gaussianReal A m hβ) fun x ↦
    sup'_le_softmax hβ (fun i ↦ affineGaussianProcess A m i x)
  have h2 : ∫ h, softmax β (fun i ↦ affineGaussianProcess B m i h) ∂μ₂ ≤
      (∫ h, finiteGaussianSup B m h ∂μ₂) + β⁻¹ * c := by
    calc ∫ h, softmax β (fun i ↦ affineGaussianProcess B m i h) ∂μ₂
        ≤ ∫ h, (finiteGaussianSup B m h + β⁻¹ * c) ∂μ₂ :=
          integral_mono (integrable_softmax_add_linear_pi_gaussianReal B m hβ)
            (hsupY_int.add (integrable_const _)) fun h ↦
            softmax_le_sup'_add hβ (fun i ↦ affineGaussianProcess B m i h)
      _ = _ := by
          rw [integral_add hsupY_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hβc : β⁻¹ * c ≤ ε := by
    rw [show β⁻¹ * c = ε * (c / (c + 1)) by dsimp only [β]; field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith [integral_softmax_add_le_of_sq_sub_le A B m hcomp hβ]

private lemma integrable_of_lipschitzWith_pi_gaussianReal {κ : Type*} [Fintype κ]
    {K : ℝ≥0} {f : (κ → ℝ) → ℝ}
    (hf : LipschitzWith K (fun x : EuclideanSpace ℝ κ ↦ f x.ofLp)) :
    Integrable f (Measure.pi fun _ : κ ↦ gaussianReal 0 1) := by
  set μ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gaussianReal 0 1
  set c : ℝ := ∫ y, f y ∂μ
  have hsub := hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hf
  have hfc : Continuous f :=
    hf.continuous.comp (PiLp.continuous_toLp 2 fun _ : κ ↦ ℝ)
  have hdiff_int : Integrable (fun x ↦ f x - c) μ := by
    refine ((hsub.integrable_exp_mul 1).add (hsub.integrable_exp_mul (-1))).mono'
      (hfc.sub continuous_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply, one_mul, neg_mul]
    rcases le_total 0 (f x - c) with hx | hx
    · rw [abs_of_nonneg hx]
      linarith [Real.add_one_le_exp (f x - c), Real.exp_pos (-(f x - c))]
    · rw [abs_of_nonpos hx]
      linarith [Real.add_one_le_exp (-(f x - c)), Real.exp_pos (f x - c)]
  have hfeq : f = fun x ↦ (f x - c) + c := funext fun x ↦ (sub_add_cancel (f x) c).symm
  rw [hfeq]
  exact hdiff_int.add (integrable_const c)

private lemma compactGaussianSup_tendsto_sup'
    {K κ : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] [Fintype κ]
    {T : ℕ → Finset K} (hT_ne : ∀ N, (T N).Nonempty)
    (hT_dense : ∀ (k : K) (N : ℕ), ∃ y ∈ T (N + 1), dist k y < 1 / ((N + 1 : ℕ) : ℝ))
    (C : K → κ → ℝ) (m : K → ℝ) (hC : Continuous C) (hm : Continuous m) (g : κ → ℝ) :
    Tendsto (fun N : ℕ ↦ (T N).sup' (hT_ne N) fun k ↦ affineGaussianProcess C m k g)
      atTop (𝓝 (compactGaussianSup C m g)) := by
  obtain ⟨kmax, hkmax⟩ := exists_eq_compactGaussianSup hC hm g
  rw [← hkmax, Metric.tendsto_atTop]
  intro ε hε
  have hcont := continuous_affineGaussianProcess_index hC hm g
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := kmax)) ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨M + 1, fun N hN ↦ ?_⟩
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
  obtain ⟨y, hyT, hy_dist⟩ := hT_dense kmax N'
  have hN'_ge : M ≤ N' := by omega
  have hlt_δ : dist y kmax < δ := by
    rw [dist_comm]
    exact hy_dist.trans_le <|
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hN'_ge 1)).trans hM.le
  have hy_eps : affineGaussianProcess C m kmax g - ε < affineGaussianProcess C m y g := by
    have hdist_lt := hδ_lt hlt_δ
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist_lt
    linarith
  have hsup_ge : affineGaussianProcess C m y g ≤
      (T (N' + 1)).sup' (hT_ne (N' + 1)) fun k ↦ affineGaussianProcess C m k g :=
    Finset.le_sup' (fun k ↦ affineGaussianProcess C m k g) hyT
  have hsup_le : ((T (N' + 1)).sup' (hT_ne (N' + 1)) fun k ↦ affineGaussianProcess C m k g) ≤
      affineGaussianProcess C m kmax g := by
    refine Finset.sup'_le (hT_ne (N' + 1)) (fun k ↦ affineGaussianProcess C m k g) fun k _ ↦ ?_
    rw [hkmax]
    exact le_compactGaussianSup hC hm g k
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

private lemma integral_compactGaussianSup_tendsto
    {K κ : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] [Fintype κ]
    {k₀ : K} {T : ℕ → Finset K} (hT_mem₀ : ∀ N, k₀ ∈ T N) (hT_ne : ∀ N, (T N).Nonempty)
    (hT_dense : ∀ (k : K) (N : ℕ), ∃ y ∈ T (N + 1), dist k y < 1 / ((N + 1 : ℕ) : ℝ))
    (C : K → κ → ℝ) (m : K → ℝ) (hC : Continuous C) (hm : Continuous m) :
    Tendsto (fun N : ℕ ↦
        ∫ g, ((T N).sup' (hT_ne N) fun k ↦ affineGaussianProcess C m k g)
          ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1))
      atTop (𝓝 (∫ g, compactGaussianSup C m g ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1))) := by
  set μ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gaussianReal 0 1
  have hvar_cont : Continuous fun k : K ↦ ∑ a : κ, C k a ^ 2 := by
    fun_prop
  obtain ⟨kv, _, hkv⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hvar_cont.continuousOn
  set σ : ℝ≥0 := ⟨√(∑ a : κ, C kv a ^ 2), Real.sqrt_nonneg _⟩
  have hvar_le (k : K) : ∑ a : κ, C k a ^ 2 ≤ (σ : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ a : κ, C kv a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    change ∑ a : κ, C k a ^ 2 ≤ (√(∑ a : κ, C kv a ^ 2)) ^ 2
    rw [Real.sq_sqrt hnn]
    exact hkv (Set.mem_univ k)
  have hbound_int : Integrable (fun g : κ → ℝ ↦
      |affineGaussianProcess C m k₀ g| + |compactGaussianSup C m g|) μ :=
    (integrable_of_lipschitzWith_pi_gaussianReal
      (lipschitzWith_affineGaussianProcess C m k₀ (hvar_le k₀))).abs.add
      (integrable_of_lipschitzWith_pi_gaussianReal
        (lipschitzWith_compactGaussianSup hC hm hvar_le)).abs
  refine tendsto_integral_of_dominated_convergence
    (fun g ↦ |affineGaussianProcess C m k₀ g| + |compactGaussianSup C m g|)
    (fun N ↦ (Continuous.finset_sup'_apply (hT_ne N) fun k _ ↦
      continuous_affineGaussianProcess_arg C m k).aestronglyMeasurable)
    hbound_int (fun N ↦ ae_of_all _ fun g ↦ ?_)
    (ae_of_all _ (compactGaussianSup_tendsto_sup' hT_ne hT_dense C m hC hm))
  have hlow : affineGaussianProcess C m k₀ g ≤
      (T N).sup' (hT_ne N) fun k ↦ affineGaussianProcess C m k g :=
    Finset.le_sup' (fun k ↦ affineGaussianProcess C m k g) (hT_mem₀ N)
  have hhigh : ((T N).sup' (hT_ne N) fun k ↦ affineGaussianProcess C m k g) ≤
      compactGaussianSup C m g :=
    Finset.sup'_le (hT_ne N) (fun k ↦ affineGaussianProcess C m k g) fun k _ ↦
      le_compactGaussianSup hC hm g k
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le (affineGaussianProcess C m k₀ g), abs_nonneg (compactGaussianSup C m g)]
  · linarith [le_abs_self (compactGaussianSup C m g), abs_nonneg (affineGaussianProcess C m k₀ g)]

private lemma finset_sup'_eq_finiteGaussianSup
    {K κ : Type*} [Fintype κ] (S : Finset K) (hS : S.Nonempty) (hne : Nonempty ↥S)
    (C : K → κ → ℝ) (m : K → ℝ) (g : κ → ℝ) :
    (S.sup' hS fun k ↦ affineGaussianProcess C m k g) =
      @finiteGaussianSup ↥S κ S.fintypeCoeSort hne _
        (fun k : ↥S ↦ C k.1) (fun k : ↥S ↦ m k.1) g := by
  rw [@finiteGaussianSup_apply ↥S κ S.fintypeCoeSort hne _]
  refine le_antisymm
    (Finset.sup'_le hS (fun k ↦ affineGaussianProcess C m k g) fun k hk ↦ ?_)
    (Finset.sup'_le (@Finset.univ_nonempty ↥S S.fintypeCoeSort hne)
      (fun j : ↥S ↦ affineGaussianProcess (fun k : ↥S ↦ C k.1)
        (fun k : ↥S ↦ m k.1) j g)
      fun k _ ↦ ?_)
  · exact Finset.le_sup'
      (f := fun j : ↥S ↦ affineGaussianProcess
        (fun k : ↥S ↦ C k.1) (fun k : ↥S ↦ m k.1) j g)
      (@Finset.mem_univ ↥S S.fintypeCoeSort ⟨k, hk⟩)
  · exact Finset.le_sup' (f := fun k : K ↦ affineGaussianProcess C m k g) k.2

/-- **Sudakov–Fernique Gaussian comparison with deterministic drift (compact metric index set).**
For a nonempty compact metric space `K` and continuous `A, B, m`, if
`∑ a, (A k₁ a - A k₂ a) ^ 2 ≤ ∑ b, (B k₁ b - B k₂ b) ^ 2` for all `k₁, k₂ ∈ K`, then
`𝔼[sup_{k ∈ K} (∑ a, A k a g_a + m_k)] ≤ 𝔼[sup_{k ∈ K} (∑ b, B k b h_b + m_k)]`. -/
theorem integral_compactGaussianSup_le_of_sq_sub_le
    {K κ₁ κ₂ : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] [Fintype κ₁] [Fintype κ₂]
    (A : K → κ₁ → ℝ) (B : K → κ₂ → ℝ) (m : K → ℝ)
    (hA : Continuous A) (hB : Continuous B) (hm : Continuous m)
    (hcomp : ∀ k₁ k₂ : K, ∑ a : κ₁, (A k₁ a - A k₂ a) ^ 2 ≤ ∑ b : κ₂, (B k₁ b - B k₂ b) ^ 2) :
    ∫ g, compactGaussianSup A m g ∂(Measure.pi fun _ : κ₁ ↦ gaussianReal 0 1) ≤
      ∫ h, compactGaussianSup B m h ∂(Measure.pi fun _ : κ₂ ↦ gaussianReal 0 1) := by
  classical
  have hcov : ∀ N : ℕ, ∃ t : Finset K, ∀ k : K, ∃ y ∈ t, dist k y < 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp
      (isCompact_univ (X := K)).totallyBounded (1 / ((N + 1 : ℕ) : ℝ)) (by positivity)
    refine ⟨hs_fin.toFinset, fun k ↦ ?_⟩
    obtain ⟨y, hy, hky⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ k))
    exact ⟨y, hs_fin.mem_toFinset.mpr hy, Metric.mem_ball.mp hky⟩
  choose net hnet using hcov
  let k₀ : K := Classical.arbitrary K
  let T : ℕ → Finset K := Nat.rec {k₀} fun N prev ↦ prev ∪ net N
  have hT_mem₀ (N : ℕ) : k₀ ∈ T N := by
    induction N with
    | zero => exact Finset.mem_singleton_self k₀
    | succ N ih => exact Finset.mem_union_left _ ih
  have hT_ne (N : ℕ) : (T N).Nonempty := ⟨k₀, hT_mem₀ N⟩
  have hT_dense (k : K) (N : ℕ) : ∃ y ∈ T (N + 1), dist k y < 1 / ((N + 1 : ℕ) : ℝ) := by
    obtain ⟨y, hy, hky⟩ := hnet N k
    exact ⟨y, Finset.mem_union_right _ hy, hky⟩
  refine le_of_tendsto_of_tendsto
    (integral_compactGaussianSup_tendsto hT_mem₀ hT_ne hT_dense A m hA hm)
    (integral_compactGaussianSup_tendsto hT_mem₀ hT_ne hT_dense B m hB hm)
    (Eventually.of_forall fun N ↦ ?_)
  have hne : Nonempty ↥(T N) := ⟨⟨k₀, hT_mem₀ N⟩⟩
  dsimp only
  rw [integral_congr_ae (ae_of_all _ (finset_sup'_eq_finiteGaussianSup (T N) (hT_ne N) hne A m)),
    integral_congr_ae (ae_of_all _ (finset_sup'_eq_finiteGaussianSup (T N) (hT_ne N) hne B m))]
  exact @integral_finiteGaussianSup_le_of_sq_sub_le ↥(T N) κ₁ κ₂ (T N).fintypeCoeSort hne _ _
    (fun k : ↥(T N) ↦ A k.1) (fun k : ↥(T N) ↦ B k.1) (fun k : ↥(T N) ↦ m k.1)
    fun k₁ k₂ ↦ hcomp k₁.1 k₂.1

end SudakovFerniqueDrift

/-! ### 3. Borell–TIS concentration inequalities -/

section BorellTISConcentration

/-- **Borell–TIS Gaussian concentration inequality (finite index set, sharp variance proxy).**
If `X_i(g) = ∑ a, A i a * g a + m i` satisfies `Var(X_i) = ∑ a, A i a ^ 2 ≤ σ ^ 2` for every
`i ∈ ι`, then for all `t ≥ 0`,
`ℙ(max_i X_i - 𝔼[max_i X_i] ≥ t) ≤ exp(-t ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_finiteGaussianSup_sub_integral_ge_le
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (m : ι → ℝ) {σ : ℝ≥0}
    (hvar : ∀ i : ι, ∑ a : κ, A i a ^ 2 ≤ (σ : ℝ) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real
        {g | t ≤ finiteGaussianSup A m g -
          ∫ y, finiteGaussianSup A m y ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)} ≤
      Real.exp (-t ^ 2 / (2 * (σ : ℝ) ^ 2)) :=
  measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (lipschitzWith_finiteGaussianSup A m hvar) ht

/-- **Borell–TIS Gaussian concentration inequality (finite index set, `8σ²` denominator).** -/
theorem measureReal_finiteGaussianSup_sub_integral_ge_le_eight
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (A : ι → κ → ℝ) (m : ι → ℝ) {σ : ℝ≥0}
    (hvar : ∀ i : ι, ∑ a : κ, A i a ^ 2 ≤ (σ : ℝ) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real
        {g | t ≤ finiteGaussianSup A m g -
          ∫ y, finiteGaussianSup A m y ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)} ≤
      Real.exp (-t ^ 2 / (8 * (σ : ℝ) ^ 2)) := by
  refine (measureReal_finiteGaussianSup_sub_integral_ge_le A m hvar ht).trans
    (Real.exp_le_exp.mpr ?_)
  rcases eq_or_lt_of_le (σ.coe_nonneg) with h0 | hpos
  · simp [← h0]
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith [sq_pos_of_pos hpos])

/-- **Borell–TIS Gaussian concentration inequality (compact topological index set, sharp
variance proxy).**
If `K` is a nonempty compact topological space, `A : K → κ → ℝ` and `m : K → ℝ` are continuous,
and `∑ a, A k a ^ 2 ≤ σ ^ 2` for all `k ∈ K`, then for all `t ≥ 0`,
`ℙ(sup_{k ∈ K} X_k - 𝔼[sup_{k ∈ K} X_k] ≥ t) ≤ exp(-t ^ 2 / (2 * σ ^ 2))`. -/
theorem measureReal_compactGaussianSup_sub_integral_ge_le
    {K κ : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] [Fintype κ]
    (A : K → κ → ℝ) (m : K → ℝ) (hA : Continuous A) (hm : Continuous m) {σ : ℝ≥0}
    (hvar : ∀ k : K, ∑ a : κ, A k a ^ 2 ≤ (σ : ℝ) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real
        {g | t ≤ compactGaussianSup A m g -
          ∫ y, compactGaussianSup A m y ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)} ≤
      Real.exp (-t ^ 2 / (2 * (σ : ℝ) ^ 2)) :=
  measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith
    (lipschitzWith_compactGaussianSup hA hm hvar) ht

/-- **Borell–TIS Gaussian concentration inequality (compact topological index set, `8σ²`
denominator).** -/
theorem measureReal_compactGaussianSup_sub_integral_ge_le_eight
    {K κ : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] [Fintype κ]
    (A : K → κ → ℝ) (m : K → ℝ) (hA : Continuous A) (hm : Continuous m) {σ : ℝ≥0}
    (hvar : ∀ k : K, ∑ a : κ, A k a ^ 2 ≤ (σ : ℝ) ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ gaussianReal 0 1).real
        {g | t ≤ compactGaussianSup A m g -
          ∫ y, compactGaussianSup A m y ∂(Measure.pi fun _ : κ ↦ gaussianReal 0 1)} ≤
      Real.exp (-t ^ 2 / (8 * (σ : ℝ) ^ 2)) := by
  refine (measureReal_compactGaussianSup_sub_integral_ge_le A m hA hm hvar ht).trans
    (Real.exp_le_exp.mpr ?_)
  rcases eq_or_lt_of_le (σ.coe_nonneg) with h0 | hpos
  · simp [← h0]
  · rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith [sq_pos_of_pos hpos])

end BorellTISConcentration

/-! ### 4. Non-vacuity and variance-proxy sharpness witness -/

section Witnesses

/-- **Non-vacuity and sharpness witness for Borell–TIS concentration**:
1. On `Fin 2`, `max (g 0, g 1) - 𝔼[max (g 0, g 1)]` satisfies the `σ = 1` tail bound
   `≤ exp(-1 / 2) < 1`.
2. When `Var(X_0) = 16 > 1 = σ ^ 2`, the variance condition fails for `σ = 1`, and the `σ = 1`
   bound fails at `t = 2`: `ℙ(4 * g 0 - 𝔼[4 * g 0] ≥ 2) > exp(-2 ^ 2 / (2 * 1 ^ 2))`. -/
theorem exists_borellTIS_witness_and_sharpness :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    (μ.real {g | 1 ≤ finiteGaussianSup A 0 g - ∫ y, finiteGaussianSup A 0 y ∂μ} ≤
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) ∧
      Real.exp (-(1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1) ∧
    let μ₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    let B : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 4
    ¬ (∑ a : Fin 1, B 0 a ^ 2 ≤ ((1 : ℝ≥0) : ℝ) ^ 2) ∧
      Real.exp (-(2 : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) <
        μ₁.real {g | 2 ≤ finiteGaussianSup B 0 g - ∫ y, finiteGaussianSup B 0 y ∂μ₁} := by
  dsimp only
  have hvar2 : ∀ i : Fin 2, ∑ a : Fin 2, (if i = a then (1 : ℝ) else 0) ^ 2 ≤
      ((1 : ℝ≥0) : ℝ) ^ 2 := fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_two]
  have htail2 := measureReal_finiteGaussianSup_sub_integral_ge_le
    (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 0) 0 hvar2 zero_le_one
  have hexp2_lt : Real.exp (-(1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨⟨htail2, hexp2_lt⟩, ?_, ?_⟩
  · norm_num
  · set μ₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1
    set B : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 4
    have hsup_eq (g : Fin 1 → ℝ) : finiteGaussianSup B 0 g = 4 * g 0 := by
      simp [finiteGaussianSup_apply, affineGaussianProcess_apply, B]
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) (0 : Fin 1)
    have hint_g0 : ∫ y : Fin 1 → ℝ, y 0 ∂μ₁ = 0 := by
      have h := integral_map (μ := μ₁) (f := fun t : ℝ ↦ t)
        hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable
      rw [hmp.map_eq, integral_id_gaussianReal] at h
      exact h.symm
    have hmean : ∫ y, finiteGaussianSup B 0 y ∂μ₁ = 0 := by
      simp_rw [hsup_eq, integral_const_mul, hint_g0, mul_zero]
    have hset : {g : Fin 1 → ℝ | 2 ≤ finiteGaussianSup B 0 g - ∫ y, finiteGaussianSup B 0 y ∂μ₁} =
        (fun g : Fin 1 → ℝ ↦ g 0) ⁻¹' Set.Ici (1 / 2) := by
      ext g
      rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, hmean, hsup_eq, sub_zero]
      constructor <;> intro h <;> linarith
    have hmeas_real : μ₁.real ((fun g : Fin 1 → ℝ ↦ g 0) ⁻¹' Set.Ici (1 / 2)) =
        1 - cdf (gaussianReal 0 1) (1 / 2) := by
      have hmap : (gaussianReal 0 1).real (Set.Ici (1 / 2)) =
          μ₁.real ((fun g : Fin 1 → ℝ ↦ g 0) ⁻¹' Set.Ici (1 / 2)) := by
        rw [measureReal_def, measureReal_def, ← hmp.map_eq,
          Measure.map_apply hmp.measurable measurableSet_Ici]
      rw [← hmap, cdf_eq_real]
      have hu : Set.Ici (1 / 2 : ℝ) = {1 / 2} ∪ Set.Ioi (1 / 2) := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      have hIci : (gaussianReal 0 1).real (Set.Ioi (1 / 2)) =
          (gaussianReal 0 1).real (Set.Ici (1 / 2)) := by
        rw [measureReal_def, measureReal_def, hu,
          measure_union (by simp) measurableSet_Ioi,
          (nullSingletonClass_gaussianReal one_ne_zero).measure_singleton, zero_add]
      have hsum : (gaussianReal 0 1).real (Set.Iic (1 / 2)) +
          (gaussianReal 0 1).real (Set.Ioi (1 / 2)) = 1 := by
        rw [← Set.compl_Iic, measureReal_add_measureReal_compl measurableSet_Iic, probReal_univ]
      linarith
    have hcdf_lt : cdf (gaussianReal 0 1) (1 / 2) < 0.71 := by
      rw [cdf_gaussianReal_zero_one]
      have herf : TauCeti.Real.erf ((1 / 2 : ℝ) / √2) ≤
          (2 / √Real.pi) * ((1 / 2 : ℝ) / √2) := by
        rw [TauCeti.Real.erf_def]
        have hint_le : ∫ t in (0 : ℝ)..((1 / 2 : ℝ) / √2), Real.exp (-t ^ 2) ≤
            ∫ _t in (0 : ℝ)..((1 / 2 : ℝ) / √2), (1 : ℝ) :=
          intervalIntegral.integral_mono_on (by positivity)
            (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
            fun t _ ↦ Real.exp_le_one_iff.mpr (by linarith [sq_nonneg t])
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_le
        exact mul_le_mul_of_nonneg_left hint_le (by positivity)
      have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hsqrt_pi : √(3 : ℝ) < √Real.pi := Real.sqrt_lt_sqrt (by positivity) hpi_gt
      have hprod : √(3 : ℝ) * √2 > 2.4 := by
        rw [← Real.sqrt_mul (by positivity)]
        exact (Real.lt_sqrt (by positivity)).mpr (by norm_num)
      have hbound : (2 / √Real.pi) * ((1 / 2 : ℝ) / √2) < 0.42 := by
        rw [show (2 / √Real.pi) * ((1 / 2 : ℝ) / √2) = 1 / (√Real.pi * √2) by ring]
        rw [div_lt_iff₀ (by positivity)]
        have h1' : √(3 : ℝ) * √2 < √Real.pi * √2 :=
          mul_lt_mul_of_pos_right hsqrt_pi (Real.sqrt_pos.mpr zero_lt_two)
        linarith
      linarith
    have hexp_lt : Real.exp (-(2 : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2)) < 0.14 := by
      rw [show -(2 : ℝ) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ) ^ 2) = -2 by norm_num]
      have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (7.29 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have hmul : Real.exp (-2) * Real.exp 2 = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (-2)]
    rw [hset, hmeas_real]
    linarith

end Witnesses

end ProbabilityTheory
