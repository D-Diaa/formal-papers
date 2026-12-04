module

public import PaperLib.Statistics.OptimalDesign.KieferWolfowitz

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convergence of the Adaptive Wynn Algorithm for Locally $D$-Optimal Designs

This module proves the deterministic and almost-sure convergence of the adaptive Wynn sequential
design algorithm (Freise–Gaffke–Schwabe 2019, Corollary 3.2) under standard Lean axioms:

1. **Adaptive Wynn paths**:
   `ProbabilityTheory.IsAdaptiveWynnPath` characterizes paths $x : \mathbb{N} \to \mathcal{X}$
   starting from a uniformly positive-definite initial design of size $n_{\mathrm{st}} \ge 1$ and
   selecting $x_{n+1} \in \arg\max_{z \in \mathcal{X}} f(\theta_n, z)^{\top}
   M_n(f(\theta_n), x)^{-1} f(\theta_n, z)$ for all $n \ge n_{\mathrm{st}}$.
2. **Spectral regularization and perturbation bounds**:
   Spectral expansion of $(A + \varepsilon I)^{-1}$ yields a uniform regularized
   directional-variance lower bound whenever the smallest eigenvalue of $A$ drops below
   $\delta > 0$, together with operator-norm quadratic-form perturbation bounds.
3. **Pathwise and almost-sure convergence**:
   When $\mathcal{X}$ is compact and nonempty,
   $f : \Theta \times \mathcal{X} \to \mathbb{R}^{\iota}$
   is continuous, $\mathrm{span}(\mathrm{range}(f(\bar{\theta}))) = \mathbb{R}^{\iota}$, and
   $\theta_n \to \bar{\theta}$, every adaptive Wynn path satisfies
   $M_n(f(\bar{\theta}), x) \to M(\xi^*)$ and $M_n(f(\tilde{\theta}_n), x) \to M(\xi^*)$ for any
   consistent plug-in sequence $\tilde{\theta}_n \to \bar{\theta}$, where $M(\xi^*)$ is the unique
   locally $D$-optimal information matrix at $\bar{\theta}$.

## Main declarations

* `ProbabilityTheory.IsAdaptiveWynnPath`, `ProbabilityTheory.isAdaptiveWynnPath_def`,
  `ProbabilityTheory.isAdaptiveWynnPath_iff`, `ProbabilityTheory.exists_adaptiveWynnPath`.
* `ProbabilityTheory.tendsto_infoMatrix_empirical_of_isAdaptiveWynnPath`,
  `ProbabilityTheory.tendsto_plugIn_infoMatrix_of_isAdaptiveWynnPath`,
  `ProbabilityTheory.ae_tendsto_plugIn_infoMatrix_of_isAdaptiveWynnPath`,
  `ProbabilityTheory.exists_isAdaptiveWynnPath_witness`.
-/

@[expose] public section

open Filter PaperLib.ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix Real

namespace ProbabilityTheory

/-! ### 1. Adaptive Wynn Paths -/

section AdaptiveWynnPath

variable {X Θ ι : Type*}

/-- A sequence of design points `x : ℕ → X` is an **adaptive Wynn path** for the regression family
`f : Θ → X → ι → ℝ` driven by parameter estimates `θ : ℕ → Θ` starting from `n_st ≥ 1` if the
initial empirical information matrix `M_{n_st}(f τ, x)` is positive definite for every `τ : Θ` and
each subsequent design point `x (n + 1)` (`n ≥ n_st`) maximizes the plug-in directional variance
`z ↦ f (θ n) z ⬝ᵥ (M_n(f (θ n), x)⁻¹ *ᵥ f (θ n) z)` over `X`. -/
def IsAdaptiveWynnPath [Fintype ι] [DecidableEq ι] (f : Θ → X → ι → ℝ) (n_st : ℕ)
    (x : ℕ → X) (θ : ℕ → Θ) : Prop :=
  1 ≤ n_st ∧
    (∀ τ : Θ, (empiricalInfoMatrix (f τ) x n_st).PosDef) ∧
    ∀ n, n_st ≤ n → ∀ z : X,
      f (θ n) z ⬝ᵥ ((empiricalInfoMatrix (f (θ n)) x n)⁻¹ *ᵥ f (θ n) z) ≤
        f (θ n) (x (n + 1)) ⬝ᵥ
          ((empiricalInfoMatrix (f (θ n)) x n)⁻¹ *ᵥ f (θ n) (x (n + 1)))

theorem isAdaptiveWynnPath_def [Fintype ι] [DecidableEq ι] (f : Θ → X → ι → ℝ) (n_st : ℕ)
    (x : ℕ → X) (θ : ℕ → Θ) :
    IsAdaptiveWynnPath f n_st x θ ↔
      1 ≤ n_st ∧
        (∀ τ : Θ, (empiricalInfoMatrix (f τ) x n_st).PosDef) ∧
        ∀ n, n_st ≤ n → ∀ z : X,
          f (θ n) z ⬝ᵥ ((empiricalInfoMatrix (f (θ n)) x n)⁻¹ *ᵥ f (θ n) z) ≤
            f (θ n) (x (n + 1)) ⬝ᵥ
              ((empiricalInfoMatrix (f (θ n)) x n)⁻¹ *ᵥ f (θ n) (x (n + 1))) :=
  Iff.rfl

@[simp, grind =]
theorem isAdaptiveWynnPath_iff [Fintype ι] [DecidableEq ι] (f : Θ → X → ι → ℝ) (n_st : ℕ)
    (x : ℕ → X) (θ : ℕ → Θ) :
    IsAdaptiveWynnPath f n_st x θ ↔
      1 ≤ n_st ∧
        (∀ τ : Θ, (empiricalInfoMatrix (f τ) x n_st).PosDef) ∧
        ∀ n, n_st ≤ n → ∀ z : X,
          f (θ n) z ⬝ᵥ ((empiricalInfoMatrix (f (θ n)) x n)⁻¹ *ᵥ f (θ n) z) ≤
            f (θ n) (x (n + 1)) ⬝ᵥ
              ((empiricalInfoMatrix (f (θ n)) x n)⁻¹ *ᵥ f (θ n) (x (n + 1))) :=
  Iff.rfl

/-- Existence of an adaptive Wynn path extending any uniformly positive-definite starting sequence
on a compact nonempty design space `X`. -/
theorem exists_adaptiveWynnPath [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] (f : Θ → X → ι → ℝ) (hf : ∀ τ : Θ, Continuous (f τ))
    {n_st : ℕ} (hn_st : 1 ≤ n_st) (x_init : ℕ → X)
    (hinit : ∀ τ : Θ, (empiricalInfoMatrix (f τ) x_init n_st).PosDef) (θ : ℕ → Θ) :
    ∃ x : ℕ → X, (∀ k ≤ n_st, x k = x_init k) ∧ IsAdaptiveWynnPath f n_st x θ := by
  have hstep_ex (τ : Θ) (M : Matrix ι ι ℝ) :
      ∃ x_max : X, ∀ z : X, f τ z ⬝ᵥ (M⁻¹ *ᵥ f τ z) ≤ f τ x_max ⬝ᵥ (M⁻¹ *ᵥ f τ x_max) := by
    have hfτ := hf τ
    have hcont : Continuous (fun z : X ↦ f τ z ⬝ᵥ (M⁻¹ *ᵥ f τ z)) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    exact ⟨x_max, fun z ↦ hmax (Set.mem_univ z)⟩
  choose step hstep using hstep_ex
  let pref : (n : ℕ) → ℕ → X := Nat.rec x_init fun n g k ↦
    if k = n + 1 then
      if n + 1 ≤ n_st then x_init (n + 1) else step (θ n) (empiricalInfoMatrix (f (θ n)) g n)
    else g k
  let x : ℕ → X := fun k ↦ pref k k
  have hpref_eq (n : ℕ) : ∀ k ≤ n, pref n k = x k := by
    induction n with
    | zero => intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
    | succ m ih =>
      intro k hk; rcases Nat.of_le_succ hk with hkm | rfl
      · simpa only [pref, show k ≠ m + 1 by omega, ↓reduceIte] using ih k hkm
      · rfl
  have hinit_eq : ∀ k ≤ n_st, x k = x_init k
    | 0, _ => rfl
    | m + 1, hk => by simp only [x, pref, ↓reduceIte, hk]
  refine ⟨x, hinit_eq, hn_st, fun τ ↦ ?_, fun n hn z ↦ ?_⟩
  · rw [empiricalInfoMatrix_congr_le (f τ) fun i _ hi ↦ hinit_eq i hi]; exact hinit τ
  · have hsucc : x (n + 1) = step (θ n) (empiricalInfoMatrix (f (θ n)) x n) := by
      dsimp only [x, pref]; simp only [↓reduceIte, show ¬ (n + 1 ≤ n_st) by omega]
      exact congrArg (step (θ n)) (empiricalInfoMatrix_congr_le (f (θ n)) fun i _ hi ↦
        hpref_eq n i hi)
    rw [hsucc]; exact hstep (θ n) (empiricalInfoMatrix (f (θ n)) x n) z

end AdaptiveWynnPath

/-! ### 2. Spectral Regularization and Quadratic-Form Perturbation Bounds -/

section SpectralRegularization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma abs_dotProduct_le_norm_mul (a b : ι → ℝ) :
    |a ⬝ᵥ b| ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  have h : a ⬝ᵥ b = ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h]; exact abs_real_inner_le_norm _ _

private lemma inv_add_smul_one_mulVec_eq_sum {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (u : ι → ℝ) :
    WithLp.toLp 2 ((A + ε • 1)⁻¹ *ᵥ u) =
      ∑ i : ι, (⟪hA.isHermitian.eigenvectorBasis i, WithLp.toLp 2 u⟫_ℝ /
        (hA.isHermitian.eigenvalues i + ε)) • hA.isHermitian.eigenvectorBasis i := by
  set b := hA.isHermitian.eigenvectorBasis
  set μ := hA.isHermitian.eigenvalues
  set uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hAe_pos : (A + ε • 1).PosDef := hA.add_posSemidef (Matrix.PosSemidef.one.smul hε)
  have hinv_mul (i : ι) : (A + ε • 1)⁻¹ *ᵥ (b i : ι → ℝ) = (μ i + ε)⁻¹ • (b i : ι → ℝ) := by
    have hμe : 0 < μ i + ε := add_pos_of_pos_of_nonneg (hA.eigenvalues_pos i) hε
    have hleft : (A + ε • 1)⁻¹ * (A + ε • 1) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hAe_pos.det_pos.ne')
    have hAe : (A + ε • 1) *ᵥ (b i : ι → ℝ) = (μ i + ε) • (b i : ι → ℝ) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        hA.isHermitian.mulVec_eigenvectorBasis i, add_smul]
    have h1 := congrArg ((A + ε • 1)⁻¹ *ᵥ ·) hAe
    rw [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg ((μ i + ε)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ hμe.ne', one_smul] at h2
    exact h2.symm
  have hvec : (A + ε • 1)⁻¹ *ᵥ u = ∑ i : ι, (⟪b i, uE⟫_ℝ / (μ i + ε)) • (b i : ι → ℝ) := by
    have hdecomp : u = ∑ i : ι, ⟪b i, uE⟫_ℝ • (b i : ι → ℝ) := by
      simpa [uE] using congrArg WithLp.ofLp (b.sum_repr' uE).symm
    conv_lhs => rw [hdecomp]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_smul, hinv_mul i, smul_smul, div_eq_mul_inv]
  rw [hvec]; ext j; simp

private lemma quadForm_inv_add_smul_one_eq_sum {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (u : ι → ℝ) :
    u ⬝ᵥ ((A + ε • 1)⁻¹ *ᵥ u) =
      ∑ i : ι, ⟪hA.isHermitian.eigenvectorBasis i, WithLp.toLp 2 u⟫_ℝ ^ 2 /
        (hA.isHermitian.eigenvalues i + ε) := by
  have hinner : u ⬝ᵥ ((A + ε • 1)⁻¹ *ᵥ u) =
      ⟪WithLp.toLp 2 u, WithLp.toLp 2 ((A + ε • 1)⁻¹ *ᵥ u)⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [hinner, inv_add_smul_one_mulVec_eq_sum hA hε u, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_smul_right, real_inner_comm (WithLp.toLp 2 u)]; ring

private lemma quadForm_inv_add_smul_one_le {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {ε : ℝ} (hε : 0 ≤ ε) (u : ι → ℝ) :
    u ⬝ᵥ ((B + ε • 1)⁻¹ *ᵥ u) ≤ u ⬝ᵥ (B⁻¹ *ᵥ u) := by
  have h0 := quadForm_inv_add_smul_one_eq_sum hB le_rfl u
  simp only [zero_smul, add_zero] at h0
  rw [quadForm_inv_add_smul_one_eq_sum hB hε u, h0]
  exact Finset.sum_le_sum fun i _ ↦
    div_le_div_of_nonneg_left (sq_nonneg _) (hB.eigenvalues_pos i) (by linarith)

private lemma norm_toLp_inv_mulVec_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {δ : ℝ} (hδ : 0 < δ) (heig : ∀ i : ι, δ ≤ hA.isHermitian.eigenvalues i) (u : ι → ℝ) :
    ‖WithLp.toLp 2 (A⁻¹ *ᵥ u)‖ ≤ δ⁻¹ * ‖WithLp.toLp 2 u‖ := by
  set b := hA.isHermitian.eigenvectorBasis
  set μ := hA.isHermitian.eigenvalues
  set uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hinv_u : WithLp.toLp 2 (A⁻¹ *ᵥ u) = ∑ i : ι, (⟪b i, uE⟫_ℝ / μ i) • b i := by
    simpa [b, μ, uE] using inv_add_smul_one_mulVec_eq_sum hA le_rfl u
  have hsq_lhs : ‖WithLp.toLp 2 (A⁻¹ *ᵥ u)‖ ^ 2 = ∑ i : ι, (⟪b i, uE⟫_ℝ / μ i) ^ 2 := by
    rw [hinv_u, ← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, b.inner_eq_one i, mul_one]
    · intro j _ hji; rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsq_le : ‖WithLp.toLp 2 (A⁻¹ *ᵥ u)‖ ^ 2 ≤ (δ⁻¹ * ‖uE‖) ^ 2 := by
    rw [hsq_lhs, mul_pow, ← b.sum_sq_inner_right uE, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [div_pow, inv_pow, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hδ)
      (sq_le_sq.mpr (by rw [abs_of_pos hδ, abs_of_pos (hA.eigenvalues_pos i)]; exact heig i))
  nlinarith [norm_nonneg (WithLp.toLp 2 (A⁻¹ *ᵥ u)),
    mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg uE)]

private lemma norm_toLp_inv_add_smul_one_mulVec_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {ε : ℝ} (hε : 0 < ε) (u : ι → ℝ) :
    ‖WithLp.toLp 2 ((A + ε • 1)⁻¹ *ᵥ u)‖ ≤ ε⁻¹ * ‖WithLp.toLp 2 u‖ := by
  have hAe_pos : (A + ε • 1).PosDef := hA.add_posSemidef (Matrix.PosSemidef.one.smul hε.le)
  have heig : ∀ i : ι, ε ≤ hAe_pos.isHermitian.eigenvalues i := fun i ↦ by
    set v := (hAe_pos.isHermitian.eigenvectorBasis i : ι → ℝ)
    have hvv : v ⬝ᵥ v = 1 := by
      have h1 := hAe_pos.isHermitian.eigenvectorBasis.inner_eq_one i
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [v] using h1
    have hquad : v ⬝ᵥ ((A + ε • 1) *ᵥ v) = hAe_pos.isHermitian.eigenvalues i := by
      rw [hAe_pos.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hvv, mul_one]
    have hA_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
      simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 v
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, hvv, mul_one] at hquad
    linarith
  exact norm_toLp_inv_mulVec_le hAe_pos hε heig u

private lemma quadForm_inv_perturb_le {P Q : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : Q.PosDef)
    {L Δ γ r : ℝ} (hL : 0 ≤ L) (hΔ : 0 ≤ Δ) (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (hP_op : ∀ w : ι → ℝ, ‖WithLp.toLp 2 (P⁻¹ *ᵥ w)‖ ≤ L * ‖WithLp.toLp 2 w‖)
    (hQ_op : ∀ w : ι → ℝ, ‖WithLp.toLp 2 (Q⁻¹ *ᵥ w)‖ ≤ L * ‖WithLp.toLp 2 w‖)
    (hPQ : ∀ w : ι → ℝ, ‖WithLp.toLp 2 ((Q - P) *ᵥ w)‖ ≤ Δ * ‖WithLp.toLp 2 w‖)
    {u v : ι → ℝ} (hu : ‖WithLp.toLp 2 u‖ ≤ γ) (hv : ‖WithLp.toLp 2 v‖ ≤ γ)
    (huv : ‖WithLp.toLp 2 (u - v)‖ ≤ r) :
    |u ⬝ᵥ (P⁻¹ *ᵥ u) - v ⬝ᵥ (Q⁻¹ *ᵥ v)| ≤ 2 * L * γ * r + L ^ 2 * γ ^ 2 * Δ := by
  have hPinv_symm : (P⁻¹)ᵀ = P⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.inv.isHermitian.eq
  have hinv_diff : P⁻¹ - Q⁻¹ = P⁻¹ * (Q - P) * Q⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'), Matrix.mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), Matrix.one_mul]
  have hsplit : u ⬝ᵥ (P⁻¹ *ᵥ u) - v ⬝ᵥ (Q⁻¹ *ᵥ v) =
      u ⬝ᵥ (P⁻¹ *ᵥ (u - v)) + (u - v) ⬝ᵥ (P⁻¹ *ᵥ v) +
        (P⁻¹ *ᵥ v) ⬝ᵥ ((Q - P) *ᵥ (Q⁻¹ *ᵥ v)) := by
    have h1 : u ⬝ᵥ (P⁻¹ *ᵥ u) - v ⬝ᵥ (P⁻¹ *ᵥ v) =
        u ⬝ᵥ (P⁻¹ *ᵥ (u - v)) + (u - v) ⬝ᵥ (P⁻¹ *ᵥ v) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
    have h2 : v ⬝ᵥ (P⁻¹ *ᵥ v) - v ⬝ᵥ (Q⁻¹ *ᵥ v) = (P⁻¹ *ᵥ v) ⬝ᵥ ((Q - P) *ᵥ (Q⁻¹ *ᵥ v)) := by
      rw [← dotProduct_sub, ← Matrix.sub_mulVec, hinv_diff, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hPinv_symm]
    linarith
  have hPv : ‖WithLp.toLp 2 (P⁻¹ *ᵥ v)‖ ≤ L * γ := (hP_op v).trans (mul_le_mul_of_nonneg_left hv hL)
  have hQv : ‖WithLp.toLp 2 (Q⁻¹ *ᵥ v)‖ ≤ L * γ := (hQ_op v).trans (mul_le_mul_of_nonneg_left hv hL)
  have hb1 : |u ⬝ᵥ (P⁻¹ *ᵥ (u - v))| ≤ L * γ * r := by
    have := (abs_dotProduct_le_norm_mul u _).trans (mul_le_mul hu
      ((hP_op (u - v)).trans (mul_le_mul_of_nonneg_left huv hL)) (norm_nonneg _) hγ)
    linarith
  have hb2 : |(u - v) ⬝ᵥ (P⁻¹ *ᵥ v)| ≤ L * γ * r := by
    have := (abs_dotProduct_le_norm_mul (u - v) _).trans (mul_le_mul huv hPv (norm_nonneg _) hr)
    linarith
  have hb3 : |(P⁻¹ *ᵥ v) ⬝ᵥ ((Q - P) *ᵥ (Q⁻¹ *ᵥ v))| ≤ L ^ 2 * γ ^ 2 * Δ := by
    have hmid := (hPQ _).trans (mul_le_mul_of_nonneg_left hQv hΔ)
    have := (abs_dotProduct_le_norm_mul _ _).trans
      (mul_le_mul hPv hmid (norm_nonneg _) (mul_nonneg hL hγ))
    nlinarith
  rw [hsplit]
  linarith [abs_add_le (u ⬝ᵥ (P⁻¹ *ᵥ (u - v)) + (u - v) ⬝ᵥ (P⁻¹ *ᵥ v))
    ((P⁻¹ *ᵥ v) ⬝ᵥ ((Q - P) *ᵥ (Q⁻¹ *ᵥ v))),
    abs_add_le (u ⬝ᵥ (P⁻¹ *ᵥ (u - v))) ((u - v) ⬝ᵥ (P⁻¹ *ᵥ v))]

private lemma regularized_quadForm_ge_of_min_eig_lt {X : Type*} [Nonempty ι]
    (g : X → ι → ℝ) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ)
    (hγ_bound : ∀ z : X, ‖WithLp.toLp 2 (g z)‖ ≤ γ)
    (hκ_bound : ∀ v : EuclideanSpace ℝ ι, ∃ z : X, κ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (g z)⟫_ℝ ^ 2)
    {x_max : X} (hmax : ∀ z : X, g z ⬝ᵥ (A⁻¹ *ᵥ g z) ≤ g x_max ⬝ᵥ (A⁻¹ *ᵥ g x_max))
    (hmin_lt : ∃ i : ι, hA.isHermitian.eigenvalues i <
      κ * (κ / (8 * ((Fintype.card ι : ℝ) + 1))) / (2 * γ ^ 2)) :
    2 * ((Fintype.card ι : ℝ) + 1) ≤
      g x_max ⬝ᵥ ((A + (κ / (8 * ((Fintype.card ι : ℝ) + 1))) • 1)⁻¹ *ᵥ g x_max) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set ε : ℝ := κ / (8 * (d + 1))
  set δ : ℝ := κ * ε / (2 * γ ^ 2)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hε_pos : 0 < ε := by positivity
  set b := hA.isHermitian.eigenvectorBasis
  set μ := hA.isHermitian.eigenvalues
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  obtain ⟨i₁, hi₁_lt⟩ := hmin_lt
  have hμ₀_lt : μ i₀ < δ := lt_of_le_of_lt (hi₀_min i₁ (Finset.mem_univ i₁)) hi₁_lt
  have hμ₀_pos : 0 < μ i₀ := hA.eigenvalues_pos i₀
  obtain ⟨z₀, hz₀⟩ := hκ_bound (b i₀)
  rw [b.orthonormal.1 i₀, one_pow, mul_one] at hz₀
  set α : ι → ℝ := fun i ↦ ⟪b i, WithLp.toLp 2 (g x_max)⟫_ℝ ^ 2
  have hsum_α_inv_ge : κ / μ i₀ ≤ ∑ i : ι, α i / μ i := by
    have h1 := div_le_div_of_nonneg_right hz₀ hμ₀_pos.le
    have h2 : ⟪b i₀, WithLp.toLp 2 (g z₀)⟫_ℝ ^ 2 / μ i₀ ≤
        ∑ i : ι, ⟪b i, WithLp.toLp 2 (g z₀)⟫_ℝ ^ 2 / μ i :=
      Finset.single_le_sum (f := fun i ↦ ⟪b i, WithLp.toLp 2 (g z₀)⟫_ℝ ^ 2 / μ i)
        (fun i _ ↦ div_nonneg (sq_nonneg _) (hA.eigenvalues_pos i).le) (Finset.mem_univ i₀)
    have h3 : ∑ i : ι, ⟪b i, WithLp.toLp 2 (g z₀)⟫_ℝ ^ 2 / μ i = g z₀ ⬝ᵥ (A⁻¹ *ᵥ g z₀) := by
      simpa using (quadForm_inv_add_smul_one_eq_sum hA le_rfl (g z₀)).symm
    have h4 : g x_max ⬝ᵥ (A⁻¹ *ᵥ g x_max) = ∑ i : ι, α i / μ i := by
      simpa [α] using quadForm_inv_add_smul_one_eq_sum hA le_rfl (g x_max)
    exact ((h1.trans h2).trans (h3 ▸ hmax z₀)).trans h4.le
  have hsum_α_le : ∑ i : ι, α i ≤ γ ^ 2 := by
    rw [show ∑ i : ι, α i = ‖WithLp.toLp 2 (g x_max)‖ ^ 2 from b.sum_sq_inner_right _]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hγ]; exact hγ_bound x_max)
  let J : Finset ι := Finset.univ.filter fun i ↦ μ i ≤ ε
  have hJc_le : ∑ i ∈ Jᶜ, α i / μ i ≤ γ ^ 2 / ε := by
    have hstep : ∑ i ∈ Jᶜ, α i / μ i ≤ ∑ i ∈ Jᶜ, α i / ε := Finset.sum_le_sum fun i hi ↦
      div_le_div_of_nonneg_left (sq_nonneg _) hε_pos (lt_of_not_ge fun hle ↦
        (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)).le
    have hsub : ∑ i ∈ Jᶜ, α i / ε ≤ (∑ i : ι, α i) / ε := by
      rw [Finset.sum_div]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ div_nonneg (sq_nonneg _) hε_pos.le
    exact (hstep.trans hsub).trans (div_le_div_of_nonneg_right hsum_α_le hε_pos.le)
  have hγ2_lt : γ ^ 2 / ε < κ / (2 * μ i₀) := by
    rw [div_lt_div_iff₀ hε_pos (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hμ₀_lt (by positivity : 0 < 2 * γ ^ 2)
    have hδ_eq : 2 * γ ^ 2 * δ = κ * ε := by dsimp [δ]; field_simp [hγ.ne']
    linarith
  have hJ_inv_ge : κ / (2 * μ i₀) ≤ ∑ i ∈ J, α i / μ i := by
    linarith [Finset.sum_add_sum_compl J (fun i ↦ α i / μ i),
      show κ / μ i₀ - κ / (2 * μ i₀) = κ / (2 * μ i₀) by ring]
  have hJ_sum_ge : κ / 2 ≤ ∑ i ∈ J, α i := by
    have hle : ∑ i ∈ J, α i / μ i ≤ (∑ i ∈ J, α i) / μ i₀ := by
      rw [Finset.sum_div]
      exact Finset.sum_le_sum fun i _ ↦
        div_le_div_of_nonneg_left (sq_nonneg _) hμ₀_pos (hi₀_min i (Finset.mem_univ i))
    have hcomb := (div_le_div_iff₀ (by positivity) hμ₀_pos).mp (hJ_inv_ge.trans hle)
    nlinarith
  rw [quadForm_inv_add_smul_one_eq_sum hA hε_pos.le (g x_max)]
  have hge1 : ∑ i ∈ J, α i / (μ i + ε) ≤ ∑ i : ι, α i / (μ i + ε) :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦
      div_nonneg (sq_nonneg _) (add_pos (hA.eigenvalues_pos i) hε_pos).le
  have hge2 : (∑ i ∈ J, α i) / (2 * ε) ≤ ∑ i ∈ J, α i / (μ i + ε) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i hi ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      (add_pos (hA.eigenvalues_pos i) hε_pos) (by linarith [(Finset.mem_filter.mp hi).2])
  have hge3 : 2 * (d + 1) ≤ (∑ i ∈ J, α i) / (2 * ε) := by
    have h1 := div_le_div_of_nonneg_right hJ_sum_ge (by positivity : 0 ≤ 2 * ε)
    have h2 : (κ / 2) / (2 * ε) = 2 * (d + 1) := by
      dsimp [ε]; field_simp [hκ.ne', (by positivity : (0 : ℝ) < d + 1).ne']; ring
    linarith
  exact (hge3.trans hge2).trans hge1

end SpectralRegularization

/-! ### 3. Pathwise and Almost-Sure Convergence of Adaptive Wynn Paths -/

section AdaptiveWynnConvergence

variable {X Θ ι : Type*}

private lemma norm_toLp_elemInfoMatrix_sub_mulVec_le [Fintype ι] {a b : ι → ℝ} {γ r : ℝ}
    (ha : ‖WithLp.toLp 2 a‖ ≤ γ) (hb : ‖WithLp.toLp 2 b‖ ≤ γ)
    (hab : ‖WithLp.toLp 2 (a - b)‖ ≤ r) (w : ι → ℝ) :
    ‖WithLp.toLp 2 ((elemInfoMatrix a - elemInfoMatrix b) *ᵥ w)‖ ≤
      2 * γ * r * ‖WithLp.toLp 2 w‖ := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans ha
  have hr : 0 ≤ r := (norm_nonneg _).trans hab
  have hvec : WithLp.toLp 2 ((elemInfoMatrix a - elemInfoMatrix b) *ᵥ w) =
      ((a - b) ⬝ᵥ w) • WithLp.toLp 2 a + (b ⬝ᵥ w) • WithLp.toLp 2 (a - b) := by
    ext i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, elemInfoMatrix_mulVec, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_add, WithLp.ofLp_smul, sub_dotProduct]
    change a ⬝ᵥ w * a i - b ⬝ᵥ w * b i = (a ⬝ᵥ w - b ⬝ᵥ w) * a i + b ⬝ᵥ w * (a i - b i)
    ring
  rw [hvec]
  calc
    ‖((a - b) ⬝ᵥ w) • WithLp.toLp 2 a + (b ⬝ᵥ w) • WithLp.toLp 2 (a - b)‖
        ≤ ‖((a - b) ⬝ᵥ w) • WithLp.toLp 2 a‖ + ‖(b ⬝ᵥ w) • WithLp.toLp 2 (a - b)‖ :=
      norm_add_le _ _
    _ = |(a - b) ⬝ᵥ w| * ‖WithLp.toLp 2 a‖ + |b ⬝ᵥ w| * ‖WithLp.toLp 2 (a - b)‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    _ ≤ (r * ‖WithLp.toLp 2 w‖) * γ + (γ * ‖WithLp.toLp 2 w‖) * r := add_le_add
        (mul_le_mul ((abs_dotProduct_le_norm_mul (a - b) w).trans
          (mul_le_mul_of_nonneg_right hab (norm_nonneg _))) ha (norm_nonneg _)
          (mul_nonneg hr (norm_nonneg _)))
        (mul_le_mul ((abs_dotProduct_le_norm_mul b w).trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) hab (norm_nonneg _)
          (mul_nonneg hγ (norm_nonneg _)))
    _ = 2 * γ * r * ‖WithLp.toLp 2 w‖ := by ring

private lemma norm_toLp_empiricalInfoMatrix_sub_mulVec_le [Fintype ι] {f g : X → ι → ℝ}
    {γ r : ℝ} (hf : ∀ z, ‖WithLp.toLp 2 (f z)‖ ≤ γ) (hg : ∀ z, ‖WithLp.toLp 2 (g z)‖ ≤ γ)
    (hfg : ∀ z, ‖WithLp.toLp 2 (f z - g z)‖ ≤ r) (x : ℕ → X) {n : ℕ} (hn : 0 < n) (w : ι → ℝ) :
    ‖WithLp.toLp 2 ((empiricalInfoMatrix f x n - empiricalInfoMatrix g x n) *ᵥ w)‖ ≤
      2 * γ * r * ‖WithLp.toLp 2 w‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrew : WithLp.toLp 2 ((empiricalInfoMatrix f x n - empiricalInfoMatrix g x n) *ᵥ w) =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 n,
        WithLp.toLp 2 ((elemInfoMatrix (f (x i)) - elemInfoMatrix (g (x i))) *ᵥ w) := by
    ext j
    simp only [empiricalInfoMatrix_def, ← smul_sub, ← Finset.sum_sub_distrib, Matrix.smul_mulVec,
      Matrix.sum_mulVec, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsum_le : ‖∑ i ∈ Finset.Icc 1 n,
        WithLp.toLp 2 ((elemInfoMatrix (f (x i)) - elemInfoMatrix (g (x i))) *ᵥ w)‖ ≤
      (n : ℝ) * (2 * γ * r * ‖WithLp.toLp 2 w‖) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      norm_toLp_elemInfoMatrix_sub_mulVec_le (hf (x i)) (hg (x i)) (hfg (x i)) w).trans
      (by simp [Nat.card_Icc])
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn_pos.le)).trans
    (by field_simp [hn_pos.ne']; rfl)

private lemma eventually_uniform_norm_sub_le [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Θ] [Fintype ι] (f : Θ → X → ι → ℝ)
    (hf : Continuous (Function.uncurry f)) {θ : ℕ → Θ} {θ_bar : Θ}
    (hθ : Tendsto θ atTop (𝓝 θ_bar)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ z : X, ‖WithLp.toLp 2 (f (θ n) z - f θ_bar z)‖ ≤ r := by
  let φ : Θ × X → ℝ := fun p ↦ ‖WithLp.toLp 2 (f p.1 p.2 - f θ_bar p.2)‖
  have hφ_cont : Continuous φ :=
    (((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp hf).sub
      ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp
        (hf.comp (continuous_const.prodMk continuous_snd)))).norm
  have hsub : ({θ_bar} : Set Θ) ×ˢ (Set.univ : Set X) ⊆ {p : Θ × X | φ p < r} := by
    rintro ⟨τ, z⟩ ⟨hτ, _⟩
    have hτeq : τ = θ_bar := Set.mem_singleton_iff.mp hτ
    change φ (τ, z) < r
    rw [hτeq]; dsimp only [φ]; rw [sub_self]; simpa using hr
  obtain ⟨U, V, hU_open, _, hθU, hV_univ, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (isOpen_lt hφ_cont continuous_const)
      hsub
  filter_upwards [hθ.eventually (hU_open.mem_nhds (hθU rfl))] with n hn z
  exact (hUV (Set.mk_mem_prod hn (hV_univ (Set.mem_univ z)))).le

private lemma exists_norm_le_and_quadForm_ge_at [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    [Fintype ι] [Nonempty ι] (g : X → ι → ℝ) (hg : Continuous g)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤) :
    ∃ γ κ : ℝ, 0 < γ ∧ 0 < κ ∧ κ ≤ γ ^ 2 ∧
      (∀ z : X, ‖WithLp.toLp 2 (g z)‖ ≤ γ) ∧
      (∀ v : EuclideanSpace ℝ ι, ∃ z : X, κ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (g z)⟫_ℝ ^ 2) := by
  let p : ℕ := Fintype.card ι
  have _ : NeZero p := ⟨Fintype.card_ne_zero⟩
  let eL : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)
  let F : Unit → X → EuclideanSpace ℝ (Fin p) := fun _ z ↦ eL (WithLp.toLp 2 (g z))
  have hF_cont : Continuous (Function.uncurry F) :=
    eL.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp (hg.comp continuous_snd))
  have hF_span : ∀ u : Unit, Submodule.span ℝ (Set.range (F u)) = ⊤ := fun _ ↦ by
    rw [eq_top_iff]; intro w _
    have hmem : WithLp.ofLp (eL.symm w) ∈ Submodule.span ℝ (Set.range g) :=
      hspan ▸ Submodule.mem_top
    rw [← show eL (WithLp.toLp 2 (WithLp.ofLp (eL.symm w))) = w by simp]
    refine Submodule.span_induction (p := fun a _ ↦
        eL (WithLp.toLp 2 a) ∈ Submodule.span ℝ (Set.range (F ())))
      (by rintro _ ⟨z, rfl⟩; exact Submodule.subset_span ⟨z, rfl⟩) (by simp)
      (fun a b _ _ ha hb ↦ by
        rw [show WithLp.toLp 2 (a + b) = WithLp.toLp 2 a + WithLp.toLp 2 b by rfl, map_add]
        exact Submodule.add_mem _ ha hb)
      (fun r a _ ha ↦ by
        rw [show WithLp.toLp 2 (r • a) = r • WithLp.toLp 2 a by rfl, map_smul]
        exact Submodule.smul_mem _ r ha) hmem
  obtain ⟨γ, κ, hγ, hκ, hκγ, hγ_b, hκ_b⟩ :=
    exists_norm_le_and_quadForm_ge_of_compact F hF_cont hF_span
  refine ⟨γ, κ, hγ, hκ, hκγ, fun z ↦ by simpa [F, eL.norm_map] using hγ_b () z, fun v ↦ ?_⟩
  obtain ⟨z, hz⟩ := hκ_b () (eL v)
  exact ⟨z, by simpa [F, eL.norm_map, eL.inner_map_map] using hz⟩

private lemma eigenvalues_ge_half_of_sub_op_le [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) {δ : ℝ}
    (hA_eig : ∀ i : ι, δ ≤ hA.isHermitian.eigenvalues i)
    (hBA_op : ∀ w : ι → ℝ, ‖WithLp.toLp 2 ((A - B) *ᵥ w)‖ ≤ (δ / 2) * ‖WithLp.toLp 2 w‖) :
    ∀ i : ι, δ / 2 ≤ hB.isHermitian.eigenvalues i := by
  intro i
  set v := (hB.isHermitian.eigenvectorBasis i : ι → ℝ)
  have hvv : v ⬝ᵥ v = 1 := by
    have h1 := hB.isHermitian.eigenvectorBasis.inner_eq_one i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [v] using h1
  have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := hB.isHermitian.eigenvectorBasis.orthonormal.1 i
  have hB_val : v ⬝ᵥ (B *ᵥ v) = hB.isHermitian.eigenvalues i := by
    rw [hB.isHermitian.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  have hA_ge : δ ≤ v ⬝ᵥ (A *ᵥ v) := by
    set bA := hA.isHermitian.eigenvectorBasis
    set μA := hA.isHermitian.eigenvalues
    set vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    have hAv : WithLp.toLp 2 (A *ᵥ v) = ∑ j : ι, (⟪bA j, vE⟫_ℝ * μA j) • bA j := by
      have hdecomp : v = ∑ j : ι, ⟪bA j, vE⟫_ℝ • (bA j : ι → ℝ) := by
        simpa [vE] using congrArg WithLp.ofLp (bA.sum_repr' vE).symm
      have hvec : A *ᵥ v = ∑ j : ι, (⟪bA j, vE⟫_ℝ * μA j) • (bA j : ι → ℝ) := by
        conv_lhs => rw [hdecomp]
        rw [Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [Matrix.mulVec_smul, hA.isHermitian.mulVec_eigenvectorBasis j, smul_smul]
      rw [hvec]; ext k; simp
    have hquad : v ⬝ᵥ (A *ᵥ v) = ∑ j : ι, μA j * ⟪bA j, vE⟫_ℝ ^ 2 := by
      have h1 : v ⬝ᵥ (A *ᵥ v) = ⟪vE, WithLp.toLp 2 (A *ᵥ v)⟫_ℝ := by
        simp [vE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [h1, hAv, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [inner_smul_right, real_inner_comm vE (bA j)]; ring
    have hpars : ∑ j : ι, ⟪bA j, vE⟫_ℝ ^ 2 = 1 := by
      rw [bA.sum_sq_inner_right vE, hv_norm, one_pow]
    rw [hquad]
    calc
      δ = ∑ j : ι, δ * ⟪bA j, vE⟫_ℝ ^ 2 := by rw [← Finset.mul_sum, hpars, mul_one]
      _ ≤ ∑ j : ι, μA j * ⟪bA j, vE⟫_ℝ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hA_eig j) (sq_nonneg _)
  have hdiff_le : |v ⬝ᵥ (A *ᵥ v) - v ⬝ᵥ (B *ᵥ v)| ≤ δ / 2 := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]
    have h1 := (abs_dotProduct_le_norm_mul v _).trans
      (mul_le_mul_of_nonneg_left (hBA_op v) (norm_nonneg _))
    rwa [hv_norm, one_mul, mul_one] at h1
  linarith [(abs_le.mp hdiff_le).2]

private lemma tendsto_of_det_tendsto_in_convexHull [TopologicalSpace X] [CompactSpace X]
    [Fintype ι] [DecidableEq ι] (g : X → ι → ℝ) (hg : Continuous g)
    {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal g ξ_star)
    {B : ℕ → Matrix ι ι ℝ} {n_st : ℕ}
    (hmem : ∀ n, n_st ≤ n → B n ∈ convexHull ℝ (Set.range (fun z : X ↦ elemInfoMatrix (g z))))
    (hdet : Tendsto (fun n : ℕ ↦ (B n).det) atTop (𝓝 (infoMatrix g ξ_star).det)) :
    Tendsto B atTop (𝓝 (infoMatrix g ξ_star)) := by
  classical
  set M_star : Matrix ι ι ℝ := infoMatrix g ξ_star
  let Φ : X → Matrix ι ι ℝ := fun z ↦ elemInfoMatrix (g z)
  have hΦ_cont : Continuous Φ :=
    continuous_matrix fun i j ↦ ((continuous_apply i).comp hg).mul ((continuous_apply j).comp hg)
  have hK_cpt : IsCompact (convexHull ℝ (Set.range Φ)) := (isCompact_range hΦ_cont).convexHull
  rw [tendsto_nhds]; intro U hU_open hM_star_U; by_contra hnot_ev
  have hfreq : ∃ᶠ n in atTop, n_st ≤ n ∧ B n ∉ U := Filter.frequently_atTop.mpr fun N ↦ by
    by_contra hnone; push Not at hnone; apply hnot_ev
    filter_upwards [Filter.eventually_ge_atTop (max N n_st)] with n hn
    exact hnone n ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  let G : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | n_st ≤ n ∧ B n ∉ U}
  have _ : G.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have _ : (Filter.map B G).NeBot := Filter.NeBot.map inferInstance B
  have hFG_le : Filter.map B G ≤ 𝓟 (convexHull ℝ (Set.range Φ) \ U) :=
    Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <| Filter.mem_inf_of_right fun n ⟨hn, hU⟩ ↦
      ⟨hmem n hn, hU⟩
  obtain ⟨M₀, hM₀_KU, hM₀_cl⟩ := (hK_cpt.diff hU_open) (f := Filter.map B G) hFG_le
  have hdet_cl : ClusterPt M₀.det (Filter.map (fun n ↦ (B n).det) G) := by
    simpa [Filter.map_map, Function.comp_def] using
      hM₀_cl.map (continuous_id.matrix_det.continuousAt) Filter.tendsto_map
  have hM₀_det : M₀.det = M_star.det := eq_of_nhds_neBot (hdet_cl.mono (hdet.mono_left inf_le_left))
  obtain ⟨κ_idx, _, w, z, hw0, hw1, hz, rfl⟩ :=
    (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hM₀_KU.1
  choose x_c hx_c using fun i : κ_idx ↦ hz i
  let ξ₀ : DiscreteDesign X := DiscreteDesign.finsetComb Finset.univ w
    (fun i ↦ DiscreteDesign.dirac (x_c i)) (fun i _ ↦ hw0 i) hw1
  have hM₀_eq : infoMatrix g ξ₀ = ∑ i : κ_idx, w i • z i := by
    rw [infoMatrix_finsetComb]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [infoMatrix_dirac]; exact congrArg (w i • ·) (hx_c i)
  have hξ₀_opt : IsLocallyDOptimal g ξ₀ :=
    ⟨(infoMatrix_posSemidef g ξ₀).posDef_iff_det_ne_zero.mpr
      (by rw [hM₀_eq, hM₀_det]; exact hopt.1.det_pos.ne'),
     fun ξ ↦ by rw [hM₀_eq, hM₀_det]; exact hopt.2 ξ⟩
  exact hM₀_KU.2 ((hM₀_eq ▸ hξ₀_opt.infoMatrix_eq hopt).symm ▸ hM_star_U)

/-- **Adaptive Wynn Algorithm Convergence Theorem** (Freise–Gaffke–Schwabe 2019, Corollary 3.2):
on a compact nonempty design space `X`, if `f : Θ → X → ι → ℝ` (`[Nonempty ι]`) is jointly
continuous, `Set.range (f θ_bar)` spans `ι → ℝ`, `x` is an adaptive Wynn path driven by `θ`,
`θ n → θ_bar`, and `ξ_star` is locally $D$-optimal for `f θ_bar`, then the empirical information
matrices `empiricalInfoMatrix (f θ_bar) x n` converge to the unique optimal information matrix
`infoMatrix (f θ_bar) ξ_star`. -/
theorem tendsto_infoMatrix_empirical_of_isAdaptiveWynnPath
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [TopologicalSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : Θ → X → ι → ℝ) (hf : Continuous (Function.uncurry f))
    {n_st : ℕ} {x : ℕ → X} {θ : ℕ → Θ} {θ_bar : Θ}
    (hspan : Submodule.span ℝ (Set.range (f θ_bar)) = ⊤)
    (hpath : IsAdaptiveWynnPath f n_st x θ)
    (hθ : Tendsto θ atTop (𝓝 θ_bar))
    {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal (f θ_bar) ξ_star) :
    Tendsto (fun n : ℕ ↦ empiricalInfoMatrix (f θ_bar) x n) atTop
      (𝓝 (infoMatrix (f θ_bar) ξ_star)) := by
  classical
  set M_star : Matrix ι ι ℝ := infoMatrix (f θ_bar) ξ_star
  set A : ℕ → Matrix ι ι ℝ := fun n ↦ empiricalInfoMatrix (f (θ n)) x n
  set B : ℕ → Matrix ι ι ℝ := fun n ↦ empiricalInfoMatrix (f θ_bar) x n
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hn_st : 1 ≤ n_st := hpath.1
  have hB_pos : ∀ n, n_st ≤ n → (B n).PosDef :=
    empiricalInfoMatrix_posDef_of_ge (f θ_bar) x hn_st (hpath.2.1 θ_bar)
  have hA_pos : ∀ n, n_st ≤ n → (A n).PosDef := fun n hn ↦
    empiricalInfoMatrix_posDef_of_ge (f (θ n)) x hn_st (hpath.2.1 (θ n)) n hn
  have hf_bar_cont : Continuous (f θ_bar) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨γ₀, κ₀, hγ₀, hκ₀, _, hγ₀_b, hκ₀_b⟩ :=
    exists_norm_le_and_quadForm_ge_at (f θ_bar) hf_bar_cont hspan
  set γ : ℝ := 2 * γ₀
  set κ : ℝ := κ₀ / 4
  have hγ : 0 < γ := by positivity
  have hκ : 0 < κ := by positivity
  set ε : ℝ := κ / (8 * (d + 1))
  set δ : ℝ := κ * ε / (2 * γ ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hL_le (n : ℕ) (hn : n_st ≤ n) : Real.log (B n).det ≤ Real.log M_star.det := by
    have hn_pos : 0 < n := lt_of_lt_of_le hn_st hn
    exact (Real.log_le_log_iff (hB_pos n hn).det_pos hopt.1.det_pos).mpr <| by
      simpa only [B, empiricalInfoMatrix_eq_infoMatrix (f θ_bar) x hn_pos] using
        hopt.2 (DiscreteDesign.empirical n hn_pos x)
  have hlog_det_tendsto :
      Tendsto (fun n : ℕ ↦ Real.log (B n).det) atTop (𝓝 (Real.log M_star.det)) := by
    rw [Metric.tendsto_atTop]; intro η_raw hη_raw
    set η : ℝ := min η_raw 1
    have hη_pos : 0 < η := lt_min hη_raw zero_lt_one
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hη_le_raw : η ≤ η_raw := min_le_left _ _
    let r₁ : ℝ := min γ₀ (Real.sqrt κ₀ / 2)
    let r₂ : ℝ := 1 / (2 * ε⁻¹ * γ + 2 * ε⁻¹ ^ 2 * γ ^ 3 + 1)
    let r₃ : ℝ := δ / (4 * γ)
    let r₄ : ℝ := (η / 8) / (2 * (2 / δ) * γ + 2 * (2 / δ) ^ 2 * γ ^ 3 + 1)
    let r : ℝ := min (min r₁ r₂) (min r₃ r₄)
    have hr_pos : 0 < r :=
      lt_min (lt_min (lt_min hγ₀ (half_pos (Real.sqrt_pos.mpr hκ₀))) (by positivity))
        (lt_min (by positivity) (by positivity))
    obtain ⟨N₁, hN₁⟩ :=
      Filter.eventually_atTop.mp (eventually_uniform_norm_sub_le f hf hθ hr_pos)
    let M₁ : ℕ := Nat.ceil (2 * d / η) + 1
    let M₂ : ℕ := Nat.ceil (8 * (d + 1) ^ 2 / η) + 1
    let N₂ : ℕ := max (max n_st N₁) (max M₁ M₂)
    have hN₂_nst : n_st ≤ N₂ := (le_max_left _ _).trans (le_max_left _ _)
    have hN₂_N₁ : N₁ ≤ N₂ := (le_max_right _ _).trans (le_max_left _ _)
    have hN₂_M₁ : M₁ ≤ N₂ := (le_max_left _ _).trans (le_max_right _ _)
    have hN₂_M₂ : M₂ ≤ N₂ := (le_max_right _ _).trans (le_max_right _ _)
    have hd_step_ge : ∀ n, N₂ ≤ n → Real.log (B n).det ≤ Real.log M_star.det - η / 2 →
        d + η / 4 ≤ f θ_bar (x (n + 1)) ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar (x (n + 1))) := by
      intro n hn hlog_gap
      have hn_nst : n_st ≤ n := hN₂_nst.trans hn
      have hn_pos : 0 < n := lt_of_lt_of_le hn_st hn_nst
      have hdiff_r := hN₁ n (hN₂_N₁.trans hn)
      have hbar_γ : ∀ z : X, ‖WithLp.toLp 2 (f θ_bar z)‖ ≤ γ := fun z ↦
        (hγ₀_b z).trans (by dsimp [γ]; linarith)
      have hθn_γ : ∀ z : X, ‖WithLp.toLp 2 (f (θ n) z)‖ ≤ γ := fun z ↦ by
        have htri : ‖WithLp.toLp 2 (f (θ n) z)‖ ≤
            ‖WithLp.toLp 2 (f θ_bar z)‖ + ‖WithLp.toLp 2 (f (θ n) z - f θ_bar z)‖ :=
          (show WithLp.toLp 2 (f (θ n) z) =
            WithLp.toLp 2 (f θ_bar z) + WithLp.toLp 2 (f (θ n) z - f θ_bar z) by ext i; simp) ▸
            norm_add_le _ _
        have hr_γ₀ : r ≤ γ₀ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        linarith [hγ₀_b z, hdiff_r z, hr_γ₀]
      have hAB_op : ∀ w : ι → ℝ,
          ‖WithLp.toLp 2 ((B n - A n) *ᵥ w)‖ ≤ (2 * γ * r) * ‖WithLp.toLp 2 w‖ := fun w ↦
        norm_toLp_empiricalInfoMatrix_sub_mulVec_le hbar_γ hθn_γ (fun z ↦ by
          rw [show WithLp.toLp 2 (f θ_bar z - f (θ n) z) =
            -WithLp.toLp 2 (f (θ n) z - f θ_bar z) by ext i; simp, norm_neg]; exact hdiff_r z)
          x hn_pos w
      have hBA_op : ∀ w : ι → ℝ,
          ‖WithLp.toLp 2 ((A n - B n) *ᵥ w)‖ ≤ (2 * γ * r) * ‖WithLp.toLp 2 w‖ := fun w ↦
        norm_toLp_empiricalInfoMatrix_sub_mulVec_le hθn_γ hbar_γ hdiff_r x hn_pos w
      by_cases hcaseA : ∃ i : ι, (hA_pos n hn_nst).isHermitian.eigenvalues i < δ
      · have hκ_θn : ∀ v : EuclideanSpace ℝ ι,
            ∃ z : X, κ * ‖v‖ ^ 2 ≤ ⟪v, WithLp.toLp 2 (f (θ n) z)⟫_ℝ ^ 2 := fun v ↦ by
          obtain ⟨z, hz⟩ := hκ₀_b v
          refine ⟨z, ?_⟩
          have hsqrt_le : Real.sqrt κ₀ * ‖v‖ ≤ |⟪v, WithLp.toLp 2 (f θ_bar z)⟫_ℝ| := by
            have h1 : (Real.sqrt κ₀ * ‖v‖) ^ 2 ≤ |⟪v, WithLp.toLp 2 (f θ_bar z)⟫_ℝ| ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hκ₀.le, sq_abs]; exact hz
            nlinarith [mul_nonneg (Real.sqrt_nonneg κ₀) (norm_nonneg v),
              abs_nonneg ⟪v, WithLp.toLp 2 (f θ_bar z)⟫_ℝ]
          have hdiff_in : |⟪v, WithLp.toLp 2 (f (θ n) z)⟫_ℝ - ⟪v, WithLp.toLp 2 (f θ_bar z)⟫_ℝ| ≤
              r * ‖v‖ := by
            rw [← inner_sub_right, show WithLp.toLp 2 (f (θ n) z) - WithLp.toLp 2 (f θ_bar z) =
              WithLp.toLp 2 (f (θ n) z - f θ_bar z) by ext i; simp]
            exact (abs_real_inner_le_norm _ _).trans
              (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hdiff_r z) (norm_nonneg v))
          have hr_k : r ≤ Real.sqrt κ₀ / 2 :=
            ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
          have habs_ge : (Real.sqrt κ₀ / 2) * ‖v‖ ≤ |⟪v, WithLp.toLp 2 (f (θ n) z)⟫_ℝ| := by
            have htri := abs_sub_abs_le_abs_sub ⟪v, WithLp.toLp 2 (f θ_bar z)⟫_ℝ
              ⟪v, WithLp.toLp 2 (f (θ n) z)⟫_ℝ
            rw [abs_sub_comm] at htri
            linarith [mul_le_mul_of_nonneg_right hr_k (norm_nonneg v)]
          have hlhs : ((Real.sqrt κ₀ / 2) * ‖v‖) ^ 2 = κ * ‖v‖ ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hκ₀.le]; dsimp [κ]; ring
          rw [← hlhs, ← sq_abs ⟪v, WithLp.toLp 2 (f (θ n) z)⟫_ℝ]
          nlinarith [mul_nonneg (div_nonneg (Real.sqrt_nonneg κ₀) (by norm_num : (0 : ℝ) ≤ 2))
            (norm_nonneg v), abs_nonneg ⟪v, WithLp.toLp 2 (f (θ n) z)⟫_ℝ]
        have hreg := regularized_quadForm_ge_of_min_eig_lt (f (θ n)) (hA_pos n hn_nst) hγ hκ
          hθn_γ hκ_θn (hpath.2.2 n hn_nst) hcaseA
        have hpert := quadForm_inv_perturb_le
          ((hA_pos n hn_nst).add_posSemidef (Matrix.PosSemidef.one.smul hε_pos.le))
          ((hB_pos n hn_nst).add_posSemidef (Matrix.PosSemidef.one.smul hε_pos.le))
          (inv_nonneg.mpr hε_pos.le) (by positivity : (0 : ℝ) ≤ 2 * γ * r) hγ.le hr_pos.le
          (norm_toLp_inv_add_smul_one_mulVec_le (hA_pos n hn_nst) hε_pos)
          (norm_toLp_inv_add_smul_one_mulVec_le (hB_pos n hn_nst) hε_pos)
          (fun w ↦ by rw [show (B n + ε • 1) - (A n + ε • 1) = B n - A n by abel]; exact hAB_op w)
          (hθn_γ (x (n + 1))) (hbar_γ (x (n + 1))) (hdiff_r (x (n + 1)))
        have hpert_le1 : 2 * ε⁻¹ * γ * r + ε⁻¹ ^ 2 * γ ^ 2 * (2 * γ * r) ≤ 1 := by
          have hden : 0 < 2 * ε⁻¹ * γ + 2 * ε⁻¹ ^ 2 * γ ^ 3 + 1 := by positivity
          have h1 := mul_le_mul_of_nonneg_right
            ((min_le_left _ _).trans (min_le_right _ _) : r ≤ r₂) hden.le
          dsimp [r₂] at h1; rw [one_div_mul_cancel hden.ne'] at h1; nlinarith [hr_pos]
        have hmono := quadForm_inv_add_smul_one_le (hB_pos n hn_nst) hε_pos.le (f θ_bar (x (n + 1)))
        linarith [(abs_le.mp (hpert.trans hpert_le1)).2]
      · push Not at hcaseA
        have h2γr_le : 2 * γ * r ≤ δ / 2 := by
          have h3 := mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans (min_le_left _ _) : r ≤ r₃) (by positivity : (0 : ℝ) ≤ 2 * γ)
          dsimp [r₃] at h3
          have h4 : 2 * γ * (δ / (4 * γ)) = δ / 2 := by field_simp [hγ.ne']; ring
          linarith
        have hB_eig := eigenvalues_ge_half_of_sub_op_le (hA_pos n hn_nst) (hB_pos n hn_nst) hcaseA
          fun w ↦ (hBA_op w).trans (mul_le_mul_of_nonneg_right h2γr_le (norm_nonneg _))
        have hA_op (w : ι → ℝ) :
            ‖WithLp.toLp 2 ((A n)⁻¹ *ᵥ w)‖ ≤ (2 / δ) * ‖WithLp.toLp 2 w‖ :=
          (norm_toLp_inv_mulVec_le (hA_pos n hn_nst) hδ_pos hcaseA w).trans
            (mul_le_mul_of_nonneg_right (by
              rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hδ_pos.le)
              (norm_nonneg _))
        have hB_op (w : ι → ℝ) :
            ‖WithLp.toLp 2 ((B n)⁻¹ *ᵥ w)‖ ≤ (2 / δ) * ‖WithLp.toLp 2 w‖ := by
          have h1 := norm_toLp_inv_mulVec_le (hB_pos n hn_nst) (half_pos hδ_pos) hB_eig w
          rwa [show (δ / 2)⁻¹ = 2 / δ by rw [inv_div]] at h1
        have hpert_bound : 2 * (2 / δ) * γ * r + (2 / δ) ^ 2 * γ ^ 2 * (2 * γ * r) ≤ η / 8 := by
          have hden : 0 < 2 * (2 / δ) * γ + 2 * (2 / δ) ^ 2 * γ ^ 3 + 1 := by positivity
          have h1 := mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_right _ _) : r ≤ r₄) hden.le
          dsimp [r₄] at h1; rw [div_mul_cancel₀ _ hden.ne'] at h1; nlinarith [hr_pos]
        have hpert_z (z : X) :
            |f (θ n) z ⬝ᵥ ((A n)⁻¹ *ᵥ f (θ n) z) - f θ_bar z ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar z)| ≤
              η / 8 :=
          (quadForm_inv_perturb_le (hA_pos n hn_nst) (hB_pos n hn_nst) (by positivity)
            (by positivity) hγ.le hr_pos.le hA_op hB_op hAB_op (hθn_γ z) (hbar_γ z)
            (hdiff_r z)).trans hpert_bound
        have htr_ge : η / 2 ≤ Matrix.trace ((B n)⁻¹ * (M_star - B n)) := by
          linarith [Matrix.log_det_le_add_trace_mul_sub (hB_pos n hn_nst) hopt.1]
        have htr_eq : Matrix.trace ((B n)⁻¹ * (M_star - B n)) =
            (∑ z ∈ ξ_star.support, ξ_star z * (f θ_bar z ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar z))) - d := by
          rw [Matrix.mul_sub, Matrix.trace_sub, trace_mul_infoMatrix,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hB_pos n hn_nst).det_pos.ne'),
            Matrix.trace_one]
        have hex_z : ∃ z : X, d + η / 2 ≤ f θ_bar z ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar z) := by
          by_contra hall; push Not at hall
          have hsum_lt : ∑ z ∈ ξ_star.support,
                ξ_star z * (f θ_bar z ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar z)) <
              ∑ z ∈ ξ_star.support, ξ_star z * (d + η / 2) :=
            Finset.sum_lt_sum_of_nonempty ξ_star.support_nonempty fun z hz ↦
              mul_lt_mul_of_pos_left (hall z) (ξ_star.apply_pos_of_mem_support hz)
          rw [← Finset.sum_mul, ξ_star.sum_support_eq_one, one_mul] at hsum_lt; linarith
        obtain ⟨z_star, hz_star⟩ := hex_z
        linarith [(abs_le.mp (hpert_z z_star)).1, hpath.2.2 n hn_nst z_star,
          (abs_le.mp (hpert_z (x (n + 1)))).2]
    have hinc_good : ∀ n, N₂ ≤ n → Real.log (B n).det ≤ Real.log M_star.det - η / 2 →
        (η / 8) * (n : ℝ)⁻¹ ≤ Real.log (B (n + 1)).det - Real.log (B n).det := by
      intro n hn hgap
      have hn_nst : n_st ≤ n := hN₂_nst.trans hn
      have hn_pos : 0 < n := lt_of_lt_of_le hn_st hn_nst
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [log_det_empiricalInfoMatrix_succ_sub (f θ_bar) x hn_pos (hB_pos n hn_nst)]
      have hlog1 : Real.log (1 + (n : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (n : ℝ)⁻¹)]
      set u : ℝ := (d + η / 4) / (n : ℝ)
      have hlog2 : u / (1 + u) ≤
          Real.log (1 + (f θ_bar (x (n + 1)) ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar (x (n + 1)))) / (n : ℝ)) := by
        have hmon := Real.log_le_log (by positivity : (0 : ℝ) < 1 + u)
          (add_le_add_right (div_le_div_of_nonneg_right (hd_step_ge n hn hgap) hn_real.le) 1)
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + u))
        rw [Real.log_inv] at h
        have heq : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
          field_simp [(by positivity : (0 : ℝ) < 1 + u).ne']; ring
        linarith
      have hmul_η : 8 * (d + 1) ^ 2 ≤ (n : ℝ) * η := (div_le_iff₀ hη_pos).mp <|
        (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (hN₂_M₂.trans hn))
      have hrew : u / (1 + u) - d * (n : ℝ)⁻¹ - (η / 8) * (n : ℝ)⁻¹ =
          ((η / 8) * (n : ℝ) - (d + η / 8) * (d + η / 4)) /
            ((n : ℝ) * ((n : ℝ) + d + η / 4)) := by
        dsimp [u]
        field_simp [hn_real.ne', (by positivity : (0 : ℝ) < 1 + u).ne',
          (by positivity : (0 : ℝ) < (n : ℝ) + d + η / 4).ne']; ring
      have hdiv_nn : 0 ≤ u / (1 + u) - d * (n : ℝ)⁻¹ - (η / 8) * (n : ℝ)⁻¹ := by
        rw [hrew]; exact div_nonneg (by nlinarith) (by positivity)
      nlinarith
    have hinc_any : ∀ n, N₂ ≤ n → -(η / 2) < Real.log (B (n + 1)).det - Real.log (B n).det := by
      intro n hn
      have hn_nst : n_st ≤ n := hN₂_nst.trans hn
      have hn_pos : 0 < n := lt_of_lt_of_le hn_st hn_nst
      have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [log_det_empiricalInfoMatrix_succ_sub (f θ_bar) x hn_pos (hB_pos n hn_nst)]
      have hd_nn : 0 ≤ f θ_bar (x (n + 1)) ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar (x (n + 1))) := by
        simpa [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hB_pos n hn_nst).inv.posSemidef).2 _
      have hlog_pos := Real.log_nonneg (by linarith [div_nonneg hd_nn hn_real.le] :
        1 ≤ 1 + (f θ_bar (x (n + 1)) ⬝ᵥ ((B n)⁻¹ *ᵥ f θ_bar (x (n + 1)))) / (n : ℝ))
      have hlog1 : Real.log (1 + (n : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (n : ℝ)⁻¹)]
      have hn_gt : 2 * d / η < (n : ℝ) := by
        have h1 : (Nat.ceil (2 * d / η) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN₂_M₁.trans hn
        linarith [Nat.le_ceil (2 * d / η)]
      have hd_div_lt : d * (n : ℝ)⁻¹ < η / 2 := by
        rw [mul_inv_lt_iff₀ hn_real]; linarith [(div_lt_iff₀ hη_pos).mp hn_gt]
      nlinarith
    have hex_m : ∃ m, N₂ ≤ m ∧ Real.log M_star.det - η / 2 < Real.log (B m).det := by
      by_contra hall; push Not at hall
      have htele : ∀ k : ℕ,
          Real.log (B N₂).det + (η / 8) * ∑ j ∈ Finset.range k, ((N₂ + j : ℕ) : ℝ)⁻¹ ≤
            Real.log (B (N₂ + k)).det := fun k ↦ by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← Nat.add_assoc]
          linarith [hinc_good (N₂ + m) (Nat.le_add_right N₂ m)
            (hall (N₂ + m) (Nat.le_add_right _ _))]
      have hsum_bdd : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((N₂ + j : ℕ) : ℝ)⁻¹ ≤
          (Real.log M_star.det - Real.log (B N₂).det) / (η / 8) := fun k ↦ by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < η / 8)]
        linarith [htele k, hL_le (N₂ + k) (hN₂_nst.trans (Nat.le_add_right N₂ k))]
      exact Real.not_summable_natCast_inv <| (summable_nat_add_iff N₂).mp <| by
        simpa [Nat.add_comm] using summable_of_sum_range_le (fun j ↦ by positivity) hsum_bdd
    obtain ⟨m, hm_N₂, hm_gt⟩ := hex_m
    refine ⟨m, fun n hn ↦ ?_⟩
    have hstay : Real.log M_star.det - η < Real.log (B n).det := by
      induction n, hn using Nat.le_induction with
      | base => linarith
      | succ k hk ih =>
        by_cases hgap : Real.log (B k).det ≤ Real.log M_star.det - η / 2
        · linarith [hinc_good k (hm_N₂.trans hk) hgap,
            show 0 ≤ (η / 8) * (k : ℝ)⁻¹ by positivity]
        · push Not at hgap; linarith [hinc_any k (hm_N₂.trans hk)]
    have hupper := hL_le n (hN₂_nst.trans (hm_N₂.trans hn))
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hdet_tendsto : Tendsto (fun n : ℕ ↦ (B n).det) atTop (𝓝 M_star.det) := by
    have hexp := (Real.continuous_exp.tendsto (Real.log M_star.det)).comp hlog_det_tendsto
    rw [Real.exp_log hopt.1.det_pos] at hexp
    exact hexp.congr' <| (Filter.eventually_ge_atTop n_st).mono fun n hn ↦
      Real.exp_log (hB_pos n hn).det_pos
  exact tendsto_of_det_tendsto_in_convexHull (f θ_bar) hf_bar_cont hopt
    (fun n hn ↦ empiricalInfoMatrix_mem_convexHull (f θ_bar) x (lt_of_lt_of_le hn_st hn))
    hdet_tendsto

/-- **Plug-in convergence of empirical information matrices** along an adaptive Wynn path:
under the hypotheses of `tendsto_infoMatrix_empirical_of_isAdaptiveWynnPath`, for ANY convergent
parameter sequence `θ_tilde n → θ_bar` (e.g. `θ_tilde = θ` or a separate consistent estimator),
`empiricalInfoMatrix (f (θ_tilde n)) x n → infoMatrix (f θ_bar) ξ_star`. -/
theorem tendsto_plugIn_infoMatrix_of_isAdaptiveWynnPath
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [TopologicalSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : Θ → X → ι → ℝ) (hf : Continuous (Function.uncurry f))
    {n_st : ℕ} {x : ℕ → X} {θ θ_tilde : ℕ → Θ} {θ_bar : Θ}
    (hspan : Submodule.span ℝ (Set.range (f θ_bar)) = ⊤)
    (hpath : IsAdaptiveWynnPath f n_st x θ)
    (hθ : Tendsto θ atTop (𝓝 θ_bar))
    (hθ_tilde : Tendsto θ_tilde atTop (𝓝 θ_bar))
    {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal (f θ_bar) ξ_star) :
    Tendsto (fun n : ℕ ↦ empiricalInfoMatrix (f (θ_tilde n)) x n) atTop
      (𝓝 (infoMatrix (f θ_bar) ξ_star)) := by
  have hbase := tendsto_infoMatrix_empirical_of_isAdaptiveWynnPath f hf hspan hpath hθ hopt
  have hf_bar_cont : Continuous (f θ_bar) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨γ₀, _, hγ₀, _, _, hγ₀_b, _⟩ :=
    exists_norm_le_and_quadForm_ge_at (f θ_bar) hf_bar_cont hspan
  set D : ℕ → Matrix ι ι ℝ :=
    fun n ↦ empiricalInfoMatrix (f (θ_tilde n)) x n - empiricalInfoMatrix (f θ_bar) x n
  have hdiff_zero : Tendsto D atTop (𝓝 0) := by
    have hentries (i j : ι) : Tendsto (fun n : ℕ ↦ D n i j) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let r : ℝ := min γ₀ (ε / (4 * γ₀ + 1))
      have hr_pos : 0 < r := lt_min hγ₀ (by positivity)
      obtain ⟨N₁, hN₁⟩ :=
        Filter.eventually_atTop.mp (eventually_uniform_norm_sub_le f hf hθ_tilde hr_pos)
      refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
      have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hn)
      have hdiff_r := hN₁ n ((le_max_left _ _).trans hn)
      have hbar_2γ (z : X) : ‖WithLp.toLp 2 (f θ_bar z)‖ ≤ 2 * γ₀ := (hγ₀_b z).trans (by linarith)
      have htilde_2γ (z : X) : ‖WithLp.toLp 2 (f (θ_tilde n) z)‖ ≤ 2 * γ₀ := by
        have htri : ‖WithLp.toLp 2 (f (θ_tilde n) z)‖ ≤
            ‖WithLp.toLp 2 (f θ_bar z)‖ + ‖WithLp.toLp 2 (f (θ_tilde n) z - f θ_bar z)‖ :=
          (show WithLp.toLp 2 (f (θ_tilde n) z) = WithLp.toLp 2 (f θ_bar z) +
            WithLp.toLp 2 (f (θ_tilde n) z - f θ_bar z) by ext k; simp) ▸ norm_add_le _ _
        linarith [hγ₀_b z, hdiff_r z, min_le_left γ₀ (ε / (4 * γ₀ + 1))]
      let e_j : ι → ℝ := Pi.single j 1
      have hop := norm_toLp_empiricalInfoMatrix_sub_mulVec_le htilde_2γ hbar_2γ hdiff_r x hn_pos e_j
      rw [show ‖WithLp.toLp 2 e_j‖ = 1 by simp [e_j], mul_one] at hop
      have hentry : |D n i j| ≤ ‖WithLp.toLp 2 (D n *ᵥ e_j)‖ := by
        rw [← show (D n *ᵥ e_j) i = D n i j by
          simp [Matrix.mulVec, dotProduct, e_j, Pi.single_apply]]
        exact PiLp.norm_apply_le (WithLp.toLp 2 (D n *ᵥ e_j)) i
      have hr_bound : 2 * (2 * γ₀) * r < ε := by
        have h2 : 0 < 4 * γ₀ + 1 := by positivity
        have h3 := mul_le_mul_of_nonneg_left (min_le_right γ₀ (ε / (4 * γ₀ + 1))) h2.le
        rw [mul_div_cancel₀ _ h2.ne'] at h3; linarith
      rw [dist_zero_right, Real.norm_eq_abs]; exact (hentry.trans hop).trans_lt hr_bound
    have hcont : Continuous (Matrix.of : (ι → ι → ℝ) → Matrix ι ι ℝ) :=
      continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    have hpi : Tendsto (fun (n : ℕ) (i j : ι) ↦ D n i j) atTop (𝓝 (fun _ _ ↦ (0 : ℝ))) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentries i j
    exact (hcont.tendsto (fun _ _ ↦ (0 : ℝ))).comp hpi
  simpa [D] using hdiff_zero.add hbase

/-- **Almost-sure plug-in convergence of the adaptive Wynn algorithm** on any measure space
`(Ω, P)`: if almost surely `X_seq · ω` is an adaptive Wynn path driven by `θ_hat · ω`,
`θ_hat · ω → θ_bar`, and `θ_tilde · ω → θ_bar`, then almost surely
`empiricalInfoMatrix (f (θ_tilde n ω)) (X_seq · ω) n → infoMatrix (f θ_bar) ξ_star`. -/
theorem ae_tendsto_plugIn_infoMatrix_of_isAdaptiveWynnPath
    {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [TopologicalSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (f : Θ → X → ι → ℝ) (hf : Continuous (Function.uncurry f))
    {n_st : ℕ} {X_seq : ℕ → Ω → X} {θ_hat θ_tilde : ℕ → Ω → Θ} {θ_bar : Θ}
    (hspan : Submodule.span ℝ (Set.range (f θ_bar)) = ⊤)
    (hpath : ∀ᵐ ω ∂P, IsAdaptiveWynnPath f n_st (fun n ↦ X_seq n ω) (fun n ↦ θ_hat n ω))
    (hθ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_hat n ω) atTop (𝓝 θ_bar))
    (hθ_tilde : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θ_tilde n ω) atTop (𝓝 θ_bar))
    {ξ_star : DiscreteDesign X} (hopt : IsLocallyDOptimal (f θ_bar) ξ_star) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ empiricalInfoMatrix (f (θ_tilde n ω)) (fun k ↦ X_seq k ω) n)
      atTop (𝓝 (infoMatrix (f θ_bar) ξ_star)) := by
  filter_upwards [hpath, hθ, hθ_tilde] with ω h1 h2 h3
  exact tendsto_plugIn_infoMatrix_of_isAdaptiveWynnPath f hf hspan h1 h2 h3 hopt

/-- `[Nontrivial]` positive and negative witnesses for `IsAdaptiveWynnPath`,
`tendsto_infoMatrix_empirical_of_isAdaptiveWynnPath`, and
`tendsto_plugIn_infoMatrix_of_isAdaptiveWynnPath` on the nontrivial parameter space `ℝ` and
design space `Fin 2`, with non-constant convergent parameter sequence `θ n = (n + 1)⁻¹ → 0`. -/
theorem exists_isAdaptiveWynnPath_witness :
    ∃ (f : ℝ → Fin 2 → Fin 2 → ℝ) (x x_bad : ℕ → Fin 2) (θ : ℕ → ℝ)
      (ξ_star : DiscreteDesign (Fin 2)),
      θ 0 ≠ θ 1 ∧ Tendsto θ atTop (𝓝 0) ∧
        IsAdaptiveWynnPath f 2 x θ ∧ ¬ IsAdaptiveWynnPath f 2 x_bad θ ∧
        IsLocallyDOptimal (f 0) ξ_star ∧
        Tendsto (fun n : ℕ ↦ empiricalInfoMatrix (f 0) x n) atTop
          (𝓝 (infoMatrix (f 0) ξ_star)) ∧
        Tendsto (fun n : ℕ ↦ empiricalInfoMatrix (f (θ n)) x n) atTop
          (𝓝 (infoMatrix (f 0) ξ_star)) := by
  let f : ℝ → Fin 2 → Fin 2 → ℝ := fun τ i j ↦ (1 + τ ^ 2) * (if i = j then 1 else 0)
  let θ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let x_init : ℕ → Fin 2 := fun k ↦ if k = 1 then 0 else 1
  let x_bad : ℕ → Fin 2 := fun _ ↦ 0
  have hθ_tend : Tendsto θ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf_cont : Continuous (Function.uncurry f) := continuous_pi fun j ↦
    (continuous_const.add (continuous_fst.pow 2)).mul
      ((continuous_of_discreteTopology (f := fun i : Fin 2 ↦ if i = j then (1 : ℝ) else 0)).comp
        continuous_snd)
  have hM2 (τ : ℝ) : empiricalInfoMatrix (f τ) x_init 2 =
      ((1 + τ ^ 2) ^ 2 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [empiricalInfoMatrix_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    ext i j; fin_cases i <;> fin_cases j <;> simp [f, x_init, elemInfoMatrix_apply] <;> ring
  have hinit_pos (τ : ℝ) : (empiricalInfoMatrix (f τ) x_init 2).PosDef :=
    hM2 τ ▸ Matrix.PosDef.one.smul (by positivity)
  obtain ⟨x, _, hpath⟩ := exists_adaptiveWynnPath f (fun _ ↦ continuous_of_discreteTopology)
    (by norm_num : 1 ≤ 2) x_init hinit_pos θ
  have hnot_path : ¬ IsAdaptiveWynnPath f 2 x_bad θ := fun hbad ↦ by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp (hbad.2.1 0)).2
      (show (Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 by intro h; simpa using congrFun h 1)
    rw [empiricalInfoMatrix_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide] at hpos
    simp [f, x_bad, dotProduct, Matrix.mulVec, Fin.sum_univ_two, two_mul,
      elemInfoMatrix_apply] at hpos
  let ξ_star : DiscreteDesign (Fin 2) := DiscreteDesign.empiricalFin (by norm_num : 0 < 2) id
  have hM_star : infoMatrix (f 0) ξ_star = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [infoMatrix_empiricalFin]; ext i j
    fin_cases i <;> fin_cases j <;> simp [f, Fin.sum_univ_two, elemInfoMatrix_apply]
  have hopt : IsLocallyDOptimal (f 0) ξ_star := by
    rw [isLocallyDOptimal_iff_quadForm_le_card (f 0)
      (hM_star ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2))]
    have hinv : (infoMatrix (f 0) ξ_star)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      Matrix.inv_eq_right_inv <| by
        rw [hM_star, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    intro z; rw [hinv]; fin_cases z <;> simp [f, dotProduct, Matrix.mulVec]
  have hspan : Submodule.span ℝ (Set.range (f 0)) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [show v = v 0 • f 0 0 + v 1 • f 0 1 by ext j; fin_cases j <;> simp [f]]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact ⟨f, x, x_bad, θ, ξ_star, by norm_num [θ], hθ_tend, hpath, hnot_path, hopt,
    tendsto_infoMatrix_empirical_of_isAdaptiveWynnPath f hf_cont hspan hpath hθ_tend hopt,
    tendsto_plugIn_infoMatrix_of_isAdaptiveWynnPath f hf_cont hspan hpath hθ_tend hθ_tend hopt⟩

end AdaptiveWynnConvergence

end ProbabilityTheory
