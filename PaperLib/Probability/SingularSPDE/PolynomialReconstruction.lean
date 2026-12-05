module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.SingularSPDE.DistributionalReconstruction
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Probability.SingularSPDE.NegReconstructionProof
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Group.Integral

/-!
# Anisotropic Polynomial Models, Classical Recovery, and Negative-Regularity Reconstruction

Building on `PaperLib.Probability.SingularSPDE.DistributionalReconstruction`, this module
develops four components:

1. **Canonical $d$-dimensional anisotropic polynomial model**: homogeneities
   $|k|_{\mathfrak{s}} = \sum_{i=1}^d k_i \mathfrak{s}_i$, realization
   $(\Pi_x^{\mathrm{poly}} X^k)(\varphi) = \int (y - x)^k \varphi(y)\,dy$, binomial recentering
   $\Gamma_{x, y}^{\mathrm{poly}}$, and `isDistributionalModel_polyModel` with positive and
   negative examples.
2. **Classical continuous-function recovery**: for $\gamma > 0$ and any $\gamma$-truncated
   $F \in \mathcal{D}^\gamma(\Gamma^{\mathrm{poly}})$, $x \mapsto F(x)_0$ is continuous and
   $\mathcal{R} F = \mathrm{Distribution.ofFun}\, \top\, (x \mapsto F(x)_0)$, with constant-jet
   and zero-jet specializations.
3. **Unrestricted non-temperedness counterexample**: $f(x) = \exp(x_0^2)$ ($d > 0$) yields a
   valid $\gamma = 1$ polynomial modelled distribution reconstructed in
   $\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ that admits no continuous linear extension to
   $\mathcal{S}(\mathbb{R}^d, \mathbb{R})$.
4. **Hairer's negative-regularity ($\gamma < 0$) reconstruction theorem**:
   `hairer_distributional_reconstruction_neg`, explicit base cases (zero section, minimal-degree
   constant sectors, negative-homogeneity Dirac-delta model), sharpness counterexamples
   (non-uniqueness for $\gamma < 0$ and homogeneity-exponent sharpness for $\delta_{x_0}$),
   difference regularity, and reconstruction corollaries.

## Main declarations

* `ProbabilityTheory.polyModelDeg`, `ProbabilityTheory.polyModelMonomial`,
  `ProbabilityTheory.polyModelEval`, `ProbabilityTheory.polyModelPi`,
  `ProbabilityTheory.polyModelGamma`, `ProbabilityTheory.polyModelGamma_comp`,
  `ProbabilityTheory.polyModelPi_polyModelGamma`,
  `ProbabilityTheory.isDistributionalModel_polyModel`,
  `ProbabilityTheory.not_isDistributionalModel_polyModel_zero_scaling`.
* `ProbabilityTheory.continuous_polyDegreeZero`,
  `ProbabilityTheory.hasReconstructionBound_ofFun_polyDegreeZero`,
  `ProbabilityTheory.distributionalReconstruct_polyModel_eq_ofFun`,
  `ProbabilityTheory.distributionalReconstruct_polyModel_apply`,
  `ProbabilityTheory.distributionalReconstruct_polyModel_constJet`,
  `ProbabilityTheory.distributionalReconstruct_polyModel_zeroJet`.
* `ProbabilityTheory.expSqFun`, `ProbabilityTheory.expSqPolyJet`,
  `ProbabilityTheory.isDistModelledDistribution_expSqPolyJet`,
  `ProbabilityTheory.isTruncatedAtOn_expSqPolyJet`,
  `ProbabilityTheory.hasReconstructionBound_expSqPolyJet`,
  `ProbabilityTheory.not_exists_polyGrowth_expSqFun`,
  `ProbabilityTheory.not_exists_schwartz_extension_expSqFun`.
* `ProbabilityTheory.diracModelPi`, `ProbabilityTheory.isDistributionalModel_dirac`,
  `ProbabilityTheory.hasReconstructionBound_ofFun_const_zero_of_neg_pure`,
  `ProbabilityTheory.hasReconstructionBound_minDeg_const_pure`,
  `ProbabilityTheory.hasReconstructionBound_dirac_const_neg_pure`,
  `ProbabilityTheory.not_existsUnique_reconstruction_of_neg_pure`,
  `ProbabilityTheory.not_isDistributionalModel_dirac_of_gt_neg_scalingDim_pure`,
  `ProbabilityTheory.HasReconstructionBound.sub_hasLocalHolderRegularity`,
  `ProbabilityTheory.hairer_distributional_reconstruction_neg`,
  `ProbabilityTheory.distributionalReconstructNeg`,
  `ProbabilityTheory.hasReconstructionBound_distributionalReconstructNeg`,
  `ProbabilityTheory.hasLocalHolderRegularity_distributionalReconstructNeg`,
  `ProbabilityTheory.hasLocalHolderRegularity_sub_distributionalReconstructNeg`,
  `ProbabilityTheory.hasLocalHolderRegularity_distributionalReconstructNeg_add_sub`,
  `ProbabilityTheory.hasLocalHolderRegularity_distributionalReconstructNeg_smul_sub`.
-/

@[expose] public section

open Finset MeasureTheory TopologicalSpace Filter SchwartzMap
open PaperLib.ProbabilityTheory
open scoped Distributions Topology

namespace ProbabilityTheory

/-! ### Canonical $d$-dimensional anisotropic polynomial regularity structure and model -/

section PolynomialModel

variable {d N : ℕ}

/-- Anisotropically scaled homogeneity $|k|_{\mathfrak{s}} = \sum_{i=1}^d k_i \mathfrak{s}_i$ on
the finite multi-index box $(\mathrm{Fin}\, d \to \mathrm{Fin}\, (N + 1))$. -/
def polyModelDeg (s : Fin d → ℕ) (k : Fin d → Fin (N + 1)) : ℝ :=
  ((∑ i : Fin d, (k i : ℕ) * s i : ℕ) : ℝ)

/-- Definitional unfolding of `polyModelDeg`. -/
lemma polyModelDeg_def (s : Fin d → ℕ) (k : Fin d → Fin (N + 1)) :
    polyModelDeg s k = ((∑ i : Fin d, (k i : ℕ) * s i : ℕ) : ℝ) := rfl

/-- The zero multi-index has scaled homogeneity $0$. -/
@[simp, grind =] theorem polyModelDeg_zero (s : Fin d → ℕ) :
    polyModelDeg s (0 : Fin d → Fin (N + 1)) = 0 := by simp [polyModelDeg_def]

/-- Nonnegativity of polynomial homogeneities `polyModelDeg`. -/
theorem polyModelDeg_nonneg (s : Fin d → ℕ) (k : Fin d → Fin (N + 1)) :
    0 ≤ polyModelDeg s k := Nat.cast_nonneg _

/-- Strict monotonicity of `polyModelDeg` under proper multi-index increase for valid scalings. -/
theorem polyModelDeg_lt_of_le_of_ne {s : Fin d → ℕ} (hs : IsScaling s)
    {l k : Fin d → Fin (N + 1)} (hle : l ≤ k) (hne : l ≠ k) :
    polyModelDeg s l < polyModelDeg s k := by
  rw [polyModelDeg_def, polyModelDeg_def]
  exact_mod_cast Finset.sum_lt_sum (fun i _ ↦ Nat.mul_le_mul_right (s i) (hle i)) (by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_univ i, Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_ne (hle i) (Fin.val_ne_of_ne hi)) ((isScaling_iff.mp hs) i)⟩)

/-- Every nonzero multi-index has strictly positive homogeneity under a valid scaling. -/
theorem polyModelDeg_pos_of_ne_zero {s : Fin d → ℕ} (hs : IsScaling s)
    {k : Fin d → Fin (N + 1)} (hk : k ≠ 0) : 0 < polyModelDeg s k := by
  have hle : (0 : Fin d → Fin (N + 1)) ≤ k := fun i ↦ Fin.zero_le (k i)
  simpa only [polyModelDeg_zero] using polyModelDeg_lt_of_le_of_ne hs hle hk.symm

/-- Centered multivariate polynomial monomial $(y - x)^k = \prod_{i=1}^d (y_i - x_i)^{k_i}$. -/
def polyModelMonomial (k : Fin d → Fin (N + 1)) (x y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, (y i - x i) ^ (k i : ℕ)

/-- Definitional unfolding of `polyModelMonomial`. -/
lemma polyModelMonomial_def (k : Fin d → Fin (N + 1)) (x y : Fin d → ℝ) :
    polyModelMonomial k x y = ∏ i : Fin d, (y i - x i) ^ (k i : ℕ) := rfl

/-- The degree-zero polynomial monomial $(y - x)^0$ equals $1$. -/
@[simp, grind =] theorem polyModelMonomial_zero (x y : Fin d → ℝ) :
    polyModelMonomial (0 : Fin d → Fin (N + 1)) x y = 1 := by simp [polyModelMonomial_def]

/-- Diagonal evaluation $(x - x)^k = \delta_{k, 0}$. -/
theorem polyModelMonomial_self (k : Fin d → Fin (N + 1)) (x : Fin d → ℝ) :
    polyModelMonomial k x x = if k = 0 then 1 else 0 := by
  classical
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false, polyModelMonomial_def]
    obtain ⟨i, hi⟩ : ∃ i, (k i : ℕ) ≠ 0 := by
      by_contra h; push Not at h; exact hk (funext fun i ↦ Fin.ext (h i))
    exact Finset.prod_eq_zero (mem_univ i) (by simp [zero_pow hi])

/-- Continuity of $y \mapsto (y - x)^k$. -/
theorem continuous_polyModelMonomial (k : Fin d → Fin (N + 1)) (x : Fin d → ℝ) :
    Continuous (polyModelMonomial k x) :=
  continuous_finsetProd univ fun i _ ↦ ((continuous_apply i).sub continuous_const).pow (k i : ℕ)

/-- Pointwise polynomial realization $P_{x, \tau}(y) = \sum_k \tau_k (y - x)^k$ centered at $x$. -/
def polyModelEval (x : Fin d → ℝ) (τ : (Fin d → Fin (N + 1)) → ℝ) (y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d → Fin (N + 1), τ k * polyModelMonomial k x y

/-- Definitional unfolding of `polyModelEval`. -/
lemma polyModelEval_def (x : Fin d → ℝ) (τ : (Fin d → Fin (N + 1)) → ℝ) (y : Fin d → ℝ) :
    polyModelEval x τ y = ∑ k : Fin d → Fin (N + 1), τ k * polyModelMonomial k x y := rfl

/-- Evaluating $P_{x, \tau}$ at its own basepoint $x$ recovers $\tau_0$. -/
@[simp, grind =] theorem polyModelEval_self (x : Fin d → ℝ) (τ : (Fin d → Fin (N + 1)) → ℝ) :
    polyModelEval x τ x = τ 0 := by
  classical
  rw [polyModelEval_def, Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [polyModelMonomial_self, hk])
    (fun h ↦ absurd (mem_univ 0) h)]; simp

/-- Continuity of $y \mapsto P_{x, \tau}(y)$. -/
theorem continuous_polyModelEval (x : Fin d → ℝ) (τ : (Fin d → Fin (N + 1)) → ℝ) :
    Continuous (polyModelEval x τ) :=
  continuous_finsetSum univ fun k _ ↦ continuous_const.mul (continuous_polyModelMonomial k x)

/-- Canonical $d$-dimensional **polynomial model realization** $\Pi^{\mathrm{poly}}_x$ sending
$\tau$ to $\varphi \mapsto \int \varphi(y) \sum_k \tau_k (y - x)^k\,dy$ in
$\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$. -/
noncomputable def polyModelPi (d N : ℕ) (x : Fin d → ℝ) :
    ((Fin d → Fin (N + 1)) → ℝ) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ) where
  toFun τ := Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (polyModelEval x τ) volume ⊤
  map_add' τ₁ τ₂ := by
    have hadd : polyModelEval x (τ₁ + τ₂) = polyModelEval x τ₁ + polyModelEval x τ₂ := by
      ext y; simp only [polyModelEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd]
    exact Distribution.ofFun_add
      ((continuous_polyModelEval x τ₁).locallyIntegrable.locallyIntegrableOn _)
      ((continuous_polyModelEval x τ₂).locallyIntegrable.locallyIntegrableOn _)
  map_smul' c τ := by
    have hsmul : polyModelEval x (c • τ) = c • polyModelEval x τ := by
      ext y; simp only [polyModelEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hsmul, RingHom.id_apply]; exact Distribution.ofFun_smul c

/-- Definitional unfolding of `polyModelPi`. -/
lemma polyModelPi_def (d N : ℕ) (x : Fin d → ℝ) (τ : (Fin d → Fin (N + 1)) → ℝ) :
    polyModelPi d N x τ =
      Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (polyModelEval x τ) volume ⊤ := rfl

/-- Evaluation of `polyModelPi d N x τ` on a test function $\varphi$. -/
@[simp, grind =] theorem polyModelPi_apply (d N : ℕ) (x : Fin d → ℝ)
    (τ : (Fin d → Fin (N + 1)) → ℝ) (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    polyModelPi d N x τ φ = ∫ y, (φ : (Fin d → ℝ) → ℝ) y * polyModelEval x τ y := by
  rw [polyModelPi_def, Distribution.ofFun_apply
    ((continuous_polyModelEval x τ).locallyIntegrable.locallyIntegrableOn _)]; rfl

/-- Canonical $d$-dimensional **polynomial Taylor transport** operator
$(\Gamma^{\mathrm{poly}}_{x, y} \tau)_\ell = \sum_{k \ge \ell} \binom{k}{\ell}
(x - y)^{k - \ell} \tau_k$. -/
noncomputable def polyModelGamma (d N : ℕ) (x y : Fin d → ℝ) :
    ((Fin d → Fin (N + 1)) → ℝ) →L[ℝ] ((Fin d → Fin (N + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun l ↦ ∑ k ∈ univ.filter (l ≤ ·),
    (∏ i : Fin d, ((k i : ℕ).choose (l i : ℕ) : ℝ) *
      (x i - y i) ^ ((k i : ℕ) - (l i : ℕ))) • ContinuousLinearMap.proj k

/-- Definitional unfolding of `polyModelGamma`. -/
lemma polyModelGamma_def (d N : ℕ) (x y : Fin d → ℝ) :
    polyModelGamma d N x y = ContinuousLinearMap.pi fun l ↦ ∑ k ∈ univ.filter (l ≤ ·),
      (∏ i : Fin d, ((k i : ℕ).choose (l i : ℕ) : ℝ) *
        (x i - y i) ^ ((k i : ℕ) - (l i : ℕ))) • ContinuousLinearMap.proj k := rfl

/-- Coordinate evaluation of `polyModelGamma d N x y τ` at multi-index $\ell$. -/
@[simp, grind =] theorem polyModelGamma_apply (d N : ℕ) (x y : Fin d → ℝ)
    (τ : (Fin d → Fin (N + 1)) → ℝ) (l : Fin d → Fin (N + 1)) :
    polyModelGamma d N x y τ l = ∑ k ∈ univ.filter (l ≤ ·),
      (∏ i : Fin d, ((k i : ℕ).choose (l i : ℕ) : ℝ) *
        (x i - y i) ^ ((k i : ℕ) - (l i : ℕ))) * τ k := by
  simp only [polyModelGamma, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- Identity law $\Gamma^{\mathrm{poly}}_{x, x} = \mathrm{id}$. -/
@[simp, grind =] theorem polyModelGamma_self (d N : ℕ) (x : Fin d → ℝ) :
    polyModelGamma d N x x = ContinuousLinearMap.id ℝ ((Fin d → Fin (N + 1)) → ℝ) := by
  ext τ l; simp only [polyModelGamma_apply, sub_self, ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single l (fun k hk hkl ↦ by
    obtain ⟨i, hne⟩ := Function.ne_iff.mp hkl.symm
    have hi : (l i : ℕ) < (k i : ℕ) :=
      lt_of_le_of_ne ((mem_filter.mp hk).2 i) (Fin.val_ne_of_ne hne)
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [zero_pow (Nat.sub_ne_zero_of_lt hi)]), zero_mul])
    (fun h ↦ absurd (mem_filter.mpr ⟨mem_univ l, le_rfl⟩) h)]; simp

/-- Degree-zero projection identity $(\Gamma^{\mathrm{poly}}_{y, x} \tau)_0 = P_{x, \tau}(y)$. -/
theorem polyModelGamma_apply_zero (d N : ℕ) (x y : Fin d → ℝ) (τ : (Fin d → Fin (N + 1)) → ℝ) :
    polyModelGamma d N y x τ 0 = polyModelEval x τ y := by
  rw [polyModelGamma_apply, polyModelEval_def,
    Finset.filter_eq_self.mpr fun k _ i ↦ Fin.zero_le (k i)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [polyModelMonomial_def, mul_comm]; congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Strict lower-triangularity of $\Gamma^{\mathrm{poly}}_{x, y}$ with respect to
`polyModelDeg s` under any valid scaling $\mathfrak{s}$. -/
theorem isStrictlyLowerTriangular_polyModelGamma {s : Fin d → ℕ} (hs : IsScaling s)
    (x y : Fin d → ℝ) :
    IsStrictlyLowerTriangular (polyModelDeg s) (polyModelGamma d N x y) := fun τ l hτ ↦ by
  rw [polyModelGamma_apply, Finset.sum_eq_single l (fun k hk hkl ↦ by
    rw [hτ k (polyModelDeg_lt_of_le_of_ne hs (mem_filter.mp hk).2 hkl.symm), mul_zero])
    (fun h ↦ absurd (mem_filter.mpr ⟨mem_univ l, le_rfl⟩) h)]; simp

private lemma poly_binom_sum_1d (l k : Fin (N + 1)) (hlk : l ≤ k) (a b : ℝ) :
    ∑ m ∈ univ.filter (fun m : Fin (N + 1) ↦ l ≤ m ∧ m ≤ k),
        ((m : ℕ).choose (l : ℕ) : ℝ) * ((k : ℕ).choose (m : ℕ) : ℝ) *
          a ^ ((m : ℕ) - (l : ℕ)) * b ^ ((k : ℕ) - (m : ℕ)) =
      ((k : ℕ).choose (l : ℕ) : ℝ) * (a + b) ^ ((k : ℕ) - (l : ℕ)) := by
  rw [add_pow, mul_sum]
  refine sum_bij (fun m _ ↦ (m : ℕ) - (l : ℕ))
    (fun m hm ↦ by have := (mem_filter.mp hm).2.2; exact mem_range.mpr (by omega))
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      have := (mem_filter.mp hm₁).2.1; have := (mem_filter.mp hm₂).2.1; ext; omega)
    (fun j hj ↦ by
      have hjl := Nat.lt_succ_iff.mp (mem_range.mp hj); have hkN := Nat.lt_succ_iff.mp k.2
      exact ⟨⟨(l : ℕ) + j, by omega⟩,
        by simp only [mem_filter, mem_univ, true_and, Fin.le_def]; omega, by simp⟩)
    fun m hm ↦ by
      have hlm : (l : ℕ) ≤ (m : ℕ) := (mem_filter.mp hm).2.1
      have hmk : (m : ℕ) ≤ (k : ℕ) := (mem_filter.mp hm).2.2
      have hch : (((k : ℕ).choose (m : ℕ) : ℕ) : ℝ) * (((m : ℕ).choose (l : ℕ) : ℕ) : ℝ) =
          (((k : ℕ).choose (l : ℕ) : ℕ) : ℝ) *
            ((((k : ℕ) - (l : ℕ)).choose ((m : ℕ) - (l : ℕ)) : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_mul (n := k) (k := m) (s := l) hlm
      rw [show (k : ℕ) - (l : ℕ) - ((m : ℕ) - (l : ℕ)) = (k : ℕ) - (m : ℕ) by omega]
      linear_combination (a ^ ((m : ℕ) - (l : ℕ)) * b ^ ((k : ℕ) - (m : ℕ))) * hch

/-- **Chen's multiplicative transport identity** for `polyModelGamma`. -/
theorem polyModelGamma_comp (d N : ℕ) (x y z : Fin d → ℝ) :
    (polyModelGamma d N x y).comp (polyModelGamma d N y z) = polyModelGamma d N x z := by
  ext τ l; simp only [ContinuousLinearMap.comp_apply, polyModelGamma_apply]
  trans ∑ k ∈ univ.filter (l ≤ ·),
      (∑ m ∈ univ.filter (fun m : Fin d → Fin (N + 1) ↦ l ≤ m ∧ m ≤ k),
        ∏ i : Fin d, ((m i : ℕ).choose (l i : ℕ) : ℝ) * ((k i : ℕ).choose (m i : ℕ) : ℝ) *
          (x i - y i) ^ ((m i : ℕ) - (l i : ℕ)) * (y i - z i) ^ ((k i : ℕ) - (m i : ℕ))) * τ k
  · simp_rw [mul_sum, sum_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
    rw [sum_sigma', sum_sigma']
    refine sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨m, k⟩ hp ↦ by
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.trans hp.2, hp.1, hp.2⟩)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
      (fun ⟨k, m⟩ hp ↦ by
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
        exact ⟨⟨m, k⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp.2.1⟩,
          mem_filter.mpr ⟨mem_univ _, hp.2.2⟩⟩, rfl⟩)
      (fun ⟨m, k⟩ _ ↦ by congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by ring)
  · refine sum_congr rfl fun k hk ↦ ?_; congr 1
    have hpi : univ.filter (fun m : Fin d → Fin (N + 1) ↦ l ≤ m ∧ m ≤ k) =
        Fintype.piFinset fun i : Fin d ↦
          univ.filter (fun m : Fin (N + 1) ↦ l i ≤ m ∧ m ≤ k i) := by
      ext m; simp [Fintype.mem_piFinset, Pi.le_def, forall_and]
    rw [hpi, ← Finset.prod_univ_sum
      (t := fun i : Fin d ↦ univ.filter (fun m : Fin (N + 1) ↦ l i ≤ m ∧ m ≤ k i))
      (f := fun i u ↦ ((u : ℕ).choose (l i : ℕ) : ℝ) * ((k i : ℕ).choose (u : ℕ) : ℝ) *
        (x i - y i) ^ ((u : ℕ) - (l i : ℕ)) * (y i - z i) ^ ((k i : ℕ) - (u : ℕ)))]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [poly_binom_sum_1d (l i) (k i) ((mem_filter.mp hk).2 i) (x i - y i) (y i - z i),
        show x i - y i + (y i - z i) = x i - z i by ring]

/-- Pointwise polynomial recentering identity
$P_{x, \Gamma^{\mathrm{poly}}_{x, y} \tau}(z) = P_{y, \tau}(z)$. -/
theorem polyModelEval_polyModelGamma (d N : ℕ) (x y z : Fin d → ℝ)
    (τ : (Fin d → Fin (N + 1)) → ℝ) :
    polyModelEval x (polyModelGamma d N x y τ) z = polyModelEval y τ z := by
  rw [← polyModelGamma_apply_zero d N x z (polyModelGamma d N x y τ),
    ← ContinuousLinearMap.comp_apply, polyModelGamma_comp, polyModelGamma_apply_zero]

/-- Distributional recentering identity
$\Pi^{\mathrm{poly}}_x(\Gamma^{\mathrm{poly}}_{x, y} \tau) = \Pi^{\mathrm{poly}}_y \tau$. -/
theorem polyModelPi_polyModelGamma (d N : ℕ) (x y : Fin d → ℝ) (τ : (Fin d → Fin (N + 1)) → ℝ) :
    polyModelPi d N x (polyModelGamma d N x y τ) = polyModelPi d N y τ := by
  ext φ; rw [polyModelPi_apply, polyModelPi_apply]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [polyModelEval_polyModelGamma])

private lemma abs_sub_le_scaledDist_pow {s : Fin d → ℕ} (hs : IsScaling s)
    (x y : Fin d → ℝ) (i : Fin d) : |x i - y i| ≤ scaledDist s x y ^ s i := by
  have hsi : (0 : ℝ) < (s i : ℝ) := Nat.cast_pos.mpr ((isScaling_iff.mp hs) i)
  have hle : |x i - y i| ^ ((s i : ℝ)⁻¹) ≤ scaledDist s x y := by
    rw [scaledDist_def]
    exact Finset.single_le_sum (f := fun j : Fin d ↦ |x j - y j| ^ ((s j : ℝ)⁻¹))
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (mem_univ i)
  calc |x i - y i| = (|x i - y i| ^ ((s i : ℝ)⁻¹)) ^ (s i : ℝ) := by
        rw [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hsi.ne', Real.rpow_one]
    _ ≤ scaledDist s x y ^ (s i : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle hsi.le
    _ = scaledDist s x y ^ s i := Real.rpow_natCast _ _

/-- **Polynomial model theorem**: for every dimension $d$, truncation degree $N$, regularity
order $r$, and valid anisotropic scaling $\mathfrak{s}$, `(polyModelPi d N, polyModelGamma d N)`
satisfies `IsDistributionalModel`. -/
theorem isDistributionalModel_polyModel {s : Fin d → ℕ} (hs : IsScaling s) (r : ℕ) :
    IsDistributionalModel s (polyModelDeg s) r (polyModelPi d N) (polyModelGamma d N) := by
  refine ⟨polyModelGamma_self d N, polyModelGamma_comp d N,
    isStrictlyLowerTriangular_polyModelGamma hs, polyModelPi_polyModelGamma d N, fun _ _ ↦ ?_⟩
  let V : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal
  let B : ℝ := ((2 : ℝ) ^ N) ^ d
  refine ⟨max V B, le_trans ENNReal.toReal_nonneg (le_max_left _ _),
    fun x _ lam hlam _ φ hφ a τ hτ ↦ ?_, fun x _ y _ a b _ τ hτ ↦ ?_⟩
  · let ψ := scaledTestFunction s x hlam φ
    have hpt : ∀ z : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) z * polyModelEval x τ z| ≤
        |(ψ : (Fin d → ℝ) → ℝ) z| * (‖τ a‖ * lam ^ polyModelDeg s a) := fun z ↦ by
      by_cases hψ0 : ψ z = 0
      · simp [hψ0]
      · have heval : polyModelEval x τ z = τ a * polyModelMonomial a x z := by
          rw [polyModelEval_def, Finset.sum_eq_single a (fun c _ hca ↦ by rw [hτ c hca, zero_mul])
            (fun h ↦ absurd (mem_univ a) h)]
        rw [heval, abs_mul, abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
        rw [polyModelMonomial_def, Finset.abs_prod, polyModelDeg_def, Real.rpow_natCast,
          ← Finset.prod_pow_eq_pow_sum]
        gcongr with i _; rw [abs_pow, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_le_of_scaledTestFunction_ne_zero hφ hψ0 i) _
    rw [polyModelPi_apply]
    have hint : Integrable (fun z ↦ (ψ : (Fin d → ℝ) → ℝ) z * polyModelEval x τ z) volume := by
      simpa only [smul_eq_mul] using
        ψ.integrable_smul ((continuous_polyModelEval x τ).locallyIntegrable.locallyIntegrableOn _)
    calc |∫ z, (ψ : (Fin d → ℝ) → ℝ) z * polyModelEval x τ z|
        ≤ ∫ z, |(ψ : (Fin d → ℝ) → ℝ) z| * (‖τ a‖ * lam ^ polyModelDeg s a) :=
          MeasureTheory.abs_integral_le_integral_abs.trans
            (integral_mono hint.norm ((ψ.integrable (locallyIntegrableOn_const 1)).norm.mul_const _)
              hpt)
      _ = (∫ z, |(φ : (Fin d → ℝ) → ℝ) z|) * (‖τ a‖ * lam ^ polyModelDeg s a) := by
          rw [integral_mul_const, integral_abs_scaledTestFunction]
      _ ≤ max V B * ‖τ a‖ * lam ^ polyModelDeg s a := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ).trans
              (le_max_left _ _))
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hlam.le _))
  · rw [polyModelGamma_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hle : b ≤ a
    · rw [Finset.sum_eq_single a (fun c _ hca ↦ by rw [hτ c hca, mul_zero])
        (fun h ↦ absurd (mem_filter.mpr ⟨mem_univ a, hle⟩) h), abs_mul, Finset.abs_prod]
      have hdeg_eq : polyModelDeg s a - polyModelDeg s b =
          ((∑ i : Fin d, ((a i : ℕ) - (b i : ℕ)) * s i : ℕ) : ℝ) := by
        rw [polyModelDeg_def, polyModelDeg_def]
        have hnat : (∑ i : Fin d, ((a i : ℕ) - (b i : ℕ)) * s i) +
            (∑ i : Fin d, (b i : ℕ) * s i) = ∑ i : Fin d, (a i : ℕ) * s i := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [← Nat.add_mul, Nat.sub_add_cancel (hle i)]
        have hcast : ((∑ i : Fin d, ((a i : ℕ) - (b i : ℕ)) * s i : ℕ) : ℝ) +
            ((∑ i : Fin d, (b i : ℕ) * s i : ℕ) : ℝ) =
            ((∑ i : Fin d, (a i : ℕ) * s i : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hprod_le : (∏ i : Fin d, |((a i : ℕ).choose (b i : ℕ) : ℝ) *
            (x i - y i) ^ ((a i : ℕ) - (b i : ℕ))|) ≤
          B * scaledDist s x y ^ (polyModelDeg s a - polyModelDeg s b) := by
        rw [hdeg_eq, Real.rpow_natCast, ← Finset.prod_pow_eq_pow_sum,
          show B = ∏ _i : Fin d, (2 : ℝ) ^ N by simp [B], ← Finset.prod_mul_distrib]
        gcongr with i _
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, mul_comm ((a i : ℕ) - (b i : ℕ)),
          pow_mul]
        have hch : (((a i : ℕ).choose (b i : ℕ) : ℕ) : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast (Nat.choose_le_two_pow _ _).trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp (a i).2))
        exact mul_le_mul hch (pow_le_pow_left₀ (abs_nonneg _)
          (abs_sub_le_scaledDist_pow hs x y i) _) (pow_nonneg (abs_nonneg _) _) (by positivity)
      calc (∏ i : Fin d, |((a i : ℕ).choose (b i : ℕ) : ℝ) *
            (x i - y i) ^ ((a i : ℕ) - (b i : ℕ))|) * |τ a|
          ≤ B * scaledDist s x y ^ (polyModelDeg s a - polyModelDeg s b) * |τ a| :=
            mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
        _ ≤ max V B * |τ a| * scaledDist s x y ^ (polyModelDeg s a - polyModelDeg s b) := by
            rw [mul_right_comm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right V B) (abs_nonneg _))
              (Real.rpow_nonneg (scaledDist_nonneg s x y) _)
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [hτ k (fun h ↦ hle (h ▸ (mem_filter.mp hk).2)), mul_zero], abs_zero]
      exact mul_nonneg (mul_nonneg (le_trans ENNReal.toReal_nonneg (le_max_left _ _))
        (abs_nonneg _)) (Real.rpow_nonneg (scaledDist_nonneg s x y) _)

/-- Negative witness: when $\mathfrak{s} = 0$ on $d > 0$ and $N > 0$,
`(polyModelPi d N, polyModelGamma d N)` fails `IsDistributionalModel`. -/
theorem not_isDistributionalModel_polyModel_zero_scaling (hd : 0 < d) (hN : 0 < N) (r : ℕ) :
    ¬ IsDistributionalModel (fun _ : Fin d ↦ 0) (polyModelDeg (fun _ : Fin d ↦ 0)) r
      (polyModelPi d N) (polyModelGamma d N) := by
  classical
  intro hmod
  let e₁ : Fin d → Fin (N + 1) := fun _ ↦ ⟨1, Nat.succ_lt_succ hN⟩
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun f : Fin d → Fin (N + 1) ↦ (f ⟨0, hd⟩ : ℕ)) h; simp [e₁] at this
  have hlt := hmod.2.2.1 (fun _ ↦ 1) 0 (Pi.single e₁ 1) 0
    fun a ha ↦ by simp [polyModelDeg_def] at ha
  rw [polyModelGamma_apply_zero, polyModelEval_def, Finset.sum_eq_single e₁
    (fun k _ hke ↦ by simp [Pi.single_eq_of_ne hke]) (fun h ↦ absurd (mem_univ e₁) h)] at hlt
  simp [polyModelMonomial_def, e₁, Pi.single_eq_of_ne he₁_ne.symm] at hlt

end PolynomialModel

/-! ### Classical continuous-function recovery for polynomial modelled distributions -/

section ClassicalRecovery

variable {d N : ℕ} {s : Fin d → ℕ}

/-- Strict lower-triangularity fixes every vector supported in the minimal homogeneity sector. -/
theorem IsStrictlyLowerTriangular.apply_eq_self_of_minDeg {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {deg : I → ℝ} {Γ : (∀ a, T a) →L[ℝ] (∀ a, T a)}
    (hΓ : IsStrictlyLowerTriangular deg Γ) {α₀ : ℝ} (hα₀ : ∀ a : I, α₀ ≤ deg a)
    {τ₀ : ∀ a, T a} (hτ₀ : ∀ a : I, deg a ≠ α₀ → τ₀ a = 0) : Γ τ₀ = τ₀ := by
  ext b; exact hΓ τ₀ b fun a hba ↦ hτ₀ a (ne_of_gt (lt_of_le_of_lt (hα₀ b) hba))

/-- **Minimal-homogeneity constant sector**: in any distributional model $(\Pi, \Gamma)$ with
minimal homogeneity $\alpha_0$, any $\tau_0$ supported in the $\alpha_0$-sector defines a
constant modelled distribution $f(x) \equiv \tau_0$ that is $\gamma$-truncated whenever
$\alpha_0 < \gamma$ and reconstructed exactly by $\Pi_{x_0} \tau_0$. -/
theorem hasReconstructionBound_minDeg_const_pure {I : Type*} {T : I → Type*}
    [Finite I] [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hmod : IsDistributionalModel s deg r P Γ)
    (x₀ : Fin d → ℝ) {τ₀ : ∀ a, T a} (hτ₀ : ∀ a : I, deg a ≠ α₀ → τ₀ a = 0) (hαγ : α₀ < γ) :
    IsDistModelledDistribution s deg Γ γ (fun _ ↦ τ₀) ∧
    IsTruncatedAtOn deg (Set.univ : Set (Fin d → ℝ)) γ (fun _ ↦ τ₀) ∧
    HasReconstructionBound s r P γ (fun _ ↦ τ₀) (P x₀ τ₀) := by
  have heq : (fun _ : Fin d → ℝ ↦ τ₀) = fun x ↦ Γ x x₀ τ₀ :=
    funext fun x ↦ ((hmod.2.2.1 x x₀).apply_eq_self_of_minDeg hα₀ hτ₀).symm
  rw [heq]
  exact ⟨isDistModelledDistribution_transported_const hmod x₀ τ₀ γ,
    isTruncatedAtOn_transported_const hmod x₀ fun a ha ↦ hτ₀ a (ne_of_gt (lt_of_lt_of_le hαγ ha)),
    hasReconstructionBound_transported_const hmod x₀ τ₀ γ⟩

/-- **Continuity of the degree-zero component**: for any valid scaling $\mathfrak{s}$,
$\gamma > 0$, and $F \in \mathcal{D}^\gamma(\Gamma^{\mathrm{poly}})$, $x \mapsto F(x)_0$ is
continuous on $\mathbb{R}^d$. -/
theorem continuous_polyDegreeZero (hs : IsScaling s) {γ : ℝ} (hγ : 0 < γ)
    {F : (Fin d → ℝ) → (Fin d → Fin (N + 1)) → ℝ}
    (hF : IsDistModelledDistribution s (polyModelDeg s) (polyModelGamma d N) γ F) :
    Continuous (fun x ↦ F x 0) := by
  rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨C, _, _, hinc⟩ := hF (Metric.closedBall x₀ 1) (isCompact_closedBall x₀ 1)
  have hlim_dist : Tendsto (fun y ↦ C * scaledDist s y x₀ ^ γ) (𝓝 x₀) (𝓝 0) := by
    have hcont : Continuous (fun y ↦ C * scaledDist s y x₀ ^ γ) :=
      continuous_const.mul ((continuous_scaledDist_left s x₀).rpow_const fun _ ↦ Or.inr hγ.le)
    simpa [scaledDist_self hs x₀, Real.zero_rpow hγ.ne'] using hcont.tendsto x₀
  have hlim_eval : Tendsto (polyModelEval x₀ (F x₀)) (𝓝 x₀) (𝓝 (F x₀ 0)) := by
    simpa [polyModelEval_self] using (continuous_polyModelEval x₀ (F x₀)).tendsto x₀
  have hdiff : Tendsto (fun y ↦ F y 0 - polyModelEval x₀ (F x₀) y) (𝓝 x₀) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim_dist
    filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with y hy
    have hb := hinc y hy x₀ (Metric.mem_closedBall_self zero_le_one) 0 (by simpa using hγ)
    rw [polyModelGamma_apply_zero, polyModelDeg_zero, sub_zero] at hb; exact hb
  have hsum := (hdiff.add hlim_eval).congr fun y ↦ by ring
  rw [zero_add] at hsum; exact hsum

/-- **Reconstruction bound for classical polynomial jets**: for any valid scaling $\mathfrak{s}$,
order $r$, $\gamma > 0$, and $F \in \mathcal{D}^\gamma(\Gamma^{\mathrm{poly}})$,
`Distribution.ofFun ⊤ (fun x ↦ F x 0) volume ⊤` satisfies `HasReconstructionBound`. -/
theorem hasReconstructionBound_ofFun_polyDegreeZero (hs : IsScaling s) (r : ℕ) {γ : ℝ}
    (hγ : 0 < γ) {F : (Fin d → ℝ) → (Fin d → Fin (N + 1)) → ℝ}
    (hF : IsDistModelledDistribution s (polyModelDeg s) (polyModelGamma d N) γ F) :
    HasReconstructionBound s r (polyModelPi d N) γ F
      (Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun x ↦ F x 0) volume ⊤) := by
  have hf_loc : LocallyIntegrableOn (fun x ↦ F x 0) (⊤ : Opens (Fin d → ℝ)) volume :=
    (continuous_polyDegreeZero hs hγ hF).locallyIntegrable.locallyIntegrableOn _
  intro K hK; obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  let R₁ : ℝ := max R 0 + 1
  obtain ⟨CF, hCF, _, hinc⟩ := hF (Metric.closedBall 0 R₁) (isCompact_closedBall 0 R₁)
  let V : ℝ := (volume (Metric.closedBall (0 : Fin d → ℝ) 1)).toReal
  refine ⟨CF * (d : ℝ) ^ γ * V,
    mul_nonneg (mul_nonneg hCF (Real.rpow_nonneg (Nat.cast_nonneg d) _)) ENNReal.toReal_nonneg,
    fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx
  have hxK₁ : x ∈ Metric.closedBall (0 : Fin d → ℝ) R₁ := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0]
  let ψ := scaledTestFunction s x hlam φ
  have hpe_loc : LocallyIntegrableOn (polyModelEval x (F x)) (⊤ : Opens (Fin d → ℝ)) volume :=
    (continuous_polyModelEval x (F x)).locallyIntegrable.locallyIntegrableOn _
  have hint_sub : Integrable (fun y ↦ (ψ : (Fin d → ℝ) → ℝ) y *
      (F y 0 - polyModelEval x (F x) y)) volume :=
    ((ψ.integrable_smul hf_loc).sub (ψ.integrable_smul hpe_loc)).congr
      (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_sub])
  have hsub_eq : (Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun y ↦ F y 0) volume ⊤ -
      polyModelPi d N x (F x)) ψ =
      ∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (F y 0 - polyModelEval x (F x) y) := by
    rw [sub_apply, Distribution.ofFun_apply hf_loc, polyModelPi_apply]
    change (∫ y, (ψ : (Fin d → ℝ) → ℝ) y • F y 0) -
        (∫ y, (ψ : (Fin d → ℝ) → ℝ) y • polyModelEval x (F x) y) = _
    rw [← integral_sub (ψ.integrable_smul hf_loc) (ψ.integrable_smul hpe_loc)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [smul_eq_mul, mul_sub])
  rw [hsub_eq]
  have hpt : ∀ y : Fin d → ℝ, |(ψ : (Fin d → ℝ) → ℝ) y * (F y 0 - polyModelEval x (F x) y)| ≤
      |(ψ : (Fin d → ℝ) → ℝ) y| * (CF * ((d : ℝ) * lam) ^ γ) := fun y ↦ by
    by_cases hψ0 : ψ y = 0
    · simp [hψ0]
    · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hyx := norm_sub_le_of_scaledTestFunction_ne_zero hs hlam1 hφ hψ0
      have hyK₁ : y ∈ Metric.closedBall (0 : Fin d → ℝ) R₁ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
        linarith [le_max_left R 0]
      have hdiff := hinc y hyK₁ x hxK₁ 0 (by simpa using hγ)
      rw [polyModelGamma_apply_zero, polyModelDeg_zero, sub_zero, Real.norm_eq_abs] at hdiff
      exact hdiff.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (scaledDist_nonneg s y x)
        (scaledDist_le_of_scaledTestFunction_ne_zero hs hφ hψ0) hγ.le) hCF)
  calc |∫ y, (ψ : (Fin d → ℝ) → ℝ) y * (F y 0 - polyModelEval x (F x) y)|
      ≤ ∫ y, |(ψ : (Fin d → ℝ) → ℝ) y| * (CF * ((d : ℝ) * lam) ^ γ) :=
        MeasureTheory.abs_integral_le_integral_abs.trans
          (integral_mono hint_sub.norm
            ((ψ.integrable (locallyIntegrableOn_const 1)).norm.mul_const _) hpt)
    _ = (∫ z, |(φ : (Fin d → ℝ) → ℝ) z|) * (CF * ((d : ℝ) * lam) ^ γ) := by
        rw [integral_mul_const, integral_abs_scaledTestFunction]
    _ ≤ V * (CF * ((d : ℝ) * lam) ^ γ) :=
        mul_le_mul_of_nonneg_right (integral_abs_le_volume_closedBall_of_isUnitBallTestFunction hφ)
          (mul_nonneg hCF (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg d) hlam.le) _))
    _ = CF * (d : ℝ) ^ γ * V * lam ^ γ := by
        rw [Real.mul_rpow (Nat.cast_nonneg d) hlam.le]; ring

/-- **Classical continuous-function recovery**: for $d > 0$, valid
scaling $\mathfrak{s}$, $r > 0$, $\gamma > 0$, and $\gamma$-truncated
$F \in \mathcal{D}^\gamma(\Gamma^{\mathrm{poly}})$ with degree-zero component $f$,
$\mathcal{R} F = \mathrm{Distribution.ofFun}\, \top\, f$. -/
theorem distributionalReconstruct_polyModel_eq_ofFun {r : ℕ} {γ : ℝ}
    {F : (Fin d → ℝ) → (Fin d → Fin (N + 1)) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hd : 0 < d) (hs : IsScaling s) (hr : -(0 : ℝ) < (r : ℝ)) (hγ : 0 < γ)
    (hF : IsDistModelledDistribution s (polyModelDeg s) (polyModelGamma d N) γ F)
    (htrunc : IsTruncatedAtOn (polyModelDeg s) Set.univ γ F) (hf : ∀ x, F x 0 = f x) :
    distributionalReconstruct hd hs (polyModelDeg_nonneg s) hr hγ
      (isDistributionalModel_polyModel hs r) hF htrunc =
      Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) f volume ⊤ := by
  have heq : (fun x ↦ F x 0) = f := funext hf; rw [← heq]
  exact (eq_distributionalReconstruct_of_hasReconstructionBound hd hs (polyModelDeg_nonneg s) hr hγ
    (isDistributionalModel_polyModel hs r) hF htrunc
    (hasReconstructionBound_ofFun_polyDegreeZero hs r hγ hF)).symm

/-- **Integral evaluation for classical polynomial recovery**:
$(\mathcal{R} F)(\varphi) = \int_{\mathbb{R}^d} \varphi(y) f(y)\,dy$. -/
theorem distributionalReconstruct_polyModel_apply {r : ℕ} {γ : ℝ}
    {F : (Fin d → ℝ) → (Fin d → Fin (N + 1)) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hd : 0 < d) (hs : IsScaling s) (hr : -(0 : ℝ) < (r : ℝ)) (hγ : 0 < γ)
    (hF : IsDistModelledDistribution s (polyModelDeg s) (polyModelGamma d N) γ F)
    (htrunc : IsTruncatedAtOn (polyModelDeg s) Set.univ γ F) (hf : ∀ x, F x 0 = f x)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) :
    distributionalReconstruct hd hs (polyModelDeg_nonneg s) hr hγ
      (isDistributionalModel_polyModel hs r) hF htrunc φ =
      ∫ y, (φ : (Fin d → ℝ) → ℝ) y * f y := by
  have hf_cont : Continuous f :=
    (funext hf : (fun x ↦ F x 0) = f) ▸ continuous_polyDegreeZero hs hγ hF
  rw [distributionalReconstruct_polyModel_eq_ofFun hd hs hr hγ hF htrunc hf,
    Distribution.ofFun_apply (hf_cont.locallyIntegrable.locallyIntegrableOn _)]; rfl

/-- **Constant-function recovery**: for $\gamma > 0$, the constant
degree-zero jet $x \mapsto c \cdot \mathbf{1}$ reconstructs to $c \cdot \mathbf{1}$. -/
theorem distributionalReconstruct_polyModel_constJet {r : ℕ} {γ : ℝ}
    (hd : 0 < d) (hs : IsScaling s) (hr : -(0 : ℝ) < (r : ℝ)) (hγ : 0 < γ) (c : ℝ) :
    have hbase := hasReconstructionBound_minDeg_const_pure (polyModelDeg_nonneg s)
      (isDistributionalModel_polyModel (N := N) hs r) 0
      (τ₀ := Pi.single (M := fun _ : Fin d → Fin (N + 1) ↦ ℝ) 0 c)
      (fun a ha ↦ Pi.single_eq_of_ne (M := fun _ : Fin d → Fin (N + 1) ↦ ℝ)
        (fun h : a = 0 ↦ ha (h ▸ polyModelDeg_zero s)) c) hγ
    distributionalReconstruct hd hs (polyModelDeg_nonneg s) hr hγ
      (isDistributionalModel_polyModel hs r) hbase.1 hbase.2.1 = c • constOneDist d := by
  intro hbase
  rw [distributionalReconstruct_polyModel_eq_ofFun (N := N) (f := fun _ ↦ c)
    hd hs hr hγ hbase.1 hbase.2.1 (fun _ ↦ by simp),
    constOneDist_def, ← Distribution.ofFun_smul]
  congr 1; ext _; simp

/-- **Zero-jet classical recovery**: any pure degree-zero jet
$x \mapsto f(x) \cdot \mathbf{1}$ in $\mathcal{D}^\gamma(\Gamma^{\mathrm{poly}})$ ($\gamma > 0$)
reconstructs to `Distribution.ofFun ⊤ f volume ⊤`. -/
theorem distributionalReconstruct_polyModel_zeroJet {r : ℕ} {γ : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hd : 0 < d) (hs : IsScaling s) (hr : -(0 : ℝ) < (r : ℝ)) (hγ : 0 < γ)
    (hf : IsDistModelledDistribution s (polyModelDeg s) (polyModelGamma d N) γ
      (fun x ↦ Pi.single (M := fun _ : Fin d → Fin (N + 1) ↦ ℝ) 0 (f x))) :
    distributionalReconstruct hd hs (polyModelDeg_nonneg s) hr hγ
      (isDistributionalModel_polyModel hs r) hf
      (fun _ _ a ha ↦ Pi.single_eq_of_ne
        (fun h ↦ by rw [h, polyModelDeg_zero] at ha; linarith) _) =
      Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) f volume ⊤ :=
  distributionalReconstruct_polyModel_eq_ofFun hd hs hr hγ hf _ (fun _ ↦ by simp)

end ClassicalRecovery

/-! ### Unrestricted non-temperedness counterexample -/

section NonTemperedCounterexample

private lemma norm_pi_single_of_nonneg {d : ℕ} (i₀ : Fin d) {r : ℝ} (hr : 0 ≤ r) :
    ‖(Pi.single i₀ r : Fin d → ℝ)‖ = r := by
  classical
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr).mpr fun i ↦ ?_) ?_
  · by_cases hi : i = i₀
    · subst hi; simp [Real.norm_eq_abs, abs_of_nonneg hr]
    · simp [Pi.single_eq_of_ne hi, hr]
  · simpa [Real.norm_eq_abs, abs_of_nonneg hr] using
      norm_le_pi_norm (Pi.single i₀ r : Fin d → ℝ) i₀

private lemma exists_mul_pow_lt_exp_sq (A : ℝ) (k : ℕ) :
    ∃ M : ℝ, 2 ≤ M ∧ A * M ^ k < Real.exp (M ^ 2) := by
  let M : ℝ := max 2 (max A 0 + 1) * ((k + 1).factorial : ℝ)
  have hfac_pos : (0 : ℝ) < (k + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac_ge : (1 : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_pos (k + 1)
  have hM2 : 2 ≤ M := by nlinarith [le_max_left 2 (max A 0 + 1)]
  refine ⟨M, hM2, ?_⟩
  have hdiv : M ^ (k + 1) / (k + 1).factorial ≤ Real.exp (M ^ 2) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) (k + 1))
      hfac_pos.le).trans (Real.pow_div_factorial_le_exp (M ^ 2) (by positivity) (k + 1))
  have hgt : A * M ^ k < M ^ (k + 1) / (k + 1).factorial := by
    rw [pow_succ', mul_div_right_comm, mul_div_cancel_right₀ _ hfac_pos.ne']
    exact mul_lt_mul_of_pos_right
      (((le_max_left A 0).trans_lt (lt_add_one _)).trans_le (le_max_right 2 _))
      (pow_pos (by linarith) k)
  exact hgt.trans_le hdiv

/-- Super-exponentially growing smooth function $x \mapsto \exp(x_0^2)$ on $\mathbb{R}^d$
($d > 0$). -/
noncomputable def expSqFun {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : ℝ :=
  Real.exp ((x ⟨0, hd⟩) ^ 2)

/-- Definitional unfolding of `expSqFun`. -/
lemma expSqFun_def {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    expSqFun hd x = Real.exp ((x ⟨0, hd⟩) ^ 2) := rfl

/-- Continuity of `expSqFun`. -/
theorem continuous_expSqFun {d : ℕ} (hd : 0 < d) : Continuous (expSqFun hd) :=
  ((continuous_apply (⟨0, hd⟩ : Fin d)).pow 2).rexp

/-- Degree-zero polynomial jet $x \mapsto \exp(x_0^2) \cdot \mathbf{1}$ on $\mathbb{R}^d$. -/
noncomputable def expSqPolyJet {d : ℕ} (hd : 0 < d) (N : ℕ) (x : Fin d → ℝ) :
    (Fin d → Fin (N + 1)) → ℝ :=
  Pi.single 0 (expSqFun hd x)

/-- Definitional unfolding of `expSqPolyJet`. -/
lemma expSqPolyJet_def {d : ℕ} (hd : 0 < d) (N : ℕ) (x : Fin d → ℝ) :
    expSqPolyJet hd N x = Pi.single 0 (expSqFun hd x) := rfl

/-- Evaluation of `expSqPolyJet` at multi-index $0$ recovers `expSqFun`. -/
@[simp, grind =] theorem expSqPolyJet_apply_zero {d : ℕ} (hd : 0 < d) (N : ℕ) (x : Fin d → ℝ) :
    expSqPolyJet hd N x 0 = expSqFun hd x := by simp [expSqPolyJet_def]

private lemma eq_zero_of_polyModelDeg_ones_lt_one {d N : ℕ} {a : Fin d → Fin (N + 1)}
    (ha : polyModelDeg (fun _ : Fin d ↦ 1) a < 1) : a = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, (a i : ℕ) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext fun i ↦ Fin.ext (hall i))
  have hpos : 1 ≤ ∑ j : Fin d, (a j : ℕ) * 1 := (Nat.pos_of_ne_zero hi).trans_le (by
    simpa using Finset.single_le_sum (f := fun j ↦ (a j : ℕ) * 1)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  rw [polyModelDeg_def] at ha
  have : (1 : ℝ) ≤ ((∑ j : Fin d, (a j : ℕ) * 1 : ℕ) : ℝ) := by exact_mod_cast hpos
  linarith

private lemma abs_exp_sq_sub_le {M a b : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |Real.exp (a ^ 2) - Real.exp (b ^ 2)| ≤ 2 * M * Real.exp (M ^ 2) * |a - b| := by
  have hderiv : ∀ t : ℝ,
      HasDerivAt (Real.exp ∘ fun u : ℝ ↦ u ^ 2) (2 * t * Real.exp (t ^ 2)) t := fun t ↦
    ((Real.hasDerivAt_exp (t ^ 2)).comp t (by simpa using hasDerivAt_pow 2 t)).congr_deriv (by ring)
  have hbound : ∀ t ∈ Set.Icc (-M) M,
      ‖deriv (Real.exp ∘ fun u : ℝ ↦ u ^ 2) t‖ ≤ 2 * M * Real.exp (M ^ 2) := fun t ht ↦ by
    rw [(hderiv t).deriv, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ),
      abs_of_pos (Real.exp_pos _)]
    have ht_abs : |t| ≤ M := abs_le.mpr ht
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith [sq_abs t, abs_nonneg t]))
      (Real.exp_pos _).le (by positivity)
  simpa [Function.comp_apply, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc (-M) M) (abs_le.mp hb) (abs_le.mp ha)

/-- `expSqPolyJet hd N` is a valid $\gamma = 1$ modelled distribution in the isotropic polynomial
regularity structure on $\mathbb{R}^d$ ($d > 0$). -/
theorem isDistModelledDistribution_expSqPolyJet {d : ℕ} (hd : 0 < d) (N : ℕ) :
    IsDistModelledDistribution (fun _ : Fin d ↦ 1) (polyModelDeg (fun _ : Fin d ↦ 1))
      (polyModelGamma d N) 1 (expSqPolyJet hd N) := by
  classical
  intro K hK; obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max R 0
  have hM : ∀ x ∈ K, |x ⟨0, hd⟩| ≤ M := fun x hx ↦
    (norm_le_pi_norm x ⟨0, hd⟩).trans
      ((by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hx : ‖x‖ ≤ R).trans
        (le_max_left R 0))
  refine ⟨max (Real.exp (M ^ 2)) (2 * M * Real.exp (M ^ 2)),
    le_trans (Real.exp_pos _).le (le_max_left _ _), fun x hx a ha ↦ ?_,
    fun x hx y hy b hb ↦ ?_⟩
  · have ha0 := eq_zero_of_polyModelDeg_ones_lt_one ha; subst ha0
    simp only [expSqPolyJet_apply_zero, expSqFun_def, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (by
      nlinarith [hM x hx, sq_abs (x ⟨0, hd⟩), abs_nonneg (x ⟨0, hd⟩)])).trans (le_max_left _ _)
  · have hb0 := eq_zero_of_polyModelDeg_ones_lt_one hb; subst hb0
    have hgam : polyModelGamma d N x y (expSqPolyJet hd N y) 0 = expSqFun hd y := by
      rw [polyModelGamma_apply_zero, polyModelEval_def, Finset.sum_eq_single 0
        (fun k _ hk ↦ by simp [expSqPolyJet_def, Pi.single_eq_of_ne hk])
        (fun h ↦ absurd (mem_univ 0) h)]; simp
    rw [hgam, expSqPolyJet_apply_zero, expSqFun_def, expSqFun_def, polyModelDeg_zero,
      sub_zero, Real.rpow_one, Real.norm_eq_abs]
    have hcoord : |x ⟨0, hd⟩ - y ⟨0, hd⟩| ≤ scaledDist (fun _ : Fin d ↦ 1) x y := by
      rw [scaledDist_def]
      simpa using Finset.single_le_sum (f := fun i : Fin d ↦ |x i - y i| ^ (((1 : ℕ) : ℝ)⁻¹))
        (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (mem_univ (⟨0, hd⟩ : Fin d))
    calc |Real.exp ((x ⟨0, hd⟩) ^ 2) - Real.exp ((y ⟨0, hd⟩) ^ 2)|
        ≤ 2 * M * Real.exp (M ^ 2) * |x ⟨0, hd⟩ - y ⟨0, hd⟩| :=
          abs_exp_sq_sub_le (le_max_right R 0) (hM x hx) (hM y hy)
      _ ≤ max (Real.exp (M ^ 2)) (2 * M * Real.exp (M ^ 2)) * scaledDist (fun _ : Fin d ↦ 1) x y :=
          mul_le_mul (le_max_right _ _) hcoord (abs_nonneg _)
            (le_trans (Real.exp_pos _).le (le_max_left _ _))

/-- `expSqPolyJet hd N` is $1$-truncated in the isotropic polynomial regularity structure. -/
theorem isTruncatedAtOn_expSqPolyJet {d : ℕ} (hd : 0 < d) (N : ℕ) :
    IsTruncatedAtOn (polyModelDeg (fun _ : Fin d ↦ 1)) Set.univ 1 (expSqPolyJet hd N) := by
  classical
  intro _ _ a ha
  exact Pi.single_eq_of_ne (fun h ↦ by rw [h, polyModelDeg_zero] at ha; linarith) _

/-- `expSqPolyJet hd N` admits the regular $\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ reconstruction
`Distribution.ofFun ⊤ (expSqFun hd) volume ⊤`. -/
theorem hasReconstructionBound_expSqPolyJet {d : ℕ} (hd : 0 < d) (N r : ℕ) :
    HasReconstructionBound (fun _ : Fin d ↦ 1) r (polyModelPi d N) 1 (expSqPolyJet hd N)
      (Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (expSqFun hd) volume ⊤) := by
  simpa only [expSqPolyJet_apply_zero] using
    hasReconstructionBound_ofFun_polyDegreeZero (isScaling_ones d) r zero_lt_one
      (isDistModelledDistribution_expSqPolyJet hd N)

/-- `expSqFun hd` fails every polynomial growth bound $|f(x)| \le C (1 + \|x\|)^m$. -/
theorem not_exists_polyGrowth_expSqFun {d : ℕ} (hd : 0 < d) :
    ¬ ∃ (m : ℕ) (C : ℝ), ∀ x : Fin d → ℝ, |expSqFun hd x| ≤ C * (1 + ‖x‖) ^ m := by
  classical
  rintro ⟨m, C, hpoly⟩
  obtain ⟨M, hM2, hlt⟩ := exists_mul_pow_lt_exp_sq (max C 0 * (2 : ℝ) ^ m) m
  have hb := hpoly (Pi.single ⟨0, hd⟩ M)
  rw [expSqFun_def, Pi.single_eq_same, norm_pi_single_of_nonneg ⟨0, hd⟩ (by linarith),
    abs_of_pos (Real.exp_pos _)] at hb
  have hpow : C * (1 + M) ^ m ≤ max C 0 * (2 : ℝ) ^ m * M ^ m := by
    calc C * (1 + M) ^ m ≤ max C 0 * (2 * M) ^ m :=
          mul_le_mul (le_max_left C 0) (pow_le_pow_left₀ (by positivity) (by linarith) m)
            (by positivity) (le_max_right C 0)
      _ = max C 0 * (2 : ℝ) ^ m * M ^ m := by rw [mul_pow]; ring
  linarith

private lemma seminorm_translate_testFun_le {d : ℕ} {φ₀ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hsupp : tsupport (φ₀ : (Fin d → ℝ) → ℝ) ⊆ Metric.closedBall 0 1) (v : Fin d → ℝ) (k n : ℕ) :
    let φv : (Fin d → ℝ) → ℝ := fun y ↦ φ₀ (y - v)
    have hcpt : HasCompactSupport φv := φ₀.hasCompactSupport.comp_homeomorph (Homeomorph.subRight v)
    have hdiff : ContDiff ℝ (⊤ : ℕ∞) φv := φ₀.contDiff.comp (contDiff_id.sub contDiff_const)
    SchwartzMap.seminorm ℝ k n (hcpt.toSchwartzMap hdiff) ≤
      (‖v‖ + 1) ^ k * SchwartzMap.seminorm ℝ 0 n
        (φ₀.hasCompactSupport.toSchwartzMap φ₀.contDiff) := by
  intro φv hcpt hdiff
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun z ↦ ?_
  change ‖z‖ ^ k * ‖iteratedFDeriv ℝ n (fun w ↦ (φ₀ : (Fin d → ℝ) → ℝ) (w - v)) z‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  by_cases hmem : z - v ∈ Metric.closedBall (0 : Fin d → ℝ) 1
  · rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hz : ‖z‖ ≤ ‖v‖ + 1 := by
      have : ‖z‖ ≤ ‖z - v‖ + ‖v‖ := by simpa using norm_add_le (z - v) v
      linarith
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz k)
      (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ
        (φ₀.hasCompactSupport.toSchwartzMap φ₀.contDiff) n (z - v)) (norm_nonneg _) (by positivity)
  · have hzero : (φ₀ : (Fin d → ℝ) → ℝ) =ᶠ[𝓝 (z - v)] 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hmem] with w hw
      by_contra hne; exact hw (hsupp (subset_tsupport (φ₀ : (Fin d → ℝ) → ℝ) hne))
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hzero n).eq_of_nhds, iteratedFDeriv_zero,
      Pi.zero_apply, norm_zero, mul_zero]; positivity

/-- **Non-temperedness of the Gaussian-square reconstruction**: the regular distribution
`Distribution.ofFun ⊤ (expSqFun hd) volume ⊤` in $\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$
(the exact Hairer reconstruction of `expSqPolyJet hd N`) admits **no** continuous linear
extension to Schwartz space $\mathcal{S}(\mathbb{R}^d, \mathbb{R})$. -/
theorem not_exists_schwartz_extension_expSqFun {d : ℕ} (hd : 0 < d) :
    ¬ ∃ Λ : 𝓢(Fin d → ℝ, ℝ) →L[ℝ] ℝ,
      ∀ φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ),
        Λ (φ.hasCompactSupport.toSchwartzMap φ.contDiff) =
          Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (expSqFun hd) volume ⊤ φ := by
  classical
  rintro ⟨Λ, hΛ⟩
  obtain ⟨S, C, _, hle⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ (Fin d → ℝ) ℝ)
    ((normSeminorm ℝ ℝ).comp Λ.toLinearMap) (continuous_norm.comp Λ.continuous)
  obtain ⟨φ₀, hφ₀_ub, hφ₀_nn, hI₀_pos⟩ := exists_nonneg_isUnitBallTestFunction_integral_pos d 0
  let ψ₀ : 𝓢(Fin d → ℝ, ℝ) := φ₀.hasCompactSupport.toSchwartzMap φ₀.contDiff
  let I₀ : ℝ := ∫ z, (φ₀ : (Fin d → ℝ) → ℝ) z
  let K : ℕ := S.sup Prod.fst
  let B : ℝ := ∑ p ∈ S, SchwartzMap.seminorm ℝ 0 p.2 ψ₀
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun p _ ↦ apply_nonneg _ ψ₀
  obtain ⟨M, hM2, hM_exp⟩ := exists_mul_pow_lt_exp_sq ((C : ℝ) * (B + 1) * (2 : ℝ) ^ K / I₀) K
  let r : ℝ := M + 1
  let v : Fin d → ℝ := Pi.single ⟨0, hd⟩ r
  have hv_norm : ‖v‖ = r := norm_pi_single_of_nonneg ⟨0, hd⟩ (by linarith)
  let φv : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ) :=
    ⟨fun y ↦ φ₀ (y - v), φ₀.contDiff.comp (contDiff_id.sub contDiff_const),
      φ₀.hasCompactSupport.comp_homeomorph (Homeomorph.subRight v), Set.subset_univ _⟩
  let ψv : 𝓢(Fin d → ℝ, ℝ) := φv.hasCompactSupport.toSchwartzMap φv.contDiff
  have hlow : Real.exp (M ^ 2) * I₀ ≤ Λ ψv := by
    rw [hΛ φv, Distribution.ofFun_apply
      ((continuous_expSqFun hd).locallyIntegrable.locallyIntegrableOn _),
      show I₀ = ∫ y, (φv : (Fin d → ℝ) → ℝ) y from
        (integral_sub_right_eq_self (fun z : Fin d → ℝ ↦ (φ₀ : (Fin d → ℝ) → ℝ) z) v).symm,
      ← integral_const_mul]
    refine integral_mono ((φv.integrable (locallyIntegrableOn_const 1)).const_mul _)
      (φv.integrable_smul ((continuous_expSqFun hd).locallyIntegrable.locallyIntegrableOn _))
      fun y ↦ ?_
    by_cases hy0 : (φv : (Fin d → ℝ) → ℝ) y = 0
    · simp [hy0]
    · have hmem : ‖y - v‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          hφ₀_ub.1 (subset_tsupport (φ₀ : (Fin d → ℝ) → ℝ) hy0)
      have hcoord : |y ⟨0, hd⟩ - r| ≤ 1 := by
        simpa [v, Real.norm_eq_abs] using (norm_le_pi_norm (y - v) ⟨0, hd⟩).trans hmem
      have hyM : M ≤ y ⟨0, hd⟩ := by linarith [(abs_le.mp hcoord).1]
      rw [smul_eq_mul, mul_comm (Real.exp (M ^ 2))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hφ₀_nn (y - v))
  have hup_sem : (S.sup (schwartzSeminormFamily ℝ (Fin d → ℝ) ℝ)) ψv ≤ (r + 1) ^ K * (B + 1) := by
    rw [Seminorm.finset_sup_apply, ← NNReal.coe_mk ((r + 1) ^ K * (B + 1)) (by positivity),
      NNReal.coe_le_coe]
    refine Finset.sup_le fun p hp ↦ Subtype.mk_le_mk.mpr ?_
    have h1 : SchwartzMap.seminorm ℝ p.1 p.2 ψv ≤
        (r + 1) ^ p.1 * SchwartzMap.seminorm ℝ 0 p.2 ψ₀ := by
      simpa only [hv_norm] using seminorm_translate_testFun_le hφ₀_ub.1 v p.1 p.2
    have hpB : SchwartzMap.seminorm ℝ 0 p.2 ψ₀ ≤ B :=
      Finset.single_le_sum (f := fun p' : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ 0 p'.2 ψ₀)
        (fun p' _ ↦ apply_nonneg _ ψ₀) hp
    change SchwartzMap.seminorm ℝ p.1 p.2 ψv ≤ (r + 1) ^ K * (B + 1)
    exact h1.trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := Prod.fst) hp))
      (by linarith) (apply_nonneg _ _) (by positivity))
  have hup : |Λ ψv| ≤ ((C : ℝ) * (B + 1) * (2 : ℝ) ^ K) * M ^ K := by
    have hq : |Λ ψv| ≤ (C : ℝ) * (S.sup (schwartzSeminormFamily ℝ (Fin d → ℝ) ℝ)) ψv := by
      simpa [Real.norm_eq_abs, smul_apply, NNReal.smul_def] using hle ψv
    calc |Λ ψv| ≤ (C : ℝ) * ((r + 1) ^ K * (B + 1)) :=
          hq.trans (mul_le_mul_of_nonneg_left hup_sem C.coe_nonneg)
      _ ≤ (C : ℝ) * ((2 * M) ^ K * (B + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by dsimp [r]; linarith) K) (by positivity))
            C.coe_nonneg
      _ = ((C : ℝ) * (B + 1) * (2 : ℝ) ^ K) * M ^ K := by rw [mul_pow]; ring
  have hstrict : ((C : ℝ) * (B + 1) * (2 : ℝ) ^ K) * M ^ K < Real.exp (M ^ 2) * I₀ := by
    have := mul_lt_mul_of_pos_right hM_exp hI₀_pos
    rwa [mul_right_comm, div_mul_cancel₀ _ hI₀_pos.ne'] at this
  linarith [le_abs_self (Λ ψv)]

end NonTemperedCounterexample

/-! ### Negative-regularity reconstruction ($\gamma < 0$) -/

section NegativeRegularityFoundations

/-- **Zero section under negative regularity ($\gamma < 0$)**: for any $\gamma < 0$ and any
constant $c \in \mathbb{R}$, `Distribution.ofFun ⊤ (fun _ ↦ c) volume ⊤` (in particular $0$ for
$c = 0$) satisfies `HasReconstructionBound` for $f = 0$. -/
theorem hasReconstructionBound_ofFun_const_zero_of_neg_pure {d : ℕ} {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)] {s : Fin d → ℕ} {r : ℕ}
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    {γ : ℝ} (hγ : γ < 0) (c : ℝ) :
    HasReconstructionBound s r P γ (0 : (Fin d → ℝ) → ∀ a, T a)
      (Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun _ ↦ c) volume ⊤) := by
  have heq : Distribution.ofFun (⊤ : Opens (Fin d → ℝ)) (fun _ ↦ c) volume ⊤ =
      0 + c • constOneDist d := by
    rw [zero_add, constOneDist_def, ← Distribution.ofFun_smul]; congr 1; ext _; simp
  rw [heq]
  exact hasReconstructionBound_add_smul_constOneDist_of_nonpos hγ.le
    (hasReconstructionBound_zero s r P γ) c

/-- Canonical **Dirac-delta negative-homogeneity model** realization
$\Pi^{\delta_{x_0}}_x(\tau) = \tau_0 \cdot \delta_{x_0}$ on `Fin 1 → ℝ`, of homogeneity
$-|\mathfrak{s}| < 0$. -/
noncomputable def diracModelPi (d : ℕ) (x₀ : Fin d → ℝ) :
    (Fin d → ℝ) → ((Fin 1 → ℝ) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)) :=
  fun _ ↦ { toFun := fun τ ↦ τ 0 • Distribution.delta x₀
            map_add' := fun _ _ ↦ by simp [add_smul]
            map_smul' := fun _ _ ↦ by simp [smul_smul] }

/-- Definitional unfolding of `diracModelPi`. -/
lemma diracModelPi_def (d : ℕ) (x₀ x : Fin d → ℝ) (τ : Fin 1 → ℝ) :
    diracModelPi d x₀ x τ = τ 0 • Distribution.delta x₀ := rfl

/-- Evaluation of `diracModelPi d x₀ x τ` on a test function $\varphi$. -/
@[simp, grind =] theorem diracModelPi_apply (d : ℕ) (x₀ x : Fin d → ℝ) (τ : Fin 1 → ℝ)
    (φ : 𝓓((⊤ : Opens (Fin d → ℝ)), ℝ)) : diracModelPi d x₀ x τ φ = τ 0 * φ x₀ := by
  rw [diracModelPi_def, smul_apply, Distribution.delta_apply, smul_eq_mul]

/-- Positive witness of negative homogeneity: `(diracModelPi d x₀, zeroOrderModelGamma d)` is a
distributional model of homogeneity $-|\mathfrak{s}|$ for every scaling $\mathfrak{s}$ and order
$r$. -/
theorem isDistributionalModel_dirac (d r : ℕ) (s : Fin d → ℕ) (x₀ : Fin d → ℝ) :
    IsDistributionalModel s (fun _ : Fin 1 ↦ -(scalingDim s : ℝ)) r
      (diracModelPi d x₀) (zeroOrderModelGamma d) := by
  refine ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ isStrictlyLowerTriangular_id _,
    fun _ _ _ ↦ rfl, fun _ _ ↦ ⟨1, zero_le_one, fun x _ lam hlam _ φ hφ a τ _ ↦ ?_,
      fun _ _ _ _ _ _ hlt ↦ (lt_irrefl _ hlt).elim⟩⟩
  have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
  rw [diracModelPi_apply, scaledTestFunction_apply, one_mul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (zpow_pos hlam _), ← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_apply_le_one_of_isUnitBallTestFunction hφ _) (Real.rpow_nonneg hlam.le _)) (abs_nonneg _)

/-- **Base Case (under standard Lean axioms) 2 (nontrivial negative-homogeneity Dirac
reconstruction)**: for any
$x_0 \in \mathbb{R}^d$ and $\gamma > -|\mathfrak{s}|$ (in particular $-|\mathfrak{s}| < \gamma <
0$), the nonzero constant section $f(x) \equiv 1$ in `diracModelPi d x₀` is a $\gamma$-truncated
modelled distribution reconstructed by $\delta_{x_0}$. -/
theorem hasReconstructionBound_dirac_const_neg_pure (d r : ℕ) (s : Fin d → ℕ) (x₀ : Fin d → ℝ)
    {γ : ℝ} (hγ : -(scalingDim s : ℝ) < γ) :
    IsDistModelledDistribution s (fun _ : Fin 1 ↦ -(scalingDim s : ℝ))
      (zeroOrderModelGamma d) γ (fun _ _ ↦ (1 : ℝ)) ∧
    IsTruncatedAtOn (fun _ : Fin 1 ↦ -(scalingDim s : ℝ)) (Set.univ : Set (Fin d → ℝ)) γ
      (fun _ _ ↦ (1 : ℝ)) ∧
    HasReconstructionBound s r (diracModelPi d x₀) γ (fun _ _ ↦ (1 : ℝ))
      (Distribution.delta x₀) := by
  simpa [diracModelPi_def] using hasReconstructionBound_minDeg_const_pure
    (α₀ := -(scalingDim s : ℝ)) (fun _ ↦ le_rfl) (isDistributionalModel_dirac d r s x₀) x₀
    (τ₀ := fun _ ↦ (1 : ℝ)) (fun _ hne ↦ (hne rfl).elim) hγ

/-- **Under standard Lean axioms, difference regularity**: any two distributions $\mathcal{R}_1,
\mathcal{R}_2$
satisfying `HasReconstructionBound` for the same $(P, f, \gamma)$ differ by an element of
$\mathcal{C}_{\mathfrak{s}}^\gamma$. -/
theorem HasReconstructionBound.sub_hasLocalHolderRegularity {d : ℕ} {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)] {s : Fin d → ℕ} {r : ℕ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {γ : ℝ} {f : (Fin d → ℝ) → ∀ a, T a} {R₁ R₂ : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (h₁ : HasReconstructionBound s r P γ f R₁) (h₂ : HasReconstructionBound s r P γ f R₂) :
    HasLocalHolderRegularity s r γ (R₁ - R₂) := fun K hK ↦ by
  obtain ⟨C₁, hC₁, hb₁⟩ := h₁ K hK; obtain ⟨C₂, hC₂, hb₂⟩ := h₂ K hK
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun x hx lam hlam hlam1 φ hφ ↦ ?_⟩
  rw [show (R₁ - R₂) (scaledTestFunction s x hlam φ) =
      (R₁ - P x (f x)) (scaledTestFunction s x hlam φ) -
      (R₂ - P x (f x)) (scaledTestFunction s x hlam φ) by simp only [sub_apply]; ring, add_mul]
  exact (abs_sub _ _).trans
    (add_le_add (hb₁ x hx lam hlam hlam1 φ hφ) (hb₂ x hx lam hlam hlam1 φ hφ))

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (non-uniqueness for $\gamma < 0$)**:
for every
$\gamma < 0$, both $0$ and `constOneDist d` (which is nonzero) satisfy `HasReconstructionBound`
for $f = 0$, so unique reconstruction fails whenever $\gamma < 0$. -/
theorem not_existsUnique_reconstruction_of_neg_pure {d : ℕ} {I : Type*} {T : I → Type*}
    [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)] {s : Fin d → ℕ} {r : ℕ}
    (P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)))
    {γ : ℝ} (hγ : γ < 0) :
    ¬ ∃! R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ),
      HasReconstructionBound s r P γ (0 : (Fin d → ℝ) → ∀ a, T a) R := by
  rintro ⟨R, _, huniq⟩
  exact constOneDist_ne_zero d
    ((huniq (constOneDist d) (hasReconstructionBound_ofFun_const_zero_of_neg_pure P hγ 1)).trans
      (huniq 0 (hasReconstructionBound_zero s r P γ)).symm)

/-- **Sharpness (under standard Lean axioms) Counterexample 2 (exact homogeneity sharpness for
$\delta_{x_0}$)**:
for every $\alpha > -|\mathfrak{s}|$, `diracModelPi d x₀` fails the distributional model scaling
bound at homogeneity $\alpha$. -/
theorem not_isDistributionalModel_dirac_of_gt_neg_scalingDim_pure (d r : ℕ) (s : Fin d → ℕ)
    (x₀ : Fin d → ℝ) {α : ℝ} (hα : -(scalingDim s : ℝ) < α) :
    ¬ IsDistributionalModel s (fun _ : Fin 1 ↦ α) r
      (diracModelPi d x₀) (zeroOrderModelGamma d) := by
  intro hmod
  obtain ⟨C, hC, hPi, _⟩ := hmod.2.2.2.2 (Metric.closedBall x₀ 1) (isCompact_closedBall x₀ 1)
  obtain ⟨φ, hφ_ub, hφ_nn, hI_pos⟩ := exists_nonneg_isUnitBallTestFunction_integral_pos d r
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Fin d → ℝ, 0 < φ z₀ := by
    by_contra hall; push Not at hall
    have hzero : (φ : (Fin d → ℝ) → ℝ) = 0 := funext fun z ↦ le_antisymm (hall z) (hφ_nn z)
    simp [hzero] at hI_pos
  have hz₀_le : ‖z₀‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hφ_ub.1 (subset_tsupport (φ : (Fin d → ℝ) → ℝ) hz₀.ne')
  have hsum_pos : 0 < (scalingDim s : ℝ) + α := by linarith
  have hfrac_pos : 0 < φ z₀ / (2 * (C + 1)) := by positivity
  let lam : ℝ := min 1 ((φ z₀ / (2 * (C + 1))) ^ (((scalingDim s : ℝ) + α)⁻¹))
  have hlam_pos : 0 < lam := lt_min zero_lt_one (Real.rpow_pos_of_pos hfrac_pos _)
  have hlam1 : lam ≤ 1 := min_le_left _ _
  let x : Fin d → ℝ := fun i ↦ x₀ i - lam ^ s i * z₀ i
  have hx_mem : x ∈ Metric.closedBall x₀ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    rw [Pi.sub_apply, show x i - x₀ i = -(lam ^ s i * z₀ i) by simp [x], norm_neg, Real.norm_eq_abs,
      abs_mul, abs_of_pos (pow_pos hlam_pos _)]
    have hz_i : |z₀ i| ≤ 1 := (norm_le_pi_norm z₀ i).trans hz₀_le
    exact (mul_le_mul (pow_le_one₀ hlam_pos.le hlam1) hz_i (abs_nonneg _) zero_le_one).trans_eq
      (mul_one 1)
  have hinv : scalingInvApply s lam (x₀ - x) = z₀ := by
    ext i
    simp only [scalingInvApply_apply, Pi.sub_apply, x, sub_sub_cancel, zpow_neg, zpow_natCast]
    field_simp [(pow_pos hlam_pos (s i)).ne']
  have hb := hPi x hx_mem lam hlam_pos hlam1 φ hφ_ub 0 (fun _ ↦ 1)
    (fun b hb ↦ (hb (Subsingleton.elim b 0)).elim)
  rw [diracModelPi_apply, scaledTestFunction_apply, hinv, one_mul, norm_one, mul_one,
    abs_of_pos (mul_pos (zpow_pos hlam_pos _) hz₀), ← Real.rpow_intCast, Int.cast_neg,
    Int.cast_natCast] at hb
  have hmul := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hlam_pos.le (scalingDim s : ℝ))
  rw [show lam ^ (scalingDim s : ℝ) * (lam ^ (-(scalingDim s : ℝ)) * φ z₀) = φ z₀ by
        rw [← mul_assoc, ← Real.rpow_add hlam_pos, add_neg_cancel, Real.rpow_zero, one_mul],
    show lam ^ (scalingDim s : ℝ) * (C * lam ^ α) = C * lam ^ ((scalingDim s : ℝ) + α) by
        rw [Real.rpow_add hlam_pos]; ring] at hmul
  have hlam_pow : lam ^ ((scalingDim s : ℝ) + α) ≤ φ z₀ / (2 * (C + 1)) :=
    (Real.rpow_le_rpow hlam_pos.le (min_le_right _ _) hsum_pos.le).trans_eq
      (Real.rpow_inv_rpow hfrac_pos.le hsum_pos.ne')
  have hlt : C * lam ^ ((scalingDim s : ℝ) + α) < φ z₀ := by
    calc C * lam ^ ((scalingDim s : ℝ) + α) ≤ C * (φ z₀ / (2 * (C + 1))) :=
          mul_le_mul_of_nonneg_left hlam_pow hC
      _ = (C / (2 * (C + 1))) * φ z₀ := by ring
      _ < 1 * φ z₀ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hz₀
      _ = φ z₀ := one_mul _
  linarith

end NegativeRegularityFoundations

/-! ### Hairer's negative-regularity reconstruction theorem and corollaries -/

/-- **Hairer's Distributional Reconstruction Theorem for Negative Regularity** (Hairer 2014,
*Invent. Math.* 198(2), Theorem 3.10, $\gamma < 0$ branch): for a valid anisotropic scaling
$\mathfrak{s}$ on $\mathbb{R}^d$ ($d \ge 1$), a finite regularity structure with minimal
homogeneity $\alpha_0$, test-function order $r > -\alpha_0$, negative exponent $\gamma < 0$,
distributional model $(\Pi, \Gamma)$, and $\gamma$-truncated $f \in \mathcal{D}^\gamma(\Gamma)$,
there exists a (non-unique) distribution $\mathcal{R} \in \mathcal{D}'(\mathbb{R}^d, \mathbb{R})$
satisfying `HasReconstructionBound`. -/
theorem hairer_distributional_reconstruction_neg {d : ℕ} {I : Type*} {T : I → Type*}
    [Finite I] [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
    {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
    {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
    {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}
    {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s)
    (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    ∃ R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ), HasReconstructionBound s r P γ f R :=
  hairer_distributional_reconstruction_neg_proof hd hs hα₀ hr hγ hmod hf htrunc

section HairerDistributionalReconstructionNeg

variable {d : ℕ} {I : Type*} {T : I → Type*}
  [Finite I] [∀ a, SeminormedAddCommGroup (T a)] [∀ a, NormedSpace ℝ (T a)]
  {s : Fin d → ℕ} {deg : I → ℝ} {r : ℕ} {α₀ γ : ℝ}
  {P : (Fin d → ℝ) → ((∀ a, T a) →ₗ[ℝ] 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ))}
  {Γ : (Fin d → ℝ) → (Fin d → ℝ) → ((∀ a, T a) →L[ℝ] (∀ a, T a))}

/-- Chosen negative-regularity **distributional reconstruction** $\mathcal{R}^- f \in
\mathcal{D}'(\mathbb{R}^d, \mathbb{R})$ from `hairer_distributional_reconstruction_neg`. -/
noncomputable def distributionalReconstructNeg {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ) :=
  Classical.choose (hairer_distributional_reconstruction_neg hd hs hα₀ hr hγ hmod hf htrunc)

/-- Definitional unfolding of `distributionalReconstructNeg`. -/
lemma distributionalReconstructNeg_def {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htrunc =
      Classical.choose
        (hairer_distributional_reconstruction_neg hd hs hα₀ hr hγ hmod hf htrunc) := rfl

/-- `distributionalReconstructNeg` satisfies `HasReconstructionBound`. -/
theorem hasReconstructionBound_distributionalReconstructNeg {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    HasReconstructionBound s r P γ f
      (distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htrunc) :=
  Classical.choose_spec (hairer_distributional_reconstruction_neg hd hs hα₀ hr hγ hmod hf htrunc)

/-- Regularity of the negative-regularity reconstruction:
$\mathcal{R}^- f \in \mathcal{C}_{\mathfrak{s}}^{\min(\alpha_0, \gamma)}$. -/
theorem hasLocalHolderRegularity_distributionalReconstructNeg {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) :
    HasLocalHolderRegularity s r (min α₀ γ)
      (distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htrunc) :=
  (hasReconstructionBound_distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf
    htrunc).hasLocalHolderRegularity hα₀ hmod hf htrunc

/-- Uniqueness modulo $\mathcal{C}_{\mathfrak{s}}^\gamma$: any distribution $\mathcal{R}$
satisfying `HasReconstructionBound` for $f$ at $\gamma < 0$ differs from
`distributionalReconstructNeg` by an element of $\mathcal{C}_{\mathfrak{s}}^\gamma$. -/
theorem hasLocalHolderRegularity_sub_distributionalReconstructNeg {f : (Fin d → ℝ) → ∀ a, T a}
    {R : 𝓓'((⊤ : Opens (Fin d → ℝ)), ℝ)}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ) (hf : IsDistModelledDistribution s deg Γ γ f)
    (htrunc : IsTruncatedAtOn deg Set.univ γ f) (hR : HasReconstructionBound s r P γ f R) :
    HasLocalHolderRegularity s r γ
      (R - distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htrunc) :=
  ProbabilityTheory.HasReconstructionBound.sub_hasLocalHolderRegularity hR
    (hasReconstructionBound_distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htrunc)

/-- Additivity modulo $\mathcal{C}_{\mathfrak{s}}^\gamma$:
$\mathcal{R}^-(f + g) - (\mathcal{R}^- f + \mathcal{R}^- g) \in
\mathcal{C}_{\mathfrak{s}}^\gamma$. -/
theorem hasLocalHolderRegularity_distributionalReconstructNeg_add_sub
    {f g : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f) (hg : IsDistModelledDistribution s deg Γ γ g)
    (htf : IsTruncatedAtOn deg Set.univ γ f) (htg : IsTruncatedAtOn deg Set.univ γ g) :
    HasLocalHolderRegularity s r γ
      (distributionalReconstructNeg hd hs hα₀ hr hγ hmod (hf.add hg) (htf.add htg) -
        (distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htf +
          distributionalReconstructNeg hd hs hα₀ hr hγ hmod hg htg)) :=
  ProbabilityTheory.HasReconstructionBound.sub_hasLocalHolderRegularity
    (hasReconstructionBound_distributionalReconstructNeg hd hs hα₀ hr hγ hmod
      (hf.add hg) (htf.add htg))
    ((hasReconstructionBound_distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htf).add
      (hasReconstructionBound_distributionalReconstructNeg hd hs hα₀ hr hγ hmod hg htg))

/-- Scalar homogeneity modulo $\mathcal{C}_{\mathfrak{s}}^\gamma$:
$\mathcal{R}^-(c \cdot f) - c \cdot \mathcal{R}^- f \in \mathcal{C}_{\mathfrak{s}}^\gamma$. -/
theorem hasLocalHolderRegularity_distributionalReconstructNeg_smul_sub
    (c : ℝ) {f : (Fin d → ℝ) → ∀ a, T a}
    (hd : 0 < d) (hs : IsScaling s) (hα₀ : ∀ a : I, α₀ ≤ deg a) (hr : -α₀ < (r : ℝ)) (hγ : γ < 0)
    (hmod : IsDistributionalModel s deg r P Γ)
    (hf : IsDistModelledDistribution s deg Γ γ f) (htf : IsTruncatedAtOn deg Set.univ γ f) :
    HasLocalHolderRegularity s r γ
      (distributionalReconstructNeg hd hs hα₀ hr hγ hmod (hf.smul c) (htf.smul c) -
        c • distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htf) :=
  ProbabilityTheory.HasReconstructionBound.sub_hasLocalHolderRegularity
    (hasReconstructionBound_distributionalReconstructNeg hd hs hα₀ hr hγ hmod
      (hf.smul c) (htf.smul c))
    ((hasReconstructionBound_distributionalReconstructNeg hd hs hα₀ hr hγ hmod hf htf).smul c)

end HairerDistributionalReconstructionNeg

end ProbabilityTheory
