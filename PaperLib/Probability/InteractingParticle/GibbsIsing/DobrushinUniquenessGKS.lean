module

public import PaperLib.Probability.StatisticalMechanics.DobrushinComparison
public import PaperLib.Probability.StatisticalMechanics.DobrushinUniqueness
public import PaperLib.Probability.StatisticalMechanics.IsingCorrelation

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Dobrushin Uniqueness, Glauber Rapid Mixing, Ising GKS Inequalities, and Pressure Bounds

Canonical foundations for interacting Gibbs specifications and finite-volume Ising models:
1. General-site Dobrushin interdependence matrices (`dobrushinInterdependenceMatrix`) and the
   finite-product conditional-law bridge (`dobrushinMatrix`).
2. Finite couplings (`IsFiniteCoupling`), maximal/glued couplings, and Hamming–Wasserstein $W_1$
   metric structure (`hammingWasserstein1`), triangle inequality, and Markov convexity.
3. General-site DLR uniqueness, finite-site $(1 - \alpha)^{-1}$ comparison and $W_1$ uniqueness
   (`dobrushin_highTemp_wasserstein_uniqueness`), and resolvent decay
   (`dobrushinResolvent_exp_decay`).
4. $O(n \log(n / \varepsilon))$ rapid mixing of heat-bath Glauber dynamics via path coupling
   (`glauberDynamics_dobrushin_rapidMixing`).
5. Sharp $\tanh$ Dobrushin bound (`dobrushinMatrix_isingGibbsVec_le_tanh`) and Ising Glauber mixing.
6. Ginibre duplicate-spin identity/positivity and GKS-I, GKS-II, and monotonicity inequalities
   (`ferromagneticIsing_gksFirst_and_second`).
7. Ising pressure joint convexity, Lipschitz stability, high-temperature correlation decay
   (`isingPressure_convex_highTemp_decay`), and nontrivial `Fin 2` witnesses.

All results are proved under standard Lean axioms.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset MeasureTheory

namespace ProbabilityTheory.InteractingGibbsIsing

open ProbabilityTheory

/-! ### 1. General-site Dobrushin interdependence matrix -/

section DobrushinInterdependence

variable {I : Type*} {Ξ : I → Type*} [∀ k, MeasurableSpace (Ξ k)]

/-- Canonical Dobrushin interdependence matrix $C_{i, j}(\pi) = \sup_{\eta \equiv_{\ne j} \eta'}
d_{\mathrm{TV}}(\pi_i(\cdot \mid \eta), \pi_i(\cdot \mid \eta'))$ for a single-site kernel
specification $\pi$. -/
@[expose] noncomputable def dobrushinInterdependenceMatrix
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) : Matrix I I ℝ :=
  Matrix.of fun i j ↦ dobrushinEntry π i j

/-- Definitional unfolding of `dobrushinInterdependenceMatrix`. -/
theorem dobrushinInterdependenceMatrix_def (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) :
    dobrushinInterdependenceMatrix π = Matrix.of fun i j ↦ dobrushinEntry π i j := rfl

/-- Entrywise evaluation of `dobrushinInterdependenceMatrix`. -/
@[simp, grind =]
theorem dobrushinInterdependenceMatrix_apply (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) :
    dobrushinInterdependenceMatrix π i j = dobrushinEntry π i j := rfl

/-- Every entry of `dobrushinInterdependenceMatrix π` is nonnegative. -/
theorem dobrushinInterdependenceMatrix_nonneg (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) (i j : I) :
    0 ≤ dobrushinInterdependenceMatrix π i j := dobrushinEntry_nonneg π i j

/-- Every entry of `dobrushinInterdependenceMatrix π` is at most $1$ for Markov kernels. -/
theorem dobrushinInterdependenceMatrix_le_one (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    [∀ i, IsMarkovKernel (π i)] (i j : I) :
    dobrushinInterdependenceMatrix π i j ≤ 1 := dobrushinEntry_le_one π i j

/-- Diagonal vanishing for boundary-only single-site kernels. -/
theorem dobrushinInterdependenceMatrix_diag {π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)}
    (hπ : IsBoundaryOnlySiteKernel π) (i : I) :
    dobrushinInterdependenceMatrix π i i = 0 := dobrushinEntry_self_eq_zero hπ i

/-- Single-site conditional total-variation sensitivity bound via
`dobrushinInterdependenceMatrix`. -/
theorem probTvDist_le_dobrushinInterdependenceMatrix (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i))
    [∀ i, IsMarkovKernel (π i)] (i j : I) {η ζ : ∀ k, Ξ k} (heq : ∀ k, k ≠ j → η k = ζ k) :
    probTvDist (π i η) (π i ζ) ≤ dobrushinInterdependenceMatrix π i j :=
  probTvDist_le_dobrushinEntry π i j heq

/-- Characterization of `SatisfiesDobrushin` via `dobrushinInterdependenceMatrix`. -/
theorem satisfiesDobrushin_iff_dobrushinInterdependenceMatrix
    (π : ∀ i : I, Kernel (∀ k, Ξ k) (Ξ i)) :
    SatisfiesDobrushin π ↔ (∀ i, Summable (dobrushinInterdependenceMatrix π i)) ∧
      ∃ c < 1, ∀ i, ∑' j, dobrushinInterdependenceMatrix π i j ≤ c := satisfiesDobrushin_iff

end DobrushinInterdependence

section FiniteSiteKernel

variable {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (Ξ i)] [∀ i, MeasurableSpace (Ξ i)] [∀ i, MeasurableSingletonClass (Ξ i)]

/-- Single-site Markov kernel family induced by a strictly positive finite-product distribution
$\mu$. -/
noncomputable def siteCondKernel (μ : (∀ i, Ξ i) → ℝ) (hμ : ∀ z, 0 < μ z) (i : I) :
    Kernel (∀ k, Ξ k) (Ξ i) :=
  have : MeasurableSingletonClass (∀ k, Ξ k) := ⟨fun f ↦ by
    rw [← Set.univ_pi_singleton]; exact MeasurableSet.univ_pi fun k ↦ measurableSet_singleton (f k)⟩
  let _ : DiscreteMeasurableSpace (∀ k, Ξ k) := ⟨fun s ↦ s.to_countable.measurableSet⟩
  Kernel.mk (fun z ↦ (isProbDist_siteCondDist hμ i z).toPMF.toMeasure) Measurable.of_discrete

/-- Pointwise evaluation of `siteCondKernel`. -/
@[simp, grind =]
theorem siteCondKernel_apply (μ : (∀ i, Ξ i) → ℝ) (hμ : ∀ z, 0 < μ z) (i : I) (z : ∀ k, Ξ k) :
    siteCondKernel μ hμ i z = (isProbDist_siteCondDist hμ i z).toPMF.toMeasure := by
  rw [siteCondKernel]; rfl

/-- Each `siteCondKernel μ hμ i` is a Markov kernel. -/
instance instIsMarkovKernelSiteCondKernel (μ : (∀ i, Ξ i) → ℝ) (hμ : ∀ z, 0 < μ z) (i : I) :
    IsMarkovKernel (siteCondKernel μ hμ i) :=
  ⟨fun z ↦ by rw [siteCondKernel_apply]; exact PMF.toMeasure.isProbabilityMeasure _⟩

/-- `siteCondKernel μ hμ` is a boundary-only single-site kernel family. -/
theorem isBoundaryOnlySiteKernel_siteCondKernel (μ : (∀ i, Ξ i) → ℝ) (hμ : ∀ z, 0 < μ z) :
    IsBoundaryOnlySiteKernel (siteCondKernel μ hμ) := fun i η ζ heq ↦ by
  rw [siteCondKernel_apply, siteCondKernel_apply]; congr 1; ext u
  simp [IsProbDist.toPMF_apply, siteCondDist_eq_of_forall_ne μ i heq u]

/-- Equivalence between `dobrushinInterdependenceMatrix (siteCondKernel μ hμ)` and the finite
Dobrushin matrix `dobrushinMatrix μ`. -/
theorem dobrushinInterdependenceMatrix_siteCondKernel_eq (μ : (∀ i, Ξ i) → ℝ) (hμ : ∀ z, 0 < μ z) :
    dobrushinInterdependenceMatrix (siteCondKernel μ hμ) = dobrushinMatrix μ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [dobrushinInterdependenceMatrix_diag (isBoundaryOnlySiteKernel_siteCondKernel μ hμ),
      dobrushinMatrix_diag]
  · rw [dobrushinInterdependenceMatrix_apply, dobrushinEntry_def, dobrushinEntryOn_def]
    refine le_antisymm ?_ ?_
    · refine Real.sSup_le (fun r ⟨η, _, ζ, _, heq, hr⟩ ↦ ?_) (dobrushinMatrix_nonneg μ i j)
      rw [hr, siteCondKernel_apply, siteCondKernel_apply,
        ← tvDistVec_eq_probTvDist (isProbDist_siteCondDist hμ i η)
          (isProbDist_siteCondDist hμ i ζ)]
      have hζ : ζ = Function.update η j (ζ j) := funext fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, heq k hkj]
      rw [hζ]; exact tvDistVec_siteCondDist_le_dobrushinMatrix μ hij η (ζ j)
    · rw [dobrushinMatrix_def, Matrix.of_apply, ite_eq_right hij]
      split_ifs with hne
      · refine Finset.sup'_le _ _ fun ⟨η, u⟩ _ ↦ ?_
        rw [tvDistVec_eq_probTvDist (isProbDist_siteCondDist hμ i η)
          (isProbDist_siteCondDist hμ i (Function.update η j u)),
          ← siteCondKernel_apply, ← siteCondKernel_apply]
        exact probTvDist_le_dobrushinEntry (siteCondKernel μ hμ) i j
          fun k hkj ↦ (Function.update_of_ne hkj u η).symm
      · exact dobrushinEntry_nonneg _ _ _

end FiniteSiteKernel

/-! ### 2. Finite-configuration couplings and Hamming–Wasserstein $W_1$ metric -/

section HammingWasserstein

section GeneralCouplings

section BasicCouplings
variable {S : Type*}

/-- Independent product coupling $(x, y) \mapsto \mu(x) \nu(y)$ of two finite probability
distributions. -/
@[expose] def finProdCoupling (μ ν : S → ℝ) (p : S × S) : ℝ := μ p.1 * ν p.2

/-- Entrywise evaluation of `finProdCoupling`. -/
@[simp, grind =]
theorem finProdCoupling_apply (μ ν : S → ℝ) (p : S × S) :
    finProdCoupling μ ν p = μ p.1 * ν p.2 := rfl

/-- Diagonal identity coupling $(x, y) \mapsto \mathbf{1}_{x = y} \mu(x)$ of $\mu$ with itself. -/
@[expose] def finDiagCoupling [DecidableEq S] (μ : S → ℝ) (p : S × S) : ℝ :=
  if p.1 = p.2 then μ p.1 else 0

/-- Entrywise evaluation of `finDiagCoupling`. -/
@[simp, grind =]
theorem finDiagCoupling_apply [DecidableEq S] (μ : S → ℝ) (p : S × S) :
    finDiagCoupling μ p = if p.1 = p.2 then μ p.1 else 0 := rfl

end BasicCouplings

variable {S : Type*} [Fintype S]

/-- A real-valued coupling $\gamma : S \times S \to \mathbb{R}$ of finite distributions
$\mu, \nu : S \to \mathbb{R}$ is pointwise nonnegative with row sums $\mu$ and column sums $\nu$.
-/
@[expose] def IsFiniteCoupling (γ : S × S → ℝ) (μ ν : S → ℝ) : Prop :=
  (∀ p, 0 ≤ γ p) ∧ (∀ x : S, ∑ y : S, γ (x, y) = μ x) ∧ (∀ y : S, ∑ x : S, γ (x, y) = ν y)

/-- Definitional unfolding of `IsFiniteCoupling`. -/
theorem isFiniteCoupling_def (γ : S × S → ℝ) (μ ν : S → ℝ) :
    IsFiniteCoupling γ μ ν = ((∀ p, 0 ≤ γ p) ∧ (∀ x : S, ∑ y : S, γ (x, y) = μ x) ∧
      (∀ y : S, ∑ x : S, γ (x, y) = ν y)) := rfl

/-- Characterization of `IsFiniteCoupling`. -/
@[simp, grind =]
theorem isFiniteCoupling_iff {γ : S × S → ℝ} {μ ν : S → ℝ} :
    IsFiniteCoupling γ μ ν ↔ (∀ p, 0 ≤ γ p) ∧ (∀ x : S, ∑ y : S, γ (x, y) = μ x) ∧
      (∀ y : S, ∑ x : S, γ (x, y) = ν y) := Iff.rfl

lemma IsFiniteCoupling.nonneg {γ : S × S → ℝ} {μ ν : S → ℝ}
    (hγ : IsFiniteCoupling γ μ ν) (p : S × S) : 0 ≤ γ p := hγ.1 p

lemma IsFiniteCoupling.sum_snd {γ : S × S → ℝ} {μ ν : S → ℝ}
    (hγ : IsFiniteCoupling γ μ ν) (x : S) : ∑ y : S, γ (x, y) = μ x := hγ.2.1 x

lemma IsFiniteCoupling.sum_fst {γ : S × S → ℝ} {μ ν : S → ℝ}
    (hγ : IsFiniteCoupling γ μ ν) (y : S) : ∑ x : S, γ (x, y) = ν y := hγ.2.2 y

/-- Symmetry of finite couplings under coordinate swap. -/
theorem IsFiniteCoupling.swap {γ : S × S → ℝ} {μ ν : S → ℝ} (hγ : IsFiniteCoupling γ μ ν) :
    IsFiniteCoupling (fun p : S × S ↦ γ (p.2, p.1)) ν μ :=
  ⟨fun p ↦ hγ.nonneg (p.2, p.1), fun x ↦ hγ.sum_fst x, fun y ↦ hγ.sum_snd y⟩

/-- Every finite coupling of probability distributions is a joint probability distribution. -/
theorem IsFiniteCoupling.isProbDist {γ : S × S → ℝ} {μ ν : S → ℝ}
    (hγ : IsFiniteCoupling γ μ ν) (hμ : IsProbDist μ) : IsProbDist γ :=
  isProbDist_iff.mpr ⟨hγ.nonneg, by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun x _ ↦ hγ.sum_snd x).trans hμ.sum_eq_one⟩

/-- The independent product coupling is a valid `IsFiniteCoupling` for probability distributions.
-/
theorem isFiniteCoupling_finProdCoupling {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsFiniteCoupling (finProdCoupling μ ν) μ ν :=
  ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (hν.nonneg p.2),
    fun x ↦ by simp [finProdCoupling, ← Finset.mul_sum, hν.sum_eq_one],
    fun y ↦ by simp [finProdCoupling, ← Finset.sum_mul, hμ.sum_eq_one]⟩

/-- The diagonal coupling is a valid self-coupling whenever $\mu \ge 0$. -/
theorem isFiniteCoupling_finDiagCoupling [DecidableEq S] {μ : S → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    IsFiniteCoupling (finDiagCoupling μ) μ μ :=
  ⟨fun p ↦ by dsimp [finDiagCoupling]; split_ifs; exacts [hμ p.1, le_rfl],
    fun x ↦ by simp [finDiagCoupling], fun y ↦ by simp [finDiagCoupling, eq_comm]⟩

/-- Explicit maximal coupling $\gamma_{\max}(\mu, \nu)$ on a finite space $S$, placing mass
$\min(\mu(x), \nu(x))$ on the diagonal $(x, x)$ and coupling residual mass independently. -/
@[expose] noncomputable def finMaximalCoupling [DecidableEq S] (μ ν : S → ℝ) (p : S × S) : ℝ :=
  (if p.1 = p.2 then min (μ p.1) (ν p.1) else 0) +
    (μ p.1 - min (μ p.1) (ν p.1)) * (ν p.2 - min (μ p.2) (ν p.2)) / tvDistVec μ ν

/-- Entrywise evaluation of `finMaximalCoupling`. -/
@[simp, grind =]
theorem finMaximalCoupling_apply [DecidableEq S] (μ ν : S → ℝ) (p : S × S) :
    finMaximalCoupling μ ν p = (if p.1 = p.2 then min (μ p.1) (ν p.1) else 0) +
      (μ p.1 - min (μ p.1) (ν p.1)) * (ν p.2 - min (μ p.2) (ν p.2)) / tvDistVec μ ν := rfl

/-- Diagonal evaluation of `finMaximalCoupling`. -/
theorem finMaximalCoupling_diag [DecidableEq S] (μ ν : S → ℝ) (x : S) :
    finMaximalCoupling μ ν (x, x) = min (μ x) (ν x) := by
  rw [finMaximalCoupling_apply, ite_eq_left rfl, show (μ x - min (μ x) (ν x)) *
    (ν x - min (μ x) (ν x)) = 0 by rcases le_total (μ x) (ν x) with hle | hle <;> simp [hle],
    zero_div, add_zero]

private lemma one_sub_sum_min_eq_tvDistVec {μ ν : S → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    1 - ∑ x : S, min (μ x) (ν x) = tvDistVec μ ν := by
  have hsum : ∑ x : S, (μ x + ν x - 2 * min (μ x) (ν x)) = ∑ x : S, |μ x - ν x| :=
    Finset.sum_congr rfl fun x _ ↦ by
      linarith [max_add_min (μ x) (ν x), max_sub_min_eq_abs' (μ x) (ν x)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hμ.sum_eq_one,
    hν.sum_eq_one] at hsum
  rw [tvDistVec_apply]; linarith

private lemma sum_diag_add_offDiag [DecidableEq S] (γ : S × S → ℝ) :
    (∑ x : S, γ (x, x)) + (∑ p : S × S, if p.1 ≠ p.2 then γ p else 0) = ∑ p : S × S, γ p := by
  rw [← show (∑ p : S × S, if p.1 = p.2 then γ p else 0) = ∑ x : S, γ (x, x) by
    rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun x _ ↦ by simp,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by by_cases h : p.1 = p.2 <;> simp [h]

/-- `finMaximalCoupling μ ν` is a valid `IsFiniteCoupling` for probability distributions. -/
theorem isFiniteCoupling_finMaximalCoupling [DecidableEq S] {μ ν : S → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsFiniteCoupling (finMaximalCoupling μ ν) μ ν := by
  refine ⟨fun p ↦ add_nonneg (by split_ifs; exacts [le_min (hμ.nonneg p.1) (hν.nonneg p.1), le_rfl])
      (div_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
        (sub_nonneg.mpr (min_le_right _ _))) (tvDistVec_nonneg μ ν)), fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [finMaximalCoupling_apply, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hν.sum_eq_one, one_sub_sum_min_eq_tvDistVec hμ hν]
    by_cases htv : tvDistVec μ ν = 0
    · rw [htv, div_zero, add_zero, tvDistVec_eq_zero_iff.mp htv, min_self]
    · rw [mul_div_cancel_right₀ _ htv]; ring
  · simp only [finMaximalCoupling_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib,
      hμ.sum_eq_one, one_sub_sum_min_eq_tvDistVec hμ hν]
    by_cases htv : tvDistVec μ ν = 0
    · rw [htv, div_zero, add_zero, tvDistVec_eq_zero_iff.mp htv, min_self]
    · rw [mul_comm (tvDistVec μ ν), mul_div_cancel_right₀ _ htv]; ring

/-- Exact off-diagonal disagreement mass of `finMaximalCoupling μ ν` equals `tvDistVec μ ν`. -/
theorem sum_offDiag_finMaximalCoupling [DecidableEq S] {μ ν : S → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    ∑ p : S × S, (if p.1 ≠ p.2 then finMaximalCoupling μ ν p else 0) = tvDistVec μ ν := by
  have hsplit := sum_diag_add_offDiag (finMaximalCoupling μ ν)
  simp_rw [finMaximalCoupling_diag] at hsplit
  rw [((isFiniteCoupling_finMaximalCoupling hμ hν).isProbDist hμ).sum_eq_one] at hsplit
  linarith [one_sub_sum_min_eq_tvDistVec hμ hν]

/-- Gluing of two finite couplings $\gamma_1$ (from $\mu$ to $\rho$) and $\gamma_2$ (from
$\rho$ to $\nu$) over the intermediate state $y \in S$. -/
@[expose] noncomputable def finGlueCoupling (γ₁ γ₂ : S × S → ℝ) (ρ : S → ℝ) (p : S × S) : ℝ :=
  ∑ y : S, if ρ y = 0 then 0 else γ₁ (p.1, y) * γ₂ (y, p.2) / ρ y

/-- Entrywise evaluation of `finGlueCoupling`. -/
@[simp, grind =]
theorem finGlueCoupling_apply (γ₁ γ₂ : S × S → ℝ) (ρ : S → ℝ) (p : S × S) :
    finGlueCoupling γ₁ γ₂ ρ p =
      ∑ y : S, if ρ y = 0 then 0 else γ₁ (p.1, y) * γ₂ (y, p.2) / ρ y := rfl

private lemma coupling_eq_zero_of_marginal_eq_zero {γ : S × S → ℝ} {μ ν : S → ℝ}
    (hγ : IsFiniteCoupling γ μ ν) :
    (∀ x y, μ x = 0 → γ (x, y) = 0) ∧ (∀ x y, ν y = 0 → γ (x, y) = 0) :=
  ⟨fun x y hx ↦ (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hγ.nonneg (x, w)).mp
      ((hγ.sum_snd x).trans hx) y (Finset.mem_univ y),
   fun x y hy ↦ (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ hγ.nonneg (u, y)).mp
      ((hγ.sum_fst y).trans hy) x (Finset.mem_univ x)⟩

/-- The glued coupling `finGlueCoupling γ₁ γ₂ ρ` is a valid finite coupling of $\mu$ and $\nu$.
-/
theorem isFiniteCoupling_finGlueCoupling {γ₁ γ₂ : S × S → ℝ} {μ ρ ν : S → ℝ}
    (hγ₁ : IsFiniteCoupling γ₁ μ ρ) (hγ₂ : IsFiniteCoupling γ₂ ρ ν) :
    IsFiniteCoupling (finGlueCoupling γ₁ γ₂ ρ) μ ν := by
  have hρ_nn : ∀ y, 0 ≤ ρ y := fun y ↦
    hγ₁.sum_fst y ▸ Finset.sum_nonneg fun x _ ↦ hγ₁.nonneg (x, y)
  have hz1 := (coupling_eq_zero_of_marginal_eq_zero hγ₁).2
  have hz2 := (coupling_eq_zero_of_marginal_eq_zero hγ₂).1
  refine ⟨fun p ↦ Finset.sum_nonneg fun y _ ↦ by
    split_ifs; exacts [le_rfl,
      div_nonneg (mul_nonneg (hγ₁.nonneg (p.1, y)) (hγ₂.nonneg (y, p.2))) (hρ_nn y)],
    fun x ↦ ?_, fun z ↦ ?_⟩
  · simp_rw [finGlueCoupling_apply]; rw [Finset.sum_comm, ← hγ₁.sum_snd x]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h0 : ρ y = 0
    · simp [h0, hz1 x y h0]
    · simp only [h0, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum, hγ₂.sum_snd y]
      exact mul_div_cancel_right₀ _ h0
  · simp_rw [finGlueCoupling_apply]; rw [Finset.sum_comm, ← hγ₂.sum_fst z]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases h0 : ρ y = 0
    · simp [h0, hz2 y z h0]
    · simp only [h0, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul, hγ₁.sum_fst y]
      rw [mul_comm (ρ y), mul_div_cancel_right₀ _ h0]

end GeneralCouplings
section HammingW1
variable {I : Type*} {Ξ : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (Ξ i)] [∀ i, DecidableEq (Ξ i)]

/-- Hamming–Wasserstein $W_1$ distance between two finite-configuration laws $\mu, \nu$ on
$\Omega = \prod_{i \in I} \Xi_i$. -/
@[expose] noncomputable def hammingWasserstein1 (μ ν : (∀ i, Ξ i) → ℝ) : ℝ :=
  sInf {c : ℝ | ∃ γ : (∀ i, Ξ i) × (∀ i, Ξ i) → ℝ,
    IsFiniteCoupling γ μ ν ∧ c = ∑ p, γ p * (hammingDist p.1 p.2 : ℝ)}

/-- Definitional unfolding of `hammingWasserstein1`. -/
theorem hammingWasserstein1_def (μ ν : (∀ i, Ξ i) → ℝ) :
    hammingWasserstein1 μ ν = sInf {c : ℝ | ∃ γ : (∀ i, Ξ i) × (∀ i, Ξ i) → ℝ,
      IsFiniteCoupling γ μ ν ∧ c = ∑ p, γ p * (hammingDist p.1 p.2 : ℝ)} := rfl

private lemma hammingWasserstein1_bddBelow (μ ν : (∀ i, Ξ i) → ℝ) :
    BddBelow {c : ℝ | ∃ γ : (∀ i, Ξ i) × (∀ i, Ξ i) → ℝ,
      IsFiniteCoupling γ μ ν ∧ c = ∑ p, γ p * (hammingDist p.1 p.2 : ℝ)} :=
  ⟨0, fun _ ⟨_, hγ, hc⟩ ↦ hc ▸ Finset.sum_nonneg fun p _ ↦
    mul_nonneg (hγ.nonneg p) (Nat.cast_nonneg _)⟩

private lemma hammingWasserstein1_nonempty {μ ν : (∀ i, Ξ i) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    {c : ℝ | ∃ γ : (∀ i, Ξ i) × (∀ i, Ξ i) → ℝ,
      IsFiniteCoupling γ μ ν ∧ c = ∑ p, γ p * (hammingDist p.1 p.2 : ℝ)}.Nonempty :=
  ⟨_, ⟨finProdCoupling μ ν, isFiniteCoupling_finProdCoupling hμ hν, rfl⟩⟩

/-- Every valid finite coupling provides an upper bound on `hammingWasserstein1 μ ν`. -/
theorem hammingWasserstein1_le_of_isFiniteCoupling {γ : (∀ i, Ξ i) × (∀ i, Ξ i) → ℝ}
    {μ ν : (∀ i, Ξ i) → ℝ} (hγ : IsFiniteCoupling γ μ ν) :
    hammingWasserstein1 μ ν ≤ ∑ p, γ p * (hammingDist p.1 p.2 : ℝ) :=
  csInf_le (hammingWasserstein1_bddBelow μ ν) ⟨γ, hγ, rfl⟩

/-- Nonnegativity $0 \le W_1(\mu, \nu)$. -/
theorem hammingWasserstein1_nonneg (μ ν : (∀ i, Ξ i) → ℝ) : 0 ≤ hammingWasserstein1 μ ν :=
  Real.sInf_nonneg fun _ ⟨_, hγ, hc⟩ ↦ hc ▸ Finset.sum_nonneg fun p _ ↦
    mul_nonneg (hγ.nonneg p) (Nat.cast_nonneg _)

/-- Reflexivity $W_1(\mu, \mu) = 0$ whenever $\mu \ge 0$. -/
@[simp]
theorem hammingWasserstein1_self {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 ≤ μ z) :
    hammingWasserstein1 μ μ = 0 :=
  le_antisymm ((hammingWasserstein1_le_of_isFiniteCoupling
      (isFiniteCoupling_finDiagCoupling hμ)).trans_eq
    (Finset.sum_eq_zero fun p _ ↦ by by_cases h : p.1 = p.2 <;> simp [finDiagCoupling, h]))
    (hammingWasserstein1_nonneg μ μ)

/-- Symmetry $W_1(\mu, \nu) = W_1(\nu, \mu)$. -/
theorem hammingWasserstein1_comm (μ ν : (∀ i, Ξ i) → ℝ) :
    hammingWasserstein1 μ ν = hammingWasserstein1 ν μ := by
  have hset : {c : ℝ | ∃ γ, IsFiniteCoupling γ μ ν ∧ c = ∑ p, γ p * (hammingDist p.1 p.2 : ℝ)} =
      {c : ℝ | ∃ γ, IsFiniteCoupling γ ν μ ∧ c = ∑ p, γ p * (hammingDist p.1 p.2 : ℝ)} := by
    ext c; constructor <;> rintro ⟨γ, hγ, rfl⟩ <;>
      refine ⟨fun p ↦ γ (p.2, p.1), hγ.swap, ?_⟩ <;>
      rw [← Equiv.sum_comp (Equiv.prodComm (∀ i, Ξ i) (∀ i, Ξ i))] <;>
      exact Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ by simp [hammingDist_comm]
  rw [hammingWasserstein1_def, hammingWasserstein1_def, hset]

/-- Diameter bound: for probability distributions $\mu, \nu$, $W_1(\mu, \nu) \le |I|$. -/
theorem hammingWasserstein1_le_card {μ ν : (∀ i, Ξ i) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) : hammingWasserstein1 μ ν ≤ (Fintype.card I : ℝ) := by
  have hγ := isFiniteCoupling_finProdCoupling hμ hν
  refine (hammingWasserstein1_le_of_isFiniteCoupling hγ).trans
    ((Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hammingDist_le_card_fintype) (hγ.nonneg p)).trans_eq ?_)
  rw [← Finset.sum_mul, (hγ.isProbDist hμ).sum_eq_one, one_mul]

/-- Total-variation domination: for probability distributions $\mu, \nu$,
$d_{\mathrm{TV}}(\mu, \nu) \le W_1(\mu, \nu)$. -/
theorem tvDistVec_le_hammingWasserstein1 {μ ν : (∀ i, Ξ i) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) : tvDistVec μ ν ≤ hammingWasserstein1 μ ν := by
  refine le_csInf (hammingWasserstein1_nonempty hμ hν) fun c ⟨γ, hγ, hc⟩ ↦ ?_; subst hc
  have hsum_diag : ∑ x, γ (x, x) ≤ ∑ x, min (μ x) (ν x) := Finset.sum_le_sum fun x _ ↦
    le_min (hγ.sum_snd x ▸ Finset.single_le_sum (fun y _ ↦ hγ.nonneg (x, y)) (Finset.mem_univ x))
      (hγ.sum_fst x ▸ Finset.single_le_sum (fun y _ ↦ hγ.nonneg (y, x)) (Finset.mem_univ x))
  have hsplit := sum_diag_add_offDiag γ; rw [(hγ.isProbDist hμ).sum_eq_one] at hsplit
  have hoff_le : (∑ p : (∀ i, Ξ i) × (∀ i, Ξ i), if p.1 ≠ p.2 then γ p else 0) ≤
      ∑ p : (∀ i, Ξ i) × (∀ i, Ξ i), γ p * (hammingDist p.1 p.2 : ℝ) :=
    Finset.sum_le_sum fun p _ ↦ by
      by_cases h : p.1 = p.2
      · simp [h]
      · simpa [h] using mul_le_mul_of_nonneg_left
          (show (1 : ℝ) ≤ (hammingDist p.1 p.2 : ℝ) by exact_mod_cast hammingDist_pos.mpr h)
          (hγ.nonneg p)
  linarith [one_sub_sum_min_eq_tvDistVec hμ hν]

/-- Definiteness of `hammingWasserstein1`: for probability distributions $\mu, \nu$,
$W_1(\mu, \nu) = 0 \iff \mu = \nu$. -/
theorem hammingWasserstein1_eq_zero_iff {μ ν : (∀ i, Ξ i) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) : hammingWasserstein1 μ ν = 0 ↔ μ = ν :=
  ⟨fun h0 ↦ tvDistVec_eq_zero_iff.mp (le_antisymm
      ((tvDistVec_le_hammingWasserstein1 hμ hν).trans_eq h0) (tvDistVec_nonneg μ ν)),
    fun h ↦ h ▸ hammingWasserstein1_self hμ.nonneg⟩

/-- Triangle inequality $W_1(\mu, \nu) \le W_1(\mu, \rho) + W_1(\rho, \nu)$ via coupling gluing. -/
theorem hammingWasserstein1_triangle {μ ρ ν : (∀ i, Ξ i) → ℝ}
    (hμ : IsProbDist μ) (hρ : IsProbDist ρ) (hν : IsProbDist ν) :
    hammingWasserstein1 μ ν ≤ hammingWasserstein1 μ ρ + hammingWasserstein1 ρ ν := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c₁, ⟨γ₁, hγ₁, rfl⟩, hc₁⟩ := exists_lt_of_csInf_lt
    (hammingWasserstein1_nonempty hμ hρ) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨c₂, ⟨γ₂, hγ₂, rfl⟩, hc₂⟩ := exists_lt_of_csInf_lt
    (hammingWasserstein1_nonempty hρ hν) (lt_add_of_pos_right _ (half_pos hε))
  have hz1 := (coupling_eq_zero_of_marginal_eq_zero hγ₁).2
  have hz2 := (coupling_eq_zero_of_marginal_eq_zero hγ₂).1
  have hglue := isFiniteCoupling_finGlueCoupling hγ₁ hγ₂
  have hle : ∑ p, finGlueCoupling γ₁ γ₂ ρ p * (hammingDist p.1 p.2 : ℝ) ≤
      (∑ p, γ₁ p * (hammingDist p.1 p.2 : ℝ)) + (∑ p, γ₂ p * (hammingDist p.1 p.2 : ℝ)) := by
    simp only [finGlueCoupling_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have hstep : ∑ y : ∀ i, Ξ i, ∑ p : (∀ i, Ξ i) × (∀ i, Ξ i),
        (if ρ y = 0 then 0 else γ₁ (p.1, y) * γ₂ (y, p.2) / ρ y) * (hammingDist p.1 p.2 : ℝ) ≤
        ∑ y : ∀ i, Ξ i, ∑ p : (∀ i, Ξ i) × (∀ i, Ξ i),
          (if ρ y = 0 then 0 else γ₁ (p.1, y) * γ₂ (y, p.2) / ρ y) *
            ((hammingDist p.1 y : ℝ) + (hammingDist y p.2 : ℝ)) :=
      Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
        (by exact_mod_cast hammingDist_triangle p.1 y p.2)
        (by split_ifs; exacts [le_rfl,
          div_nonneg (mul_nonneg (hγ₁.nonneg _) (hγ₂.nonneg _)) (hρ.nonneg y)])
    refine hstep.trans_eq ?_; simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    · rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h0 : ρ y = 0
      · simp [h0, hz1 x y h0]
      · simp_rw [ite_eq_right h0, show ∀ z, (γ₁ (x, y) * γ₂ (y, z) / ρ y) * (hammingDist x y : ℝ) =
            (γ₁ (x, y) * (hammingDist x y : ℝ) / ρ y) * γ₂ (y, z) from fun _ ↦ by ring,
          ← Finset.mul_sum, hγ₂.sum_snd y, div_mul_cancel₀ _ h0]
    · rw [Fintype.sum_prod_type]; simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases h0 : ρ y = 0
      · simp [h0, hz2 y z h0]
      · simp_rw [ite_eq_right h0, show ∀ x, (γ₁ (x, y) * γ₂ (y, z) / ρ y) * (hammingDist y z : ℝ) =
            γ₁ (x, y) * (γ₂ (y, z) * (hammingDist y z : ℝ) / ρ y) from fun _ ↦ by ring,
          ← Finset.sum_mul, hγ₁.sum_fst y, mul_div_cancel₀ _ h0]
  have hW := hammingWasserstein1_le_of_isFiniteCoupling hglue
  change _ < hammingWasserstein1 μ ρ + ε / 2 at hc₁
  change _ < hammingWasserstein1 ρ ν + ε / 2 at hc₂; linarith

/-- Convexity of Hamming–Wasserstein $W_1$ under couplings / Markov kernel pushforwards: if
$\gamma$ couples $\nu_1$ and $\nu_2$, and for each pair $(x, y)$, $\kappa(x, y)$ couples
$P(x)$ and $P(y)$, then $W_1(\nu_1 P, \nu_2 P) \le \sum_{x, y} \gamma(x, y) W_1(P(x), P(y))$. -/
theorem hammingWasserstein1_vecMul_le {ν₁ ν₂ : (∀ i, Ξ i) → ℝ} (hν₁ : IsProbDist ν₁)
    {P : Matrix (∀ i, Ξ i) (∀ i, Ξ i) ℝ} (hP : IsStochasticMatrix P)
    {γ : (∀ i, Ξ i) × (∀ i, Ξ i) → ℝ} (hγ : IsFiniteCoupling γ ν₁ ν₂) :
    hammingWasserstein1 (ν₁ ᵥ* P) (ν₂ ᵥ* P) ≤
      ∑ p : (∀ i, Ξ i) × (∀ i, Ξ i), γ p * hammingWasserstein1 (P p.1) (P p.2) := by
  have : Nonempty (∀ i, Ξ i) := hν₁.nonempty
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hPprob : ∀ z, IsProbDist (P z) := fun z ↦
    isProbDist_iff.mpr ⟨fun y ↦ hP.nonneg z y, hP.row_sum z⟩
  have hpick : ∀ p : (∀ i, Ξ i) × (∀ i, Ξ i), ∃ κ, IsFiniteCoupling κ (P p.1) (P p.2) ∧
      ∑ q, κ q * (hammingDist q.1 q.2 : ℝ) < hammingWasserstein1 (P p.1) (P p.2) + ε := fun p ↦ by
    obtain ⟨c, ⟨κ, hκ, rfl⟩, hc⟩ := exists_lt_of_csInf_lt
      (hammingWasserstein1_nonempty (hPprob p.1) (hPprob p.2)) (lt_add_of_pos_right _ hε)
    exact ⟨κ, hκ, hc⟩
  choose κ hκ_coup hκ_lt using hpick
  let Γ : (∀ i, Ξ i) × (∀ i, Ξ i) → ℝ := fun q ↦ ∑ p, γ p * κ p q
  have hΓ : IsFiniteCoupling Γ (ν₁ ᵥ* P) (ν₂ ᵥ* P) := by
    refine ⟨fun q ↦ Finset.sum_nonneg fun p _ ↦ mul_nonneg (hγ.nonneg p) ((hκ_coup p).nonneg q),
      fun z₁ ↦ ?_, fun z₂ ↦ ?_⟩
    · simp only [Γ, Matrix.vecMul, dotProduct]; rw [Finset.sum_comm, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, fun x y ↦ (hκ_coup (x, y)).sum_snd z₁, ← Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hγ.sum_snd x, mul_comm]
    · simp only [Γ, Matrix.vecMul, dotProduct]; rw [Finset.sum_comm, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, fun x y ↦ (hκ_coup (x, y)).sum_fst z₂]; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [hγ.sum_fst y, mul_comm]
  refine (hammingWasserstein1_le_of_isFiniteCoupling hΓ).trans ?_
  simp only [Γ, Finset.sum_mul]; rw [Finset.sum_comm]
  calc ∑ p, ∑ q, (γ p * κ p q) * (hammingDist q.1 q.2 : ℝ)
      = ∑ p, γ p * ∑ q, κ p q * (hammingDist q.1 q.2 : ℝ) := Finset.sum_congr rfl fun p _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ p, γ p * (hammingWasserstein1 (P p.1) (P p.2) + ε) :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (hκ_lt p).le (hγ.nonneg p)
    _ = (∑ p, γ p * hammingWasserstein1 (P p.1) (P p.2)) + ε := by
        simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
        rw [← Finset.sum_mul, (hγ.isProbDist hν₁).sum_eq_one, one_mul]

/-- Lipschitz expectation bound with respect to `hammingWasserstein1`: for observables $f$ with
$\delta_i(f) \le L$, $|\mathbb{E}_\mu[f] - \mathbb{E}_\nu[f]| \le L \cdot W_1(\mu, \nu)$. -/
theorem abs_sum_mul_sub_le_mul_hammingWasserstein1 {μ ν : (∀ i, Ξ i) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) {f : (∀ i, Ξ i) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hosc : ∀ i, finSiteOsc f i ≤ L) :
    |∑ z, μ z * f z - ∑ z, ν z * f z| ≤ L * hammingWasserstein1 μ ν := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · obtain ⟨z₀⟩ := hμ.nonempty
    have hfz : ∀ z, f z = f z₀ := fun z ↦ sub_eq_zero.mp (abs_nonpos_iff.mp
      ((abs_sub_le_sum_finSiteOsc f z z₀).trans
        ((Finset.sum_le_sum fun i _ ↦ hosc i).trans_eq (by simp))))
    have hdiff : ∑ z, μ z * f z - ∑ z, ν z * f z = 0 := by
      simp_rw [hfz, ← Finset.sum_mul, hμ.sum_eq_one, hν.sum_eq_one, one_mul, sub_self]
    rw [hdiff, abs_zero, zero_mul, zero_add]; exact hε.le
  · obtain ⟨c, ⟨γ, hγ, rfl⟩, hc⟩ := exists_lt_of_csInf_lt
      (hammingWasserstein1_nonempty hμ hν) (lt_add_of_pos_right _ (div_pos hε hL_pos))
    have hdiff : ∑ z, μ z * f z - ∑ z, ν z * f z = ∑ p, γ p * (f p.1 - f p.2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
      · rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun x _ ↦ by
          rw [← Finset.sum_mul Finset.univ (fun y ↦ γ (x, y)) (f x), hγ.sum_snd x]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ by
          rw [← Finset.sum_mul Finset.univ (fun x ↦ γ (x, y)) (f y), hγ.sum_fst y]
    have habs : |∑ z, μ z * f z - ∑ z, ν z * f z| ≤
        L * ∑ p, γ p * (hammingDist p.1 p.2 : ℝ) := by
      rw [hdiff, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hγ.nonneg p)]
      have hf : |f p.1 - f p.2| ≤ L * (hammingDist p.1 p.2 : ℝ) := by
        have aux : ∀ s : Finset I, |f (fun i ↦ if i ∈ s then p.1 i else p.2 i) - f p.2| ≤
            L * ((s.filter fun i ↦ p.1 i ≠ p.2 i).card : ℝ) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            set g : ∀ i, Ξ i := fun i ↦ if i ∈ s then p.1 i else p.2 i
            rw [show (fun i ↦ if i ∈ insert j s then p.1 i else p.2 i) = Function.update g j (p.1 j)
              from funext fun i ↦ by by_cases hi : i =
                j <;> [ (subst hi; simp [g]) ; simp [hi, g] ]]
            by_cases hpj : p.1 j = p.2 j
            · rw [show Function.update g j (p.1 j) = g from funext fun i ↦ by
                  by_cases hi : i = j <;> [ (subst hi; simp [g, hj, hpj]) ; simp [hi, g] ],
                Finset.filter_insert, ite_eq_right (not_not.mpr hpj)]; exact ih
            · rw [Finset.filter_insert, ite_eq_left hpj,
                Finset.card_insert_of_notMem (by simp [hj]), Nat.cast_add, Nat.cast_one,
                mul_add, mul_one]
              have hstep : |f (Function.update g j (p.1 j)) - f g| ≤ L := by
                rw [abs_sub_comm]; exact (abs_sub_update_le_finSiteOsc f j g (p.1 j)).trans (hosc j)
              linarith [abs_sub_le (f (Function.update g j (p.1 j))) (f g) (f p.2)]
        simpa [hammingDist] using aux Finset.univ
      exact (mul_le_mul_of_nonneg_left hf (hγ.nonneg p)).trans_eq (by ring)
    have hL_hc := mul_le_mul_of_nonneg_left hc.le hL_pos.le
    rw [mul_add, mul_div_cancel₀ _ hL_pos.ne'] at hL_hc; exact habs.trans hL_hc

end HammingW1
end HammingWasserstein

/-! ### 3. General-site Dobrushin uniqueness, finite-site comparison, and resolvent decay -/

section DobrushinUniquenessAndDecay

/-- General-site DLR uniqueness under `IsVolDLRCompatible` and `SatisfiesDobrushin`. -/
theorem dobrushin_dlr_uniqueness {I : Type*} {Ξ : I → Type*}
    [∀ k, MeasurableSpace (Ξ k)]
    {γ : Finset I → Kernel (∀ k, Ξ k) (∀ k, Ξ k)} [∀ i, IsMarkovKernel (γ {i})]
    (hγ : IsBoundaryOnlyVolKernel γ) (hql : IsTVQuasilocal (inducedSiteKernel γ))
    (hdob : SatisfiesDobrushin (inducedSiteKernel γ))
    {Q₁ Q₂ : Measure (∀ k, Ξ k)} [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hQ₁ : IsVolDLRCompatible γ Q₁) (hQ₂ : IsVolDLRCompatible γ Q₂) : Q₁ = Q₂ :=
  eq_of_isVolDLRCompatible_of_satisfiesDobrushin hγ hql hdob hQ₁ hQ₂

/-- High-temperature Dobrushin uniqueness, $(1 - \alpha)^{-1}$ comparison, and Hamming–Wasserstein
uniqueness on finite configuration spaces. -/
theorem dobrushin_highTemp_wasserstein_uniqueness {I : Type*} {Ξ : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Ξ i)]
    {μ ν : (∀ i, Ξ i) → ℝ} (hμ_prob : IsProbDist μ) (hμ_pos : ∀ z, 0 < μ z)
    (hν_prob : IsProbDist ν) {α : ℝ} (hα : α < 1)
    (hrow : ∀ i, ∑ k, dobrushinMatrix μ i k ≤ α) (hcol : ∀ k, ∑ i, dobrushinMatrix μ i k ≤ α) :
    (∀ f : (∀ i, Ξ i) → ℝ, (∀ i, finSiteOsc f i ≤ 1) →
      |∑ z, μ z * f z - ∑ z, ν z * f z| ≤
        (1 - α)⁻¹ * ∑ k, ∑ z, ν z * tvDistVec (siteCondDist μ k z) (siteCondDist ν k z)) ∧
    (siteCondDist μ = siteCondDist ν →
      ∀ [∀ i, DecidableEq (Ξ i)], hammingWasserstein1 μ ν = 0 ∧ μ = ν) := by
  classical
  refine ⟨fun f hf ↦ ?_, fun hcond _ ↦ ?_⟩
  · set b : I → ℝ := fun k ↦ ∑ z, ν z * tvDistVec (siteCondDist μ k z) (siteCondDist ν k z)
    have hb_nn : ∀ k, 0 ≤ b k := fun k ↦
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (hν_prob.nonneg z) (tvDistVec_nonneg _ _)
    refine (follmer_comparison hμ_prob hμ_pos hν_prob hα hrow f).trans
      ((Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (hf i)
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (dobrushinResolvent_nonneg (dobrushinMatrix_nonneg μ) i k) (hb_nn k))).trans_eq
        (mul_one _)).trans ?_)
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
        (dobrushinResolvent_col_sum_le (dobrushinMatrix_nonneg μ) hα hcol k) (hb_nn k)
  · have hμν : μ = ν := funext fun z₀ ↦ by
      let f : (∀ i, Ξ i) → ℝ := fun z ↦ if z = z₀ then 1 else 0
      have hcomp := follmer_comparison hμ_prob hμ_pos hν_prob hα hrow f
      simp only [hcond, tvDistVec_self, mul_zero, Finset.sum_const_zero] at hcomp
      have hrhs : ∑ i, (dobrushinResolvent (dobrushinMatrix μ) *ᵥ fun _ : I ↦ (0 : ℝ)) i *
          finSiteOsc f i = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [Matrix.mulVec, dotProduct]
      rw [hrhs, show ∑ z, μ z * f z - ∑ z, ν z * f z = μ z₀ - ν z₀ by simp [f]] at hcomp
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hcomp)
    subst hμν; exact ⟨hammingWasserstein1_self hμ_prob.nonneg, rfl⟩

private lemma pow_eq_zero_of_lt_dist {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → I → ℕ) (hd_self : ∀ i, d i i = 0) (hd_tri : ∀ i j k, d i k ≤ d i j + d j k)
    (C : Matrix I I ℝ) (hC_range : ∀ i j, 1 < d i j → C i j = 0) :
    ∀ (n : ℕ) (i j : I), n < d i j → (C ^ n) i j = 0
  | 0, i, j, hn => by simp [show i ≠ j from fun h ↦ by subst h; rw [hd_self i] at hn; omega]
  | n + 1, i, j, hn => by
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : d k j ≤ 1
    · rw [pow_eq_zero_of_lt_dist d hd_self hd_tri C hC_range n i k
        (by have := hd_tri i k j; omega), zero_mul]
    · push Not at h1; rw [hC_range k j h1, mul_zero]

private lemma pow_nonneg_entry {I : Type*} [Fintype I] [DecidableEq I]
    {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) : ∀ (n : ℕ) (i j : I), 0 ≤ (C ^ n) i j
  | 0, i, j => by by_cases hij : i = j <;> simp [hij]
  | n + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg_entry hC n i k) (hC k j)

private lemma sum_pow_row_le_entry {I : Type*} [Fintype I] [DecidableEq I]
    {C : Matrix I I ℝ} (hC : ∀ i j, 0 ≤ C i j) {α : ℝ}
    (hrow : ∀ i, ∑ j, C i j ≤ α) : ∀ (n : ℕ) (i : I), ∑ j, (C ^ n) i j ≤ α ^ n
  | 0, i => by simp [Matrix.one_apply]
  | n + 1, i => by
    rw [pow_succ, pow_succ]
    refine ((show ∑ j, (C ^ n * C) i j = ∑ k, (C ^ n) i k * ∑ j, C k j by
      simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]).trans_le
      (by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hrow k) (pow_nonneg_entry hC n i k))).trans
      (mul_le_mul_of_nonneg_right (sum_pow_row_le_entry hC hrow n i)
        ((Finset.sum_nonneg fun j _ ↦ hC i j).trans (hrow i)))

/-- Exponential decay of the Dobrushin resolvent $D_{i, j} \le \alpha^{d(i, j)} (1 - \alpha)^{-1}$
for finite-range specifications on a pseudo-metric graph. -/
theorem dobrushinResolvent_exp_decay {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → I → ℕ) (hd_self : ∀ i, d i i = 0) (hd_tri : ∀ i j k, d i k ≤ d i j + d j k)
    {C : Matrix I I ℝ} (hC_nn : ∀ i j, 0 ≤ C i j) (hC_range : ∀ i j, 1 < d i j → C i j = 0)
    {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1) (hrow : ∀ i, ∑ j, C i j ≤ α) (i j : I) :
    dobrushinResolvent C i j ≤ α ^ (d i j) * (1 - α)⁻¹ := by
  have hpow_le : ∀ n : ℕ, (C ^ n) i j ≤ α ^ n := fun n ↦
    (Finset.single_le_sum (fun k _ ↦ pow_nonneg_entry hC_nn n i k) (Finset.mem_univ j)).trans
      (sum_pow_row_le_entry hC_nn hrow n i)
  have hgeom : Summable (fun n : ℕ ↦ α ^ n) := summable_geometric_of_lt_one hα_nn hα_lt
  have hsumm_C : Summable (fun n : ℕ ↦ (C ^ n) i j) :=
    Summable.of_nonneg_of_le (fun n ↦ pow_nonneg_entry hC_nn n i j) hpow_le hgeom
  rw [dobrushinResolvent_apply, show (∑' n : ℕ, (C ^ n) i j) = ∑' k : ℕ, (C ^ (k + d i j)) i j by
    rw [← hsumm_C.sum_add_tsum_nat_add (d i j), Finset.sum_eq_zero fun n hn ↦
      pow_eq_zero_of_lt_dist d hd_self hd_tri C hC_range n i j (Finset.mem_range.mp hn), zero_add]]
  exact (((summable_nat_add_iff (d i j)).mpr hsumm_C).tsum_le_tsum (fun k ↦ hpow_le (k + d i j))
    ((summable_nat_add_iff (d i j)).mpr hgeom)).trans_eq (by
      simp_rw [pow_add, mul_comm _ (α ^ d i j)]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hα_nn hα_lt])

end DobrushinUniquenessAndDecay

/-! ### 4. Rapid mixing of single-site heat-bath Glauber dynamics via path coupling -/

section GlauberRapidMixing
variable {I : Type*} {Ξ : I → Type*} [DecidableEq I] [∀ i, DecidableEq (Ξ i)]

private lemma hammingDist_update_update_self_le [Fintype I] {σ τ : ∀ i, Ξ i} (i : I) (u v : Ξ i) :
    hammingDist (Function.update σ i u) (Function.update τ i v) ≤
      hammingDist σ τ + (if u = v then 0 else 1) - (if σ i = τ i then 0 else 1) := by
  have hsub : ∀ s : Finset I,
      (s.filter fun k ↦ Function.update σ i u k ≠ Function.update τ i v k).card +
        (if i ∈ s ∧ σ i ≠ τ i then 1 else 0) ≤
      (s.filter fun k ↦ σ k ≠ τ k).card + (if i ∈ s ∧ u ≠ v then 1 else 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      by_cases hki : k = i
      · subst hki
        rw [Finset.filter_insert, Finset.filter_insert, Function.update_self, Function.update_self]
        simp only [hk, false_and, ↓reduceIte] at ih ⊢
        by_cases huv : u = v <;> by_cases hστ : σ k = τ k <;>
          simp [Finset.card_insert_of_notMem, hk, huv, hστ] at ih ⊢ <;> omega
      · rw [Finset.filter_insert, Finset.filter_insert, Function.update_of_ne hki,
          Function.update_of_ne hki]
        simp only [show (i ∈ insert k s) = (i ∈ s) from
          propext (Finset.mem_insert.trans (or_iff_right (Ne.symm hki)))]
        by_cases hst : σ k = τ k <;> simp [Finset.card_insert_of_notMem, hk, hst] at ih ⊢ <;> omega
  have huniv := hsub Finset.univ; simp only [Finset.mem_univ, true_and] at huniv
  change (Finset.univ.filter fun k ↦ Function.update σ i u k ≠ Function.update τ i v k).card ≤
    (Finset.univ.filter fun k ↦ σ k ≠ τ k).card + (if u = v then 0 else 1) -
      (if σ i = τ i then 0 else 1)
  by_cases huv : u = v <;> by_cases hστ : σ i = τ i <;> simp [huv, hστ] at huniv ⊢ <;> omega

private lemma exists_update_of_heatBathSite_ne_zero [Fintype I] [∀ i, Fintype (Ξ i)]
    (μ : (∀ i, Ξ i) → ℝ) {i : I} {z x : ∀ k, Ξ k} (hne : heatBathSite μ i z x ≠ 0) :
    ∃ u : Ξ i, x = Function.update z i u := by
  have hall : ∀ k ≠ i, x k = z k := by
    by_contra hn; push Not at hn; obtain ⟨k, hki, hxk⟩ := hn
    exact hne (heatBathSite_eq_zero_of_ne μ i hki hxk)
  exact ⟨x i, funext fun k ↦ by by_cases hk : k = i <;> [ (subst hk; simp) ; simp [hk, hall k hk] ]⟩

variable [∀ i, Fintype (Ξ i)]
private lemma sum_update_ite [Fintype I] (z : ∀ k, Ξ k) (i : I) (f : (∀ k, Ξ k) → ℝ) :
    ∑ y : ∀ k, Ξ k, (if ∃ v : Ξ i, y = Function.update z i v then f y else 0) =
      ∑ v : Ξ i, f (Function.update z i v) := by
  rw [← Finset.sum_filter, show (Finset.univ.filter fun y : ∀ k, Ξ k ↦
      ∃ v : Ξ i, y = Function.update z i v) = Finset.univ.image (fun v ↦ Function.update z i v)
      by ext y; simp [eq_comm], Finset.sum_image (fun _ _ _ _ h ↦ by simpa using congrFun h i)]

private lemma sum_glauber_marginal [Fintype I] {μ : (∀ i, Ξ i) → ℝ} (i : I) (σ τ x : ∀ k, Ξ k)
    (g : Ξ i × Ξ i → ℝ) (hg : ∀ u, ∑ v, g (u, v) = siteCondDist μ i σ u) :
    ∑ y : ∀ k, Ξ k, (if (∃ w, x = Function.update σ i w) ∧ (∃ v, y = Function.update τ i v) then
        g (x i, y i) else 0) = heatBathSite μ i σ x := by
  by_cases hx : ∃ u : Ξ i, x = Function.update σ i u
  · obtain ⟨u, rfl⟩ := hx
    simp_rw [show ∀ y, (if (∃ w, Function.update σ i u = Function.update σ i w) ∧
          (∃ v, y = Function.update τ i v) then g (Function.update σ i u i, y i) else 0) =
        if ∃ v, y = Function.update τ i v then g (u, y i) else 0 from fun y ↦ by
      by_cases hy : ∃ v, y = Function.update τ i v <;>
        simp [hy, show ∃ w, Function.update σ i u = Function.update σ i w from ⟨u, rfl⟩],
      sum_update_ite τ i (fun y ↦ g (u, y i)), Function.update_self, hg u, heatBathSite_update]
  · simp_rw [show ∀ y, (if (∃ w, x = Function.update σ i w) ∧ (∃ v, y = Function.update τ i v)
        then g (x i, y i) else 0) = 0 from fun _ ↦ by simp [hx], Finset.sum_const_zero]
    by_contra hne; exact hx (exists_update_of_heatBathSite_ne_zero μ (Ne.symm hne))

private noncomputable def glauberSiteCoupling
    (μ : (∀ i, Ξ i) → ℝ) (σ τ : ∀ i, Ξ i) (i j : I) (q : Ξ i × Ξ i) : ℝ :=
  if i = j then (if q.1 = q.2 then siteCondDist μ i σ q.1 else 0)
  else finMaximalCoupling (siteCondDist μ i σ) (siteCondDist μ i τ) q

private lemma isFiniteCoupling_glauberSiteCoupling {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z)
    {σ τ : ∀ i, Ξ i} {i j : I} (hτ : τ = Function.update σ j (τ j)) :
    IsFiniteCoupling (glauberSiteCoupling μ σ τ i j)
      (siteCondDist μ i σ) (siteCondDist μ i τ) := by
  have hsite : ∀ z, IsProbDist (siteCondDist μ i z) := fun z ↦ isProbDist_siteCondDist hμ i z
  by_cases hij : i = j
  · subst hij
    have hcond : siteCondDist μ i τ = siteCondDist μ i σ := funext fun u ↦
      siteCondDist_eq_of_forall_ne μ i (fun k hki ↦ by rw [hτ, Function.update_of_ne hki]) u
    rw [hcond]; simpa [glauberSiteCoupling] using isFiniteCoupling_finDiagCoupling (hsite σ).nonneg
  · simpa [glauberSiteCoupling, hij] using isFiniteCoupling_finMaximalCoupling (hsite σ) (hsite τ)

variable [Fintype I]

private noncomputable def glauberStepCoupling
    (μ : (∀ i, Ξ i) → ℝ) (σ τ : ∀ i, Ξ i) (j : I) (p : (∀ i, Ξ i) × (∀ i, Ξ i)) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i : I,
    if (∃ u : Ξ i, p.1 = Function.update σ i u) ∧ (∃ v : Ξ i, p.2 = Function.update τ i v) then
      glauberSiteCoupling μ σ τ i j (p.1 i, p.2 i) else 0

private lemma isFiniteCoupling_glauberStepCoupling
    {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) {σ τ : ∀ i, Ξ i} {j : I}
    (hτ : τ = Function.update σ j (τ j)) :
    IsFiniteCoupling (glauberStepCoupling μ σ τ j) (heatBathScan μ σ) (heatBathScan μ τ) := by
  refine ⟨fun p ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card I)))
      (Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact (isFiniteCoupling_glauberSiteCoupling hμ hτ).nonneg _
        · exact le_rfl), fun x ↦ ?_, fun y ↦ ?_⟩
  · simp only [glauberStepCoupling, heatBathScan_apply, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
      sum_glauber_marginal i σ τ x _ (isFiniteCoupling_glauberSiteCoupling hμ hτ).sum_snd
  · simp only [glauberStepCoupling, heatBathScan_apply, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [and_comm] using sum_glauber_marginal i τ σ y
        (fun q ↦ glauberSiteCoupling μ σ τ i j (q.2, q.1))
        (isFiniteCoupling_glauberSiteCoupling hμ hτ).sum_fst

private lemma hammingWasserstein1_heatBathScan_step_le [Nonempty I]
    {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) {α : ℝ} (hcol : ∀ j, ∑ i, dobrushinMatrix μ i j ≤ α)
    {σ τ : ∀ i, Ξ i} (hd : hammingDist σ τ = 1) :
    hammingWasserstein1 (heatBathScan μ σ) (heatBathScan μ τ) ≤
      1 - (1 - α) / (Fintype.card I : ℝ) := by
  obtain ⟨j, hτ⟩ : ∃ j : I, τ = Function.update σ j (τ j) := by
    obtain ⟨j, hj⟩ :=
      Finset.card_eq_one.mp (hd : (Finset.univ.filter fun k : I ↦ σ k ≠ τ k).card = 1)
    refine ⟨j, funext fun k ↦ ?_⟩
    by_cases hkj : k = j
    · subst hkj; simp
    · rw [Function.update_of_ne hkj]; by_contra hne
      have hk_mem : k ∈ Finset.univ.filter (fun k : I ↦ σ k ≠ τ k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, Ne.symm hne⟩
      rw [hj, Finset.mem_singleton] at hk_mem; exact hkj hk_mem
  refine (hammingWasserstein1_le_of_isFiniteCoupling
    (isFiniteCoupling_glauberStepCoupling hμ hτ)).trans ?_
  have hsite : ∀ i z, IsProbDist (siteCondDist μ i z) := fun i z ↦ isProbDist_siteCondDist hμ i z
  have hsum_eq : ∑ p : (∀ i, Ξ i) × (∀ i, Ξ i),
      glauberStepCoupling μ σ τ j p * (hammingDist p.1 p.2 : ℝ) ≤
      (Fintype.card I : ℝ)⁻¹ * ∑ i : I, if i = j then (0 : ℝ) else 1 + dobrushinMatrix μ i j := by
    simp only [glauberStepCoupling, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hterm_eq : ∑ p : (∀ k, Ξ k) × (∀ k, Ξ k), (if (∃ u : Ξ i, p.1 = Function.update σ i u) ∧
            (∃ v : Ξ i, p.2 = Function.update τ i v) then
          glauberSiteCoupling μ σ τ i j (p.1 i, p.2 i) else 0) * (hammingDist p.1 p.2 : ℝ) =
        ∑ q : Ξ i × Ξ i, glauberSiteCoupling μ σ τ i j q *
          (hammingDist (Function.update σ i q.1) (Function.update τ i q.2) : ℝ) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hnest : ∀ x, ∑ y : ∀ k, Ξ k,
          (if (∃ u, x = Function.update σ i u) ∧ (∃ v, y = Function.update τ i v) then
            glauberSiteCoupling μ σ τ i j (x i, y i) else 0) * (hammingDist x y : ℝ) =
          if ∃ u, x = Function.update σ i u then
            ∑ v : Ξ i, glauberSiteCoupling μ σ τ i j (x i, v) *
              (hammingDist x (Function.update τ i v) : ℝ) else 0 := fun x ↦ by
        by_cases hx : ∃ u, x = Function.update σ i u
        · simp only [hx, true_and, ↓reduceIte, ite_mul, zero_mul]
          simpa [Function.update_self] using sum_update_ite τ i
            (fun y ↦ glauberSiteCoupling μ σ τ i j (x i, y i) * (hammingDist x y : ℝ))
        · simp [hx]
      simp_rw [hnest, sum_update_ite σ i, Function.update_self]
    rw [hterm_eq]; by_cases hij : i = j
    · subst hij; refine (Finset.sum_nonpos fun ⟨u, v⟩ _ ↦ ?_).trans_eq (by simp)
      by_cases huv : u = v
      · subst huv; simp [show Function.update σ i u = Function.update τ i u by
          rw [hτ, Function.update_idem]]
      · simp [glauberSiteCoupling, huv]
    · simp only [hij, ↓reduceIte]
      have hle1 : ∑ q : Ξ i × Ξ i, glauberSiteCoupling μ σ τ i j q *
          (hammingDist (Function.update σ i q.1) (Function.update τ i q.2) : ℝ) ≤
          ∑ q : Ξ i × Ξ i, finMaximalCoupling (siteCondDist μ i σ) (siteCondDist μ i τ) q *
              (1 + if q.1 ≠ q.2 then (1 : ℝ) else 0) := Finset.sum_le_sum fun ⟨u, v⟩ _ ↦ by
        have hle_uv : (hammingDist (Function.update σ i u) (Function.update τ i v) : ℝ) ≤
            1 + if u ≠ v then (1 : ℝ) else 0 := by
          have hd_uv := hammingDist_update_update_self_le i u v (σ := σ) (τ := τ)
          have hσi : σ i = τ i := by rw [hτ, Function.update_of_ne hij]
          rw [hd, ite_eq_left hσi, Nat.sub_zero] at hd_uv
          by_cases huv : u = v
          · rw [ite_eq_left huv, add_zero] at hd_uv
            rw [ite_eq_right (not_not.mpr huv), add_zero]; exact_mod_cast hd_uv
          · rw [ite_eq_right huv] at hd_uv; rw [ite_eq_left huv]; exact_mod_cast hd_uv
        simpa [glauberSiteCoupling, hij] using mul_le_mul_of_nonneg_left hle_uv
          ((isFiniteCoupling_glauberSiteCoupling hμ hτ).nonneg (u, v))
      have hmax_eq : ∑ q : Ξ i × Ξ i, finMaximalCoupling (siteCondDist μ i σ)
            (siteCondDist μ i τ) q * (1 + if q.1 ≠ q.2 then (1 : ℝ) else 0) =
          1 + tvDistVec (siteCondDist μ i σ) (siteCondDist μ i τ) := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]; congr 1
        · exact ((isFiniteCoupling_finMaximalCoupling (hsite i σ) (hsite i τ)).isProbDist
            (hsite i σ)).sum_eq_one
        · rw [← sum_offDiag_finMaximalCoupling (hsite i σ) (hsite i τ)]
          exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp
      have hdob : tvDistVec (siteCondDist μ i σ) (siteCondDist μ i τ) ≤ dobrushinMatrix μ i j := by
        rw [hτ]; exact tvDistVec_siteCondDist_le_dobrushinMatrix μ hij σ (τ j)
      linarith
  have hn_pos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcol_j := hcol j
  have hsum_split : (∑ i : I, if i = j then (0 : ℝ) else 1 + dobrushinMatrix μ i j) =
      ((Fintype.card I : ℝ) - 1) + ∑ i : I, dobrushinMatrix μ i j := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl, add_zero,
      ← Finset.sum_erase_add Finset.univ (fun i ↦ dobrushinMatrix μ i j) (Finset.mem_univ j),
      dobrushinMatrix_diag, add_zero, Finset.sum_congr rfl (fun i hi ↦ ite_eq_right
        (Finset.mem_erase.mp hi).1), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  refine hsum_eq.trans ?_; rw [hsum_split]
  calc (Fintype.card I : ℝ)⁻¹ * (((Fintype.card I : ℝ) - 1) + ∑ i : I, dobrushinMatrix μ i j)
      ≤ (Fintype.card I : ℝ)⁻¹ * ((Fintype.card I : ℝ) - (1 - α)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)
    _ = 1 - (1 - α) / (Fintype.card I : ℝ) := by field_simp [hn_pos.ne']

private lemma hammingWasserstein1_heatBathScan_geodesic [Nonempty I]
    {μ : (∀ i, Ξ i) → ℝ} (hμ : ∀ z, 0 < μ z) {α : ℝ} (hcol : ∀ j, ∑ i, dobrushinMatrix μ i j ≤ α) :
    ∀ (d : ℕ) (σ τ : ∀ i, Ξ i), hammingDist σ τ ≤ d →
      hammingWasserstein1 (heatBathScan μ σ) (heatBathScan μ τ) ≤
        (1 - (1 - α) / (Fintype.card I : ℝ)) * (hammingDist σ τ : ℝ) := by
  have hP := isStochasticMatrix_heatBathScan hμ
  have hprob : ∀ z, IsProbDist (heatBathScan μ z) := fun z ↦
    isProbDist_iff.mpr ⟨fun w ↦ hP.nonneg z w, hP.row_sum z⟩
  intro d; induction d with
  | zero =>
    intro σ τ hd
    rw [hammingDist_eq_zero.mp (Nat.le_zero.mp hd), hammingDist_self, Nat.cast_zero, mul_zero,
      hammingWasserstein1_self (hprob τ).nonneg]
  | succ d ih =>
    intro σ τ hd
    rcases le_or_gt (hammingDist σ τ) d with hle | hlt
    · exact ih σ τ hle
    · have hdeq : hammingDist σ τ = d + 1 := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < hammingDist σ τ)
      have hσj : σ j ≠ τ j := (Finset.mem_filter.mp hj).2
      let ρ : ∀ i, Ξ i := Function.update σ j (τ j)
      have h1 : hammingDist σ ρ = 1 := by
        rw [hammingDist, show Finset.univ.filter (fun i : I ↦ σ i ≠ ρ i) = {j} by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ρ]
          by_cases hij : i = j <;> [ (subst hij; simp [hσj]) ; simp [hij] ], Finset.card_singleton]
      have h2 : hammingDist ρ τ = d := by
        have hcard : (Finset.univ.filter fun i : I ↦ ρ i ≠ τ i).card + 1 = hammingDist σ τ := by
          rw [show Finset.univ.filter (fun i : I ↦ ρ i ≠ τ i) =
              (Finset.univ.filter fun i : I ↦ σ i ≠ τ i).erase j by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ρ]
            by_cases hij : i = j <;> [ (subst hij; simp) ; simp [hij] ]]
          exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hσj⟩)
        change (Finset.univ.filter fun i : I ↦ ρ i ≠ τ i).card = d; omega
      have htri := hammingWasserstein1_triangle (hprob σ) (hprob ρ) (hprob τ)
      have hs1 := hammingWasserstein1_heatBathScan_step_le hμ hcol h1
      have hs2 := (ih ρ τ h2.le).trans_eq (by rw [h2])
      rw [hdeq, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; linarith

/-- Rapid mixing ($O(n \log(n / \varepsilon))$) of single-site heat-bath Glauber dynamics
$P = Q^\mu$ under Dobrushin's column-sum contraction condition
$\max_j \sum_i C^\mu_{i, j} \le \alpha < 1$. -/
theorem glauberDynamics_dobrushin_rapidMixing [Nonempty I]
    {μ : (∀ i, Ξ i) → ℝ} (hμ_prob : IsProbDist μ) (hμ : ∀ z, 0 < μ z)
    {α : ℝ} (hα_lt : α < 1) (hcol : ∀ j, ∑ i, dobrushinMatrix μ i j ≤ α) :
    let P := heatBathScan μ
    let n : ℝ := Fintype.card I
    let κ : ℝ := 1 - (1 - α) / n
    (∀ ν₁ ν₂ : (∀ i, Ξ i) → ℝ, IsProbDist ν₁ → IsProbDist ν₂ →
      hammingWasserstein1 (ν₁ ᵥ* P) (ν₂ ᵥ* P) ≤ κ * hammingWasserstein1 ν₁ ν₂) ∧
    (∀ t : ℕ, P.maxTvDist μ t ≤ n * κ ^ t) ∧
    (∀ t : ℕ, P.maxTvDist μ t ≤ n * Real.exp (-(t : ℝ) * (1 - α) / n)) ∧
    (∀ ε : ℝ, 0 < ε → P.mixingTime μ ε ≤ Nat.ceil (n / (1 - α) * Real.log (n / ε))) := by
  intro P n κ
  have hP := isStochasticMatrix_heatBathScan hμ
  have hstat : IsStationaryMeasure P μ :=
    (isReversibleMeasure_heatBathScan μ).isStationaryMeasure hP
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hκ_nn : 0 ≤ κ := by
    have hα_nn : 0 ≤ α := (Finset.sum_nonneg fun i _ ↦
      dobrushinMatrix_nonneg μ i (Classical.arbitrary I)).trans (hcol (Classical.arbitrary I))
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
    have h2 : (1 - α) / n ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
    dsimp [κ]; linarith
  have hκ_lt : κ < 1 := by dsimp [κ]; linarith [div_pos (sub_pos.mpr hα_lt) hn_pos]
  have hcontract : ∀ ν₁ ν₂ : (∀ i, Ξ i) → ℝ, IsProbDist ν₁ → IsProbDist ν₂ →
      hammingWasserstein1 (ν₁ ᵥ* P) (ν₂ ᵥ* P) ≤ κ * hammingWasserstein1 ν₁ ν₂ := by
    intro ν₁ ν₂ hν₁ hν₂; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨c, ⟨γ, hγ, rfl⟩, hc⟩ := exists_lt_of_csInf_lt
      (hammingWasserstein1_nonempty hν₁ hν₂) (lt_add_of_pos_right _ hε)
    change _ < hammingWasserstein1 ν₁ ν₂ + ε at hc
    have hsum : ∑ p : (∀ i, Ξ i) × (∀ i, Ξ i), γ p * hammingWasserstein1 (P p.1) (P p.2) ≤
        κ * ∑ p : (∀ i, Ξ i) × (∀ i, Ξ i), γ p * (hammingDist p.1 p.2 : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦
        (mul_le_mul_of_nonneg_left (hammingWasserstein1_heatBathScan_geodesic hμ hcol
          (hammingDist p.1 p.2) p.1 p.2 le_rfl) (hγ.nonneg p)).trans_eq (by ring)
    linarith [hammingWasserstein1_vecMul_le hν₁ hP hγ, mul_le_mul_of_nonneg_left hc.le hκ_nn,
      mul_le_of_le_one_left hε.le hκ_lt.le]
  have hpow_w1 : ∀ (t : ℕ) (ν : (∀ i, Ξ i) → ℝ), IsProbDist ν →
      hammingWasserstein1 (ν ᵥ* P ^ t) μ ≤ n * κ ^ t := by
    intro t; induction t with
    | zero =>
      intro ν hν; simp only [pow_zero, Matrix.vecMul_one, mul_one]
      exact hammingWasserstein1_le_card hν hμ_prob
    | succ t ih =>
      intro ν hν; rw [pow_succ, ← Matrix.vecMul_vecMul, ← show μ ᵥ* P = μ from hstat]
      exact (hcontract _ μ ((hP.pow t).vecMul_isProbDist hν) hμ_prob).trans
        ((mul_le_mul_of_nonneg_left (ih ν hν) hκ_nn).trans_eq (by rw [pow_succ]; ring))
  have htv_pow : ∀ t : ℕ, P.maxTvDist μ t ≤ n * κ ^ t := fun t ↦
    Matrix.maxTvDist_le_of_forall (mul_nonneg hn_pos.le (pow_nonneg hκ_nn t)) fun ν hν ↦
      (tvDistVec_le_hammingWasserstein1 ((hP.pow t).vecMul_isProbDist hν) hμ_prob).trans
        (hpow_w1 t ν hν)
  have htv_exp : ∀ t : ℕ, P.maxTvDist μ t ≤ n * Real.exp (-(t : ℝ) * (1 - α) / n) := fun t ↦
    (htv_pow t).trans (mul_le_mul_of_nonneg_left (by
      have hpow := pow_le_pow_left₀ hκ_nn (show κ ≤ Real.exp (-((1 - α) / n)) by
        dsimp [κ]; linarith [Real.add_one_le_exp (-((1 - α) / n))]) t
      rw [← Real.exp_nat_mul] at hpow; exact hpow.trans_eq (by congr 1; ring)) hn_pos.le)
  refine ⟨hcontract, htv_pow, htv_exp, fun ε hε ↦ Matrix.mixingTime_le_of_le ?_⟩
  set T : ℕ := Nat.ceil (n / (1 - α) * Real.log (n / ε))
  have hexp_arg : -(T : ℝ) * (1 - α) / n ≤ -Real.log (n / ε) := by
    rw [show -(T : ℝ) * (1 - α) / n = -((T : ℝ) * (1 - α) / n) by ring]
    refine neg_le_neg ((show Real.log (n / ε) = (n / (1 - α) * Real.log (n / ε)) * ((1 - α) / n) by
      field_simp [(sub_pos.mpr hα_lt).ne', hn_pos.ne']).trans_le
      ((mul_le_mul_of_nonneg_right (Nat.le_ceil _) (div_pos (sub_pos.mpr hα_lt) hn_pos).le).trans_eq
        (by ring)))
  exact (htv_exp T).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg)
    hn_pos.le).trans_eq (by
      rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hε)]; field_simp [hn_pos.ne', hε.ne']))

end GlauberRapidMixing

/-! ### 5. Sharp hyperbolic-tangent Dobrushin bound for Ising Gibbs measures -/

section IsingTanhDobrushin

private lemma abs_half_tanh_add_sub_tanh_sub_le (x a : ℝ) :
    |(1 / 2 : ℝ) * (Real.tanh (x + a) - Real.tanh (x - a))| ≤ Real.tanh |a| := by
  wlog ha : 0 ≤ a generalizing a
  · rw [← abs_neg a, show (1 / 2 : ℝ) * (Real.tanh (x + a) - Real.tanh (x - a)) =
        -((1 / 2 : ℝ) * (Real.tanh (x + -a) - Real.tanh (x - -a))) by
          rw [show x + -a = x - a by ring, show x - -a = x + a by ring]; ring, abs_neg]
    exact this (-a) (by linarith)
  rw [abs_of_nonneg ha]
  set u := Real.exp x; set v := Real.exp a
  have hu : 0 < u := Real.exp_pos x; have hv : 0 < v := Real.exp_pos a
  have hv1 : 1 ≤ v := Real.one_le_exp ha
  have h1 : Real.tanh (x + a) = (u * v - (u * v)⁻¹) / (u * v + (u * v)⁻¹) := by
    rw [Real.tanh_eq, Real.exp_add, Real.exp_neg, Real.exp_add]
  have h2 : Real.tanh (x - a) = (u * v⁻¹ - (u * v⁻¹)⁻¹) / (u * v⁻¹ + (u * v⁻¹)⁻¹) := by
    simp only [Real.tanh_eq, show -(x - a) = -x + a by ring, Real.exp_sub, Real.exp_add,
      Real.exp_neg, mul_inv, inv_inv, u, v, div_eq_mul_inv]
  have h3 : Real.tanh a = (v - v⁻¹) / (v + v⁻¹) := by rw [Real.tanh_eq, Real.exp_neg]
  have hident : (1 / 2 : ℝ) * (Real.tanh (x + a) - Real.tanh (x - a)) =
      ((v - v⁻¹) * (v + v⁻¹)) / ((u * v + (u * v)⁻¹) * (u * v⁻¹ + (u * v⁻¹)⁻¹)) := by
    rw [h1, h2]
    have hd1 : u * v + (u * v)⁻¹ ≠ 0 := by positivity
    have hd2 : u * v⁻¹ + (u * v⁻¹)⁻¹ ≠ 0 := by positivity
    field_simp [hd1, hd2, hu.ne', hv.ne']; ring
  have hvw : 0 ≤ v - v⁻¹ := sub_nonneg.mpr ((inv_le_one_of_one_le₀ hv1).trans hv1)
  rw [abs_of_nonneg (by rw [hident]; positivity), hident, h3,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hden_eq : (u * v + (u * v)⁻¹) * (u * v⁻¹ + (u * v⁻¹)⁻¹) =
      (u - u⁻¹) ^ 2 + (v + v⁻¹) ^ 2 := by
    have : (u * v + (u * v)⁻¹) * (u * v⁻¹ + (u * v⁻¹)⁻¹) - ((u - u⁻¹) ^ 2 + (v + v⁻¹) ^ 2) =
        u ^ 2 * (v * v⁻¹ - 1) + u⁻¹ ^ 2 * (v * v⁻¹ - 1) + v ^ 2 * (u * u⁻¹ - 1) +
          v⁻¹ ^ 2 * (u * u⁻¹ - 1) + 2 * (u * u⁻¹ - v * v⁻¹) := by
      rw [mul_inv, mul_inv, inv_inv]; ring
    rw [mul_inv_cancel₀ hu.ne', mul_inv_cancel₀ hv.ne'] at this; linarith
  rw [hden_eq]; nlinarith [sq_nonneg (u - u⁻¹)]

private lemma isingGibbsVec_eq_unit {V : Type*} [Fintype V] (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) :
    isingGibbsVec β J h = isingGibbsVec 1 (β • J) (β • h) := by
  have hw : ∀ ω : V → Bool, isingBoltzmannWeight β J h ω =
      isingBoltzmannWeight 1 (β • J) (β • h) ω := fun ω ↦ by
    simp only [isingBoltzmannWeight_def, isingHamiltonian_def, Matrix.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1; simp_rw [mul_assoc, ← Finset.mul_sum]; ring
  ext ω; simp only [isingGibbsVec_def, hw,
    show isingPartition β J h = isingPartition 1 (β • J) (β • h) from
      Finset.sum_congr rfl fun ω _ ↦ hw ω]

/-- Sharp hyperbolic-tangent Dobrushin interdependence bound for finite-volume Ising models:
$C^{\mu_{\beta, J, h}}_{i, k} \le \tanh(|\beta J_{i, k}|)$ whenever $J$ is symmetric with zero
diagonal, and $\sum_{k \in V} C^{\mu_{\beta, J, h}}_{i, k} \le \sum_{k \ne i} \tanh(\beta J_{i, k})$
when $J$ is ferromagnetic and $\beta \ge 0$. -/
theorem dobrushinMatrix_isingGibbsVec_le_tanh {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ v, J v v = 0) (h : V → ℝ) :
    (∀ i k : V, dobrushinMatrix (isingGibbsVec β J h) i k ≤ Real.tanh |β * J i k|) ∧
    (0 ≤ β → IsFerromagnetic J → ∀ i : V, ∑ k : V, dobrushinMatrix (isingGibbsVec β J h) i k ≤
        ∑ k ∈ Finset.univ.erase i, Real.tanh (β * J i k)) := by
  have hentry : ∀ i k : V, dobrushinMatrix (isingGibbsVec β J h) i k ≤ Real.tanh |β * J i k| := by
    intro i k
    by_cases hik : i = k
    · subst hik; simp [hJ_diag i]
    · rw [isingGibbsVec_eq_unit β J h,
        dobrushinMatrix_bool_eq_sup'_abs_flip (isingGibbsVec_pos 1 (β • J) (β • h)) hik]
      have hsymm' : (β • J).IsSymm := by ext a b; simp [hJ_symm.apply a b]
      have hdiag' : (β • J) i i = 0 := by simp [hJ_diag i]
      refine Finset.sup'_le _ _ fun σ _ ↦ ?_
      rw [siteCondDist_isingGibbsVec_true hsymm' hdiag' (β • h) σ,
        siteCondDist_isingGibbsVec_true hsymm' hdiag' (β • h) (Function.update σ k (!σ k))]
      set x : ℝ := (∑ j ∈ Finset.univ.erase k, (β • J) i j * isingSpin (σ j)) + (β • h) i
      set a : ℝ := β * J i k * isingSpin (σ k)
      have hm1 : isingLocalField (β • J) (β • h) i σ = x + a := by
        simp only [isingLocalField_def, x, a, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ β * J i j * isingSpin (σ j))
          (Finset.mem_univ k)]; ring
      have hm2 : isingLocalField (β • J) (β • h) i (Function.update σ k (!σ k)) = x - a := by
        simp only [isingLocalField_def, x, a, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ
          (fun j ↦ β * J i j * isingSpin (Function.update σ k (!σ k) j)) (Finset.mem_univ k),
          Finset.sum_congr rfl (fun j hj ↦ by
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]),
          Function.update_self, isingSpin_not]; ring
      rw [hm1, hm2, show (1 + Real.tanh (x + a)) / 2 - (1 + Real.tanh (x - a)) / 2 =
        (1 / 2 : ℝ) * (Real.tanh (x + a) - Real.tanh (x - a)) by ring]
      simpa [show |a| = |β * J i k| by dsimp [a]; rw [abs_mul, abs_isingSpin, mul_one]] using
        abs_half_tanh_add_sub_tanh_sub_le x a
  refine ⟨hentry, fun hβ hJ i ↦ ?_⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ dobrushinMatrix (isingGibbsVec β J h) i k)
    (Finset.mem_univ i), dobrushinMatrix_diag, zero_add]
  exact Finset.sum_le_sum fun k hk ↦ by
    simpa [abs_of_nonneg (mul_nonneg hβ (hJ i k (Finset.mem_erase.mp hk).1.symm))] using hentry i k

/-- Rapid mixing ($O(|V| \log(|V| / \varepsilon))$) of single-site heat-bath Glauber dynamics on
the high-temperature Ising model when $\max_i \sum_k \tanh(|\beta J_{i, k}|) \le \alpha < 1$. -/
theorem isingGlauber_highTemp_rapidMixing {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (β : ℝ) {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ v, J v v = 0)
    (h : V → ℝ) {α : ℝ} (hα_lt : α < 1)
    (hrow : ∀ i : V, ∑ k : V, Real.tanh |β * J i k| ≤ α) :
    let μ := isingGibbsVec β J h
    let P := heatBathScan μ
    let n : ℝ := Fintype.card V
    let κ : ℝ := 1 - (1 - α) / n
    (∀ ν₁ ν₂ : (V → Bool) → ℝ, IsProbDist ν₁ → IsProbDist ν₂ →
      hammingWasserstein1 (ν₁ ᵥ* P) (ν₂ ᵥ* P) ≤ κ * hammingWasserstein1 ν₁ ν₂) ∧
    (∀ t : ℕ, P.maxTvDist μ t ≤ n * κ ^ t) ∧
    (∀ t : ℕ, P.maxTvDist μ t ≤ n * Real.exp (-(t : ℝ) * (1 - α) / n)) ∧
    (∀ ε : ℝ, 0 < ε → P.mixingTime μ ε ≤ Nat.ceil (n / (1 - α) * Real.log (n / ε))) :=
  glauberDynamics_dobrushin_rapidMixing (isProbDist_isingGibbsVec β J h)
    (isingGibbsVec_pos β J h) hα_lt fun j ↦
      ((Finset.sum_le_sum fun i _ ↦
          (dobrushinMatrix_isingGibbsVec_le_tanh β hJ_symm hJ_diag h).1 i j).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ by rw [hJ_symm.apply i j])).trans (hrow j)

end IsingTanhDobrushin

/-! ### 6. Ginibre duplicate-spin identity and GKS-I / GKS-II / monotonicity inequalities -/

section IsingGKS

/-- Ginibre's duplicate-spin algebraic identity:
$\sum_{\sigma, \tau} (\sigma_A - \tau_A)(\sigma_B - \tau_B) w(\sigma) w(\tau) =
2 Z_V(\beta, J, h)^2 \mathrm{Cov}_{\beta, J, h}(\sigma_A, \sigma_B)$. -/
theorem ginibre_duplicate_spin_identity {V : Type*} [Fintype V] [DecidableEq V]
    (β : ℝ) (J : Matrix V V ℝ) (h : V → ℝ) (A B : Finset V) :
    (∑ σ : V → Bool, ∑ τ : V → Bool,
        (isingSpinProd A σ - isingSpinProd A τ) * (isingSpinProd B σ - isingSpinProd B τ) *
          isingBoltzmannWeight β J h σ * isingBoltzmannWeight β J h τ) =
      2 * isingPartition β J h ^ 2 * isingSpinCov β J h A B := by
  set w := isingBoltzmannWeight β J h; set Z := isingPartition β J h
  have hZ : 0 < Z := isingPartition_pos β J h
  have hZ_sum : Z = ∑ σ : V → Bool, w σ := by
    rw [show Z = isingPartition β J h from rfl, isingPartition_def,
      Subsingleton.elim (Fintype.ofFinite (V → Bool)) Pi.instFintype]
  have hcov : 2 * Z ^ 2 * isingSpinCov β J h A B =
      2 * ((∑ σ, w σ * (isingSpinProd A σ * isingSpinProd B σ)) * Z -
        (∑ σ, w σ * isingSpinProd A σ) * (∑ τ, w τ * isingSpinProd B τ)) := by
    rw [isingSpinCov_def, isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum,
      Subsingleton.elim (Fintype.ofFinite (V → Bool)) Pi.instFintype]
    change 2 * Z ^ 2 * ((∑ x, w x * (isingSpinProd A x * isingSpinProd B x)) / Z -
        (∑ x, w x * isingSpinProd A x) / Z * ((∑ x, w x * isingSpinProd B x) / Z)) = _
    field_simp [hZ.ne']
  rw [hcov]
  simp_rw [show ∀ σ τ : V → Bool, (isingSpinProd A σ - isingSpinProd A τ) *
      (isingSpinProd B σ - isingSpinProd B τ) * w σ * w τ =
      (w σ * (isingSpinProd A σ * isingSpinProd B σ)) * w τ +
        w σ * (w τ * (isingSpinProd A τ * isingSpinProd B τ)) -
        (w σ * isingSpinProd A σ) * (w τ * isingSpinProd B τ) -
        (w σ * isingSpinProd B σ) * (w τ * isingSpinProd A τ) from fun _ _ ↦ by ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← hZ_sum]
  ring

/-- Ginibre's duplicate-spin positivity lemma for ferromagnetic Ising models ($\beta \ge 0$,
$J_{i, j} \ge 0$ for $i \ne j$, $h \ge 0$):
$0 \le \sum_{\sigma, \tau} (\sigma_A - \tau_A)(\sigma_B - \tau_B) w_{\beta, J, h}(\sigma)
w_{\beta, J, h}(\tau)$. -/
theorem ginibre_duplicate_spin_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ i, 0 ≤ h i) (A B : Finset V) :
    0 ≤ ∑ σ : V → Bool, ∑ τ : V → Bool,
      (isingSpinProd A σ - isingSpinProd A τ) * (isingSpinProd B σ - isingSpinProd B τ) *
        isingBoltzmannWeight β J h σ * isingBoltzmannWeight β J h τ := by
  rw [ginibre_duplicate_spin_identity, isingSpinCov_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (isingSpinCov_isingSpinProd_nonneg hβ hJ hh A B)

/-- **Griffiths–Kelly–Sherman (GKS) inequalities** for ferromagnetic Ising models:
for $\beta \ge 0$, ferromagnetic $J$, and nonnegative external fields $h \ge 0$:
1. (**GKS-I**) $0 \le \langle \sigma_A \rangle_{\beta, J, h}$,
2. (**GKS-II**) $0 \le \mathrm{Cov}_{\beta, J, h}(\sigma_A, \sigma_B)$,
3. (**Monotonicity**) $\langle \sigma_A \rangle_{\beta, J, h} \le
   \langle \sigma_A \rangle_{\beta, J', h'}$ whenever $J_{i, j} \le J'_{i, j}$ for $i \ne j$ and
   $h_i \le h'_i$. -/
theorem ferromagneticIsing_gksFirst_and_second {V : Type*} [Fintype V]
    {β : ℝ} (hβ : 0 ≤ β) {J : Matrix V V ℝ} (hJ : IsFerromagnetic J)
    {h : V → ℝ} (hh : ∀ i, 0 ≤ h i) :
    (∀ A : Finset V, 0 ≤ isingExpect β J h (isingSpinProd A)) ∧
    (∀ A B : Finset V, 0 ≤ isingSpinCov β J h A B) ∧
    (∀ (J' : Matrix V V ℝ) (h' : V → ℝ), (∀ i j, i ≠ j → J i j ≤ J' i j) → (∀ i, h i ≤ h' i) →
      ∀ A : Finset V,
        isingExpect β J h (isingSpinProd A) ≤ isingExpect β J' h' (isingSpinProd A)) :=
  ⟨fun A ↦ isingExpect_isingSpinProd_nonneg hβ hJ hh A,
   fun A B ↦ by rw [isingSpinCov_def]; exact isingSpinCov_isingSpinProd_nonneg hβ hJ hh A B,
   fun J' h' hJle hhle A ↦ isingExpect_isingSpinProd_mono hβ hJ hJle hh hhle A⟩

end IsingGKS

/-! ### 7. Ising pressure convexity, Lipschitz stability, correlation decay, and witnesses -/

section IsingPressureAndDecay

private lemma isingPartition_smul_add_smul_le {V : Type*} [Fintype V]
    (β : ℝ) (J₁ J₂ : Matrix V V ℝ) (h₁ h₂ : V → ℝ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    isingPartition β (a • J₁ + b • J₂) (a • h₁ + b • h₂) ≤
      isingPartition β J₁ h₁ ^ a * isingPartition β J₂ h₂ ^ b := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hpq : (1 / a).HolderConjugate (1 / b) :=
    Real.holderConjugate_iff.mpr ⟨one_lt_one_div ha (by linarith), by simp [hab]⟩
  have hhoelder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (V → Bool))
    (f := fun ω ↦ isingBoltzmannWeight β J₁ h₁ ω ^ a)
    (g := fun ω ↦ isingBoltzmannWeight β J₂ h₂ ω ^ b) hpq
    (fun ω _ ↦ (Real.rpow_pos_of_pos (isingBoltzmannWeight_pos β J₁ h₁ ω) a).le)
    (fun ω _ ↦ (Real.rpow_pos_of_pos (isingBoltzmannWeight_pos β J₂ h₂ ω) b).le)
  have hlhs : ∑ ω : V → Bool, isingBoltzmannWeight β J₁ h₁ ω ^ a *
      isingBoltzmannWeight β J₂ h₂ ω ^ b =
      isingPartition β (a • J₁ + b • J₂) (a • h₁ + b • h₂) := by
    rw [isingPartition_def]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [isingBoltzmannWeight_def, ← Real.exp_mul, ← Real.exp_add]; congr 1
    simp only [isingHamiltonian_def, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hq : ∑ i : V, ∑ j : V, (a * J₁ i j + b * J₂ i j) * isingSpin (ω i) * isingSpin (ω j) =
        a * (∑ i : V, ∑ j : V, J₁ i j * isingSpin (ω i) * isingSpin (ω j)) +
        b * (∑ i : V, ∑ j : V, J₂ i j * isingSpin (ω i) * isingSpin (ω j)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hl : ∑ i : V, (a * h₁ i + b * h₂ i) * isingSpin (ω i) =
        a * (∑ i : V, h₁ i * isingSpin (ω i)) + b * (∑ i : V, h₂ i * isingSpin (ω i)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hq, hl]; ring
  have hrhs : ∀ (J : Matrix V V ℝ) (h : V → ℝ) (c : ℝ), 0 < c →
      (∑ ω : V → Bool, (isingBoltzmannWeight β J h ω ^ c) ^ (1 / c)) ^ (1 / (1 / c)) =
        isingPartition β J h ^ c := fun J h c hc ↦ by
    rw [one_div_one_div c, isingPartition_def]; congr 1; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Real.rpow_mul (isingBoltzmannWeight_pos β J h ω).le, mul_one_div_cancel hc.ne',
      Real.rpow_one]
  rw [hlhs, hrhs J₁ h₁ a ha, hrhs J₂ h₂ b hb] at hhoelder; exact hhoelder

/-- Joint convexity of the finite-volume Ising pressure
$\Psi_V(\beta, J, h) = \log Z_V(\beta, J, h)$ in $(J, h) \in \mathbb{R}^{V \times V} \times
\mathbb{R}^V$. -/
theorem convexOn_isingPressure_joint {V : Type*} [Fintype V] (β : ℝ) :
    ConvexOn ℝ Set.univ (fun p : Matrix V V ℝ × (V → ℝ) ↦ isingPressure β p.1 p.2) := by
  refine ⟨convex_univ, fun ⟨J₁, h₁⟩ _ ⟨J₂, h₂⟩ _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [show a = 1 by linarith]; simp
  have hZ1 := isingPartition_pos β J₁ h₁; have hZ2 := isingPartition_pos β J₂ h₂
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    isingPressure_def]
  calc Real.log (isingPartition β (a • J₁ + b • J₂) (a • h₁ + b • h₂))
      ≤ Real.log (isingPartition β J₁ h₁ ^ a * isingPartition β J₂ h₂ ^ b) :=
        Real.log_le_log (isingPartition_pos _ _ _)
          (isingPartition_smul_add_smul_le β J₁ J₂ h₁ h₂ ha_pos hb_pos hab)
    _ = a * Real.log (isingPartition β J₁ h₁) + b * Real.log (isingPartition β J₂ h₂) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hZ1 a).ne' (Real.rpow_pos_of_pos hZ2 b).ne',
          Real.log_rpow hZ1, Real.log_rpow hZ2]

/-- Lipschitz stability of the finite-volume Ising pressure $\Psi_V(\beta, J, h)$ with respect to
couplings and external fields:
$|\Psi_V(\beta, J, h) - \Psi_V(\beta, J', h')| \le
|\beta| \left(\frac{1}{2} \sum_{i, j} |J_{i, j} - J'_{i, j}| + \sum_i |h_i - h'_i|\right)$. -/
theorem abs_isingPressure_sub_le {V : Type*} [Fintype V]
    (β : ℝ) (J J' : Matrix V V ℝ) (h h' : V → ℝ) :
    |isingPressure β J h - isingPressure β J' h'| ≤
      |β| * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, |J i j - J' i j| + ∑ i : V, |h i - h' i|) := by
  set D : ℝ := |β| * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, |J i j - J' i j| + ∑ i : V, |h i - h' i|)
  have hpt : ∀ ω : V → Bool,
      |-β * isingHamiltonian J h ω - (-β * isingHamiltonian J' h' ω)| ≤ D := fun ω ↦ by
    have hsub : -β * isingHamiltonian J h ω - (-β * isingHamiltonian J' h' ω) =
        β * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (J i j - J' i j) * isingSpin (ω i) * isingSpin (ω j) +
          ∑ i : V, (h i - h' i) * isingSpin (ω i)) := by
      rw [isingHamiltonian_def J h ω, isingHamiltonian_def J' h' ω]
      have hq : (∑ i : V, ∑ j : V, J i j * isingSpin (ω i) * isingSpin (ω j)) -
          (∑ i : V, ∑ j : V, J' i j * isingSpin (ω i) * isingSpin (ω j)) =
          ∑ i : V, ∑ j : V, (J i j - J' i j) * isingSpin (ω i) * isingSpin (ω j) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hl : (∑ i : V, h i * isingSpin (ω i)) - (∑ i : V, h' i * isingSpin (ω i)) =
          ∑ i : V, (h i - h' i) * isingSpin (ω i) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linear_combination (1 / 2 : ℝ) * β * hq + β * hl
    rw [hsub, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg β)
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
        fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]))) (by norm_num)
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul, abs_isingSpin, mul_one])
  have hpart_le : ∀ (J₁ J₂ : Matrix V V ℝ) (h₁ h₂ : V → ℝ),
      (∀ ω, -β * isingHamiltonian J₁ h₁ ω ≤ -β * isingHamiltonian J₂ h₂ ω + D) →
      isingPressure β J₁ h₁ ≤ isingPressure β J₂ h₂ + D := fun J₁ J₂ h₁ h₂ hle ↦ by
    have hsum : isingPartition β J₁ h₁ ≤ Real.exp D * isingPartition β J₂ h₂ := by
      simp only [isingPartition_def, Finset.mul_sum]; refine Finset.sum_le_sum fun ω _ ↦ ?_
      rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hle ω])
    exact (Real.log_le_log (isingPartition_pos β J₁ h₁) hsum).trans_eq (by
      rw [Real.log_mul (Real.exp_pos D).ne' (isingPartition_pos β J₂ h₂).ne', Real.log_exp,
        isingPressure_def, add_comm])
  have h1 := hpart_le J J' h h' fun ω ↦ by
    have := le_abs_self (-β * isingHamiltonian J h ω - (-β * isingHamiltonian J' h' ω))
    linarith [hpt ω]
  have h2 := hpart_le J' J h' h fun ω ↦ by
    have := neg_le_abs (-β * isingHamiltonian J h ω - (-β * isingHamiltonian J' h' ω))
    linarith [hpt ω]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma finSiteOsc_isingSpinProd_singleton {V : Type*} [Finite V] [DecidableEq V] (i k : V) :
    finSiteOsc (isingSpinProd {i}) k = if k = i then 2 else 0 := by
  by_cases hki : k = i
  · subst hki; rw [ite_eq_left rfl]; refine le_antisymm
      (finSiteOsc_le_of_forall zero_le_two fun z u ↦ by
        simp only [isingSpinProd_singleton]
        linarith [abs_sub (isingSpin (z k)) (isingSpin (Function.update z k u k)),
          abs_isingSpin (z k), abs_isingSpin (Function.update z k u k)]) ?_
    have hle := abs_sub_update_le_finSiteOsc (isingSpinProd {k}) k (fun _ ↦ true) false
    simp only [isingSpinProd_singleton, Function.update_self, isingSpin_true,
      isingSpin_false] at hle
    norm_num at hle; exact hle
  · rw [ite_eq_right hki]
    exact le_antisymm (finSiteOsc_le_of_forall le_rfl fun z u ↦ by
      simp [isingSpinProd_singleton, Function.update_of_ne (Ne.symm hki)]) (finSiteOsc_nonneg _ _)

/-- High-temperature exponential decay of two-point Ising spin correlations:
$|\mathrm{Cov}_{\beta, J, h}(\sigma_i, \sigma_j)| \le \alpha^{d(i, j)} (1 - \alpha)^{-1}$
for any pseudo-metric $d : V \times V \to \mathbb{N}$ of interaction range $1$ whenever
$\max_v \sum_w \tanh(|\beta J_{v, w}|) \le \alpha < 1$. -/
theorem isingSpinCov_singleton_exp_decay {V : Type*} [Fintype V]
    (d : V → V → ℕ) (hd_self : ∀ i, d i i = 0) (hd_tri : ∀ i j k, d i k ≤ d i j + d j k)
    (β : ℝ) {J : Matrix V V ℝ} (hJ_symm : J.IsSymm) (hJ_diag : ∀ v, J v v = 0)
    (hJ_range : ∀ i j, 1 < d i j → J i j = 0)
    (h : V → ℝ) {α : ℝ} (hα_nn : 0 ≤ α) (hα_lt : α < 1)
    (hrow : ∀ i : V, ∑ j : V, Real.tanh |β * J i j| ≤ α) (i j : V) :
    |isingSpinCov β J h {i} {j}| ≤ α ^ (d i j) * (1 - α)⁻¹ := by
  classical
  set μ := isingGibbsVec β J h
  have hC_row : ∀ v : V, ∑ w : V, dobrushinMatrix μ v w ≤ α := fun v ↦
    (Finset.sum_le_sum fun w _ ↦
      (dobrushinMatrix_isingGibbsVec_le_tanh β hJ_symm hJ_diag h).1 v w).trans (hrow v)
  have hcov_eq : isingSpinCov β J h {i} {j} =
      ∑ z : V → Bool, μ z * isingSpinProd {i} z * isingSpinProd {j} z -
        (∑ z : V → Bool, μ z * isingSpinProd {i} z) *
          (∑ z : V → Bool, μ z * isingSpinProd {j} z) := by
    rw [isingSpinCov_def, isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum,
      Subsingleton.elim (Fintype.ofFinite (V → Bool)) Pi.instFintype]
    have hdiv : ∀ f : (V → Bool) → ℝ,
        (∑ x : V → Bool, isingBoltzmannWeight β J h x * f x) / isingPartition β J h =
          ∑ z : V → Bool, μ z * f z := fun f ↦ by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun z _ ↦ by
        simp only [μ, isingGibbsVec_def]; ring
    rw [hdiv, hdiv, hdiv]; simp_rw [mul_assoc]
  have hfoll := follmer_covariance_estimate (isProbDist_isingGibbsVec β J h)
    (isingGibbsVec_pos β J h) hα_lt hC_row (isingSpinProd {i}) (isingSpinProd {j})
  rw [← hcov_eq, show (1 / 4 : ℝ) * ∑ a : V, ∑ b : V, finSiteOsc (isingSpinProd {i}) a *
      dobrushinResolvent (dobrushinMatrix μ) a b * finSiteOsc (isingSpinProd {j}) b =
      dobrushinResolvent (dobrushinMatrix μ) i j by
    simp_rw [finSiteOsc_isingSpinProd_singleton]
    rw [Fintype.sum_eq_single i (fun a ha ↦ by simp [ha]), ite_eq_left rfl,
      Fintype.sum_eq_single j (fun b hb ↦ by simp [hb]), ite_eq_left rfl]; ring] at hfoll
  exact hfoll.trans (dobrushinResolvent_exp_decay d hd_self hd_tri (dobrushinMatrix_nonneg μ)
    (fun a b hab ↦ le_antisymm (by simpa [hJ_range a b hab] using
      (dobrushinMatrix_isingGibbsVec_le_tanh β hJ_symm hJ_diag h).1 a b)
      (dobrushinMatrix_nonneg μ a b)) hα_nn hα_lt hC_row i j)

/-- Bundled Ising thermodynamic pressure convexity, Lipschitz stability, and high-temperature
exponential correlation decay. -/
theorem isingPressure_convex_highTemp_decay {V : Type*} [Fintype V] (β : ℝ) :
    (∀ J : Matrix V V ℝ, ConvexOn ℝ Set.univ (isingPressure β J)) ∧
    ConvexOn ℝ Set.univ (fun p : Matrix V V ℝ × (V → ℝ) ↦ isingPressure β p.1 p.2) ∧
    (∀ (J J' : Matrix V V ℝ) (h h' : V → ℝ),
      |isingPressure β J h - isingPressure β J' h'| ≤
        |β| * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V, |J i j - J' i j| + ∑ i : V, |h i - h' i|)) ∧
    (∀ (d : V → V → ℕ) (_ : ∀ i, d i i = 0) (_ : ∀ i j k, d i k ≤ d i j + d j k)
      {J : Matrix V V ℝ} (_ : J.IsSymm) (_ : ∀ v, J v v = 0)
      (_ : ∀ i j, 1 < d i j → J i j = 0) (h : V → ℝ) {α : ℝ} (_ : 0 ≤ α) (_ : α < 1)
      (_ : ∀ i : V, ∑ j : V, Real.tanh |β * J i j| ≤ α) (i j : V),
      |isingSpinCov β J h {i} {j}| ≤ α ^ (d i j) * (1 - α)⁻¹) :=
  ⟨fun J ↦ convexOn_isingPressure β J, convexOn_isingPressure_joint β,
   fun J J' h h' ↦ abs_isingPressure_sub_le β J J' h h',
   fun d hd1 hd2 _ hJs hJd hJr h _ hα0 hα1 hrow i j ↦
     isingSpinCov_singleton_exp_decay d hd1 hd2 β hJs hJd hJr h hα0 hα1 hrow i j⟩

private abbrev fin2Cfg (a b : Bool) : Fin 2 → Bool := fun i ↦ if i = 0 then a else b

private lemma fin2Bool_sum_eq (inst : Fintype (Fin 2 → Bool)) (f : (Fin 2 → Bool) → ℝ) :
    @Finset.sum (Fin 2 → Bool) ℝ _ (@Finset.univ (Fin 2 → Bool) inst) f =
      f (fin2Cfg true true) + f (fin2Cfg true false) +
        f (fin2Cfg false true) + f (fin2Cfg false false) := by
  obtain rfl := Subsingleton.elim inst Pi.instFintype
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun p ↦ fin2Cfg p.1 p.2, fun ω ↦ (ω 0, ω 1),
     fun ⟨_, _⟩ ↦ by ext <;> rfl, fun ω ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [(Equiv.sum_comp e f).symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]; dsimp [e]; ring

private lemma isingSpinCov_fin_two_eq (J : Matrix (Fin 2) (Fin 2) ℝ) (hJ_symm : J.IsSymm)
    (hJ_diag : ∀ v, J v v = 0) (h : Fin 2 → ℝ) :
    isingPartition 1 J h ^ 2 * isingSpinCov 1 J h {0} {1} =
      4 * (Real.exp (2 * J 0 1) - Real.exp (-2 * J 0 1)) := by
  set w := isingBoltzmannWeight 1 J h; set Z := isingPartition 1 J h
  have hw : ∀ a b : Bool, w (fin2Cfg a b) =
      Real.exp (J 0 1 * isingSpin a * isingSpin b + h 0 * isingSpin a + h 1 * isingSpin b) :=
    fun a b ↦ by simp only [w, isingBoltzmannWeight_def, isingHamiltonian_def, fin2Cfg,
      Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hJ_diag 0, hJ_diag 1,
      zero_mul, zero_add, add_zero, hJ_symm.apply 1 0]; congr 1; ring
  have hZ : Z = w (fin2Cfg true true) + w (fin2Cfg true false) +
      w (fin2Cfg false true) + w (fin2Cfg false false) := by
    rw [show Z = isingPartition 1 J h from rfl, isingPartition_def]; exact fin2Bool_sum_eq _ _
  have hZ_ne : Z ≠ 0 := (isingPartition_pos 1 J h).ne'
  rw [isingSpinCov_def, isingExpect_eq_sum, isingExpect_eq_sum, isingExpect_eq_sum,
    Subsingleton.elim (Fintype.ofFinite (Fin 2 → Bool)) Pi.instFintype]
  change Z ^ 2 * ((∑ x, w x * (isingSpinProd {0} x * isingSpinProd {1} x)) / Z -
    (∑ x, w x * isingSpinProd {0} x) / Z * ((∑ x, w x * isingSpinProd {1} x) / Z)) = _
  rw [show Z ^ 2 * ((∑ x, w x * (isingSpinProd {0} x * isingSpinProd {1} x)) / Z -
      (∑ x, w x * isingSpinProd {0} x) / Z * ((∑ x, w x * isingSpinProd {1} x) / Z)) =
      (∑ x, w x * (isingSpinProd {0} x * isingSpinProd {1} x)) * Z -
      (∑ x, w x * isingSpinProd {0} x) * (∑ x, w x * isingSpinProd {1} x) by field_simp [hZ_ne],
    fin2Bool_sum_eq, fin2Bool_sum_eq, fin2Bool_sum_eq, hZ]
  simp only [isingSpinProd_singleton, fin2Cfg, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
    isingSpin_true, isingSpin_false]
  have hprod1 : w (fin2Cfg true true) * w (fin2Cfg false false) = Real.exp (2 * J 0 1) := by
    rw [hw, hw, ← Real.exp_add]; congr 1; simp [isingSpin_true, isingSpin_false]; ring
  have hprod2 : w (fin2Cfg true false) * w (fin2Cfg false true) = Real.exp (-2 * J 0 1) := by
    rw [hw, hw, ← Real.exp_add]; congr 1; simp [isingSpin_true, isingSpin_false]; ring
  linear_combination 4 * hprod1 - 4 * hprod2

/-- Concrete nontrivial positive witness on `Fin 2` for ferromagnetic GKS positivity, sharp
$\tanh$ Dobrushin bound, and exponential correlation decay, together with an antiferromagnetic
negative witness. -/
theorem exists_nontrivial_ising_gks_highTemp_witness :
    (∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (h : Fin 2 → ℝ),
      J.IsSymm ∧ (∀ v, J v v = 0) ∧ IsFerromagnetic J ∧ (∀ v, 0 < h v) ∧
      0 < isingExpect 1 J h (isingSpinProd {0}) ∧ 0 < isingSpinCov 1 J h {0} {1} ∧
      dobrushinMatrix (isingGibbsVec 1 J h) 0 1 ≤ Real.tanh (1 / 4) ∧
      |isingSpinCov 1 J h {0} {1}| ≤ Real.tanh (1 / 4) * (1 - Real.tanh (1 / 4))⁻¹) ∧
    (∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (h : Fin 2 → ℝ),
      J.IsSymm ∧ (∀ v, J v v = 0) ∧ ¬ IsFerromagnetic J ∧ isingSpinCov 1 J h {0} {1} < 0) := by
  refine ⟨?_, ?_⟩
  · let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1 / 4
    let h : Fin 2 → ℝ := fun _ ↦ 1 / 2
    have hJs : J.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
    have hJd : ∀ v : Fin 2, J v v = 0 := fun v ↦ by simp [J]
    have hh_pos : ∀ v : Fin 2, 0 < h v := fun _ ↦ by norm_num
    have ht_pos : 0 < Real.tanh (1 / 4) := by
      rw [Real.tanh_eq]; exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num)))
        (add_pos (Real.exp_pos _) (Real.exp_pos _))
    let d : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = j then 0 else 1
    have hdecay := isingSpinCov_singleton_exp_decay d (fun i ↦ by simp [d])
      (fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> decide)
      1 hJs hJd (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [d] at hij) h ht_pos.le
      (abs_lt.mp (Real.abs_tanh_lt_one (1 / 4))).2
      (fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, J]) 0 1
    simp only [d, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, pow_one] at hdecay
    have hexp_pos : 0 < isingExpect 1 J h (isingSpinProd {0}) := by
      have hlt : (0 : ℝ) < isingExpect 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) h (isingSpinProd {0}) := by
        rw [isingExpect_eq_sum]; refine div_pos ?_ (isingPartition_pos _ _ _)
        rw [fin2Bool_sum_eq]
        have hw0 : ∀ a b : Bool, isingBoltzmannWeight 1 (0 : Matrix (Fin 2) (Fin 2) ℝ) h
            (fin2Cfg a b) = Real.exp ((1 / 2 : ℝ) * isingSpin a + (1 / 2 : ℝ) * isingSpin b) :=
          fun a b ↦ by simp [isingBoltzmannWeight_def, isingHamiltonian_def, fin2Cfg, h,
            Fin.sum_univ_two]
        simp only [isingSpinProd_singleton, fin2Cfg, ↓reduceIte, hw0, isingSpin_true,
          isingSpin_false]
        linarith [Real.exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 1)]
      exact hlt.trans_le (isingExpect_isingSpinProd_mono (β := (1 : ℝ)) zero_le_one
        (J₁ := (0 : Matrix (Fin 2) (Fin 2) ℝ)) (J₂ := J) (fun _ _ _ ↦ le_rfl)
        (fun i j hij ↦ by simp [J, hij]) (h₁ := h) (h₂ := h)
        (fun v ↦ (hh_pos v).le) (fun _ ↦ le_rfl) {0})
    exact ⟨J, h, hJs, hJd, fun i j hij ↦ by simp [J, hij], hh_pos, hexp_pos, by
      nlinarith [isingSpinCov_fin_two_eq J hJs hJd h, sq_pos_of_pos (isingPartition_pos 1 J h),
        Real.exp_lt_exp.mpr (by simp [J] : -2 * J 0 1 < 2 * J 0 1)],
      by simpa [J] using (dobrushinMatrix_isingGibbsVec_le_tanh 1 hJs hJd h).1 0 1, hdecay⟩
  · let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else -1
    have hJs : J.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [J]
    have hJd : ∀ v : Fin 2, J v v = 0 := fun v ↦ by simp [J]
    exact ⟨J, fun _ ↦ 0, hJs, hJd, fun hF ↦ by
        have := hF 0 1 (by decide); simp [J] at this; norm_num at this, by
      nlinarith [isingSpinCov_fin_two_eq J hJs hJd (fun _ ↦ 0),
        sq_pos_of_pos (isingPartition_pos 1 J (fun _ ↦ 0)),
        Real.exp_lt_exp.mpr (by simp [J] : 2 * J 0 1 < -2 * J 0 1)]⟩

end IsingPressureAndDecay
end ProbabilityTheory.InteractingGibbsIsing
