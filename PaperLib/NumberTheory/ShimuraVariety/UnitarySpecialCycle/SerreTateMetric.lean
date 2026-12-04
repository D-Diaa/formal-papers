/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hermitian Bergman and Serre–Tate Polydisc Metrics on Truncated CM-Point Jet Spaces

Develops the textbook several-complex-variables Hermitian Bergman and Serre–Tate polydisc metrics
on truncated holomorphic jet spaces $J^{(<K)}$ at CM points under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Truncated Polydisc Jet Spaces (`jetIndexSet`, `serreTateJetInner`, `serreTateJetNormSq`)**:
   multi-index truncation $J^{(<K)}$, weighted Bergman monomial weights, conjugate symmetry,
   sesquilinearity, positive definiteness, Hermitian Cauchy–Schwarz, parallelogram law, and
   order/radius monotonicity.
2. **Analytic Monomial Orthogonality, Parseval Identity, and Reproducing Kernel**:
   Fourier angular and radial Bergman integrals proving exact circle/disc/polydisc monomial
   orthogonality (`discBergmanMonomialInner_eq`, `polydiscBergmanMonomialInner_eq`), Parseval
   identities (`polydiscBergmanL2Pair_eq_serreTateJetInner`, `polydiscHardyPair_eq_diag`),
   Bergman-vs-Hardy bounds, and the uniform reproducing-kernel bound
   `norm_evalJet_sq_le_bergmanKernelDiag`.
3. **Kähler Curvature, Curvature Scale Bounds, and Stirling Jet Comparison**:
   Poincaré–Bergman metric `bergmanMetricFactor`, Kähler potential `bergmanKahlerPotential`,
   constant Gaussian curvature $-4$ (`bergman_constant_curvature_neg_four`), polydisc curvature
   scale `serreTateCurvatureScale` bridging `BergmanCauchyPair.polydiscShiftedRate`, two-sided
   curvature-scale sandwiches (`serreTateCurvatureScale_sandwich`,
   `serreTateCurvatureScale_compact_three_fourths`), and multi-index Stirling factorial bounds.
4. **Metric Change-of-Variables under CM Reflex, Unitary Torus, and Möbius Actions**:
   exact unitary-torus isometry, diagonal radius transport and $m^{2(K-1)} / M^{2(K-1)}$
   distortion, coordinate-permutation covariance, CM reflex-subgroup invariance on
   `cmInflatedSubgroup ιK`, and `SU(1, 1)` Möbius metric isometry
   (`bergmanMetric_discMobius_isometry`).

## References

* S. G. Krantz, *Function Theory of Several Complex Variables*, 2nd ed., AMS Chelsea, 2001.
* N. M. Katz, *Serre–Tate local moduli*, Lecture Notes in Math. **868**, Springer, 1981, 138–202.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421**, SMF, 2020, Section 7.2.
-/

public noncomputable section

open Complex Finset MeasureTheory
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BergmanCauchyPair
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.HarmonicStirlingRem
open scoped BigOperators Real

namespace PaperLib.SerreTateMetric

private lemma prod_le_prod_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (hfa.trans hfga)

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [mul_star_eq_norm_sq, Complex.ofReal_re]

private lemma sum_piFinset_range_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (f : ι → ℕ → ℝ) :
    ∑ α ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range K), ∏ i : ι, f i (α i) =
      ∏ i : ι, ∑ n ∈ Finset.range K, f i n := by
  have hbij :
      ∑ α ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range K), ∏ i : ι, f i (α i) =
        ∑ p : ι → Fin K, ∏ i : ι, f i (p i).val := by
    refine Finset.sum_bij (fun α hα i ↦
        ⟨α i, Finset.mem_range.mp ((Fintype.mem_piFinset.mp hα) i)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun α₁ _ α₂ _ h ↦ funext fun i ↦ congrArg Fin.val (congrFun h i))
      (fun p _ ↦ ⟨fun i ↦ (p i).val,
        Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (p i).isLt,
        funext fun i ↦ Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, ← Fintype.prod_sum (fun i (j : Fin K) ↦ f i j.val)]
  exact Finset.prod_congr rfl fun i _ ↦ Fin.sum_univ_eq_sum_range (f i) K

/-! ### Section 1: Truncated Polydisc Jet Spaces and Weighted Bergman / Serre–Tate Metric -/

section TruncatedJetMetric

/-- Finite set of multi-indices `α : ι → ℕ` of total order `∑ i, α i < K`, indexing the
truncated holomorphic jet space `J^(<K)` on a polydisc with coordinate index type `ι`. -/
@[expose] def jetIndexSet (ι : Type*) [Fintype ι] [DecidableEq ι] (K : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun _ : ι ↦ Finset.range K).filter (fun α ↦ ∑ i : ι, α i < K)

/-- Exact membership characterization for `jetIndexSet ι K`: a multi-index `α` belongs to
`jetIndexSet ι K` if and only if its total degree `∑ i, α i` is strictly less than `K`. -/
theorem mem_jetIndexSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} {α : ι → ℕ} :
    α ∈ jetIndexSet ι K ↔ ∑ i : ι, α i < K := by
  simp only [jetIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hlt i
  exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hlt

/-- At truncation order `K = 0`, `jetIndexSet ι 0` is empty. -/
@[scoped simp]
theorem jetIndexSet_zero (ι : Type*) [Fintype ι] [DecidableEq ι] :
    jetIndexSet ι 0 = ∅ := by
  ext α
  simp [mem_jetIndexSet_iff]

/-- At truncation order `K = 1`, `jetIndexSet ι 1` consists solely of the zero multi-index. -/
theorem jetIndexSet_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    jetIndexSet ι 1 = {0} := by
  ext α
  rw [mem_jetIndexSet_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ funext fun i ↦
      (Finset.sum_eq_zero_iff.mp (by omega : ∑ j : ι, α j = 0)) i (Finset.mem_univ i), ?_⟩
  rintro rfl
  simp

/-- Order monotonicity of the truncated multi-index set `jetIndexSet`. -/
theorem jetIndexSet_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    jetIndexSet ι K₁ ⊆ jetIndexSet ι K₂ := fun _ hα ↦
  mem_jetIndexSet_iff.mpr (lt_of_lt_of_le (mem_jetIndexSet_iff.mp hα) hK)

/-- Dimension of the `1`-dimensional truncated jet space `J^(<K)`: `|jetIndexSet (Fin 1) K| = K`.
-/
theorem card_jetIndexSet_fin_one (K : ℕ) : (jetIndexSet (Fin 1) K).card = K := by
  refine (Finset.card_bij (fun α _ ↦ α 0)
    (fun α hα ↦ Finset.mem_range.mpr (by simpa [mem_jetIndexSet_iff] using hα))
    (fun α₁ _ α₂ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
    (fun n hn ↦ ⟨fun _ ↦ n,
      by simpa [mem_jetIndexSet_iff] using Finset.mem_range.mp hn, rfl⟩)).trans
    (Finset.card_range K)

/-- Dimension of the `2`-dimensional truncated jet space `J^(<K)`:
`|jetIndexSet (Fin 2) K| = K * (K + 1) / 2`. -/
theorem card_jetIndexSet_fin_two (K : ℕ) :
    (jetIndexSet (Fin 2) K).card = K * (K + 1) / 2 := by
  induction K with
  | zero => simp
  | succ m ih =>
    let diag : ℕ → Fin 2 → ℕ := fun j ↦ ![j, m - j]
    have hsplit : jetIndexSet (Fin 2) (m + 1) =
        jetIndexSet (Fin 2) m ∪ (Finset.range (m + 1)).image diag := by
      ext α
      simp only [mem_jetIndexSet_iff, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Fin.sum_univ_two]
      constructor
      · intro h
        by_cases hlt : α 0 + α 1 < m
        · exact Or.inl hlt
        · refine Or.inr ⟨α 0, by omega, funext fun i ↦ ?_⟩
          fin_cases i
          · rfl
          · change m - α 0 = α 1
            omega
      · rintro (h | ⟨j, hj, rfl⟩)
        · omega
        · change j + (m - j) < m + 1
          omega
    have hdisj : Disjoint (jetIndexSet (Fin 2) m) ((Finset.range (m + 1)).image diag) := by
      rw [Finset.disjoint_left]
      intro α h1 h2
      rw [mem_jetIndexSet_iff, Fin.sum_univ_two] at h1
      rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      change j + (m - j) < m at h1; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injOn (fun _ _ _ _ h ↦ congrFun h 0), Finset.card_range,
      show (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- Multi-index monomial `z^α = ∏ i, (z i)^(α i)` on the complex polydisc `ℂ^ι`. -/
@[expose] def polydiscMonomial {ι : Type*} [Fintype ι] (α : ι → ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i : ι, z i ^ α i

/-- Definitional unfolding of `polydiscMonomial`. -/
theorem polydiscMonomial_def {ι : Type*} [Fintype ι] (α : ι → ℕ) (z : ι → ℂ) :
    polydiscMonomial α z = ∏ i : ι, z i ^ α i :=
  rfl

/-- Norm of a multi-index monomial: `‖z^α‖ = ∏ i, ‖z i‖^(α i)`. -/
theorem norm_polydiscMonomial {ι : Type*} [Fintype ι] (α : ι → ℕ) (z : ι → ℂ) :
    ‖polydiscMonomial α z‖ = ∏ i : ι, ‖z i‖ ^ α i := by
  rw [polydiscMonomial_def, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ norm_pow (z i) (α i)

/-- Evaluation of a truncated holomorphic jet `c : (ι → ℕ) → ℂ` of order `< K` at `z : ι → ℂ`:
`evalJet K c z = ∑_{α ∈ J^(<K)} c(α) z^α`. -/
@[expose] def evalJet {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (c : (ι → ℕ) → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ α ∈ jetIndexSet ι K, c α * polydiscMonomial α z

/-- Definitional unfolding of `evalJet`. -/
theorem evalJet_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (c : (ι → ℕ) → ℂ) (z : ι → ℂ) :
    evalJet K c z = ∑ α ∈ jetIndexSet ι K, c α * polydiscMonomial α z :=
  rfl

/-- Multi-index factorial `α! = ∏ i, (α i)!`. -/
@[expose] def multiFactorial {ι : Type*} [Fintype ι] (α : ι → ℕ) : ℕ :=
  ∏ i : ι, (α i).factorial

/-- Definitional unfolding of `multiFactorial`. -/
theorem multiFactorial_def {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    multiFactorial α = ∏ i : ι, (α i).factorial :=
  rfl

/-- Positivity `0 < multiFactorial α` for every multi-index `α`. -/
theorem multiFactorial_pos {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    0 < multiFactorial α :=
  Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i)

/-- Weighted Bergman / Serre–Tate diagonal monomial weight on the polydisc `Δ(rad)` with
weight exponent profile `w : ι → ℝ`:
`bergmanMonomialWeight rad w α = ∏ i, rad(i)^(2 α(i) + 2) / (α(i) + w(i))`.
At `w ≡ 1`, this equals the normalized polydisc $L^2$ area norm `(1 / π)^|ι| ∫_{Δ(rad)} |z^α|^2 dA`.
-/
@[expose] def bergmanMonomialWeight {ι : Type*} [Fintype ι] (rad w : ι → ℝ) (α : ι → ℕ) : ℝ :=
  ∏ i : ι, rad i ^ (2 * α i + 2) / ((α i : ℝ) + w i)

/-- Definitional unfolding of `bergmanMonomialWeight`. -/
theorem bergmanMonomialWeight_def {ι : Type*} [Fintype ι] (rad w : ι → ℝ) (α : ι → ℕ) :
    bergmanMonomialWeight rad w α = ∏ i : ι, rad i ^ (2 * α i + 2) / ((α i : ℝ) + w i) :=
  rfl

/-- Strict positivity of `bergmanMonomialWeight` for positive radii and weight exponents. -/
theorem bergmanMonomialWeight_pos {ι : Type*} [Fintype ι] {rad w : ι → ℝ}
    (hrad : ∀ i, 0 < rad i) (hw : ∀ i, 0 < w i) (α : ι → ℕ) :
    0 < bergmanMonomialWeight rad w α := by
  rw [bergmanMonomialWeight_def]
  exact Finset.prod_pos fun i _ ↦
    div_pos (pow_pos (hrad i) _) (by linarith [Nat.cast_nonneg (α := ℝ) (α i), hw i])

/-- Nonnegativity of `bergmanMonomialWeight` for nonnegative radii and positive weight exponents. -/
theorem bergmanMonomialWeight_nonneg {ι : Type*} [Fintype ι] {rad w : ι → ℝ}
    (hrad : ∀ i, 0 ≤ rad i) (hw : ∀ i, 0 < w i) (α : ι → ℕ) :
    0 ≤ bergmanMonomialWeight rad w α := by
  rw [bergmanMonomialWeight_def]
  exact Finset.prod_nonneg fun i _ ↦
    div_nonneg (pow_nonneg (hrad i) _) (by linarith [Nat.cast_nonneg (α := ℝ) (α i), hw i])

/-- Monotonicity of `bergmanMonomialWeight` in the polydisc radius vector `rad`. -/
theorem bergmanMonomialWeight_mono_rad {ι : Type*} [Fintype ι] {rad₁ rad₂ w : ι → ℝ}
    (hrad₁ : ∀ i, 0 ≤ rad₁ i) (hle : ∀ i, rad₁ i ≤ rad₂ i) (hw : ∀ i, 0 < w i) (α : ι → ℕ) :
    bergmanMonomialWeight rad₁ w α ≤ bergmanMonomialWeight rad₂ w α := by
  rw [bergmanMonomialWeight_def, bergmanMonomialWeight_def]
  exact prod_le_prod_nonneg
    (fun i _ ↦ div_nonneg (pow_nonneg (hrad₁ i) _)
      (by linarith [Nat.cast_nonneg (α := ℝ) (α i), hw i]))
    (fun i _ ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ (hrad₁ i) (hle i) _)
      (by linarith [Nat.cast_nonneg (α := ℝ) (α i), hw i]))

/-- Shilov-torus Hardy diagonal monomial weight `∏ i, rad(i)^(2 α(i))`. -/
@[expose] def hardyMonomialWeight {ι : Type*} [Fintype ι] (rad : ι → ℝ) (α : ι → ℕ) : ℝ :=
  ∏ i : ι, rad i ^ (2 * α i)

/-- Definitional unfolding of `hardyMonomialWeight`. -/
theorem hardyMonomialWeight_def {ι : Type*} [Fintype ι] (rad : ι → ℝ) (α : ι → ℕ) :
    hardyMonomialWeight rad α = ∏ i : ι, rad i ^ (2 * α i) :=
  rfl

/-- Hermitian weighted Bergman / Serre–Tate inner product on truncated polydisc jets `J^(<K)`:
`⟨c₁, c₂⟩_{K, rad, w} = ∑_{α ∈ J^(<K)} bergmanMonomialWeight rad w α · c₁(α) · conj(c₂(α))`. -/
@[expose] def serreTateJetInner {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) : ℂ :=
  ∑ α ∈ jetIndexSet ι K, (bergmanMonomialWeight rad w α : ℂ) * c₁ α * star (c₂ α)

/-- Definitional unfolding of `serreTateJetInner`. -/
theorem serreTateJetInner_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    serreTateJetInner K rad w c₁ c₂ =
      ∑ α ∈ jetIndexSet ι K, (bergmanMonomialWeight rad w α : ℂ) * c₁ α * star (c₂ α) :=
  rfl

/-- Squared Hermitian Bergman / Serre–Tate norm on truncated polydisc jets `J^(<K)`:
`‖c‖²_{K, rad, w} = ∑_{α ∈ J^(<K)} bergmanMonomialWeight rad w α · ‖c(α)‖²`. -/
@[expose] def serreTateJetNormSq {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c : (ι → ℕ) → ℂ) : ℝ :=
  ∑ α ∈ jetIndexSet ι K, bergmanMonomialWeight rad w α * ‖c α‖ ^ 2

/-- Definitional unfolding of `serreTateJetNormSq`. -/
theorem serreTateJetNormSq_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K rad w c =
      ∑ α ∈ jetIndexSet ι K, bergmanMonomialWeight rad w α * ‖c α‖ ^ 2 :=
  rfl

/-- Conjugate symmetry of `serreTateJetInner`: `star ⟨c₁, c₂⟩ = ⟨c₂, c₁⟩`. -/
theorem serreTateJetInner_conj_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    star (serreTateJetInner K rad w c₁ c₂) = serreTateJetInner K rad w c₂ c₁ := by
  rw [serreTateJetInner_def, serreTateJetInner_def, star_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

/-- Left additivity of `serreTateJetInner`. -/
theorem serreTateJetInner_add_left {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c₁ c₂ c₃ : (ι → ℕ) → ℂ) :
    serreTateJetInner K rad w (c₁ + c₂) c₃ =
      serreTateJetInner K rad w c₁ c₃ + serreTateJetInner K rad w c₂ c₃ := by
  rw [serreTateJetInner_def, serreTateJetInner_def, serreTateJetInner_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.add_apply]
  ring

/-- Left complex linearity of `serreTateJetInner`. -/
theorem serreTateJetInner_smul_left {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (a : ℂ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    serreTateJetInner K rad w (a • c₁) c₂ = a * serreTateJetInner K rad w c₁ c₂ := by
  rw [serreTateJetInner_def, serreTateJetInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Right conjugate-linearity of `serreTateJetInner`. -/
theorem serreTateJetInner_smul_right {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (a : ℂ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    serreTateJetInner K rad w c₁ (a • c₂) = star a * serreTateJetInner K rad w c₁ c₂ := by
  rw [serreTateJetInner_def, serreTateJetInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  ring

/-- Diagonal identity equating `serreTateJetInner K rad w c c` with `serreTateJetNormSq K rad w c`.
-/
theorem serreTateJetInner_self_eq_normSq {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c : (ι → ℕ) → ℂ) :
    serreTateJetInner K rad w c c = (serreTateJetNormSq K rad w c : ℂ) := by
  rw [serreTateJetInner_def, serreTateJetNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Complex.ofReal_mul, mul_assoc, mul_star_eq_norm_sq]

/-- Nonnegativity of `serreTateJetNormSq` on any polydisc with nonnegative radii and positive
Bergman weights. -/
theorem serreTateJetNormSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    {rad w : ι → ℝ} (hrad : ∀ i, 0 ≤ rad i) (hw : ∀ i, 0 < w i) (c : (ι → ℕ) → ℂ) :
    0 ≤ serreTateJetNormSq K rad w c := by
  rw [serreTateJetNormSq_def]
  exact Finset.sum_nonneg fun α _ ↦
    mul_nonneg (bergmanMonomialWeight_nonneg hrad hw α) (sq_nonneg _)

/-- Positive definiteness of `serreTateJetNormSq` on `J^(<K)`: the squared norm vanishes if and
only if every coefficient of total order `< K` vanishes. -/
theorem serreTateJetNormSq_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    {rad w : ι → ℝ} (hrad : ∀ i, 0 < rad i) (hw : ∀ i, 0 < w i) (c : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K rad w c = 0 ↔ ∀ α ∈ jetIndexSet ι K, c α = 0 := by
  rw [serreTateJetNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (bergmanMonomialWeight_pos hrad hw α).le (sq_nonneg _)]
  refine ⟨fun h α hα ↦ ?_, fun h α hα ↦ by rw [h α hα, norm_zero, zero_pow two_ne_zero, mul_zero]⟩
  rcases mul_eq_zero.mp (h α hα) with hw0 | hc0
  · exact absurd hw0 (bergmanMonomialWeight_pos hrad hw α).ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)

/-- **Hermitian Cauchy–Schwarz Inequality** for the Bergman / Serre–Tate inner product on
`J^(<K)`: `‖⟨c₁, c₂⟩‖² ≤ ‖c₁‖² · ‖c₂‖²`. -/
theorem serreTateJetInner_cauchySchwarz {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    {rad w : ι → ℝ} (hrad : ∀ i, 0 ≤ rad i) (hw : ∀ i, 0 < w i) (c₁ c₂ : (ι → ℕ) → ℂ) :
    ‖serreTateJetInner K rad w c₁ c₂‖ ^ 2 ≤
      serreTateJetNormSq K rad w c₁ * serreTateJetNormSq K rad w c₂ := by
  have htri : ‖serreTateJetInner K rad w c₁ c₂‖ ≤
      ∑ α ∈ jetIndexSet ι K,
        (Real.sqrt (bergmanMonomialWeight rad w α) * ‖c₁ α‖) *
          (Real.sqrt (bergmanMonomialWeight rad w α) * ‖c₂ α‖) := by
    rw [serreTateJetInner_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    have hwnn : 0 ≤ bergmanMonomialWeight rad w α := bergmanMonomialWeight_nonneg hrad hw α
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hwnn, norm_star]
    have hsq := Real.mul_self_sqrt hwnn
    exact le_of_eq (by linear_combination -hsq * ‖c₁ α‖ * ‖c₂ α‖)
  have hsq_le := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := finset_sum_mul_sq_le_sq_mul_sq (jetIndexSet ι K)
    (fun α ↦ Real.sqrt (bergmanMonomialWeight rad w α) * ‖c₁ α‖)
    (fun α ↦ Real.sqrt (bergmanMonomialWeight rad w α) * ‖c₂ α‖)
  have hterm : ∀ c : (ι → ℕ) → ℂ,
      ∑ α ∈ jetIndexSet ι K, (Real.sqrt (bergmanMonomialWeight rad w α) * ‖c α‖) ^ 2 =
        serreTateJetNormSq K rad w c := fun c ↦ by
    rw [serreTateJetNormSq_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (bergmanMonomialWeight_nonneg hrad hw α)]
  rw [hterm c₁, hterm c₂] at hcs
  exact hsq_le.trans hcs

/-- **Parallelogram Law** for `serreTateJetNormSq` on `J^(<K)`. -/
theorem serreTateJetNormSq_parallelogram {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K rad w (c₁ + c₂) + serreTateJetNormSq K rad w (c₁ - c₂) =
      2 * serreTateJetNormSq K rad w c₁ + 2 * serreTateJetNormSq K rad w c₂ := by
  have hpt : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
    have h1 := congrArg Complex.re (show (a + b) * star (a + b) + (a - b) * star (a - b) =
        ((2 : ℝ) : ℂ) * (a * star a) + ((2 : ℝ) : ℂ) * (b * star b) by
      simp only [star_add, star_sub]; push_cast; ring)
    rw [Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      mul_star_re, mul_star_re, mul_star_re, mul_star_re] at h1
    exact h1
  rw [serreTateJetNormSq_def, serreTateJetNormSq_def, serreTateJetNormSq_def,
    serreTateJetNormSq_def, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  linear_combination bergmanMonomialWeight rad w α * hpt (c₁ α) (c₂ α)

/-- Monotonicity of `serreTateJetNormSq` in truncation order `K₁ ≤ K₂`. -/
theorem serreTateJetNormSq_mono_order {ι : Type*} [Fintype ι] [DecidableEq ι] {K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) {rad w : ι → ℝ} (hrad : ∀ i, 0 ≤ rad i) (hw : ∀ i, 0 < w i)
    (c : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K₁ rad w c ≤ serreTateJetNormSq K₂ rad w c := by
  rw [serreTateJetNormSq_def, serreTateJetNormSq_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (jetIndexSet_mono hK) fun α _ _ ↦
    mul_nonneg (bergmanMonomialWeight_nonneg hrad hw α) (sq_nonneg _)

/-- Monotonicity of `serreTateJetNormSq` in polydisc radii `0 ≤ rad₁ i ≤ rad₂ i`. -/
theorem serreTateJetNormSq_mono_rad {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    {rad₁ rad₂ w : ι → ℝ} (hrad₁ : ∀ i, 0 ≤ rad₁ i) (hle : ∀ i, rad₁ i ≤ rad₂ i)
    (hw : ∀ i, 0 < w i) (c : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K rad₁ w c ≤ serreTateJetNormSq K rad₂ w c := by
  rw [serreTateJetNormSq_def, serreTateJetNormSq_def]
  exact Finset.sum_le_sum fun α _ ↦
    mul_le_mul_of_nonneg_right (bergmanMonomialWeight_mono_rad hrad₁ hle hw α) (sq_nonneg _)

end TruncatedJetMetric

/-! ### Section 2: Explicit Monomial Orthogonality, Parseval Identity, and Reproducing Kernel -/

section MonomialOrthogonalityAndParseval

/-- **Angular Fourier Monomial Orthogonality**: for every integer frequency `k : ℤ`,
`∫ θ in 0..(2π), exp(i k θ) = if k = 0 then 2π else 0`. -/
theorem integral_cexp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, sub_zero, mul_one, Complex.real_smul]
    push_cast; rfl
  · simp only [hk, ↓reduceIte]
    have hki_ne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) / ((k : ℂ) * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))) θ := fun θ _ ↦ by
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)))
          (Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) * ((k : ℂ) * Complex.I)) θ := by
        simpa [mul_one] using
          ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((k : ℂ) * Complex.I)).cexp
      have hdiv := hexp.div_const ((k : ℂ) * Complex.I)
      rwa [mul_div_cancel_right₀ _ hki_ne] at hdiv
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    have h2pi : Complex.exp ((k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    dsimp only [F]; rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Normalized angular circle pairing of `z^a` and `z^b` on `|z| = R`:
`(2π)⁻¹ ∫_0^{2π} (R e^{iθ})^a conj((R e^{iθ})^b) dθ`. -/
@[expose] def circleMonomialPair (R : ℝ) (a b : ℕ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ a *
        star (((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ b)

/-- Definitional unfolding of `circleMonomialPair`. -/
theorem circleMonomialPair_def (R : ℝ) (a b : ℕ) :
    circleMonomialPair R a b =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ a *
            star (((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ b) :=
  rfl

/-- **Exact Circle Monomial Orthogonality**:
`circleMonomialPair R a b = if a = b then R^(2a) else 0`. -/
theorem circleMonomialPair_eq (R : ℝ) (a b : ℕ) :
    circleMonomialPair R a b = if a = b then ((R ^ (2 * a) : ℝ) : ℂ) else 0 := by
  have hintegrand : ∀ θ : ℝ,
      ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ a *
          star (((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ b) =
        ((R : ℂ) ^ (a + b)) *
          Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := fun θ ↦ by
    rw [mul_pow, mul_pow, star_mul, star_pow, star_pow, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    rw [show (R : ℂ) ^ a * Complex.exp ((a : ℂ) * (Complex.I * (θ : ℂ))) *
        (Complex.exp ((b : ℂ) * (-Complex.I * (θ : ℂ))) * (R : ℂ) ^ b) =
        ((R : ℂ) ^ a * (R : ℂ) ^ b) * (Complex.exp ((a : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp ((b : ℂ) * (-Complex.I * (θ : ℂ)))) by ring, ← pow_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [circleMonomialPair_def]
  simp_rw [hintegrand, intervalIntegral.integral_const_mul, integral_cexp_int_mul_I]
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte]
    rw [mul_comm ((R : ℂ) ^ (a + a)) _, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul,
      ← two_mul, Complex.ofReal_pow]
  · simp only [hab, show (a : ℤ) - (b : ℤ) ≠ 0 by omega, ↓reduceIte, mul_zero]

/-- **1D Radial Bergman Integral**: `2 ∫_0^R r^(2n + 1) dr = R^(2n + 2) / (n + 1)`. -/
theorem radial_bergman_integral_eq (R : ℝ) (n : ℕ) :
    2 * ∫ r in (0 : ℝ)..R, r ^ (2 * n + 1) = R ^ (2 * n + 2) / ((n : ℝ) + 1) := by
  rw [integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast; field_simp [(by positivity : (2 * (n : ℝ) + 1 + 1) ≠ 0),
    (by positivity : ((n : ℝ) + 1) ≠ 0)]; ring

/-- Normalized 1D area Bergman disc inner product of `z^a` and `z^b` on `|z| < R` in polar
coordinates: `(1 / π) ∫_0^R ∫_0^{2π} (r e^{iθ})^a conj((r e^{iθ})^b) r dθ dr`. -/
@[expose] def discBergmanMonomialInner (R : ℝ) (a b : ℕ) : ℂ :=
  2 * ∫ r in (0 : ℝ)..R, (r : ℂ) * circleMonomialPair r a b

/-- Definitional unfolding of `discBergmanMonomialInner`. -/
theorem discBergmanMonomialInner_def (R : ℝ) (a b : ℕ) :
    discBergmanMonomialInner R a b =
      2 * ∫ r in (0 : ℝ)..R, (r : ℂ) * circleMonomialPair r a b :=
  rfl

/-- **Exact 1D Bergman Disc Monomial Orthogonality**:
`discBergmanMonomialInner R a b = if a = b then R^(2a + 2) / (a + 1) else 0`. -/
theorem discBergmanMonomialInner_eq (R : ℝ) (a b : ℕ) :
    discBergmanMonomialInner R a b =
      if a = b then ((R ^ (2 * a + 2) / ((a : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  rw [discBergmanMonomialInner_def]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, circleMonomialPair_eq]
    have hfun : (fun r : ℝ ↦ (r : ℂ) * ((r ^ (2 * a) : ℝ) : ℂ)) =
        fun r : ℝ ↦ ((r ^ (2 * a + 1) : ℝ) : ℂ) := funext fun r ↦ by
      rw [← Complex.ofReal_mul, pow_succ, mul_comm]
    rw [hfun, intervalIntegral.integral_ofReal,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
      radial_bergman_integral_eq R a]
  · simp only [hab, ↓reduceIte, circleMonomialPair_eq, mul_zero, intervalIntegral.integral_zero]

/-- Polydisc product Bergman $L^2$ monomial pairing over `Δ(rad) = ∏_i D(0, rad i)`. -/
@[expose] def polydiscBergmanMonomialInner {ι : Type*} [Fintype ι] (rad : ι → ℝ)
    (α β : ι → ℕ) : ℂ :=
  ∏ i : ι, discBergmanMonomialInner (rad i) (α i) (β i)

/-- Definitional unfolding of `polydiscBergmanMonomialInner`. -/
theorem polydiscBergmanMonomialInner_def {ι : Type*} [Fintype ι] (rad : ι → ℝ)
    (α β : ι → ℕ) :
    polydiscBergmanMonomialInner rad α β =
      ∏ i : ι, discBergmanMonomialInner (rad i) (α i) (β i) :=
  rfl

/-- **Exact Multi-Index Polydisc Bergman Monomial Orthogonality**:
`polydiscBergmanMonomialInner rad α β = if α = β then bergmanMonomialWeight rad 1 α else 0`. -/
theorem polydiscBergmanMonomialInner_eq {ι : Type*} [Fintype ι] (rad : ι → ℝ)
    (α β : ι → ℕ) :
    polydiscBergmanMonomialInner rad α β =
      if α = β then (bergmanMonomialWeight rad (fun _ ↦ 1) α : ℂ) else 0 := by
  classical
  rw [polydiscBergmanMonomialInner_def]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [↓reduceIte, discBergmanMonomialInner_eq, bergmanMonomialWeight_def,
      Complex.ofReal_prod]
  · simp only [hαβ, ↓reduceIte]
    have hne : ∃ i : ι, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact hαβ (funext hall)
    rcases hne with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [discBergmanMonomialInner_eq, hi, ↓reduceIte]

/-- Analytic $L^2$ Bergman pairing of two truncated holomorphic jets on the polydisc `Δ(rad)`,
expanded bilinearly against `polydiscBergmanMonomialInner`. -/
@[expose] def polydiscBergmanL2Pair {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) : ℂ :=
  ∑ α ∈ jetIndexSet ι K, ∑ β ∈ jetIndexSet ι K,
    c₁ α * star (c₂ β) * polydiscBergmanMonomialInner rad α β

/-- Definitional unfolding of `polydiscBergmanL2Pair`. -/
theorem polydiscBergmanL2Pair_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    polydiscBergmanL2Pair K rad c₁ c₂ =
      ∑ α ∈ jetIndexSet ι K, ∑ β ∈ jetIndexSet ι K,
        c₁ α * star (c₂ β) * polydiscBergmanMonomialInner rad α β :=
  rfl

/-- **Polydisc Bergman Parseval Identity**: by exact monomial orthogonality, the analytic $L^2$
polydisc Bergman pairing of truncated jets equals `serreTateJetInner` with unit Bergman weights
`w ≡ 1`. -/
theorem polydiscBergmanL2Pair_eq_serreTateJetInner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (rad : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    polydiscBergmanL2Pair K rad c₁ c₂ = serreTateJetInner K rad (fun _ ↦ 1) c₁ c₂ := by
  rw [polydiscBergmanL2Pair_def, serreTateJetInner_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.sum_eq_single α]
  · simp only [polydiscBergmanMonomialInner_eq, ↓reduceIte]
    ring
  · intro β _ hβα
    simp only [polydiscBergmanMonomialInner_eq, Ne.symm hβα, ↓reduceIte, mul_zero]
  · intro hna
    exact absurd hα hna

/-- **Diagonal Parseval Norm Identity**: the $L^2$ Bergman squared norm on `Δ(rad)` coincides
identically with `serreTateJetNormSq K rad (fun _ ↦ 1) c`. -/
theorem polydiscBergmanL2NormSq_eq_serreTateJetNormSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (rad : ι → ℝ) (c : (ι → ℕ) → ℂ) :
    polydiscBergmanL2Pair K rad c c = (serreTateJetNormSq K rad (fun _ ↦ 1) c : ℂ) := by
  rw [polydiscBergmanL2Pair_eq_serreTateJetInner, serreTateJetInner_self_eq_normSq]

/-- Polydisc Shilov-torus Hardy $L^2$ pairing of truncated holomorphic jets on `∏_i {|z_i| = r_i}`.
-/
@[expose] def polydiscHardyPair {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) : ℂ :=
  ∑ α ∈ jetIndexSet ι K, ∑ β ∈ jetIndexSet ι K,
    c₁ α * star (c₂ β) * ∏ i : ι, circleMonomialPair (rad i) (α i) (β i)

/-- Definitional unfolding of `polydiscHardyPair`. -/
theorem polydiscHardyPair_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    polydiscHardyPair K rad c₁ c₂ =
      ∑ α ∈ jetIndexSet ι K, ∑ β ∈ jetIndexSet ι K,
        c₁ α * star (c₂ β) * ∏ i : ι, circleMonomialPair (rad i) (α i) (β i) :=
  rfl

/-- **Shilov-Torus Hardy Parseval Identity**: exact diagonalization of `polydiscHardyPair` against
`hardyMonomialWeight`. -/
theorem polydiscHardyPair_eq_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad : ι → ℝ) (c₁ c₂ : (ι → ℕ) → ℂ) :
    polydiscHardyPair K rad c₁ c₂ =
      ∑ α ∈ jetIndexSet ι K, (hardyMonomialWeight rad α : ℂ) * c₁ α * star (c₂ α) := by
  rw [polydiscHardyPair_def]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.sum_eq_single α]
  · have hdiag : ∏ i : ι, circleMonomialPair (rad i) (α i) (α i) =
        (hardyMonomialWeight rad α : ℂ) := by
      simp only [circleMonomialPair_eq, ↓reduceIte, hardyMonomialWeight_def, Complex.ofReal_prod]
    rw [hdiag]
    ring
  · intro β _ hβα
    have hne : ∃ i : ι, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact hβα (funext hall).symm
    rcases hne with ⟨i, hi⟩
    have h0 : ∏ j : ι, circleMonomialPair (rad j) (α j) (β j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [circleMonomialPair_eq, hi, ↓reduceIte])
    rw [h0, mul_zero]
  · intro hna
    exact absurd hα hna

/-- **Bergman-vs-Hardy Monomial Weight Sandwich** on `J^(<K)` (`1 ≤ K`): for every
`α ∈ jetIndexSet ι K` and nonnegative radii `rad`,
`((∏ i, rad i ^ 2) / K ^ |ι|) * hardyMonomialWeight rad α ≤ bergmanMonomialWeight rad 1 α ≤
(∏ i, rad i ^ 2) * hardyMonomialWeight rad α`. -/
theorem bergman_vs_hardy_weight_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : 1 ≤ K) {rad : ι → ℝ} (hrad : ∀ i, 0 ≤ rad i) {α : ι → ℕ}
    (hα : α ∈ jetIndexSet ι K) :
    ((∏ i : ι, rad i ^ 2) / (K : ℝ) ^ Fintype.card ι) * hardyMonomialWeight rad α ≤
        bergmanMonomialWeight rad (fun _ ↦ 1) α ∧
      bergmanMonomialWeight rad (fun _ ↦ 1) α ≤
        (∏ i : ι, rad i ^ 2) * hardyMonomialWeight rad α := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdeg : ∀ i : ι, α i + 1 ≤ K := fun i ↦ by
    have hlt := mem_jetIndexSet_iff.mp hα
    have hle := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  rw [bergmanMonomialWeight_def, hardyMonomialWeight_def]
  have hprod_mul : (∏ i : ι, rad i ^ 2) * (∏ i : ι, rad i ^ (2 * α i)) =
      ∏ i : ι, rad i ^ (2 * α i + 2) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]
  refine ⟨?_, ?_⟩
  · have hdiv_eq :
        ((∏ i : ι, rad i ^ 2) / (K : ℝ) ^ Fintype.card ι) * (∏ i : ι, rad i ^ (2 * α i)) =
          ∏ i : ι, rad i ^ (2 * α i + 2) / (K : ℝ) := by
      rw [div_mul_eq_mul_div, hprod_mul, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ]
    rw [hdiv_eq]
    exact prod_le_prod_nonneg
      (fun i _ ↦ div_nonneg (pow_nonneg (hrad i) _) hK_pos.le)
      (fun i _ ↦ div_le_div_of_nonneg_left (pow_nonneg (hrad i) _) (by positivity)
        (by exact_mod_cast hdeg i))
  · rw [hprod_mul]
    exact prod_le_prod_nonneg
      (fun i _ ↦ div_nonneg (pow_nonneg (hrad i) _) (by positivity))
      (fun i _ ↦ div_le_self (pow_nonneg (hrad i) _)
        (by linarith [Nat.cast_nonneg (α := ℝ) (α i)]))

/-- Diagonal Bergman reproducing kernel `K_{Δ(rad)}(z, z) = ∏_i rad(i)^2 / (rad(i)^2 - ‖z_i‖^2)^2`
on the open polydisc `Δ(rad)`. -/
@[expose] def bergmanKernelDiag {ι : Type*} [Fintype ι] (rad : ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∏ i : ι, rad i ^ 2 / (rad i ^ 2 - ‖z i‖ ^ 2) ^ 2

/-- Definitional unfolding of `bergmanKernelDiag`. -/
theorem bergmanKernelDiag_def {ι : Type*} [Fintype ι] (rad : ι → ℝ) (z : ι → ℂ) :
    bergmanKernelDiag rad z = ∏ i : ι, rad i ^ 2 / (rad i ^ 2 - ‖z i‖ ^ 2) ^ 2 :=
  rfl

private theorem sum_range_succ_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    ∑ n ∈ Finset.range K, ((n : ℝ) + 1) * x ^ n ≤ 1 / (1 - x) ^ 2 := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have htele : (1 - x) ^ 2 * (∑ n ∈ Finset.range K, ((n : ℝ) + 1) * x ^ n) =
      1 - ((K : ℝ) + 1) * x ^ K + (K : ℝ) * x ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hle1 : 1 - ((K : ℝ) + 1) * x ^ K + (K : ℝ) * x ^ (K + 1) ≤ 1 := by
    have hfac : ((K : ℝ) + 1) * x ^ K - (K : ℝ) * x ^ (K + 1) =
        x ^ K * (1 + (K : ℝ) * (1 - x)) := by ring
    have hnn : 0 ≤ x ^ K * (1 + (K : ℝ) * (1 - x)) :=
      mul_nonneg (pow_nonneg hx0 K) (by nlinarith [Nat.cast_nonneg (α := ℝ) K])
    linarith
  rw [le_div_iff₀ (sq_pos_of_pos h1mx), mul_comm]
  linarith

/-- **Uniform Bergman Reproducing-Kernel Pointwise Bound**: for every `z` in the open polydisc
`‖z i‖ < rad i` and every truncated jet `c` of arbitrary order `K`,
`‖evalJet K c z‖^2 ≤ bergmanKernelDiag rad z * serreTateJetNormSq K rad 1 c`. -/
theorem norm_evalJet_sq_le_bergmanKernelDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    {rad : ι → ℝ} (hrad : ∀ i, 0 < rad i) {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < rad i)
    (c : (ι → ℕ) → ℂ) :
    ‖evalJet K c z‖ ^ 2 ≤ bergmanKernelDiag rad z * serreTateJetNormSq K rad (fun _ ↦ 1) c := by
  have htri : ‖evalJet K c z‖ ≤
      ∑ α ∈ jetIndexSet ι K,
        (‖polydiscMonomial α z‖ / Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α)) *
          (Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α) * ‖c α‖) := by
    rw [evalJet_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ ?_)
    have hsqpos : 0 < Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α) :=
      Real.sqrt_pos.mpr (bergmanMonomialWeight_pos hrad (fun _ ↦ zero_lt_one) α)
    rw [norm_mul]
    exact le_of_eq (by field_simp [hsqpos.ne'])
  have hsq_le : ‖evalJet K c z‖ ^ 2 ≤
      (∑ α ∈ jetIndexSet ι K,
        ‖polydiscMonomial α z‖ ^ 2 / bergmanMonomialWeight rad (fun _ ↦ 1) α) *
          serreTateJetNormSq K rad (fun _ ↦ 1) c := by
    have hcs := finset_sum_mul_sq_le_sq_mul_sq (jetIndexSet ι K)
      (fun α ↦ ‖polydiscMonomial α z‖ / Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α))
      (fun α ↦ Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α) * ‖c α‖)
    have hl : ∑ α ∈ jetIndexSet ι K,
        (‖polydiscMonomial α z‖ / Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α)) ^ 2 =
        ∑ α ∈ jetIndexSet ι K,
          ‖polydiscMonomial α z‖ ^ 2 / bergmanMonomialWeight rad (fun _ ↦ 1) α :=
      Finset.sum_congr rfl fun α _ ↦ by
        rw [div_pow, Real.sq_sqrt (bergmanMonomialWeight_pos hrad (fun _ ↦ zero_lt_one) α).le]
    have hr : ∑ α ∈ jetIndexSet ι K,
        (Real.sqrt (bergmanMonomialWeight rad (fun _ ↦ 1) α) * ‖c α‖) ^ 2 =
        serreTateJetNormSq K rad (fun _ ↦ 1) c := by
      rw [serreTateJetNormSq_def]
      exact Finset.sum_congr rfl fun α _ ↦ by
        rw [mul_pow, Real.sq_sqrt (bergmanMonomialWeight_pos hrad (fun _ ↦ zero_lt_one) α).le]
    rw [hl, hr] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hker : ∑ α ∈ jetIndexSet ι K,
      ‖polydiscMonomial α z‖ ^ 2 / bergmanMonomialWeight rad (fun _ ↦ 1) α ≤
      bergmanKernelDiag rad z := by
    have hterm_eq : ∀ α : ι → ℕ,
        ‖polydiscMonomial α z‖ ^ 2 / bergmanMonomialWeight rad (fun _ ↦ 1) α =
          ∏ i : ι, (rad i ^ 2)⁻¹ * (((α i : ℝ) + 1) * (‖z i‖ ^ 2 / rad i ^ 2) ^ α i) := fun α ↦ by
      rw [norm_polydiscMonomial, bergmanMonomialWeight_def, ← Finset.prod_pow,
        ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [pow_add, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (α i) 2]
      field_simp [(hrad i).ne']
    have hsum_le : ∑ α ∈ jetIndexSet ι K,
        ‖polydiscMonomial α z‖ ^ 2 / bergmanMonomialWeight rad (fun _ ↦ 1) α ≤
        ∑ α ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range K),
          ∏ i : ι, (rad i ^ 2)⁻¹ * (((α i : ℝ) + 1) * (‖z i‖ ^ 2 / rad i ^ 2) ^ α i) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun α _ _ ↦
        div_nonneg (sq_nonneg _) (bergmanMonomialWeight_pos hrad (fun _ ↦ zero_lt_one) α).le).trans
        (le_of_eq (Finset.sum_congr rfl fun α _ ↦ hterm_eq α))
    refine hsum_le.trans ?_
    rw [sum_piFinset_range_prod K
      (fun i n ↦ (rad i ^ 2)⁻¹ * (((n : ℝ) + 1) * (‖z i‖ ^ 2 / rad i ^ 2) ^ n)),
      bergmanKernelDiag_def]
    refine prod_le_prod_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    have hx1 : ‖z i‖ ^ 2 / rad i ^ 2 < 1 :=
      (div_lt_one (sq_pos_of_pos (hrad i))).mpr
        (pow_lt_pow_left₀ (hz i) (norm_nonneg _) two_ne_zero)
    have hmul := mul_le_mul_of_nonneg_left (sum_range_succ_mul_pow_le (by positivity) hx1 K)
      (inv_nonneg.mpr (sq_nonneg (rad i)))
    have hden : rad i ^ 2 - ‖z i‖ ^ 2 ≠ 0 := by
      nlinarith [pow_lt_pow_left₀ (hz i) (norm_nonneg _) two_ne_zero]
    have hrhs : (rad i ^ 2)⁻¹ * (1 / (1 - ‖z i‖ ^ 2 / rad i ^ 2) ^ 2) =
        rad i ^ 2 / (rad i ^ 2 - ‖z i‖ ^ 2) ^ 2 := by field_simp [(hrad i).ne', hden]
    linarith
  exact hsq_le.trans (mul_le_mul_of_nonneg_right hker
    (serreTateJetNormSq_nonneg K (fun i ↦ (hrad i).le) (fun _ ↦ zero_lt_one) c))

end MonomialOrthogonalityAndParseval

/-! ### Section 3: Kähler Curvature, Curvature Scale Bounds, and Stirling Jet Comparison -/

section CurvatureScaleAndStirling

/-- Poincaré–Bergman Hermitian metric factor `g(r) = 1 / (1 - r^2)^2` on the open unit disc
`|z| < 1`. -/
@[expose] def bergmanMetricFactor (r : ℝ) : ℝ :=
  1 / (1 - r ^ 2) ^ 2

/-- Definitional unfolding of `bergmanMetricFactor`. -/
theorem bergmanMetricFactor_def (r : ℝ) :
    bergmanMetricFactor r = 1 / (1 - r ^ 2) ^ 2 :=
  rfl

/-- Origin normalization `bergmanMetricFactor 0 = 1`. -/
@[scoped simp]
theorem bergmanMetricFactor_zero : bergmanMetricFactor 0 = 1 := by
  rw [bergmanMetricFactor_def]
  norm_num

/-- Positivity and lower bound `1 ≤ bergmanMetricFactor r` on `[0, 1)`. -/
theorem one_le_bergmanMetricFactor {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 ≤ bergmanMetricFactor r := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have hsq : (1 - r ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
  rw [bergmanMetricFactor_def, one_le_div (sq_pos_of_pos h1)]
  exact hsq

/-- Bergman Kähler potential `φ(r) = -log(1 - r^2)` on the open unit disc `|z| < 1`. -/
@[expose] def bergmanKahlerPotential (r : ℝ) : ℝ :=
  -Real.log (1 - r ^ 2)

/-- Definitional unfolding of `bergmanKahlerPotential`. -/
theorem bergmanKahlerPotential_def (r : ℝ) :
    bergmanKahlerPotential r = -Real.log (1 - r ^ 2) :=
  rfl

/-- Exact bridge between `bergmanKahlerPotential` and `BergmanCauchyPair.bergmanLogWeight`:
`bergmanLogWeight r = 1 + bergmanKahlerPotential r`. -/
theorem bergmanLogWeight_eq_one_add_kahler (r : ℝ) :
    bergmanLogWeight r = 1 + bergmanKahlerPotential r := by
  rw [bergmanLogWeight_def, bergmanKahlerPotential_def]
  ring

/-- **Analytic Kähler Metric Relation**: on `t < 1`, the second radial derivative of the
Kähler potential `t ↦ -log(1 - t)` equals `(1 - t)⁻²`, matching `bergmanMetricFactor r` at
`t = r^2`. -/
theorem hasDerivAt_bergmanKahler_and_metric {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 / (1 - t)) t ∧
      HasDerivAt (fun s : ℝ ↦ 1 / (1 - s)) (1 / (1 - t) ^ 2) t := by
  have h1mt : 1 - t ≠ 0 := by linarith
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t := by
    simpa [div_eq_mul_inv] using hsub.log h1mt
  refine ⟨?_, ?_⟩
  · have hneg := (hasDerivAt_neg (Real.log (1 - t))).comp t hlog
    have hval : -1 * ((-1) / (1 - t)) = 1 / (1 - t) := by ring
    simpa [Function.comp_def, hval] using hneg
  · have hinv := hsub.fun_inv h1mt
    have hfun : (fun s : ℝ ↦ (1 - s)⁻¹) = fun s : ℝ ↦ 1 / (1 - s) :=
      funext fun s ↦ (one_div (1 - s)).symm
    rw [hfun] at hinv
    simpa [neg_neg] using hinv

/-- **Constant Holomorphic Sectional / Gaussian Curvature `-4` of the Poincaré–Bergman Metric**:
for `g(t) = (1 - t)⁻²` (`t = |z|^2 < 1`), the radial Kähler Laplacian
`∂_t (t · ∂_t log g(t))` equals `2 * g(t)`, so the Gaussian curvature
`-2 · (∂_t (t · ∂_t log g(t))) / g(t)` is identically `-4`. -/
theorem bergman_constant_curvature_neg_four {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 / (1 - s) ^ 2)) (2 / (1 - t)) t ∧
      HasDerivAt (fun s : ℝ ↦ s * (2 / (1 - s))) (2 * (1 / (1 - t) ^ 2)) t ∧
      -2 * (2 * (1 / (1 - t) ^ 2)) / (1 / (1 - t) ^ 2) = -4 := by
  have h1mt : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
  have hsq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ 1 * (-1)) t :=
    hsub.fun_pow 2
  have hinv := hsq.fun_inv (pow_ne_zero 2 h1mt)
  have hfun : (fun s : ℝ ↦ ((1 - s) ^ 2)⁻¹) = fun s : ℝ ↦ 1 / (1 - s) ^ 2 :=
    funext fun s ↦ (one_div _).symm
  rw [hfun] at hinv
  have hlog := hinv.log (one_div_ne_zero (pow_ne_zero 2 h1mt))
  have hd1 : -(2 * (1 - t) ^ 1 * (-1)) / ((1 - t) ^ 2) ^ 2 / (1 / (1 - t) ^ 2) =
      2 / (1 - t) := by
    field_simp [h1mt]
  rw [hd1] at hlog
  have h2div : HasDerivAt (fun s : ℝ ↦ 2 / (1 - s)) (2 / (1 - t) ^ 2) t := by
    have h := (hasDerivAt_bergmanKahler_and_metric ht).2.const_mul (2 : ℝ)
    have hfun2 : (fun s : ℝ ↦ (2 : ℝ) * (1 / (1 - s))) = fun s : ℝ ↦ 2 / (1 - s) :=
      funext fun s ↦ by ring
    rw [hfun2, mul_one_div] at h
    exact h
  have hprod := (hasDerivAt_id' t).fun_mul h2div
  have hd2 : 1 * (2 / (1 - t)) + t * (2 / (1 - t) ^ 2) = 2 * (1 / (1 - t) ^ 2) := by
    field_simp [h1mt]
    ring
  rw [hd2] at hprod
  exact ⟨hlog, hprod, by field_simp [h1mt]; ring⟩

/-- Polydisc Serre–Tate curvature scale over a finite mode set `Φ : Finset ι` with tensor rank
`R_ten`, jet truncation order `K_ord`, cutoff profile `ν : ι → ℕ`, and open-polydisc radii
`rad : ι → ℝ`. Coincides identically with `BergmanCauchyPair.polydiscShiftedRate`. -/
@[expose] def serreTateCurvatureScale {ι : Type*} (Φ : Finset ι) (R_ten K_ord : ℕ)
    (ν : ι → ℕ) (rad : ι → ℝ) : ℝ :=
  (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
      (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
        bergmanLogWeight (rad σ) +
    (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
      ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ))

/-- Definitional unfolding of `serreTateCurvatureScale`. -/
theorem serreTateCurvatureScale_def {ι : Type*} (Φ : Finset ι) (R_ten K_ord : ℕ)
    (ν : ι → ℕ) (rad : ι → ℝ) :
    serreTateCurvatureScale Φ R_ten K_ord ν rad =
      (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
          (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
            bergmanLogWeight (rad σ) +
        (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
          ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ)) :=
  rfl

/-- Exact definitional identification of `serreTateCurvatureScale` with
`BergmanCauchyPair.polydiscShiftedRate`. -/
theorem serreTateCurvatureScale_eq_polydiscShiftedRate {ι : Type*} (Φ : Finset ι)
    (R_ten K_ord : ℕ) (ν : ι → ℕ) (rad : ι → ℝ) :
    serreTateCurvatureScale Φ R_ten K_ord ν rad =
      polydiscShiftedRate Φ R_ten K_ord ν rad :=
  rfl

private lemma avg_ge_of_pointwise {ι : Type*} {Φ : Finset ι} (hΦ : Φ.Nonempty) {c : ℝ}
    {f : ι → ℝ} (h : ∀ σ ∈ Φ, c ≤ f σ) : c ≤ (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, f σ := by
  have hpos : (0 : ℝ) < (Φ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΦ)
  have hsum : ∑ _σ ∈ Φ, c ≤ ∑ σ ∈ Φ, f σ := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
  rwa [inv_mul_cancel_left₀ hpos.ne'] at hm

private lemma avg_le_of_pointwise {ι : Type*} {Φ : Finset ι} (hΦ : Φ.Nonempty) {c : ℝ}
    {f : ι → ℝ} (h : ∀ σ ∈ Φ, f σ ≤ c) : (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ, f σ ≤ c := by
  have hpos : (0 : ℝ) < (Φ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΦ)
  have hsum : ∑ σ ∈ Φ, f σ ≤ ∑ _σ ∈ Φ, c := Finset.sum_le_sum h
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hm := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)
  rwa [inv_mul_cancel_left₀ hpos.ne'] at hm

private lemma bergmanLogWeight_mono_disc {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (hr₂ : r₂ < 1) : bergmanLogWeight r₁ ≤ bergmanLogWeight r₂ := by
  rw [bergmanLogWeight_def, bergmanLogWeight_def]
  have hlog := Real.log_le_log (by nlinarith : 0 < 1 - r₂ ^ 2)
    (by nlinarith : 1 - r₂ ^ 2 ≤ 1 - r₁ ^ 2)
  linarith

/-- **Two-Sided Polydisc Curvature-Scale Sandwich**: for nonempty `Φ`, `1 ≤ R_ten ≤ K_ord`,
cutoffs `1 ≤ ν σ ≤ ν_max`, and radii `0 ≤ rad σ ≤ r_max < 1`, `serreTateCurvatureScale` satisfies
both the sharp logarithmic + reciprocal-root lower bound and the explicit compact-polydisc upper
bound, while dominating the geometric-mean Bergman–Cauchy pairing average. -/
theorem serreTateCurvatureScale_sandwich {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord ν_max : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : ι → ℕ} (hν_lo : ∀ σ ∈ Φ, 1 ≤ ν σ) (hν_hi : ∀ σ ∈ Φ, ν σ ≤ ν_max)
    {rad : ι → ℝ} {r_max : ℝ} (hrmax : r_max < 1)
    (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ ≤ r_max) :
    (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ) +
        ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight r_max) ≤
      serreTateCurvatureScale Φ R_ten K_ord ν rad ∧
    serreTateCurvatureScale Φ R_ten K_ord ν rad ≤
      (((ν_max : ℝ) / (R_ten : ℝ)) + (K_ord : ℝ) / (R_ten : ℝ)) * bergmanLogWeight r_max +
        (K_ord : ℝ) / (R_ten : ℝ) ∧
    (Φ.card : ℝ)⁻¹ * ∑ σ ∈ Φ,
        ((K_ord : ℝ) / (R_ten : ℝ)) * Real.sqrt (1 - (rad σ) ^ 2) ≤
      serreTateCurvatureScale Φ R_ten K_ord ν rad := by
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hK_ge1 : (1 : ℝ) ≤ (K_ord : ℝ) := Nat.one_le_cast.mpr (hR.trans hRK)
  have hrad_lt : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ rad σ < 1 :=
    fun σ hσ ↦ ⟨(hrad σ hσ).1, lt_of_le_of_lt (hrad σ hσ).2 hrmax⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [serreTateCurvatureScale_def]
    refine add_le_add (avg_ge_of_pointwise hΦ fun σ hσ ↦ ?_) (avg_ge_of_pointwise hΦ fun σ hσ ↦ ?_)
    · obtain ⟨hr0, hr1⟩ := hrad_lt σ hσ
      have hsc : 1 + Real.log (K_ord : ℝ) ≤
          (1 + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) * bergmanLogWeight (rad σ) :=
        one_add_log_le_mul_bergmanLogPotential (rad σ) (K_ord : ℝ) hr0 hr1 hK_ge1
      have hbw_nn : 0 ≤ bergmanLogWeight (rad σ) := by linarith [one_le_bergmanLogWeight hr0 hr1]
      have hν1 : (1 : ℝ) / (R_ten : ℝ) ≤ (ν σ : ℝ) / (R_ten : ℝ) :=
        div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (hν_lo σ hσ)) hR_pos.le
      have hcoef : (1 + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) / (R_ten : ℝ) ≤
          (ν σ : ℝ) / (R_ten : ℝ) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ)) := by
        rw [add_div, mul_div_assoc]; linarith
      calc (1 + Real.log (K_ord : ℝ)) / (R_ten : ℝ)
          ≤ ((1 + (1 - (rad σ) ^ 2) * (K_ord : ℝ)) / (R_ten : ℝ)) * bergmanLogWeight (rad σ) := by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsc hR_pos.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hbw_nn
    · have hbw_pos : 0 < bergmanLogWeight (rad σ) := by
        linarith [one_le_bergmanLogWeight (hrad_lt σ hσ).1 (hrad_lt σ hσ).2]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hbw_pos)
        (Real.sqrt_le_sqrt (bergmanLogWeight_mono_disc (hrad σ hσ).1 (hrad σ hσ).2 hrmax))
  · rw [serreTateCurvatureScale_def]
    refine add_le_add (avg_le_of_pointwise hΦ fun σ hσ ↦ ?_) (avg_le_of_pointwise hΦ fun σ hσ ↦ ?_)
    · obtain ⟨hr0, hrle⟩ := hrad σ hσ
      have hbw_nn : 0 ≤ bergmanLogWeight (rad σ) := by
        linarith [one_le_bergmanLogWeight hr0 (lt_of_le_of_lt hrle hrmax)]
      have hνm := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hν_hi σ hσ)) hR_pos.le
      have hKnn : 0 ≤ (K_ord : ℝ) / (R_ten : ℝ) := by positivity
      exact mul_le_mul (by nlinarith [sq_nonneg (rad σ)])
        (bergmanLogWeight_mono_disc hr0 hrle hrmax) hbw_nn (by positivity)
    · have hsq1 : 1 ≤ Real.sqrt (bergmanLogWeight (rad σ)) := by
        simpa using Real.sqrt_le_sqrt (one_le_bergmanLogWeight (hrad_lt σ hσ).1 (hrad_lt σ hσ).2)
      exact div_le_self (by positivity) hsq1
  · have hpair := polydisc_bergman_cauchy_pair_le Φ hΦ hR hRK ν hν_lo rad hrad_lt
    have hrb := polydisc_bergman_cauchy_rate_bounds Φ hΦ hR hRK ν hν_lo rad hrad_lt
    have hRc_le_Bs : polydiscRegularizedRate Φ R_ten K_ord ν rad ≤
        polydiscShiftedRate Φ R_ten K_ord ν rad := hrb.2.1
    have hRc_nn : 0 ≤ polydiscRegularizedRate Φ R_ten K_ord ν rad :=
      le_trans (one_div_pos.mpr hR_pos).le hrb.1
    have hBs_nn : 0 ≤ polydiscShiftedRate Φ R_ten K_ord ν rad := hRc_nn.trans hRc_le_Bs
    rw [serreTateCurvatureScale_eq_polydiscShiftedRate]
    exact hpair.trans ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hRc_le_Bs hBs_nn)).trans_eq
      (Real.sqrt_mul_self hBs_nn))

/-- **Compact `r² ≤ 3/4` Interior Polydisc Curvature Lower Bound**: on the canonical compact
concentric polydisc `(rad σ)^2 ≤ 3 / 4` with `1 ≤ R_ten ≤ K_ord`,
`1 / 4 + (K_ord / R_ten) / √(1 + log 4) ≤ serreTateCurvatureScale`. -/
theorem serreTateCurvatureScale_compact_three_fourths {ι : Type*} (Φ : Finset ι) (hΦ : Φ.Nonempty)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord) (ν : ι → ℕ)
    {rad : ι → ℝ} (hrad : ∀ σ ∈ Φ, 0 ≤ rad σ ∧ (rad σ) ^ 2 ≤ 3 / 4) :
    (1 / 4 : ℝ) + ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (1 + Real.log 4) ≤
      serreTateCurvatureScale Φ R_ten K_ord ν rad := by
  have hA1 : (1 : ℝ) ≤ (K_ord : ℝ) / (R_ten : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hR)).mpr (Nat.cast_le.mpr hRK)
  rw [serreTateCurvatureScale_def]
  refine add_le_add (avg_ge_of_pointwise hΦ fun σ hσ ↦ ?_) (avg_ge_of_pointwise hΦ fun σ hσ ↦ ?_)
  · obtain ⟨hr0, hrsq⟩ := hrad σ hσ
    have hbw1 : 1 ≤ bergmanLogWeight (rad σ) := one_le_bergmanLogWeight hr0 (by nlinarith)
    have hν_nn : 0 ≤ (ν σ : ℝ) / (R_ten : ℝ) := by positivity
    have hcoef : (1 / 4 : ℝ) ≤ (ν σ : ℝ) / (R_ten : ℝ) +
        (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ)) := by nlinarith
    nlinarith
  · obtain ⟨hr0, hrsq⟩ := hrad σ hσ
    have hbw_pos : 0 < bergmanLogWeight (rad σ) := by
      linarith [one_le_bergmanLogWeight hr0 (by nlinarith)]
    have hbw_le : bergmanLogWeight (rad σ) ≤ 1 + Real.log 4 := by
      rw [bergmanLogWeight_def]
      have hlog_le := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4)
        (by linarith : (1 / 4 : ℝ) ≤ 1 - (rad σ) ^ 2)
      rw [one_div, Real.log_inv] at hlog_le
      linarith
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hbw_pos)
      (Real.sqrt_le_sqrt hbw_le)

/-- **Multi-Index Stirling Factorial Comparison** (bridging `HarmonicStirlingRem`): for every
multi-index `α : ι → ℕ`, the logarithmic multi-factorial `log(α!)` satisfies the exact two-sided
Stirling sandwich
`∑ i, (α(i) log α(i) - α(i)) ≤ log(α!) ≤ ∑ i, (α(i) log α(i) - α(i) + 2 (1 + log(1 + α(i))))`. -/
theorem log_multiFactorial_stirling_bounds {ι : Type*} [Fintype ι] (α : ι → ℕ) :
    (∑ i : ι, ((α i : ℝ) * Real.log (α i : ℝ) - (α i : ℝ))) ≤
        Real.log (multiFactorial α : ℝ) ∧
      Real.log (multiFactorial α : ℝ) ≤
        ∑ i : ι, (((α i : ℝ) * Real.log (α i : ℝ) - (α i : ℝ)) +
          2 * (1 + Real.log (1 + (α i : ℝ)))) := by
  have hlog : Real.log (multiFactorial α : ℝ) = ∑ i : ι, Real.log ((α i).factorial : ℝ) := by
    rw [multiFactorial_def, Nat.cast_prod,
      Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α i))]
  rw [hlog]
  refine ⟨Finset.sum_le_sum fun i _ ↦ factorial_log_ge (α i), Finset.sum_le_sum fun i _ ↦ ?_⟩
  rcases eq_or_ne (α i) 0 with h0 | hne
  · rw [h0]
    norm_num
  · linarith [factorial_log_le (Nat.one_le_iff_ne_zero.mpr hne)]

end CurvatureScaleAndStirling

/-! ### Section 4: Metric Change-of-Variables under CM Reflex, Unitary Torus, and Möbius Actions -/

section ChangeOfVariables

/-- Diagonal unitary-torus / scaling action on jet coefficients induced by coordinate scaling
`z_i ↦ λ_i z_i`: `(diagScaleJet λ c)(α) = (∏ i, λ_i^(α_i)) · c(α)`. -/
@[expose] def diagScaleJet {ι : Type*} [Fintype ι] (lam : ι → ℂ) (c : (ι → ℕ) → ℂ) :
    (ι → ℕ) → ℂ :=
  fun α ↦ (∏ i : ι, lam i ^ α i) * c α

/-- Definitional unfolding of `diagScaleJet`. -/
theorem diagScaleJet_apply {ι : Type*} [Fintype ι] (lam : ι → ℂ) (c : (ι → ℕ) → ℂ)
    (α : ι → ℕ) :
    diagScaleJet lam c α = (∏ i : ι, lam i ^ α i) * c α :=
  rfl

/-- Coordinate equivariance of `evalJet` under `diagScaleJet`:
`evalJet K (diagScaleJet lam c) z = evalJet K c (fun i ↦ lam i * z i)`. -/
theorem evalJet_diagScaleJet {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (lam : ι → ℂ) (c : (ι → ℕ) → ℂ) (z : ι → ℂ) :
    evalJet K (diagScaleJet lam c) z = evalJet K c (fun i ↦ lam i * z i) := by
  rw [evalJet_def, evalJet_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [diagScaleJet_apply, polydiscMonomial_def, polydiscMonomial_def]
  have hprod : ∏ i : ι, (lam i * z i) ^ α i = (∏ i : ι, lam i ^ α i) * ∏ i : ι, z i ^ α i := by
    simp_rw [mul_pow]
    exact Finset.prod_mul_distrib
  rw [hprod]
  ring

/-- **Exact Unitary Torus Isometry of `serreTateJetInner`**: any diagonal reflex phase
`u : ι → ℂ` with `‖u i‖ = 1` acts as an exact Hermitian isometry on `J^(<K)`. -/
theorem serreTateJetInner_torus_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (c₁ c₂ : (ι → ℕ) → ℂ) :
    serreTateJetInner K rad w (diagScaleJet u c₁) (diagScaleJet u c₂) =
      serreTateJetInner K rad w c₁ c₂ := by
  rw [serreTateJetInner_def, serreTateJetInner_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [diagScaleJet_apply, diagScaleJet_apply, star_mul]
  have hunit : (∏ i : ι, u i ^ α i) * star (∏ i : ι, u i ^ α i) = 1 := by
    rw [star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [star_pow, ← mul_pow, mul_star_eq_norm_sq, hu i, one_pow, Complex.ofReal_one, one_pow]
  calc (bergmanMonomialWeight rad w α : ℂ) * ((∏ i : ι, u i ^ α i) * c₁ α) *
        (star (c₂ α) * star (∏ i : ι, u i ^ α i))
      = ((∏ i : ι, u i ^ α i) * star (∏ i : ι, u i ^ α i)) *
          ((bergmanMonomialWeight rad w α : ℂ) * c₁ α * star (c₂ α)) := by ring
    _ = (bergmanMonomialWeight rad w α : ℂ) * c₁ α * star (c₂ α) := by rw [hunit, one_mul]

/-- **Exact Unitary Torus Isometry of `serreTateJetNormSq`**. -/
theorem serreTateJetNormSq_torus_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) {u : ι → ℂ} (hu : ∀ i, ‖u i‖ = 1) (c : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K rad w (diagScaleJet u c) = serreTateJetNormSq K rad w c := by
  have h := serreTateJetInner_torus_isometry K rad w hu c c
  rw [serreTateJetInner_self_eq_normSq, serreTateJetInner_self_eq_normSq] at h
  exact Complex.ofReal_injective h

/-- **Exact Radius-Transport Law under Diagonal Homothety**: scaling coordinates by `lam : ι → ℂ`
with `lam i ≠ 0` transports `serreTateJetNormSq` at radii `rad` to radii `i ↦ ‖lam i‖ * rad i`
with exact Jacobian prefactor `∏ i, (‖lam i‖ ^ 2)⁻¹`. -/
theorem serreTateJetNormSq_diagScale {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) {lam : ι → ℂ} (hlam : ∀ i, lam i ≠ 0) (c : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K rad w (diagScaleJet lam c) =
      (∏ i : ι, (‖lam i‖ ^ 2)⁻¹) * serreTateJetNormSq K (fun i ↦ ‖lam i‖ * rad i) w c := by
  rw [serreTateJetNormSq_def, serreTateJetNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [diagScaleJet_apply, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow,
    bergmanMonomialWeight_def, bergmanMonomialWeight_def]
  have hwt : (∏ i : ι, rad i ^ (2 * α i + 2) / ((α i : ℝ) + w i)) *
      (∏ i : ι, ‖lam i ^ α i‖ ^ 2) =
      (∏ i : ι, (‖lam i‖ ^ 2)⁻¹) *
        ∏ i : ι, (‖lam i‖ * rad i) ^ (2 * α i + 2) / ((α i : ℝ) + w i) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hne : ‖lam i‖ ≠ 0 := norm_ne_zero_iff.mpr (hlam i)
    rw [norm_pow, mul_pow, pow_add, pow_add ‖lam i‖, ← pow_mul, mul_comm (α i) 2]
    field_simp [hne]
  linear_combination ‖c α‖ ^ 2 * hwt

/-- **Sharp Bounded-Distortion Bounds under Diagonal Scaling**: if `0 < m ≤ 1 ≤ M` and
`m ≤ ‖lam i‖ ≤ M` for all coordinates `i`, then on `J^(<K)` (`1 ≤ K`),
`m^(2(K - 1)) ‖c‖² ≤ ‖diagScaleJet lam c‖² ≤ M^(2(K - 1)) ‖c‖²`. -/
theorem serreTateJetNormSq_diagScale_distortion {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : 1 ≤ K) {rad w : ι → ℝ} (hrad : ∀ i, 0 ≤ rad i) (hw : ∀ i, 0 < w i)
    {lam : ι → ℂ} {m M : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (h1M : 1 ≤ M)
    (hlam : ∀ i, m ≤ ‖lam i‖ ∧ ‖lam i‖ ≤ M) (c : (ι → ℕ) → ℂ) :
    m ^ (2 * (K - 1)) * serreTateJetNormSq K rad w c ≤
        serreTateJetNormSq K rad w (diagScaleJet lam c) ∧
      serreTateJetNormSq K rad w (diagScaleJet lam c) ≤
        M ^ (2 * (K - 1)) * serreTateJetNormSq K rad w c := by
  have hterm : ∀ α ∈ jetIndexSet ι K,
      m ^ (2 * (K - 1)) ≤ ‖∏ i : ι, lam i ^ α i‖ ^ 2 ∧
        ‖∏ i : ι, lam i ^ α i‖ ^ 2 ≤ M ^ (2 * (K - 1)) := fun α hα ↦ by
    have hdeg : ∑ i : ι, α i ≤ K - 1 := by
      have hlt := mem_jetIndexSet_iff.mp hα
      omega
    rw [norm_prod, ← Finset.prod_pow]
    have hlo : m ^ (2 * ∑ i : ι, α i) ≤ ∏ i : ι, ‖lam i ^ α i‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      exact prod_le_prod_nonneg (fun i _ ↦ pow_nonneg hm0.le _) fun i _ ↦ by
        rw [norm_pow, ← pow_mul, mul_comm (α i) 2]
        exact pow_le_pow_left₀ hm0.le (hlam i).1 _
    have hhi : ∏ i : ι, ‖lam i ^ α i‖ ^ 2 ≤ M ^ (2 * ∑ i : ι, α i) := by
      rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      exact prod_le_prod_nonneg (fun i _ ↦ sq_nonneg _) fun i _ ↦ by
        rw [norm_pow, ← pow_mul, mul_comm (α i) 2]
        exact pow_le_pow_left₀ (norm_nonneg _) (hlam i).2 _
    exact ⟨(pow_le_pow_of_le_one hm0.le hm1 (Nat.mul_le_mul_left 2 hdeg)).trans hlo,
      hhi.trans (pow_le_pow_right₀ h1M (Nat.mul_le_mul_left 2 hdeg))⟩
  rw [serreTateJetNormSq_def, serreTateJetNormSq_def, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun α hα ↦ ?_, Finset.sum_le_sum fun α hα ↦ ?_⟩
  · rw [diagScaleJet_apply, norm_mul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hterm α hα).1 (sq_nonneg _))
      (bergmanMonomialWeight_nonneg hrad hw α)
  · rw [diagScaleJet_apply, norm_mul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_right (hterm α hα).2
      (mul_nonneg (bergmanMonomialWeight_nonneg hrad hw α) (sq_nonneg _))

/-- Coordinate-permutation action on truncated jet coefficients induced by a permutation
`g : Equiv.Perm ι`: `(permJet g c)(α) = c (α ∘ g)`. -/
@[expose] def permJet {ι : Type*} (g : Equiv.Perm ι) (c : (ι → ℕ) → ℂ) : (ι → ℕ) → ℂ :=
  fun α ↦ c (α ∘ g)

/-- Definitional unfolding of `permJet`. -/
theorem permJet_apply {ι : Type*} (g : Equiv.Perm ι) (c : (ι → ℕ) → ℂ) (α : ι → ℕ) :
    permJet g c α = c (α ∘ g) :=
  rfl

/-- Multi-index degree invariance under coordinate permutations:
`α ∘ g ∈ jetIndexSet ι K ↔ α ∈ jetIndexSet ι K`. -/
theorem mem_jetIndexSet_comp_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (g : Equiv.Perm ι) (α : ι → ℕ) :
    α ∘ g ∈ jetIndexSet ι K ↔ α ∈ jetIndexSet ι K := by
  rw [mem_jetIndexSet_iff, mem_jetIndexSet_iff]
  simp only [Function.comp_apply, Equiv.sum_comp]

/-- Coordinate equivariance of `evalJet` under `permJet`:
`evalJet K (permJet g c) z = evalJet K c (z ∘ g)`. -/
theorem evalJet_permJet {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ) (g : Equiv.Perm ι)
    (c : (ι → ℕ) → ℂ) (z : ι → ℂ) :
    evalJet K (permJet g c) z = evalJet K c (z ∘ g) := by
  rw [evalJet_def, evalJet_def]
  refine Finset.sum_bij (fun α _ ↦ α ∘ g)
    (fun α hα ↦ (mem_jetIndexSet_comp_perm K g α).mpr hα)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (g.symm i))
    (fun β hβ ↦ ⟨β ∘ g.symm, (mem_jetIndexSet_comp_perm K g.symm β).mpr hβ,
      funext fun i ↦ by simp⟩)
    fun α _ ↦ ?_
  rw [permJet_apply, polydiscMonomial_def, polydiscMonomial_def]
  exact congrArg (c (α ∘ g) * ·) (Equiv.prod_comp g (fun i ↦ z i ^ α i)).symm

/-- **Exact Covariance of `serreTateJetInner` under Coordinate Permutations**:
`⟨permJet g c₁, permJet g c₂⟩_{rad, w} = ⟨c₁, c₂⟩_{rad ∘ g, w ∘ g}`. -/
theorem serreTateJetInner_permJet {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (rad w : ι → ℝ) (g : Equiv.Perm ι) (c₁ c₂ : (ι → ℕ) → ℂ) :
    serreTateJetInner K rad w (permJet g c₁) (permJet g c₂) =
      serreTateJetInner K (rad ∘ g) (w ∘ g) c₁ c₂ := by
  rw [serreTateJetInner_def, serreTateJetInner_def]
  refine Finset.sum_bij (fun α _ ↦ α ∘ g)
    (fun α hα ↦ (mem_jetIndexSet_comp_perm K g α).mpr hα)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (g.symm i))
    (fun β hβ ↦ ⟨β ∘ g.symm, (mem_jetIndexSet_comp_perm K g.symm β).mpr hβ,
      funext fun i ↦ by simp⟩)
    fun α _ ↦ ?_
  rw [permJet_apply, permJet_apply]
  have hwt : bergmanMonomialWeight rad w α =
      bergmanMonomialWeight (rad ∘ g) (w ∘ g) (α ∘ g) := by
    rw [bergmanMonomialWeight_def, bergmanMonomialWeight_def]
    exact (Equiv.prod_comp g (fun i ↦ rad i ^ (2 * α i + 2) / ((α i : ℝ) + w i))).symm
  rw [hwt]

/-- **Isometry of `serreTateJetNormSq` under Metric-Preserving Coordinate Permutations**. -/
theorem serreTateJetNormSq_permJet_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    {rad w : ι → ℝ} (g : Equiv.Perm ι) (hrad : rad ∘ g = rad) (hw : w ∘ g = w)
    (c : (ι → ℕ) → ℂ) :
    serreTateJetNormSq K rad w (permJet g c) = serreTateJetNormSq K rad w c := by
  have h := serreTateJetInner_permJet K rad w g c c
  rw [hrad, hw, serreTateJetInner_self_eq_normSq, serreTateJetInner_self_eq_normSq] at h
  exact Complex.ofReal_injective h

/-- Canonical left-translation permutation on the CM reflex subgroup `cmInflatedSubgroup ιK`
induced by an element `τ ∈ cmInflatedSubgroup ιK`. -/
@[expose] def cmReflexLeftPerm {K E : Type*} [Field K] [Field E] [Algebra ℚ K] [Algebra ℚ E]
    (ιK : K →ₐ[ℚ] E) (τ : cmInflatedSubgroup ιK) : Equiv.Perm (cmInflatedSubgroup ιK) :=
  Equiv.mulLeft τ

/-- **CM Reflex-Group Metric Isometry on Truncated Jet Spaces**: for any CM reflex element
`τ ∈ cmInflatedSubgroup ιK` and any `τ`-invariant radius and weight profiles on
`cmInflatedSubgroup ιK`, the induced reflex action `permJet (cmReflexLeftPerm ιK τ)` is an exact
Hermitian isometry of `serreTateJetInner` and `serreTateJetNormSq`. -/
theorem serreTateJetInner_cmReflex_isometry {K E : Type*} [Field K] [Field E] [NumberField E]
    [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) (K_ord : ℕ)
    (τ : cmInflatedSubgroup ιK)
    (rad w : cmInflatedSubgroup ιK → ℝ)
    (hrad : ∀ σ, rad (τ * σ) = rad σ) (hw : ∀ σ, w (τ * σ) = w σ)
    (c₁ c₂ : (cmInflatedSubgroup ιK → ℕ) → ℂ) :
    let _instFT : Fintype (cmInflatedSubgroup ιK) := Fintype.ofFinite _
    let _instDec : DecidableEq (cmInflatedSubgroup ιK) := Classical.decEq _
    serreTateJetInner K_ord rad w (permJet (cmReflexLeftPerm ιK τ) c₁)
        (permJet (cmReflexLeftPerm ιK τ) c₂) =
      serreTateJetInner K_ord rad w c₁ c₂ := by
  intro _instFT _instDec
  have h1 : rad ∘ cmReflexLeftPerm ιK τ = rad := funext fun σ ↦ hrad σ
  have h2 : w ∘ cmReflexLeftPerm ιK τ = w := funext fun σ ↦ hw σ
  rw [serreTateJetInner_permJet, h1, h2]

/-- **CM Reflex-Group Invariance of Polydisc Curvature Scale**: left translation by any
`τ ∈ cmInflatedSubgroup ιK` leaves `serreTateCurvatureScale` over `cmInflatedSubgroup ιK`
strictly invariant. -/
theorem serreTateCurvatureScale_cmReflex_invariant {K E : Type*} [Field K] [Field E]
    [NumberField E] [Algebra ℚ K] (ιK : K →ₐ[ℚ] E) {τ : E ≃ₐ[ℚ] E}
    (hτ : τ ∈ cmInflatedSubgroup ιK) (R_ten K_ord : ℕ)
    (ν : (E ≃ₐ[ℚ] E) → ℕ) (rad : (E ≃ₐ[ℚ] E) → ℝ) :
    let instFT : Fintype (E ≃ₐ[ℚ] E) := Fintype.ofFinite (E ≃ₐ[ℚ] E)
    let Φ := @Finset.filter (E ≃ₐ[ℚ] E) (· ∈ cmInflatedSubgroup ιK) (Classical.decPred _)
      (@Finset.univ (E ≃ₐ[ℚ] E) instFT)
    serreTateCurvatureScale Φ R_ten K_ord (fun σ ↦ ν (τ * σ)) (fun σ ↦ rad (τ * σ)) =
      serreTateCurvatureScale Φ R_ten K_ord ν rad := by
  intro instFT Φ
  have hbij : ∀ f : (E ≃ₐ[ℚ] E) → ℝ, ∑ σ ∈ Φ, f (τ * σ) = ∑ σ ∈ Φ, f σ := fun f ↦ by
    refine Finset.sum_bij (fun σ _ ↦ τ * σ)
      (fun σ hσ ↦ (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨@Finset.mem_univ _ instFT _,
          (cmInflatedSubgroup ιK).mul_mem hτ
            (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2)⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨τ⁻¹ * σ, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨@Finset.mem_univ _ instFT _,
          (cmInflatedSubgroup ιK).mul_mem ((cmInflatedSubgroup ιK).inv_mem hτ)
            (((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hσ).2)⟩,
        mul_inv_cancel_left τ σ⟩)
      (fun _ _ ↦ rfl)
  rw [serreTateCurvatureScale_def, serreTateCurvatureScale_def,
    hbij (fun σ ↦ (((ν σ : ℝ) / (R_ten : ℝ)) + (1 - (rad σ) ^ 2) * ((K_ord : ℝ) / (R_ten : ℝ))) *
      bergmanLogWeight (rad σ)),
    hbij (fun σ ↦ ((K_ord : ℝ) / (R_ten : ℝ)) / Real.sqrt (bergmanLogWeight (rad σ)))]

/-- Holomorphic unit-disc Möbius automorphism `φ_a(z) = (z - a) / (1 - conj(a) z)` representing a
Serre–Tate basepoint shift in `SU(1, 1)`. -/
@[expose] def discMobius (a z : ℂ) : ℂ :=
  (z - a) / (1 - star a * z)

/-- Definitional unfolding of `discMobius`. -/
theorem discMobius_def (a z : ℂ) :
    discMobius a z = (z - a) / (1 - star a * z) :=
  rfl

/-- **Exact Radial Complement Identity for `discMobius`**: whenever `1 - conj(a) z ≠ 0`,
`1 - ‖φ_a(z)‖^2 = (1 - ‖a‖^2) (1 - ‖z‖^2) / ‖1 - conj(a) z‖^2`. -/
theorem one_sub_norm_sq_discMobius {a z : ℂ} (hden : 1 - star a * z ≠ 0) :
    1 - ‖discMobius a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
  have hden_norm : ‖1 - star a * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  rw [discMobius_def, norm_div, div_pow]
  have hid : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    have hcx : (1 - star a * z) * star (1 - star a * z) - (z - a) * star (z - a) =
        (1 - a * star a) * (1 - z * star z) := by
      simp only [star_sub, star_one, star_mul, star_star]
      ring
    have hre := congrArg Complex.re hcx
    rw [Complex.sub_re, mul_star_re, mul_star_re, mul_star_eq_norm_sq a, mul_star_eq_norm_sq z]
      at hre
    have hprod : ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) * (1 - ((‖z‖ ^ 2 : ℝ) : ℂ))).re =
        (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      norm_cast
    exact hre.trans hprod
  rw [one_sub_div (pow_ne_zero 2 hden_norm), hid]

/-- **Complex Derivative of `discMobius`**: at any `z` with `1 - conj(a) z ≠ 0`,
`φ_a'(z) = (1 - ‖a‖^2) / (1 - conj(a) z)^2`. -/
theorem hasDerivAt_discMobius {a z : ℂ} (hden : 1 - star a * z ≠ 0) :
    HasDerivAt (discMobius a) (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hden' : HasDerivAt (fun w : ℂ ↦ 1 - star a * w) (-star a) z := by
    have hm : HasDerivAt (fun w : ℂ ↦ star a * w) (star a * 1) z :=
      (hasDerivAt_id z).const_mul (star a)
    simpa [mul_one] using hm.const_sub 1
  have hq := hnum.div hden' hden
  have htop : 1 * (1 - star a * z) - (z - a) * (-star a) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← mul_star_eq_norm_sq a]
    ring
  rw [htop] at hq
  exact hq

/-- **Poincaré–Bergman Metric Isometry under `SU(1, 1)` Möbius Automorphisms**: for every `a, z`
in the open unit disc (`‖a‖ < 1`, `‖z‖ < 1`),
`‖deriv (discMobius a) z‖^2 * bergmanMetricFactor ‖discMobius a z‖ = bergmanMetricFactor ‖z‖`. -/
theorem bergmanMetric_discMobius_isometry {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖deriv (discMobius a) z‖ ^ 2 * bergmanMetricFactor ‖discMobius a z‖ =
      bergmanMetricFactor ‖z‖ := by
  have hprod_lt : ‖star a * z‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg z]
  have hden : 1 - star a * z ≠ 0 := fun h0 ↦ by
    have heq : star a * z = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hprod_lt
    exact lt_irrefl 1 hprod_lt
  have hden_norm : ‖1 - star a * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  have h1ma : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1mz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [(hasDerivAt_discMobius hden).deriv, bergmanMetricFactor_def, bergmanMetricFactor_def,
    one_sub_norm_sq_discMobius hden, norm_div, Complex.norm_real, Real.norm_of_nonneg h1ma.le,
    norm_pow]
  field_simp [hden_norm, h1ma.ne', h1mz.ne']

end ChangeOfVariables

/-! ### Section 5: Closed Concrete Non-Vacuity Witness -/

section ConcreteWitness

private theorem serreTateJetMetric_witness :
    (jetIndexSet (Fin 2) 3).card = 6 ∧
      discBergmanMonomialInner 1 2 2 = ((1 / 3 : ℝ) : ℂ) ∧
      discBergmanMonomialInner 1 2 3 = 0 ∧
      ‖deriv (discMobius (1 / 2 : ℂ)) 0‖ ^ 2 *
          bergmanMetricFactor ‖discMobius (1 / 2 : ℂ) 0‖ = 1 ∧
      (1 / 4 : ℝ) + ((4 : ℝ) / (2 : ℝ)) / Real.sqrt (1 + Real.log 4) ≤
        serreTateCurvatureScale (Finset.univ : Finset (Fin 2)) 2 4
          (fun _ ↦ 1) (fun _ ↦ 1 / 2) := by
  have hcard : (jetIndexSet (Fin 2) 3).card = 6 := by
    rw [card_jetIndexSet_fin_two]
  have hdiag : discBergmanMonomialInner 1 2 2 = ((1 / 3 : ℝ) : ℂ) := by
    simp only [discBergmanMonomialInner_eq, ↓reduceIte]
    norm_num
  have hortho : discBergmanMonomialInner 1 2 3 = 0 := by
    simp only [discBergmanMonomialInner_eq, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]
  have hmob : ‖deriv (discMobius (1 / 2 : ℂ)) 0‖ ^ 2 *
      bergmanMetricFactor ‖discMobius (1 / 2 : ℂ) 0‖ = 1 := by
    have hiso := bergmanMetric_discMobius_isometry (a := (1 / 2 : ℂ)) (z := 0)
      (by norm_num) (by norm_num)
    simpa [norm_zero, bergmanMetricFactor_zero] using hiso
  have hcurv := serreTateCurvatureScale_compact_three_fourths
    (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) (fun _ ↦ 1) (rad := fun _ ↦ 1 / 2)
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
  exact ⟨hcard, hdiag, hortho, hmob, hcurv⟩

end ConcreteWitness

end PaperLib.SerreTateMetric
