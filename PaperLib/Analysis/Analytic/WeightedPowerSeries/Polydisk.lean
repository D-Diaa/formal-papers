module

public import PaperLib.Analysis.Analytic.WeightedPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Polydisk-Weighted Power Series, Bivariate Banach Algebras, and Inductive Local Stalks

Extends `PaperLib.Analysis.Analytic.WeightedPowerSeries.Basic` to polydisk-weighted multivariate
formal power series over $\mathbb{C}$, bivariate weighted $\ell^1$ Banach algebras
$B^w_r \subseteq \mathbb{C}\llbracket x_1, \dots, x_n \rrbracket\llbracket t \rrbracket$,
fixed-weight spatial germ subalgebras, and monotone inductive local stalk subalgebras at the
origin.

## Main declarations

* **Polydisk-weighted multivariate power series**: `PaperLib.PowerSeries.polydiskWeight`,
  `PaperLib.PowerSeries.HasPolydiskL1`, `PaperLib.PowerSeries.polydiskL1Norm`,
  `PaperLib.PowerSeries.polydiskSubalgebra`, `PaperLib.PowerSeries.PolydiskPowerSeries`
  (`NormedCommRing`, `NormOneClass`, `NormedAlgebra ℂ`, `CompleteSpace`),
  `PaperLib.PowerSeries.polydiskL1Norm_scale_le_of_constantCoeff_eq_zero`,
  `PaperLib.PowerSeries.tendsto_polydiskL1Norm_scale_zero`, and
  `PaperLib.PowerSeries.polydiskGermSubalgebra`.
* **Bivariate weighted Banach algebras & local stalks**:
  `PaperLib.PowerSeries.HasBivariateWeightedL1`, `PaperLib.PowerSeries.bivariateWeightedNorm`,
  `PaperLib.PowerSeries.bivariateWeightedSubalgebra`,
  `PaperLib.PowerSeries.BivariateWeightedPowerSeries` (`NormedCommRing`, `NormOneClass`,
  `NormedAlgebra ℂ`, `CompleteSpace`, `isUnit_of_norm_sub_one_lt_one`),
  `PaperLib.PowerSeries.hasBivariateWeightedL1_mono_le`,
  `PaperLib.PowerSeries.hasBivariateWeightedL1_shrink`,
  `PaperLib.PowerSeries.bivariateGermSubalgebra`,
  `PaperLib.PowerSeries.bivariateInductiveSubalgebra`,
  `PaperLib.PowerSeries.isUnit_bivariateInductiveSubalgebra_of_constantCoeff_ne_zero`,
  `PaperLib.PowerSeries.isUnit_bivariateInductiveSubalgebra_iff`,
  `PaperLib.PowerSeries.isLocalRing_bivariateInductiveSubalgebra`,
  `PaperLib.PowerSeries.mem_maximalIdeal_bivariateInductiveSubalgebra_iff`, and
  `PaperLib.PowerSeries.exists_inv_one_sub_of_vanish_x0`.
* **Witnesses**: `PaperLib.PowerSeries.isLocalRing_bivariateInductiveSubalgebra_factorialWeight`
  and `PaperLib.PowerSeries.not_hasPolydiskL1_geomSeries`.

## References

* R. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, AMS, 2009.
* H. Grauert and R. Remmert, *Coherent Analytic Sheaves*, Springer, 1984.
* H. P. Boas and D. Khavinson, *Bohr's power series theorem in several variables*,
  Proc. Amer. Math. Soc. **125** (1997), 2975–2979.
-/

public section

noncomputable section

open Filter Topology

namespace PaperLib.PowerSeries

private theorem weightedL1_cauchy_limit {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {wt : ι → ℝ} (hwt : ∀ i, 0 < wt i) {u : ℕ → ι → E}
    (hsum : ∀ m k, Summable fun i ↦ ‖u m i - u k i‖ * wt i)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ k ≥ N, ∑' i, ‖u m i - u k i‖ * wt i < ε) :
    ∃ f : ι → E, (∀ m, Summable fun i ↦ ‖u m i - f i‖ * wt i) ∧
      Tendsto (fun m ↦ ∑' i, ‖u m i - f i‖ * wt i) atTop (𝓝 0) := by
  have hcoord : ∀ i, CauchySeq fun m ↦ u m i := fun i ↦ Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy (ε * wt i) (mul_pos hε (hwt i))
    exact ⟨N, fun m hm k hk ↦ by
      rw [dist_eq_norm]; exact lt_of_mul_lt_mul_right (lt_of_le_of_lt ((hsum m k).le_tsum i
        fun j _ ↦ mul_nonneg (norm_nonneg _) (hwt j).le) (hN m hm k hk)) (hwt i).le⟩
  choose f hf using fun i ↦ cauchySeq_tendsto_of_complete (hcoord i)
  have htail : ∀ ε > 0, ∃ N, ∀ m ≥ N,
      (Summable fun i ↦ ‖u m i - f i‖ * wt i) ∧ ∑' i, ‖u m i - f i‖ * wt i ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε; refine ⟨N, fun m hm ↦ ?_⟩
    have hfin : ∀ s : Finset ι, ∑ i ∈ s, ‖u m i - f i‖ * wt i ≤ ε := fun s ↦
      le_of_tendsto (tendsto_finsetSum s fun i _ ↦
        ((continuous_norm.tendsto _).comp (tendsto_const_nhds.sub (hf i))).mul_const (wt i))
        (by filter_upwards [eventually_ge_atTop N] with k hk
            exact le_trans ((hsum m k).sum_le_tsum s fun j _ ↦
              mul_nonneg (norm_nonneg _) (hwt j).le) (hN m hm k hk).le)
    have hs := summable_of_sum_le (fun i ↦ mul_nonneg (norm_nonneg _) (hwt i).le) hfin
    exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩
  obtain ⟨N₀, hN₀⟩ := htail 1 one_pos
  refine ⟨f, fun m ↦ Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (norm_nonneg _) (hwt i).le)
    (fun i ↦ by rw [show u m i - f i = (u m i - u N₀ i) + (u N₀ i - f i) by abel, ← add_mul]
                exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hwt i).le)
    ((hsum m N₀).add (hN₀ N₀ le_rfl).1), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  exact ⟨N, fun m hm ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (tsum_nonneg fun i ↦ mul_nonneg (norm_nonneg _) (hwt i).le)]; linarith [(hN m hm).2]⟩

private theorem half_div_mul_le_half_polydisk {a K : ℝ}
    (ha : a ≤ 1 / (2 * (K + 1))) (hK : 0 ≤ K) : a * K ≤ 1 / 2 :=
  (mul_le_mul_of_nonneg_right ha hK).trans
    (by rw [one_div_mul_eq_div, div_le_div_iff₀ (by linarith) two_pos]; linarith)

/-! ### Polydisk-weighted multivariate power series -/

section PolydiskL1
variable {n : ℕ}

/-- The polydisk monomial weight `∏ i, r i ^ (α i)`. -/
@[expose]
def polydiskWeight (r : Fin n → ℝ) (α : Fin n →₀ ℕ) : ℝ := ∏ i : Fin n, r i ^ (α i)

theorem polydiskWeight_def (r : Fin n → ℝ) (α : Fin n →₀ ℕ) :
    polydiskWeight r α = ∏ i : Fin n, r i ^ (α i) := rfl

@[simp] theorem polydiskWeight_zero (r : Fin n → ℝ) : polydiskWeight r 0 = 1 := by
  simp [polydiskWeight]

theorem polydiskWeight_pos {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) (α : Fin n →₀ ℕ) :
    0 < polydiskWeight r α := Finset.prod_pos fun i _ ↦ pow_pos (hr i) (α i)

theorem polydiskWeight_nonneg {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (α : Fin n →₀ ℕ) :
    0 ≤ polydiskWeight r α := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i) (α i)

theorem polydiskWeight_add (r : Fin n → ℝ) (α β : Fin n →₀ ℕ) :
    polydiskWeight r (α + β) = polydiskWeight r α * polydiskWeight r β := by
  simp only [polydiskWeight, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

@[simp] theorem polydiskWeight_single (r : Fin n → ℝ) (i : Fin n) (k : ℕ) :
    polydiskWeight r (Finsupp.single i k) = r i ^ k := by
  rw [polydiskWeight, Finset.prod_eq_single i (fun j _ hji ↦ by simp [Finsupp.single_eq_of_ne hji])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp

theorem polydiskWeight_mono {r₁ r₂ : Fin n → ℝ} (hr₁ : ∀ i, 0 ≤ r₁ i)
    (hle : ∀ i, r₁ i ≤ r₂ i) (α : Fin n →₀ ℕ) : polydiskWeight r₁ α ≤ polydiskWeight r₂ α := by
  classical
  suffices ∀ s : Finset (Fin n), ∏ i ∈ s, r₁ i ^ (α i) ≤ ∏ i ∈ s, r₂ i ^ (α i) from this _
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (pow_le_pow_left₀ (hr₁ a) (hle a) (α a)) ih
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr₁ i) (α i))
      (pow_nonneg (le_trans (hr₁ a) (hle a)) (α a))

theorem polydiskWeight_scale_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    polydiskWeight (fun i ↦ s * r i) α ≤ s * polydiskWeight r α := by
  rw [show polydiskWeight (fun i ↦ s * r i) α = s ^ (∑ i : Fin n, α i) * polydiskWeight r α by
    simp only [polydiskWeight, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]]
  have h1 : 1 ≤ ∑ i : Fin n, α i := by
    by_contra hlt; push Not at hlt
    exact hα (Finsupp.ext fun i ↦
      Finset.sum_eq_zero_iff.mp (Nat.lt_one_iff.mp hlt) i (Finset.mem_univ i))
  simpa using mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0 hs1 h1)
    (polydiskWeight_nonneg hr α)

/-- A multivariate formal power series `g` has finite polydisk $\ell^1$ norm on radii `r`. -/
@[expose]
def HasPolydiskL1 (r : Fin n → ℝ) (g : MvPowerSeries (Fin n) ℂ) : Prop :=
  Summable fun α : Fin n →₀ ℕ ↦ ‖MvPowerSeries.coeff α g‖ * polydiskWeight r α

theorem hasPolydiskL1_def (r : Fin n → ℝ) (g : MvPowerSeries (Fin n) ℂ) :
    HasPolydiskL1 r g ↔
      Summable fun α : Fin n →₀ ℕ ↦ ‖MvPowerSeries.coeff α g‖ * polydiskWeight r α := Iff.rfl

/-- The polydisk $\ell^1$ norm `∑' α, ‖coeff α g‖ * ∏ i, r i ^ (α i)`. -/
@[expose]
def polydiskL1Norm (r : Fin n → ℝ) (g : MvPowerSeries (Fin n) ℂ) : ℝ :=
  ∑' α : Fin n →₀ ℕ, ‖MvPowerSeries.coeff α g‖ * polydiskWeight r α

theorem polydiskL1Norm_def (r : Fin n → ℝ) (g : MvPowerSeries (Fin n) ℂ) :
    polydiskL1Norm r g = ∑' α : Fin n →₀ ℕ, ‖MvPowerSeries.coeff α g‖ * polydiskWeight r α := rfl

theorem polydiskL1Norm_nonneg {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) (g : MvPowerSeries (Fin n) ℂ) :
    0 ≤ polydiskL1Norm r g :=
  tsum_nonneg fun α ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr α)

theorem norm_coeff_mul_polydiskWeight_le {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) (α : Fin n →₀ ℕ) :
    ‖MvPowerSeries.coeff α g‖ * polydiskWeight r α ≤ polydiskL1Norm r g :=
  hg.le_tsum α fun β _ ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr β)

theorem norm_constantCoeff_le_polydiskL1Norm {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) :
    ‖MvPowerSeries.constantCoeff g‖ ≤ polydiskL1Norm r g := by
  simpa [MvPowerSeries.coeff_zero_eq_constantCoeff_apply] using
    norm_coeff_mul_polydiskWeight_le hr hg 0

@[simp] theorem hasPolydiskL1_zero (r : Fin n → ℝ) : HasPolydiskL1 r 0 := by simp [HasPolydiskL1]

@[simp] theorem polydiskL1Norm_zero (r : Fin n → ℝ) : polydiskL1Norm r 0 = 0 := by
  simp [polydiskL1Norm]

@[simp] theorem hasPolydiskL1_monomial (r : Fin n → ℝ) (α : Fin n →₀ ℕ) (c : ℂ) :
    HasPolydiskL1 r (MvPowerSeries.monomial α c) :=
  summable_of_ne_finset_zero (s := {α}) fun β hβ ↦ by
    simp [MvPowerSeries.coeff_monomial_ne (by simpa using hβ : β ≠ α)]

@[simp] theorem polydiskL1Norm_monomial (r : Fin n → ℝ) (α : Fin n →₀ ℕ) (c : ℂ) :
    polydiskL1Norm r (MvPowerSeries.monomial α c) = ‖c‖ * polydiskWeight r α := by
  rw [polydiskL1Norm, tsum_eq_single α fun β hne ↦ by simp [MvPowerSeries.coeff_monomial_ne hne]]
  simp

@[simp] theorem hasPolydiskL1_C (r : Fin n → ℝ) (c : ℂ) : HasPolydiskL1 r (MvPowerSeries.C c) := by
  simpa [MvPowerSeries.monomial_zero_eq_C_apply] using hasPolydiskL1_monomial r 0 c

@[simp] theorem polydiskL1Norm_C (r : Fin n → ℝ) (c : ℂ) :
    polydiskL1Norm r (MvPowerSeries.C c) = ‖c‖ := by
  simpa [MvPowerSeries.monomial_zero_eq_C_apply] using polydiskL1Norm_monomial r 0 c

@[simp] theorem hasPolydiskL1_one (r : Fin n → ℝ) : HasPolydiskL1 r 1 := by
  simpa using hasPolydiskL1_C r 1

@[simp] theorem polydiskL1Norm_one (r : Fin n → ℝ) : polydiskL1Norm r 1 = 1 := by
  simpa using polydiskL1Norm_C r 1

@[simp] theorem hasPolydiskL1_X (r : Fin n → ℝ) (i : Fin n) :
    HasPolydiskL1 r (MvPowerSeries.X i) := by simp [MvPowerSeries.X_def]

@[simp] theorem polydiskL1Norm_X (r : Fin n → ℝ) (i : Fin n) :
    polydiskL1Norm r (MvPowerSeries.X i) = r i := by simp [MvPowerSeries.X_def]

@[simp] theorem polydiskL1Norm_neg (r : Fin n → ℝ) (g : MvPowerSeries (Fin n) ℂ) :
    polydiskL1Norm r (-g) = polydiskL1Norm r g := by simp [polydiskL1Norm]

@[simp] theorem polydiskL1Norm_smul (r : Fin n → ℝ) (c : ℂ) (g : MvPowerSeries (Fin n) ℂ) :
    polydiskL1Norm r (c • g) = ‖c‖ * polydiskL1Norm r g := by
  rw [polydiskL1Norm, polydiskL1Norm, ← tsum_mul_left]
  congr 1; ext α; rw [MvPowerSeries.coeff_smul, norm_mul, mul_assoc]

theorem polydiskL1Norm_eq_zero_iff {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) : polydiskL1Norm r g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ polydiskL1Norm_zero r⟩; ext α
  have h0 := le_antisymm (h ▸ norm_coeff_mul_polydiskWeight_le (fun i ↦ (hr i).le) hg α)
    (mul_nonneg (norm_nonneg _) (polydiskWeight_pos hr α).le)
  simpa using norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (polydiskWeight_pos hr α).ne')

theorem HasPolydiskL1.neg {r : Fin n → ℝ} {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) :
    HasPolydiskL1 r (-g) := by simpa [HasPolydiskL1] using hg

theorem HasPolydiskL1.smul {r : Fin n → ℝ} {g : MvPowerSeries (Fin n) ℂ} (c : ℂ)
    (hg : HasPolydiskL1 r g) : HasPolydiskL1 r (c • g) := by
  rw [HasPolydiskL1, show (fun α ↦ ‖MvPowerSeries.coeff α (c • g)‖ * polydiskWeight r α) =
    fun α ↦ ‖c‖ * (‖MvPowerSeries.coeff α g‖ * polydiskWeight r α) from funext fun α ↦ by
      rw [MvPowerSeries.coeff_smul, norm_mul, mul_assoc]]; exact hg.mul_left ‖c‖

theorem HasPolydiskL1.add {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {f g : MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) (hg : HasPolydiskL1 r g) : HasPolydiskL1 r (f + g) :=
  Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr α))
    (fun α ↦ by rw [map_add, ← add_mul]
                exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (polydiskWeight_nonneg hr α))
    (Summable.add hf hg)

theorem polydiskL1Norm_add_le {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {f g : MvPowerSeries (Fin n) ℂ} (hf : HasPolydiskL1 r f) (hg : HasPolydiskL1 r g) :
    polydiskL1Norm r (f + g) ≤ polydiskL1Norm r f + polydiskL1Norm r g := by
  rw [polydiskL1Norm, polydiskL1Norm, polydiskL1Norm, ← Summable.tsum_add hf hg]
  exact (hf.add hr hg).tsum_le_tsum (fun α ↦ by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (polydiskWeight_nonneg hr α))
    (Summable.add hf hg)

theorem HasPolydiskL1.sub {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {f g : MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) (hg : HasPolydiskL1 r g) : HasPolydiskL1 r (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hr hg.neg

private theorem polydiskL1_mul_and_le {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {f g : MvPowerSeries (Fin n) ℂ} (hf : HasPolydiskL1 r f) (hg : HasPolydiskL1 r g) :
    HasPolydiskL1 r (f * g) ∧
      polydiskL1Norm r (f * g) ≤ polydiskL1Norm r f * polydiskL1Norm r g := by
  let a : (Fin n →₀ ℕ) → ℝ := fun α ↦ ‖MvPowerSeries.coeff α f‖ * polydiskWeight r α
  let b : (Fin n →₀ ℕ) → ℝ := fun α ↦ ‖MvPowerSeries.coeff α g‖ * polydiskWeight r α
  have hle : ∀ α, ‖MvPowerSeries.coeff α (f * g)‖ * polydiskWeight r α ≤
      ∑ pq ∈ Finset.antidiagonal α, a pq.1 * b pq.2 := fun α ↦ by
    rw [MvPowerSeries.coeff_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (polydiskWeight_nonneg hr α)).trans ?_
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun pq hpq ↦ le_of_eq (by
      rw [norm_mul, ← Finset.mem_antidiagonal.mp hpq, polydiskWeight_add]; dsimp [a, b]; ring)
  have hprod : Summable fun pq : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) ↦ a pq.1 * b pq.2 :=
    Summable.mul_of_nonneg hf hg (fun α ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr α))
      (fun α ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr α))
  have hanti := summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hmul : HasPolydiskL1 r (f * g) := Summable.of_nonneg_of_le
    (fun α ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr α)) hle hanti
  exact ⟨hmul, by
    change (∑' α, ‖MvPowerSeries.coeff α (f * g)‖ * polydiskWeight r α) ≤ (∑' α, a α) * (∑' α, b α)
    rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hprod]; exact hmul.tsum_le_tsum hle hanti⟩

/-- Closure of `HasPolydiskL1` under Cauchy product. -/
theorem HasPolydiskL1.mul {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i) {f g : MvPowerSeries (Fin n) ℂ}
    (hf : HasPolydiskL1 r f) (hg : HasPolydiskL1 r g) : HasPolydiskL1 r (f * g) :=
  (polydiskL1_mul_and_le hr hf hg).1

/-- Submultiplicativity of `polydiskL1Norm` under Cauchy product. -/
theorem polydiskL1Norm_mul_le {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {f g : MvPowerSeries (Fin n) ℂ} (hf : HasPolydiskL1 r f) (hg : HasPolydiskL1 r g) :
    polydiskL1Norm r (f * g) ≤ polydiskL1Norm r f * polydiskL1Norm r g :=
  (polydiskL1_mul_and_le hr hf hg).2

theorem HasPolydiskL1.mono {r₁ r₂ : Fin n → ℝ} (hr₁ : ∀ i, 0 ≤ r₁ i)
    (hle : ∀ i, r₁ i ≤ r₂ i) {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r₂ g) :
    HasPolydiskL1 r₁ g :=
  Summable.of_nonneg_of_le (fun α ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr₁ α))
    (fun α ↦ mul_le_mul_of_nonneg_left (polydiskWeight_mono hr₁ hle α) (norm_nonneg _)) hg

theorem polydiskL1Norm_mono {r₁ r₂ : Fin n → ℝ} (hr₁ : ∀ i, 0 ≤ r₁ i)
    (hle : ∀ i, r₁ i ≤ r₂ i) {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r₂ g) :
    polydiskL1Norm r₁ g ≤ polydiskL1Norm r₂ g :=
  (hg.mono hr₁ hle).tsum_le_tsum
    (fun α ↦ mul_le_mul_of_nonneg_left (polydiskWeight_mono hr₁ hle α) (norm_nonneg _)) hg

/-- Quantitative shrinking-radius decay for series vanishing at the origin. -/
theorem polydiskL1Norm_scale_le_of_constantCoeff_eq_zero {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {g : MvPowerSeries (Fin n) ℂ}
    (hg : HasPolydiskL1 r g) (hg0 : MvPowerSeries.constantCoeff g = 0) :
    polydiskL1Norm (fun i ↦ s * r i) g ≤ s * polydiskL1Norm r g := by
  have hg_s := hg.mono (fun i ↦ mul_nonneg hs0 (hr i))
    fun i ↦ by simpa using mul_le_mul_of_nonneg_right hs1 (hr i)
  rw [polydiskL1Norm, polydiskL1Norm, ← tsum_mul_left]
  refine hg_s.tsum_le_tsum (fun α ↦ ?_) (hg.mul_left s)
  by_cases hα : α = 0
  · subst hα; simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg0]
  · exact (mul_le_mul_of_nonneg_left (polydiskWeight_scale_le hs0 hs1 hr hα)
      (norm_nonneg _)).trans_eq (by ring)

/-- Shrinking-radius locality: `polydiskL1Norm (fun i ↦ s * r i) g → 0` as `s → 0⁺`. -/
theorem tendsto_polydiskL1Norm_scale_zero {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g)
    (hg0 : MvPowerSeries.constantCoeff g = 0) :
    Tendsto (fun s : ℝ ↦ polydiskL1Norm (fun i ↦ s * r i) g) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (continuous_id.tendsto 0)).mul_const (polydiskL1Norm r g))
    (by filter_upwards [self_mem_nhdsWithin] with s hs
        exact polydiskL1Norm_nonneg (fun i ↦ mul_nonneg (le_of_lt hs) (hr i)) g)
    (by filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
        exact polydiskL1Norm_scale_le_of_constantCoeff_eq_zero hr hs.1.le hs.2.le hg hg0)

/-- The polydisk $\ell^1$ Banach subalgebra `𝒪_r ⊆ MvPowerSeries (Fin n) ℂ`. -/
@[expose]
def polydiskSubalgebra (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) :
    Subalgebra ℂ (MvPowerSeries (Fin n) ℂ) where
  carrier := {g | HasPolydiskL1 r g}
  mul_mem' hf hg := hf.mul (fun i ↦ (hr i).le) hg
  one_mem' := hasPolydiskL1_one r
  add_mem' hf hg := hf.add (fun i ↦ (hr i).le) hg
  zero_mem' := hasPolydiskL1_zero r
  algebraMap_mem' c := by
    change HasPolydiskL1 r (algebraMap ℂ (MvPowerSeries (Fin n) ℂ) c)
    rw [MvPowerSeries.algebraMap_apply]; exact hasPolydiskL1_C r c

@[simp] theorem mem_polydiskSubalgebra_iff {r : Fin n → ℝ} {hr : ∀ i, 0 < r i}
    {g : MvPowerSeries (Fin n) ℂ} : g ∈ polydiskSubalgebra r hr ↔ HasPolydiskL1 r g := Iff.rfl

/-- Type alias for the polydisk $\ell^1$ Banach algebra `𝒪_r`. -/
abbrev PolydiskPowerSeries (r : Fin n → ℝ) (hr : ∀ i, 0 < r i) := polydiskSubalgebra r hr

namespace PolydiskPowerSeries
variable {r : Fin n → ℝ} {hr : ∀ i, 0 < r i}

/-- Norm on `PolydiskPowerSeries r hr` given by `polydiskL1Norm`. -/
instance instNorm : Norm (PolydiskPowerSeries r hr) := ⟨fun g ↦ polydiskL1Norm r g.1⟩

theorem norm_def (g : PolydiskPowerSeries r hr) : ‖g‖ = polydiskL1Norm r g.1 := rfl

/-- `PolydiskPowerSeries r hr` is a normed commutative ring. -/
instance instNormedCommRing : NormedCommRing (PolydiskPowerSeries r hr) where
  toCommRing := inferInstance
  norm := fun g ↦ polydiskL1Norm r g.1
  dist := fun f g ↦ polydiskL1Norm r (f.1 - g.1)
  dist_self f := by simp
  dist_comm f g := by rw [← neg_sub g.1 f.1, polydiskL1Norm_neg]
  dist_triangle f g h := by
    rw [show f.1 - h.1 = (f.1 - g.1) + (g.1 - h.1) by abel]
    exact polydiskL1Norm_add_le (fun i ↦ (hr i).le)
      (f.2.sub (fun i ↦ (hr i).le) g.2) (g.2.sub (fun i ↦ (hr i).le) h.2)
  eq_of_dist_eq_zero {f g} h := Subtype.ext (sub_eq_zero.mp
    ((polydiskL1Norm_eq_zero_iff hr (f.2.sub (fun i ↦ (hr i).le) g.2)).mp h))
  dist_eq f g := by
    change polydiskL1Norm r (f.1 - g.1) = polydiskL1Norm r (-f.1 + g.1)
    rw [show -f.1 + g.1 = -(f.1 - g.1) by abel, polydiskL1Norm_neg]
  norm_mul_le f g := polydiskL1Norm_mul_le (fun i ↦ (hr i).le) f.2 g.2

/-- Unit norm `‖1‖ = 1` in `PolydiskPowerSeries r hr`. -/
@[expose]
instance instNormOneClass : NormOneClass (PolydiskPowerSeries r hr) := ⟨polydiskL1Norm_one r⟩

/-- `PolydiskPowerSeries r hr` is a normed `ℂ`-algebra. -/
instance instNormedAlgebra : NormedAlgebra ℂ (PolydiskPowerSeries r hr) where
  toAlgebra := inferInstance
  norm_smul_le c g := by
    change polydiskL1Norm r (c • g.1) ≤ ‖c‖ * polydiskL1Norm r g.1; rw [polydiskL1Norm_smul]

/-- `PolydiskPowerSeries r hr` is nontrivial. -/
@[expose]
instance instNontrivial : Nontrivial (PolydiskPowerSeries r hr) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- Completeness of `PolydiskPowerSeries r hr`. -/
@[expose]
instance instCompleteSpace : CompleteSpace (PolydiskPowerSeries r hr) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
    obtain ⟨g, hsum, htend⟩ := weightedL1_cauchy_limit
      (u := fun m α ↦ MvPowerSeries.coeff α (u m).1) (polydiskWeight_pos hr)
      (fun m k ↦ by simpa [HasPolydiskL1, map_sub] using (u m).2.sub hr0 (u k).2)
      (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        exact ⟨N, fun m hm k hk ↦ by
          simpa [dist_eq_norm, norm_def, polydiskL1Norm, map_sub] using hN m hm k hk⟩)
    let g' : MvPowerSeries (Fin n) ℂ := g
    have hsub : ∀ m α, MvPowerSeries.coeff α ((u m).1 - g') = MvPowerSeries.coeff α (u m).1 - g α :=
      fun m α ↦ by rw [map_sub]; rfl
    refine ⟨⟨g', by
      rw [show g' = (u 0).1 - ((u 0).1 - g') by abel]
      exact (u 0).2.sub hr0 (by simpa [HasPolydiskL1, hsub] using hsum 0)⟩,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    exact ⟨N, fun m hm ↦ by
      have hd := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (tsum_nonneg fun α ↦ mul_nonneg (norm_nonneg _) (polydiskWeight_nonneg hr0 α))] at hd
      change polydiskL1Norm r ((u m).1 - g') < ε; simpa [polydiskL1Norm, hsub] using hd⟩

end PolydiskPowerSeries

/-- The ring `𝒪_{ℂⁿ, 0}` of convergent multivariate power series germs at the origin. -/
@[expose]
def polydiskGermSubalgebra (n : ℕ) : Subalgebra ℂ (MvPowerSeries (Fin n) ℂ) where
  carrier := {g | ∃ ρ > 0, HasPolydiskL1 (fun _ ↦ ρ) g}
  mul_mem' := fun ⟨ρ₁, hρ₁, hf₁⟩ ⟨ρ₂, hρ₂, hg₂⟩ ↦ ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    (HasPolydiskL1.mono (fun _ ↦ (lt_min hρ₁ hρ₂).le) (fun _ ↦ min_le_left _ _) hf₁).mul
      (fun _ ↦ (lt_min hρ₁ hρ₂).le)
      (HasPolydiskL1.mono (fun _ ↦ (lt_min hρ₁ hρ₂).le) (fun _ ↦ min_le_right _ _) hg₂)⟩
  one_mem' := ⟨1, one_pos, hasPolydiskL1_one _⟩
  add_mem' := fun ⟨ρ₁, hρ₁, hf₁⟩ ⟨ρ₂, hρ₂, hg₂⟩ ↦ ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    (HasPolydiskL1.mono (fun _ ↦ (lt_min hρ₁ hρ₂).le) (fun _ ↦ min_le_left _ _) hf₁).add
      (fun _ ↦ (lt_min hρ₁ hρ₂).le)
      (HasPolydiskL1.mono (fun _ ↦ (lt_min hρ₁ hρ₂).le) (fun _ ↦ min_le_right _ _) hg₂)⟩
  zero_mem' := ⟨1, one_pos, hasPolydiskL1_zero _⟩
  algebraMap_mem' c := ⟨1, one_pos, by
    rw [MvPowerSeries.algebraMap_apply]; exact hasPolydiskL1_C _ c⟩

theorem mem_polydiskGermSubalgebra_iff {g : MvPowerSeries (Fin n) ℂ} :
    g ∈ polydiskGermSubalgebra n ↔ ∃ ρ > 0, HasPolydiskL1 (fun _ ↦ ρ) g := Iff.rfl

end PolydiskL1

/-! ### Bivariate weighted Banach subalgebra and inductive local stalks -/

section BivariateWeightedL1
variable {n : ℕ}

/-- Membership in the bivariate weighted $\ell^1$ space `B^w_r`. -/
@[expose]
def HasBivariateWeightedL1 (w : ℕ → ℝ) (r : Fin n → ℝ)
    (f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) : Prop :=
  (∀ j, HasPolydiskL1 r (_root_.PowerSeries.coeff j f)) ∧
    Summable fun j ↦ polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w j

theorem hasBivariateWeightedL1_def (w : ℕ → ℝ) (r : Fin n → ℝ)
    (f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) :
    HasBivariateWeightedL1 w r f ↔
      (∀ j, HasPolydiskL1 r (_root_.PowerSeries.coeff j f)) ∧
        Summable fun j ↦ polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w j := Iff.rfl

/-- The bivariate weighted $\ell^1$ norm `∑' j, polydiskL1Norm r (coeff j f) * w j`. -/
@[expose]
def bivariateWeightedNorm (w : ℕ → ℝ) (r : Fin n → ℝ)
    (f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) : ℝ :=
  ∑' j, polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w j

theorem bivariateWeightedNorm_def (w : ℕ → ℝ) (r : Fin n → ℝ)
    (f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) :
    bivariateWeightedNorm w r f = ∑' j, polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w j := rfl

theorem bivariateWeightedNorm_nonneg {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i) (f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) :
    0 ≤ bivariateWeightedNorm w r f :=
  tsum_nonneg fun j ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw j)

theorem polydiskL1Norm_coeff_mul_weight_le {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) (j : ℕ) :
    polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w j ≤ bivariateWeightedNorm w r f :=
  hf.2.le_tsum j fun k _ ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw k)

@[simp] theorem hasBivariateWeightedL1_zero (w : ℕ → ℝ) (r : Fin n → ℝ) :
    HasBivariateWeightedL1 w r 0 := ⟨fun _ ↦ by simp, by simp⟩

@[simp] theorem bivariateWeightedNorm_zero (w : ℕ → ℝ) (r : Fin n → ℝ) :
    bivariateWeightedNorm w r 0 = 0 := by simp [bivariateWeightedNorm]

@[simp] theorem bivariateWeightedNorm_monomial (w : ℕ → ℝ) (r : Fin n → ℝ) (j : ℕ)
    (g : MvPowerSeries (Fin n) ℂ) :
    bivariateWeightedNorm w r (_root_.PowerSeries.monomial j g) = polydiskL1Norm r g * w j := by
  rw [bivariateWeightedNorm,
    tsum_eq_single j fun k hne ↦ by simp [_root_.PowerSeries.coeff_monomial, hne]]
  simp

@[simp] theorem bivariateWeightedNorm_neg (w : ℕ → ℝ) (r : Fin n → ℝ)
    (f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) :
    bivariateWeightedNorm w r (-f) = bivariateWeightedNorm w r f := by simp [bivariateWeightedNorm]

@[simp] theorem bivariateWeightedNorm_smul (w : ℕ → ℝ) (r : Fin n → ℝ) (c : ℂ)
    (f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) :
    bivariateWeightedNorm w r (c • f) = ‖c‖ * bivariateWeightedNorm w r f := by
  rw [bivariateWeightedNorm, bivariateWeightedNorm, ← tsum_mul_left]
  congr 1; ext j; rw [_root_.PowerSeries.coeff_smul, polydiskL1Norm_smul, mul_assoc]

theorem bivariateWeightedNorm_eq_zero_iff {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hr : ∀ i, 0 < r i) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) : bivariateWeightedNorm w r f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ bivariateWeightedNorm_zero w r⟩
  apply _root_.PowerSeries.ext; intro j
  have h0 := le_antisymm (h ▸ polydiskL1Norm_coeff_mul_weight_le (fun k ↦ (hw k).le)
    (fun i ↦ (hr i).le) hf j)
    (mul_nonneg (polydiskL1Norm_nonneg (fun i ↦ (hr i).le) _) (hw j).le)
  rw [map_zero]
  exact (polydiskL1Norm_eq_zero_iff hr (hf.1 j)).mp ((mul_eq_zero.mp h0).resolve_right (hw j).ne')

theorem hasBivariateWeightedL1_monomial (w : ℕ → ℝ) {r : Fin n → ℝ} (j : ℕ)
    {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) :
    HasBivariateWeightedL1 w r (_root_.PowerSeries.monomial j g) :=
  ⟨fun k ↦ by by_cases hkj : k = j
              · subst hkj; simpa using hg
              · simp [_root_.PowerSeries.coeff_monomial, hkj],
    summable_of_ne_finset_zero (s := {j}) fun k hk ↦ by
      simp [_root_.PowerSeries.coeff_monomial, (by simpa using hk : k ≠ j)]⟩

theorem hasBivariateWeightedL1_C (w : ℕ → ℝ) {r : Fin n → ℝ}
    {g : MvPowerSeries (Fin n) ℂ} (hg : HasPolydiskL1 r g) :
    HasBivariateWeightedL1 w r (_root_.PowerSeries.C g) := by
  simpa using hasBivariateWeightedL1_monomial w 0 hg

@[simp] theorem hasBivariateWeightedL1_one (w : ℕ → ℝ) (r : Fin n → ℝ) :
    HasBivariateWeightedL1 w r 1 := by simpa using hasBivariateWeightedL1_C w (hasPolydiskL1_one r)

@[simp] theorem hasBivariateWeightedL1_X (w : ℕ → ℝ) (r : Fin n → ℝ) :
    HasBivariateWeightedL1 w r _root_.PowerSeries.X := by
  simpa [_root_.PowerSeries.X_eq] using hasBivariateWeightedL1_monomial w 1 (hasPolydiskL1_one r)

@[simp] theorem hasBivariateWeightedL1_X_pow (w : ℕ → ℝ) (r : Fin n → ℝ) (k : ℕ) :
    HasBivariateWeightedL1 w r (_root_.PowerSeries.X ^ k) := by
  simpa [_root_.PowerSeries.X_pow_eq] using
    hasBivariateWeightedL1_monomial w k (hasPolydiskL1_one r)

theorem bivariateWeightedNorm_one {w : ℕ → ℝ} (hw0 : w 0 = 1) (r : Fin n → ℝ) :
    bivariateWeightedNorm w r 1 = 1 := by
  rw [show (1 : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) =
        _root_.PowerSeries.monomial 0 1 by simp,
    bivariateWeightedNorm_monomial, polydiskL1Norm_one, hw0, mul_one]

theorem HasBivariateWeightedL1.neg {w : ℕ → ℝ} {r : Fin n → ℝ}
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} (hf : HasBivariateWeightedL1 w r f) :
    HasBivariateWeightedL1 w r (-f) := ⟨fun j ↦ by simpa using (hf.1 j).neg, by simpa using hf.2⟩

theorem HasBivariateWeightedL1.smul {w : ℕ → ℝ} {r : Fin n → ℝ}
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} (c : ℂ) (hf : HasBivariateWeightedL1 w r f) :
    HasBivariateWeightedL1 w r (c • f) := by
  refine ⟨fun j ↦ by simpa [_root_.PowerSeries.coeff_smul] using (hf.1 j).smul c, ?_⟩
  rw [show (fun j ↦ polydiskL1Norm r (_root_.PowerSeries.coeff j (c • f)) * w j) =
    fun j ↦ ‖c‖ * (polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w j) from funext fun j ↦ by
      rw [_root_.PowerSeries.coeff_smul, polydiskL1Norm_smul, mul_assoc]]; exact hf.2.mul_left ‖c‖

theorem HasBivariateWeightedL1.add {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i) {f g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) (hg : HasBivariateWeightedL1 w r g) :
    HasBivariateWeightedL1 w r (f + g) :=
  ⟨fun j ↦ by simpa [map_add] using (hf.1 j).add hr (hg.1 j),
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw j))
      (fun j ↦ by rw [map_add, ← add_mul]
                  exact mul_le_mul_of_nonneg_right (polydiskL1Norm_add_le hr (hf.1 j) (hg.1 j))
                    (hw j)) (hf.2.add hg.2)⟩

theorem bivariateWeightedNorm_add_le {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i) {f g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) (hg : HasBivariateWeightedL1 w r g) :
    bivariateWeightedNorm w r (f + g) ≤
      bivariateWeightedNorm w r f + bivariateWeightedNorm w r g := by
  rw [bivariateWeightedNorm, bivariateWeightedNorm, bivariateWeightedNorm, ← hf.2.tsum_add hg.2]
  exact (hf.add hw hr hg).2.tsum_le_tsum (fun j ↦ by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (polydiskL1Norm_add_le hr (hf.1 j) (hg.1 j)) (hw j))
    (hf.2.add hg.2)

theorem HasBivariateWeightedL1.sub {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i) {f g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) (hg : HasBivariateWeightedL1 w r g) :
    HasBivariateWeightedL1 w r (f - g) := by rw [sub_eq_add_neg]; exact hf.add hw hr hg.neg

private theorem hasPolydiskL1_finset_sum_and_norm {ι : Type*} {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (s : Finset ι) (f : ι → MvPowerSeries (Fin n) ℂ) (hf : ∀ i ∈ s, HasPolydiskL1 r (f i)) :
    HasPolydiskL1 r (∑ i ∈ s, f i) ∧
      polydiskL1Norm r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polydiskL1Norm r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hr' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add hr hr'.1,
      (polydiskL1Norm_add_le hr (hf a (Finset.mem_insert_self a s)) hr'.1).trans
        (add_le_add le_rfl hr'.2)⟩

private theorem bivariateWeightedL1_mul_and_le {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : IsSubmultiplicativeWeight w) (hr : ∀ i, 0 ≤ r i)
    {f g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) (hg : HasBivariateWeightedL1 w r g) :
    HasBivariateWeightedL1 w r (f * g) ∧
      bivariateWeightedNorm w r (f * g) ≤
        bivariateWeightedNorm w r f * bivariateWeightedNorm w r g := by
  let a : ℕ → ℝ := fun j ↦ polydiskL1Norm r (_root_.PowerSeries.coeff j f) * w j
  let b : ℕ → ℝ := fun j ↦ polydiskL1Norm r (_root_.PowerSeries.coeff j g) * w j
  have hterm : ∀ k, HasPolydiskL1 r (_root_.PowerSeries.coeff k (f * g)) ∧
      polydiskL1Norm r (_root_.PowerSeries.coeff k (f * g)) * w k ≤
        ∑ kl ∈ Finset.antidiagonal k, a kl.1 * b kl.2 := fun k ↦ by
    rw [_root_.PowerSeries.coeff_mul]
    have hsum := hasPolydiskL1_finset_sum_and_norm hr (Finset.antidiagonal k)
      (fun kl ↦ _root_.PowerSeries.coeff kl.1 f * _root_.PowerSeries.coeff kl.2 g)
      fun kl _ ↦ (hf.1 kl.1).mul hr (hg.1 kl.2)
    refine ⟨hsum.1, (mul_le_mul_of_nonneg_right hsum.2 (hw.w_nonneg k)).trans ?_⟩
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl]
    exact (mul_le_mul (polydiskL1Norm_mul_le hr (hf.1 kl.1) (hg.1 kl.2)) (hw.w_add_le kl.1 kl.2)
      (hw.w_nonneg _) (mul_nonneg (polydiskL1Norm_nonneg hr _)
        (polydiskL1Norm_nonneg hr _))).trans_eq (by dsimp [a, b]; ring)
  have hprod : Summable fun kl : ℕ × ℕ ↦ a kl.1 * b kl.2 := Summable.mul_of_nonneg hf.2 hg.2
    (fun j ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw.w_nonneg j))
    (fun j ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw.w_nonneg j))
  have hanti := summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hsum_fg : Summable fun k ↦ polydiskL1Norm r (_root_.PowerSeries.coeff k (f * g)) * w k :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (polydiskL1Norm_nonneg hr _) (hw.w_nonneg k))
      (fun k ↦ (hterm k).2) hanti
  exact ⟨⟨fun k ↦ (hterm k).1, hsum_fg⟩, by
    change (∑' k, polydiskL1Norm r (_root_.PowerSeries.coeff k (f * g)) * w k) ≤
      (∑' k, a k) * (∑' k, b k)
    rw [hf.2.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.2 hprod]
    exact hsum_fg.tsum_le_tsum (fun k ↦ (hterm k).2) hanti⟩

/-- Closure of `HasBivariateWeightedL1` under Cauchy product. -/
theorem HasBivariateWeightedL1.mul {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : IsSubmultiplicativeWeight w) (hr : ∀ i, 0 ≤ r i)
    {f g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) (hg : HasBivariateWeightedL1 w r g) :
    HasBivariateWeightedL1 w r (f * g) := (bivariateWeightedL1_mul_and_le hw hr hf hg).1

/-- Submultiplicativity of `bivariateWeightedNorm` under Cauchy product. -/
theorem bivariateWeightedNorm_mul_le {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : IsSubmultiplicativeWeight w) (hr : ∀ i, 0 ≤ r i)
    {f g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) (hg : HasBivariateWeightedL1 w r g) :
    bivariateWeightedNorm w r (f * g) ≤
      bivariateWeightedNorm w r f * bivariateWeightedNorm w r g :=
  (bivariateWeightedL1_mul_and_le hw hr hf hg).2

theorem HasBivariateWeightedL1.mono {w₁ w₂ : ℕ → ℝ} {r₁ r₂ : Fin n → ℝ} {C : ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hr₁ : ∀ i, 0 ≤ r₁ i)
    (hwle : ∀ j, w₁ j ≤ C * w₂ j) (hrle : ∀ i, r₁ i ≤ r₂ i)
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} (hf : HasBivariateWeightedL1 w₂ r₂ f) :
    HasBivariateWeightedL1 w₁ r₁ f :=
  ⟨fun j ↦ (hf.1 j).mono hr₁ hrle,
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (polydiskL1Norm_nonneg hr₁ _) (hw₁ j))
      (fun j ↦ (mul_le_mul (polydiskL1Norm_mono hr₁ hrle (hf.1 j)) (hwle j) (hw₁ j)
        (polydiskL1Norm_nonneg (fun i ↦ le_trans (hr₁ i) (hrle i)) _)).trans_eq (by ring))
      (hf.2.mul_left C)⟩

/-- Monotonicity of `HasBivariateWeightedL1` under pointwise smaller weights and radii. -/
theorem hasBivariateWeightedL1_mono_le {w₁ w₂ : ℕ → ℝ} {r₁ r₂ : Fin n → ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hr₁ : ∀ i, 0 ≤ r₁ i) (hwle : ∀ j, w₁ j ≤ w₂ j)
    (hrle : ∀ i, r₁ i ≤ r₂ i) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w₂ r₂ f) : HasBivariateWeightedL1 w₁ r₁ f :=
  hf.mono hw₁ hr₁ (C := 1) (fun j ↦ by simpa using hwle j) hrle

/-- Monotonicity of `HasBivariateWeightedL1` when shrinking a uniform polydisk radius. -/
theorem hasBivariateWeightedL1_shrink {w : ℕ → ℝ} {ρ₁ ρ₂ : ℝ} (hw : ∀ j, 0 ≤ w j)
    (hρ₁ : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w (fun _ ↦ ρ₂) f) :
    HasBivariateWeightedL1 w (fun _ ↦ ρ₁) f :=
  hasBivariateWeightedL1_mono_le hw (fun _ ↦ hρ₁) (fun _ ↦ le_rfl) (fun _ ↦ hle) hf

theorem bivariateWeightedNorm_mono {w₁ w₂ : ℕ → ℝ} {r₁ r₂ : Fin n → ℝ} {C : ℝ}
    (hw₁ : ∀ j, 0 ≤ w₁ j) (hr₁ : ∀ i, 0 ≤ r₁ i)
    (hwle : ∀ j, w₁ j ≤ C * w₂ j) (hrle : ∀ i, r₁ i ≤ r₂ i)
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} (hf : HasBivariateWeightedL1 w₂ r₂ f) :
    bivariateWeightedNorm w₁ r₁ f ≤ C * bivariateWeightedNorm w₂ r₂ f := by
  rw [bivariateWeightedNorm, bivariateWeightedNorm, ← tsum_mul_left]
  exact (hf.mono hw₁ hr₁ hwle hrle).2.tsum_le_tsum
    (fun j ↦ (mul_le_mul (polydiskL1Norm_mono hr₁ hrle (hf.1 j)) (hwle j) (hw₁ j)
      (polydiskL1Norm_nonneg (fun i ↦ le_trans (hr₁ i) (hrle i)) _)).trans_eq (by ring))
    (hf.2.mul_left C)

theorem HasWeightedL1.mapC {w : ℕ → ℝ} (r : Fin n → ℝ) {f : _root_.PowerSeries ℂ}
    (hf : HasWeightedL1 w f) :
    HasBivariateWeightedL1 w r (_root_.PowerSeries.map (MvPowerSeries.C (σ := Fin n)) f) :=
  ⟨fun j ↦ by rw [_root_.PowerSeries.coeff_map]; exact hasPolydiskL1_C r _, by
    simpa [_root_.PowerSeries.coeff_map, polydiskL1Norm_C] using (hasWeightedL1_def w f).mp hf⟩

theorem HasBivariateWeightedL1.mapConstantCoeff {w : ℕ → ℝ} {r : Fin n → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f) :
    HasWeightedL1 w (_root_.PowerSeries.map (MvPowerSeries.constantCoeff (σ := Fin n)) f) :=
  (hasWeightedL1_def w _).mpr <|
    Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (hw j)) (fun j ↦ by
      rw [_root_.PowerSeries.coeff_map]
      exact mul_le_mul_of_nonneg_right (norm_constantCoeff_le_polydiskL1Norm hr (hf.1 j)) (hw j))
      hf.2

/-- Quantitative shrinking-radius decay for bivariate series vanishing on `{x = 0}`. -/
theorem bivariateWeightedNorm_scale_le_of_forall_constantCoeff_eq_zero {w : ℕ → ℝ}
    {r : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j) (hr : ∀ i, 0 ≤ r i)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : HasBivariateWeightedL1 w r f)
    (hf0 : ∀ j, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j f) = 0) :
    bivariateWeightedNorm w (fun i ↦ s * r i) f ≤ s * bivariateWeightedNorm w r f := by
  have hf_s := hasBivariateWeightedL1_mono_le hw (fun i ↦ mul_nonneg hs0 (hr i)) (fun _ ↦ le_rfl)
    (fun i ↦ by simpa using mul_le_mul_of_nonneg_right hs1 (hr i)) hf
  rw [bivariateWeightedNorm, bivariateWeightedNorm, ← tsum_mul_left]
  exact hf_s.2.tsum_le_tsum (fun j ↦ (mul_le_mul_of_nonneg_right
    (polydiskL1Norm_scale_le_of_constantCoeff_eq_zero hr hs0 hs1 (hf.1 j) (hf0 j))
    (hw j)).trans_eq (by ring)) (hf.2.mul_left s)

/-- The bivariate weighted Banach subalgebra
`B^w_r ⊆ _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)`. -/
@[expose]
def bivariateWeightedSubalgebra (w : ℕ → ℝ) (r : Fin n → ℝ)
    (hw : IsSubmultiplicativeWeight w) (hr : ∀ i, 0 < r i) :
    Subalgebra ℂ (_root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) where
  carrier := {f | HasBivariateWeightedL1 w r f}
  mul_mem' hf hg := hf.mul hw (fun i ↦ (hr i).le) hg
  one_mem' := hasBivariateWeightedL1_one w r
  add_mem' hf hg := hf.add hw.w_nonneg (fun i ↦ (hr i).le) hg
  zero_mem' := hasBivariateWeightedL1_zero w r
  algebraMap_mem' c := by
    change HasBivariateWeightedL1 w r
      (algebraMap ℂ (_root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) c)
    rw [_root_.PowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    exact hasBivariateWeightedL1_C w (hasPolydiskL1_C r c)

@[simp] theorem mem_bivariateWeightedSubalgebra_iff {w : ℕ → ℝ} {r : Fin n → ℝ}
    {hw : IsSubmultiplicativeWeight w} {hr : ∀ i, 0 < r i}
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} :
    f ∈ bivariateWeightedSubalgebra w r hw hr ↔ HasBivariateWeightedL1 w r f := Iff.rfl

/-- Type alias for the bivariate weighted Banach algebra `B^w_r`. -/
abbrev BivariateWeightedPowerSeries (w : ℕ → ℝ) (r : Fin n → ℝ)
    (hw : IsSubmultiplicativeWeight w) (hr : ∀ i, 0 < r i) :=
  bivariateWeightedSubalgebra w r hw hr

namespace BivariateWeightedPowerSeries
variable {w : ℕ → ℝ} {r : Fin n → ℝ} {hw : IsSubmultiplicativeWeight w} {hr : ∀ i, 0 < r i}

/-- Norm on `BivariateWeightedPowerSeries w r hw hr`. -/
instance instNorm : Norm (BivariateWeightedPowerSeries w r hw hr) :=
  ⟨fun f ↦ bivariateWeightedNorm w r f.1⟩

theorem norm_def (f : BivariateWeightedPowerSeries w r hw hr) :
    ‖f‖ = bivariateWeightedNorm w r f.1 := rfl

/-- `BivariateWeightedPowerSeries w r hw hr` is a normed commutative ring. -/
instance instNormedCommRing : NormedCommRing (BivariateWeightedPowerSeries w r hw hr) where
  toCommRing := inferInstance
  norm := fun f ↦ bivariateWeightedNorm w r f.1
  dist := fun f g ↦ bivariateWeightedNorm w r (f.1 - g.1)
  dist_self f := by simp
  dist_comm f g := by rw [← neg_sub g.1 f.1, bivariateWeightedNorm_neg]
  dist_triangle f g h := by
    rw [show f.1 - h.1 = (f.1 - g.1) + (g.1 - h.1) by abel]
    exact bivariateWeightedNorm_add_le hw.w_nonneg (fun i ↦ (hr i).le)
      (f.2.sub hw.w_nonneg (fun i ↦ (hr i).le) g.2) (g.2.sub hw.w_nonneg (fun i ↦ (hr i).le) h.2)
  eq_of_dist_eq_zero {f g} h := Subtype.ext (sub_eq_zero.mp
    ((bivariateWeightedNorm_eq_zero_iff hw.w_pos hr
      (f.2.sub hw.w_nonneg (fun i ↦ (hr i).le) g.2)).mp h))
  dist_eq f g := by
    change bivariateWeightedNorm w r (f.1 - g.1) = bivariateWeightedNorm w r (-f.1 + g.1)
    rw [show -f.1 + g.1 = -(f.1 - g.1) by abel, bivariateWeightedNorm_neg]
  norm_mul_le f g := bivariateWeightedNorm_mul_le hw (fun i ↦ (hr i).le) f.2 g.2

/-- Unit norm `‖1‖ = 1` in `BivariateWeightedPowerSeries w r hw hr`. -/
@[expose]
instance instNormOneClass : NormOneClass (BivariateWeightedPowerSeries w r hw hr) :=
  ⟨bivariateWeightedNorm_one hw.w_zero r⟩

/-- `BivariateWeightedPowerSeries w r hw hr` is a normed `ℂ`-algebra. -/
instance instNormedAlgebra : NormedAlgebra ℂ (BivariateWeightedPowerSeries w r hw hr) where
  toAlgebra := inferInstance
  norm_smul_le c f := by
    change bivariateWeightedNorm w r (c • f.1) ≤ ‖c‖ * bivariateWeightedNorm w r f.1
    rw [bivariateWeightedNorm_smul]

/-- `BivariateWeightedPowerSeries w r hw hr` is nontrivial. -/
@[expose]
instance instNontrivial : Nontrivial (BivariateWeightedPowerSeries w r hw hr) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩

/-- Completeness of `BivariateWeightedPowerSeries w r hw hr`. -/
@[expose]
instance instCompleteSpace : CompleteSpace (BivariateWeightedPowerSeries w r hw hr) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hr0 : ∀ i, 0 ≤ r i := fun i ↦ (hr i).le
    let seq : ℕ → ℕ → PolydiskPowerSeries r hr :=
      fun m j ↦ ⟨_root_.PowerSeries.coeff j (u m).1, (u m).2.1 j⟩
    obtain ⟨g, hsum, htend⟩ := weightedL1_cauchy_limit (u := seq) hw.w_pos
      (fun m k ↦ by simpa [seq, PolydiskPowerSeries.norm_def, map_sub]
        using ((u m).2.sub hw.w_nonneg hr0 (u k).2).2)
      (fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        exact ⟨N, fun m hm k hk ↦ by
          simpa [seq, dist_eq_norm, norm_def, bivariateWeightedNorm, PolydiskPowerSeries.norm_def,
            map_sub] using hN m hm k hk⟩)
    let f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ) := _root_.PowerSeries.mk fun j ↦ (g j).1
    refine ⟨⟨f, by
      rw [show f = (u 0).1 - ((u 0).1 - f) by abel]
      exact (u 0).2.sub hw.w_nonneg hr0
        ⟨fun j ↦ by rw [map_sub, _root_.PowerSeries.coeff_mk]; exact ((u 0).2.1 j).sub hr0 (g j).2,
          by simpa [seq, f, PolydiskPowerSeries.norm_def, map_sub] using hsum 0⟩⟩,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    exact ⟨N, fun m hm ↦ by
      have hd := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (tsum_nonneg fun j ↦ mul_nonneg (norm_nonneg _) (hw.w_nonneg j))] at hd
      simpa [seq, f, dist_eq_norm, norm_def, bivariateWeightedNorm, PolydiskPowerSeries.norm_def,
        map_sub] using hd⟩

/-- Neumann-series invertibility in `BivariateWeightedPowerSeries w r hw hr`. -/
theorem isUnit_of_norm_sub_one_lt_one {u : BivariateWeightedPowerSeries w r hw hr}
    (h : ‖1 - u‖ < 1) : IsUnit u := by
  simpa [sub_sub_cancel] using (Units.oneSub (1 - u) h).isUnit

end BivariateWeightedPowerSeries

/-- Fixed-weight spatial germ subalgebra `⋃_{ρ > 0} B^w_ρ`. -/
@[expose]
def bivariateGermSubalgebra (n : ℕ) (w : ℕ → ℝ) (hw : IsSubmultiplicativeWeight w) :
    Subalgebra ℂ (_root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) where
  carrier := {f | ∃ ρ > 0, HasBivariateWeightedL1 w (fun _ ↦ ρ) f}
  mul_mem' := fun ⟨ρ₁, hρ₁, hf₁⟩ ⟨ρ₂, hρ₂, hg₂⟩ ↦ ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    (hasBivariateWeightedL1_shrink hw.w_nonneg (lt_min hρ₁ hρ₂).le (min_le_left _ _) hf₁).mul hw
      (fun _ ↦ (lt_min hρ₁ hρ₂).le)
      (hasBivariateWeightedL1_shrink hw.w_nonneg (lt_min hρ₁ hρ₂).le (min_le_right _ _) hg₂)⟩
  one_mem' := ⟨1, one_pos, hasBivariateWeightedL1_one w _⟩
  add_mem' := fun ⟨ρ₁, hρ₁, hf₁⟩ ⟨ρ₂, hρ₂, hg₂⟩ ↦ ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂,
    (hasBivariateWeightedL1_shrink hw.w_nonneg (lt_min hρ₁ hρ₂).le (min_le_left _ _) hf₁).add
      hw.w_nonneg (fun _ ↦ (lt_min hρ₁ hρ₂).le)
      (hasBivariateWeightedL1_shrink hw.w_nonneg (lt_min hρ₁ hρ₂).le (min_le_right _ _) hg₂)⟩
  zero_mem' := ⟨1, one_pos, hasBivariateWeightedL1_zero w _⟩
  algebraMap_mem' c := ⟨1, one_pos, by
    rw [_root_.PowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    exact hasBivariateWeightedL1_C w (hasPolydiskL1_C _ c)⟩

theorem mem_bivariateGermSubalgebra_iff {w : ℕ → ℝ} {hw : IsSubmultiplicativeWeight w}
    {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} :
    f ∈ bivariateGermSubalgebra n w hw ↔ ∃ ρ > 0, HasBivariateWeightedL1 w (fun _ ↦ ρ) f := Iff.rfl

private theorem bivariateInductive_common {w : ℝ → ℕ → ℝ} {S h : ℝ}
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j)
    (hh : h ∈ Set.Ico 0 S) {f g : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (hf : ∃ k ∈ Set.Ioo h S, ∃ ρ > 0, HasBivariateWeightedL1 (w k) (fun _ ↦ ρ) f)
    (hg : ∃ k ∈ Set.Ioo h S, ∃ ρ > 0, HasBivariateWeightedL1 (w k) (fun _ ↦ ρ) g) :
    ∃ k ∈ Set.Ioo h S, ∃ ρ > 0,
      HasBivariateWeightedL1 (w k) (fun _ ↦ ρ) f ∧ HasBivariateWeightedL1 (w k) (fun _ ↦ ρ) g := by
  obtain ⟨k₁, hk₁, ρ₁, hρ₁, hf₁⟩ := hf; obtain ⟨k₂, hk₂, ρ₂, hρ₂, hg₂⟩ := hg
  have hk : min k₁ k₂ ∈ Set.Ioo h S := ⟨lt_min hk₁.1 hk₂.1, lt_of_le_of_lt (min_le_left _ _) hk₁.2⟩
  have hk0 : min k₁ k₂ ∈ Set.Ioo 0 S := ⟨lt_of_le_of_lt hh.1 hk.1, hk.2⟩
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  exact ⟨min k₁ k₂, hk, min ρ₁ ρ₂, hρ,
    hasBivariateWeightedL1_mono_le (hw _ hk0).w_nonneg (fun _ ↦ hρ.le)
      (hmono _ k₁ hk0.1 (min_le_left _ _) hk₁.2) (fun _ ↦ min_le_left _ _) hf₁,
    hasBivariateWeightedL1_mono_le (hw _ hk0).w_nonneg (fun _ ↦ hρ.le)
      (hmono _ k₂ hk0.1 (min_le_right _ _) hk₂.2) (fun _ ↦ min_le_right _ _) hg₂⟩

/-- Inductive stalk subalgebra `ℬ_x = ⋃_{k ∈ (h, S)} ⋃_{ρ > 0} B^{w k}_ρ` at `0 ∈ ℂⁿ`. -/
@[expose]
def bivariateInductiveSubalgebra (n : ℕ) (w : ℝ → ℕ → ℝ) (S : ℝ)
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j)
    (h : ℝ) (hh : h ∈ Set.Ico 0 S) :
    Subalgebra ℂ (_root_.PowerSeries (MvPowerSeries (Fin n) ℂ)) where
  carrier := {f | ∃ k ∈ Set.Ioo h S, ∃ ρ > 0, HasBivariateWeightedL1 (w k) (fun _ ↦ ρ) f}
  mul_mem' hf hg := by
    obtain ⟨k, hk, ρ, hρ, hf', hg'⟩ := bivariateInductive_common hw hmono hh hf hg
    exact ⟨k, hk, ρ, hρ, hf'.mul (hw k ⟨lt_of_le_of_lt hh.1 hk.1, hk.2⟩) (fun _ ↦ hρ.le) hg'⟩
  one_mem' := ⟨(h + S) / 2, ⟨by linarith [hh.2], by linarith [hh.2]⟩, 1, one_pos,
    hasBivariateWeightedL1_one _ _⟩
  add_mem' hf hg := by
    obtain ⟨k, hk, ρ, hρ, hf', hg'⟩ := bivariateInductive_common hw hmono hh hf hg
    exact ⟨k, hk, ρ, hρ,
      hf'.add (hw k ⟨lt_of_le_of_lt hh.1 hk.1, hk.2⟩).w_nonneg (fun _ ↦ hρ.le) hg'⟩
  zero_mem' := ⟨(h + S) / 2, ⟨by linarith [hh.2], by linarith [hh.2]⟩, 1, one_pos,
    hasBivariateWeightedL1_zero _ _⟩
  algebraMap_mem' c := ⟨(h + S) / 2, ⟨by linarith [hh.2], by linarith [hh.2]⟩, 1, one_pos, by
    rw [_root_.PowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    exact hasBivariateWeightedL1_C _ (hasPolydiskL1_C _ c)⟩

theorem mem_bivariateInductiveSubalgebra_iff {w : ℝ → ℕ → ℝ} {S : ℝ}
    {hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k)}
    {hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j}
    {h : ℝ} {hh : h ∈ Set.Ico 0 S} {f : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)} :
    f ∈ bivariateInductiveSubalgebra n w S hw hmono h hh ↔
      ∃ k ∈ Set.Ioo h S, ∃ ρ > 0, HasBivariateWeightedL1 (w k) (fun _ ↦ ρ) f := Iff.rfl

/-- Shrinking-radius Neumann-series inversion of `1 - err` when `err` vanishes on `{x = 0}`. -/
theorem exists_inv_one_sub_of_vanish_x0 {w : ℕ → ℝ} (hw : IsSubmultiplicativeWeight w)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {err : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ)}
    (herr : HasBivariateWeightedL1 w (fun _ ↦ ρ₀) err)
    (herr0 : ∀ j, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j err) = 0) :
    ∃ ρ > 0, ρ ≤ ρ₀ ∧ ∃ v : _root_.PowerSeries (MvPowerSeries (Fin n) ℂ),
      HasBivariateWeightedL1 w (fun _ ↦ ρ) v ∧ (1 - err) * v = 1 := by
  set M := bivariateWeightedNorm w (fun _ ↦ ρ₀) err
  have hM0 : 0 ≤ M := bivariateWeightedNorm_nonneg hw.w_nonneg (fun _ ↦ hρ₀.le) _
  set s := min 1 (1 / (2 * (M + 1)))
  have hs_pos : 0 < s := lt_min one_pos (by positivity); have hs_le1 : s ≤ 1 := min_le_left _ _
  set ρ := s * ρ₀; have hρ_pos : 0 < ρ := mul_pos hs_pos hρ₀
  have hρ_le : ρ ≤ ρ₀ := by simpa using mul_le_mul_of_nonneg_right hs_le1 hρ₀.le
  have hhr : ∀ _ : Fin n, 0 < ρ := fun _ ↦ hρ_pos
  have herr_ρ := hasBivariateWeightedL1_shrink hw.w_nonneg hρ_pos.le hρ_le herr
  let bOneSub : BivariateWeightedPowerSeries w (fun _ ↦ ρ) hw hhr :=
    ⟨1 - err, (hasBivariateWeightedL1_one w _).sub hw.w_nonneg (fun _ ↦ hρ_pos.le) herr_ρ⟩
  have hlt : ‖(1 : BivariateWeightedPowerSeries w (fun _ ↦ ρ) hw hhr) - bOneSub‖ < 1 := by
    change bivariateWeightedNorm w (fun _ ↦ ρ) (1 - (1 - err)) < 1; rw [sub_sub_cancel]
    exact ((bivariateWeightedNorm_scale_le_of_forall_constantCoeff_eq_zero hw.w_nonneg
      (fun _ ↦ hρ₀.le) hs_pos.le hs_le1 herr herr0).trans
      (half_div_mul_le_half_polydisk (min_le_right _ _) hM0)).trans_lt (by norm_num)
  obtain ⟨u, hu⟩ := BivariateWeightedPowerSeries.isUnit_of_norm_sub_one_lt_one hlt
  refine ⟨ρ, hρ_pos, hρ_le, (↑u⁻¹ : BivariateWeightedPowerSeries w (fun _ ↦ ρ) hw hhr).1,
    (↑u⁻¹ : BivariateWeightedPowerSeries w (fun _ ↦ ρ) hw hhr).2, ?_⟩
  have hmul : (u : BivariateWeightedPowerSeries w (fun _ ↦ ρ) hw hhr).1 *
      (↑u⁻¹ : BivariateWeightedPowerSeries w (fun _ ↦ ρ) hw hhr).1 = 1 :=
    congrArg Subtype.val u.mul_inv
  rwa [congrArg Subtype.val hu] at hmul

section InductiveLocal
variable {w : ℝ → ℕ → ℝ} {S : ℝ}
  {hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k)}
  {hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j}
  {h : ℝ} {hh : h ∈ Set.Ico 0 S}

/-- Every element of `bivariateInductiveSubalgebra` with nonzero constant term at `(0, 0)` is a
unit under levelwise root decay `(w k m) ^ (1 / m) → 0`. -/
theorem isUnit_bivariateInductiveSubalgebra_of_constantCoeff_ne_zero
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    {f : bivariateInductiveSubalgebra n w S hw hmono h hh}
    (hf0 : MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff f.1) ≠ 0) : IsUnit f := by
  obtain ⟨k, hk, ρ, hρ, hfk⟩ := f.2; let hwk := hw k ⟨lt_of_le_of_lt hh.1 hk.1, hk.2⟩
  let f0 := _root_.PowerSeries.map (MvPowerSeries.constantCoeff (σ := Fin n)) f.1
  have hf0_mem : HasWeightedL1 (w k) f0 := hfk.mapConstantCoeff hwk.w_nonneg (fun _ ↦ hρ.le)
  have hf0_const : _root_.PowerSeries.constantCoeff f0 ≠ 0 := by
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.PowerSeries.coeff_map,
      _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hf0
  obtain ⟨u0, hu0⟩ := WeightedPowerSeries.isUnit_of_constantCoeff_ne_zero_of_tendsto_root_zero
    (f := (⟨f0, hf0_mem⟩ : WeightedPowerSeries (w k) hwk)) (hroot k hk) hf0_const
  let liftF0 := _root_.PowerSeries.map (MvPowerSeries.C (σ := Fin n)) f0
  let liftU0 := _root_.PowerSeries.map (MvPowerSeries.C (σ := Fin n))
    (↑u0⁻¹ : WeightedPowerSeries (w k) hwk).1
  let err := -(liftU0 * (f.1 - liftF0))
  have herr_mem : HasBivariateWeightedL1 (w k) (fun _ ↦ ρ) err :=
    (((↑u0⁻¹ : WeightedPowerSeries (w k) hwk).2.mapC (fun _ ↦ ρ)).mul hwk (fun _ ↦ hρ.le)
      (hfk.sub hwk.w_nonneg (fun _ ↦ hρ.le) (hf0_mem.mapC (fun _ ↦ ρ)))).neg
  have herr0 : ∀ j, MvPowerSeries.constantCoeff (_root_.PowerSeries.coeff j err) = 0 := fun j ↦ by
    dsimp [err]; rw [map_neg, map_neg, neg_eq_zero, _root_.PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_eq_zero fun kl _ ↦ by
      simp [liftF0, f0, _root_.PowerSeries.coeff_map, MvPowerSeries.constantCoeff_C]
  obtain ⟨ρ', hρ', _, v, hv_mem, hv_mul⟩ := exists_inv_one_sub_of_vanish_x0 hwk hρ herr_mem herr0
  have h1sub : 1 - err = liftU0 * f.1 := by
    have h1 : liftU0 * liftF0 = 1 := by
      have huinv : (↑u0⁻¹ : WeightedPowerSeries (w k) hwk).1 *
          (u0 : WeightedPowerSeries (w k) hwk).1 = 1 :=
        congrArg Subtype.val u0.inv_mul
      rw [congrArg Subtype.val hu0] at huinv
      rw [← map_mul, huinv, map_one]
    dsimp [err]; rw [sub_neg_eq_add, mul_sub, h1]; ring
  refine isUnit_iff_exists_inv'.mpr ⟨⟨v * liftU0, ⟨k, hk, ρ', hρ',
    hv_mem.mul hwk (fun _ ↦ hρ'.le)
      ((↑u0⁻¹ : WeightedPowerSeries (w k) hwk).2.mapC (fun _ ↦ ρ'))⟩⟩, Subtype.ext ?_⟩
  change (v * liftU0) * f.1 = 1; rw [mul_assoc, ← h1sub, mul_comm, hv_mul]

/-- Characterization of units in `bivariateInductiveSubalgebra` under levelwise root decay. -/
theorem isUnit_bivariateInductiveSubalgebra_iff
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (f : bivariateInductiveSubalgebra n w S hw hmono h hh) :
    IsUnit f ↔ MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff f.1) ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ h0 ↦ ?_, isUnit_bivariateInductiveSubalgebra_of_constantCoeff_ne_zero hroot⟩
  subst hu
  have hmul : MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff
      ((u : bivariateInductiveSubalgebra n w S hw hmono h hh) * ↑u⁻¹).1) = 0 := by
    change MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff
      (u.1.1 * (↑u⁻¹ : bivariateInductiveSubalgebra n w S hw hmono h hh).1)) = 0
    rw [map_mul, map_mul, h0, zero_mul]
  exact zero_ne_one (hmul.symm.trans (by simp))

/-- Genuine Mathlib `IsLocalRing` instance on `bivariateInductiveSubalgebra`. -/
theorem isLocalRing_bivariateInductiveSubalgebra
    (hw : ∀ k ∈ Set.Ioo 0 S, IsSubmultiplicativeWeight (w k))
    (hmono : ∀ a b, 0 < a → a ≤ b → b < S → ∀ j, w a j ≤ w b j) (hh : h ∈ Set.Ico 0 S)
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0)) :
    IsLocalRing (bivariateInductiveSubalgebra n w S hw hmono h hh) := by
  have : Nontrivial (bivariateInductiveSubalgebra n w S hw hmono h hh) :=
    ⟨⟨0, 1, fun hEq ↦ zero_ne_one (congrArg Subtype.val hEq)⟩⟩
  refine IsLocalRing.of_nonunits_add fun {a b} ha hb ↦ ?_
  rw [mem_nonunits_iff, isUnit_bivariateInductiveSubalgebra_iff hroot, not_not] at ha hb ⊢
  change MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff (a.1 + b.1)) = 0
  rw [map_add, map_add, ha, hb, add_zero]

/-- Characterization of the maximal ideal of `bivariateInductiveSubalgebra`. -/
theorem mem_maximalIdeal_bivariateInductiveSubalgebra_iff
    (hroot : ∀ k ∈ Set.Ioo h S, Tendsto (fun m : ℕ ↦ (w k m) ^ (1 / (m : ℝ))) atTop (𝓝 0))
    (f : bivariateInductiveSubalgebra n w S hw hmono h hh) :
    let _ : IsLocalRing (bivariateInductiveSubalgebra n w S hw hmono h hh) :=
      isLocalRing_bivariateInductiveSubalgebra hw hmono hh hroot
    f ∈ IsLocalRing.maximalIdeal (bivariateInductiveSubalgebra n w S hw hmono h hh) ↔
      MvPowerSeries.constantCoeff (_root_.PowerSeries.constantCoeff f.1) = 0 := by
  intro _; rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_bivariateInductiveSubalgebra_iff hroot, not_not]

end InductiveLocal

/-! ### Positive and negative witnesses -/

section Witnesses

/-- Positive witness: for every `n : ℕ` and `h ∈ [0, 1)`, the factorial-weighted inductive
bivariate stalk subalgebra is a genuine local ring. -/
theorem isLocalRing_bivariateInductiveSubalgebra_factorialWeight (n : ℕ) {h : ℝ}
    (hh : h ∈ Set.Ico (0 : ℝ) 1) :
    IsLocalRing (bivariateInductiveSubalgebra n factorialWeight 1
      (fun _ hk ↦ isSubmultiplicativeWeight_factorialWeight hk.1)
      (fun _ _ ha hab _ j ↦ factorialWeight_mono ha hab j) h hh) :=
  isLocalRing_bivariateInductiveSubalgebra
    (fun _ hk ↦ isSubmultiplicativeWeight_factorialWeight hk.1)
    (fun _ _ ha hab _ j ↦ factorialWeight_mono ha hab j) hh
    (fun _ hk ↦ tendsto_rpow_inv_factorialWeight_zero (lt_of_le_of_lt hh.1 hk.1))

/-- Negative witness: on `Fin 1`, the geometric series `∑_k X_0^k` does not have finite polydisk
$\ell^1$ norm at radius `r 0 = 1`. -/
theorem not_hasPolydiskL1_geomSeries :
    ¬ HasPolydiskL1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 →₀ ℕ ↦ (1 : ℂ)) := by
  intro hsum
  have h1 : Summable fun k : ℕ ↦
      ‖MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) k) (fun _ : Fin 1 →₀ ℕ ↦ (1 : ℂ))‖ *
        polydiskWeight (fun _ : Fin 1 ↦ (1 : ℝ)) (Finsupp.single (0 : Fin 1) k) :=
    hsum.comp_injective (Finsupp.single_injective (0 : Fin 1))
  have hconst : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    refine h1.congr fun k ↦ ?_
    change ‖(1 : ℂ)‖ * polydiskWeight (fun _ : Fin 1 ↦ (1 : ℝ)) (Finsupp.single (0 : Fin 1) k) = 1
    simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconst.tendsto_atTop_zero)

end Witnesses

end BivariateWeightedL1

end PaperLib.PowerSeries
