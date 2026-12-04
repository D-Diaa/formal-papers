module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# The Univariate Szász–Mirakjan–Kantorovich Operator on `[0, ∞)`

This file defines the Poisson basis weights `MeasureTheory.szaszWeight`, the uniform partition cells
`MeasureTheory.szaszKantorovichCell`, and the pointwise univariate Szász–Mirakjan–Kantorovich (SMK)
operator `MeasureTheory.szaszKantorovichFn` acting on real-valued functions on `[0, ∞)`, following
O. Szász (1950) and P. L. Butzer (1954); see also F. Altomare and M. Campiti (1994) and
F. Altomare, M. Cappelletti Montano, and V. Leonessa (2013).

We establish the discrete Poisson partition of unity `∑' k, szaszWeight n k x = 1`, the dual
half-line Gamma/Erlang integral `∫ x in Set.Ici 0, szaszWeight n k x = 1 / n` for `1 ≤ n`,
pairwise disjointness and `[0, ∞)`-tiling of the Kantorovich cells `[k / n, (k + 1) / n)`,
elementary algebraic, positivity, monotonicity, Borel measurability, and half-line continuity
properties of `szaszKantorovichFn`, the exact first, second raw, and second central Korovkin moment
identities, and quantitative Shisha–Mond / Chebyshev localization together with pointwise
convergence on `[0, ∞)` for bounded continuous functions.

## Main declarations

* `MeasureTheory.szaszWeight`: the Poisson weight `exp (-n * x) * (n * x) ^ k / k!`.
* `MeasureTheory.hasSum_szaszWeight`, `MeasureTheory.tsum_szaszWeight`: discrete partition of unity
  `∑' k, szaszWeight n k x = 1`.
* `MeasureTheory.integral_Ici_szaszWeight`: half-line integral
  `∫ x in Set.Ici 0, szaszWeight n k x = 1 / n` for `1 ≤ n`.
* `MeasureTheory.szaszKantorovichCell`: the half-open cell `[k / n, (k + 1) / n)`.
* `MeasureTheory.pairwise_disjoint_szaszKantorovichCell`,
  `MeasureTheory.iUnion_szaszKantorovichCell`, `MeasureTheory.volume_szaszKantorovichCell`:
  disjoint tiling of `Set.Ici 0` into cells of Lebesgue measure `1 / n`.
* `MeasureTheory.szaszKantorovichFn`: the pointwise SMK operator
  `(K_n g)(x) = n * ∑' k, szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t`.
* `MeasureTheory.measurable_szaszKantorovichFn`,
  `MeasureTheory.continuousOn_szaszKantorovichFn_of_bdd`: Borel measurability and half-line
  continuity for bounded functions.
* `MeasureTheory.szaszKantorovichFn_id`, `MeasureTheory.szaszKantorovichFn_sq`,
  `MeasureTheory.szaszKantorovichFn_sub_sq`: exact first, second, and central moment formulas.
* `MeasureTheory.abs_szaszKantorovichFn_sub_le_of_osc`,
  `MeasureTheory.tendsto_szaszKantorovichFn_of_continuousOn_of_bdd`: quantitative localization and
  pointwise convergence on `Set.Ici 0`.
-/

@[expose] public section

open Filter Function Set Topology ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Poisson weights and dual normalizations -/

/-- The Szász–Mirakjan Poisson basis weight `p_{n, k}(x) = exp (-n * x) * (n * x) ^ k / k!`. -/
noncomputable def szaszWeight (n k : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(n : ℝ) * x) * ((n : ℝ) * x) ^ k / (Nat.factorial k : ℝ)

theorem szaszWeight_def (n k : ℕ) (x : ℝ) :
    szaszWeight n k x =
      Real.exp (-(n : ℝ) * x) * ((n : ℝ) * x) ^ k / (Nat.factorial k : ℝ) :=
  rfl

@[simp, grind =]
theorem szaszWeight_zero_right (n : ℕ) (x : ℝ) :
    szaszWeight n 0 x = Real.exp (-(n : ℝ) * x) := by
  simp [szaszWeight]

@[simp, grind =]
theorem szaszWeight_at_zero (n k : ℕ) :
    szaszWeight n k 0 = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [szaszWeight]
  · simp [szaszWeight, hk, zero_pow hk]

@[simp, grind =]
theorem szaszWeight_zero_left (k : ℕ) (x : ℝ) :
    szaszWeight 0 k x = if k = 0 then 1 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [szaszWeight]
  · simp [szaszWeight, hk, zero_pow hk]

/-- For `x ≥ 0`, every Poisson weight `szaszWeight n k x` is nonnegative. -/
theorem szaszWeight_nonneg (n k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ szaszWeight n k x := by
  rw [szaszWeight_def]
  positivity

/-- Continuous dependence of `x ↦ szaszWeight n k x` on `ℝ`. -/
@[fun_prop]
theorem continuous_szaszWeight (n k : ℕ) : Continuous (szaszWeight n k) := by
  unfold szaszWeight
  fun_prop

/-- Borel measurability of `x ↦ szaszWeight n k x` on `ℝ`. -/
@[fun_prop]
theorem measurable_szaszWeight (n k : ℕ) : Measurable (szaszWeight n k) :=
  (continuous_szaszWeight n k).measurable

/-- Discrete partition of unity: for every `n : ℕ` and `x : ℝ`, the Poisson weights sum to `1`. -/
theorem hasSum_szaszWeight (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ szaszWeight n k x) 1 := by
  have hexp :=
    (NormedSpace.expSeries_div_hasSum_exp ((n : ℝ) * x)).mul_left (Real.exp (-(n : ℝ) * x))
  convert hexp using 1
  · ext k
    rw [szaszWeight_def, mul_div_assoc]
  · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]
    ring_nf
    exact Real.exp_zero.symm

/-- Summability of `k ↦ szaszWeight n k x` for every `n : ℕ` and `x : ℝ`. -/
theorem summable_szaszWeight (n : ℕ) (x : ℝ) :
    Summable (fun k : ℕ ↦ szaszWeight n k x) :=
  (hasSum_szaszWeight n x).summable

@[simp]
theorem tsum_szaszWeight (n : ℕ) (x : ℝ) :
    (∑' k : ℕ, szaszWeight n k x) = 1 :=
  (hasSum_szaszWeight n x).tsum_eq

/-- For `x ≥ 0`, every Poisson weight satisfies `szaszWeight n k x ≤ 1`. -/
theorem szaszWeight_le_one (n k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    szaszWeight n k x ≤ 1 := by
  rw [← tsum_szaszWeight n x]
  exact Summable.le_tsum (summable_szaszWeight n x) k fun j _ ↦ szaszWeight_nonneg n j hx

private lemma szaszWeight_eq_inv_mul_gammaPDFReal {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    szaszWeight n k x = ((n : ℝ)⁻¹) * gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x := by
  have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [gammaPDFReal_nat_eq hk1 hx, Nat.add_sub_cancel, szaszWeight_def]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [mul_pow, pow_succ, neg_mul]
  field_simp

/-- Integrability of `szaszWeight n k` on the nonnegative half-line `Set.Ici 0` for `1 ≤ n`. -/
theorem integrableOn_Ici_szaszWeight {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    IntegrableOn (szaszWeight n k) (Ici (0 : ℝ)) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hint : IntegrableOn (fun x ↦ ((n : ℝ)⁻¹) * gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x)
      (Ici (0 : ℝ)) :=
    ((integrable_gammaPDFReal hk_pos hn_pos).const_mul ((n : ℝ)⁻¹)).integrableOn
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
  exact (szaszWeight_eq_inv_mul_gammaPDFReal hn k hx).symm

/-- Half-line mass identity: for `1 ≤ n` and every `k : ℕ`,
`∫ x in Set.Ici 0, szaszWeight n k x = 1 / n`. -/
theorem integral_Ici_szaszWeight {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∫ x in Ici (0 : ℝ), szaszWeight n k x) = 1 / (n : ℝ) := by
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcongr :
      (∫ x in Ici (0 : ℝ), szaszWeight n k x) =
        ∫ x in Ici (0 : ℝ), ((n : ℝ)⁻¹) * gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x :=
    setIntegral_congr_fun measurableSet_Ici fun x hx ↦
      szaszWeight_eq_inv_mul_gammaPDFReal hn k hx
  rw [hcongr, integral_const_mul]
  have hcompl : ∀ x : ℝ, ¬ 0 ≤ x → gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x = 0 := by
    intro x hx
    rw [gammaPDFReal, ite_eq_right hx]
  have hfull :
      (∫ x in Ici (0 : ℝ), gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x) =
        ∫ x, gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1 with x
    by_cases hx : 0 ≤ x
    · have hx' : x ∈ Ici (0 : ℝ) := hx
      rw [indicator_of_mem hx']
    · have hx' : x ∉ Ici (0 : ℝ) := hx
      rw [indicator_of_notMem hx', hcompl x hx]
  have hint_one : (∫ x, gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (gammaPDFReal_nonneg hk_pos hn_pos))
      (measurable_gammaPDFReal _ _).aestronglyMeasurable]
    have hlin : (∫⁻ x, ENNReal.ofReal (gammaPDFReal ((k + 1 : ℕ) : ℝ) (n : ℝ) x)) = 1 :=
      lintegral_gammaPDF_eq_one hk_pos hn_pos
    rw [hlin, ENNReal.toReal_one]
  rw [hfull, hint_one, mul_one, one_div]

/-- Extended nonnegative Lebesgue integral of `szaszWeight n k` over `Set.Ici 0` for `1 ≤ n`. -/
theorem lintegral_Ici_szaszWeight {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (szaszWeight n k x)) = ENNReal.ofReal (1 / (n : ℝ)) := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] szaszWeight n k :=
    (ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ szaszWeight_nonneg n k hx
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ici_szaszWeight hn k) hnonneg,
    integral_Ici_szaszWeight hn k]

/-! ### Kantorovich partition cells on `[0, ∞)` -/

/-- The `k`-th Kantorovich partition cell `[k / n, (k + 1) / n)` at scale `n`. -/
noncomputable def szaszKantorovichCell (n k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ))

theorem szaszKantorovichCell_def (n k : ℕ) :
    szaszKantorovichCell n k = Ico ((k : ℝ) / (n : ℝ)) (((k : ℝ) + 1) / (n : ℝ)) :=
  rfl

/-- Every Kantorovich cell is Borel measurable. -/
theorem measurableSet_szaszKantorovichCell (n k : ℕ) :
    MeasurableSet (szaszKantorovichCell n k) :=
  measurableSet_Ico

/-- Every Kantorovich cell lies inside the nonnegative half-line `Set.Ici 0`. -/
theorem szaszKantorovichCell_subset_Ici (n k : ℕ) :
    szaszKantorovichCell n k ⊆ Ici (0 : ℝ) := by
  intro t ht
  exact le_trans (by positivity) ht.1

/-- For `1 ≤ n`, the Kantorovich cells `(szaszKantorovichCell n k)_{k : ℕ}` are pairwise
disjoint. -/
theorem pairwise_disjoint_szaszKantorovichCell {n : ℕ} (hn : 1 ≤ n) :
    Pairwise (Disjoint on szaszKantorovichCell n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have haux : ∀ (i j : ℕ), i < j →
      Disjoint (szaszKantorovichCell n i) (szaszKantorovichCell n j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hij
    have hle : ((i : ℝ) + 1) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hij' hn_pos.le
    exact (lt_of_lt_of_le hti.2 hle).not_ge htj.1
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact haux i j hlt
  · exact (hij rfl).elim
  · exact (haux j i hgt).symm

/-- For `1 ≤ n`, the Kantorovich cells partition the nonnegative half-line `Set.Ici 0`. -/
theorem iUnion_szaszKantorovichCell {n : ℕ} (hn : 1 ≤ n) :
    (⋃ k : ℕ, szaszKantorovichCell n k) = Ici (0 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  ext t
  simp only [mem_iUnion, mem_Ici]
  constructor
  · rintro ⟨k, ht⟩
    exact szaszKantorovichCell_subset_Ici n k ht
  · intro ht
    refine ⟨⌊(n : ℝ) * t⌋₊, ?_, ?_⟩
    · rw [div_le_iff₀ hn_pos, mul_comm]
      exact Nat.floor_le (by positivity)
    · rw [lt_div_iff₀ hn_pos, mul_comm]
      exact Nat.lt_floor_add_one ((n : ℝ) * t)

/-- Lebesgue measure of the `k`-th Kantorovich cell at scale `n ≥ 1`. -/
theorem volume_szaszKantorovichCell {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    volume (szaszKantorovichCell n k) = ENNReal.ofReal (1 / (n : ℝ)) := by
  rw [szaszKantorovichCell_def, Real.volume_Ico]
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  field_simp
  ring

/-- Real Lebesgue measure of `szaszKantorovichCell n k` for `1 ≤ n`. -/
theorem volume_real_szaszKantorovichCell {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    volume.real (szaszKantorovichCell n k) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  rw [measureReal_def, volume_szaszKantorovichCell hn k, ENNReal.toReal_ofReal hn_pos]

/-! ### Pointwise Szász–Mirakjan–Kantorovich operator -/

/-- The pointwise univariate Szász–Mirakjan–Kantorovich operator on `ℝ → ℝ`:
`(K_n g)(x) = n * ∑' k : ℕ, szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t`. -/
noncomputable def szaszKantorovichFn (n : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (n : ℝ) * ∑' k : ℕ, szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t

theorem szaszKantorovichFn_def (n : ℕ) (g : ℝ → ℝ) :
    szaszKantorovichFn n g =
      fun x ↦ (n : ℝ) * ∑' k : ℕ, szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t :=
  rfl

theorem szaszKantorovichFn_apply (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    szaszKantorovichFn n g x =
      (n : ℝ) * ∑' k : ℕ, szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t :=
  rfl

@[simp, grind =]
theorem szaszKantorovichFn_zero_left (g : ℝ → ℝ) (x : ℝ) :
    szaszKantorovichFn 0 g x = 0 := by
  simp [szaszKantorovichFn]

@[simp, grind =]
theorem szaszKantorovichFn_zero_fun (n : ℕ) (x : ℝ) :
    szaszKantorovichFn n (0 : ℝ → ℝ) x = 0 := by
  simp [szaszKantorovichFn]

/-- Almost-everywhere congruence on `Set.Ici 0`: if `g₁ =ᵐ[volume.restrict (Set.Ici 0)] g₂`,
then `szaszKantorovichFn n g₁ x = szaszKantorovichFn n g₂ x` for every `n : ℕ` and `x : ℝ`. -/
theorem szaszKantorovichFn_congr_ae {n : ℕ} {g₁ g₂ : ℝ → ℝ}
    (h : g₁ =ᵐ[volume.restrict (Ici (0 : ℝ))] g₂) (x : ℝ) :
    szaszKantorovichFn n g₁ x = szaszKantorovichFn n g₂ x := by
  simp only [szaszKantorovichFn_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1
  exact setIntegral_congr_ae (measurableSet_szaszKantorovichCell n k)
    ((ae_restrict_iff' measurableSet_Ici).mp h |>.mono fun t ht htk ↦
      ht (szaszKantorovichCell_subset_Ici n k htk))

/-- Preservation of constants: for `1 ≤ n`, `szaszKantorovichFn n (fun _ ↦ c) x = c`. -/
@[simp]
theorem szaszKantorovichFn_const {n : ℕ} (hn : 1 ≤ n) (c x : ℝ) :
    szaszKantorovichFn n (fun _ ↦ c) x = c := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  simp only [szaszKantorovichFn_apply, setIntegral_const, smul_eq_mul,
    volume_real_szaszKantorovichCell hn]
  have hterm : (fun k : ℕ ↦ szaszWeight n k x * (1 / (n : ℝ) * c)) =
      fun k : ℕ ↦ (c / (n : ℝ)) * szaszWeight n k x := by
    ext k
    ring
  rw [hterm, tsum_mul_left, tsum_szaszWeight, mul_one]
  field_simp

/-- Scalar homogeneity of `szaszKantorovichFn`. -/
theorem szaszKantorovichFn_smul (n : ℕ) (c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    szaszKantorovichFn n (fun t ↦ c * g t) x = c * szaszKantorovichFn n g x := by
  simp only [szaszKantorovichFn_apply, integral_const_mul]
  have hterm : (fun k : ℕ ↦ szaszWeight n k x * (c * ∫ t in szaszKantorovichCell n k, g t)) =
      fun k : ℕ ↦ c * (szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t) := by
    ext k
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Negation compatibility of `szaszKantorovichFn`. -/
theorem szaszKantorovichFn_neg (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    szaszKantorovichFn n (fun t ↦ -g t) x = -szaszKantorovichFn n g x := by
  simpa using szaszKantorovichFn_smul n (-1) g x

/-- Additivity of `szaszKantorovichFn` under cell integrability and pointwise summability. -/
theorem szaszKantorovichFn_add (n : ℕ) {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (hi₁ : ∀ k, IntegrableOn g₁ (szaszKantorovichCell n k))
    (hi₂ : ∀ k, IntegrableOn g₂ (szaszKantorovichCell n k))
    (hs₁ : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g₁ t))
    (hs₂ : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g₂ t)) :
    szaszKantorovichFn n (fun t ↦ g₁ t + g₂ t) x =
      szaszKantorovichFn n g₁ x + szaszKantorovichFn n g₂ x := by
  simp only [szaszKantorovichFn_apply]
  have hterm :
      (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (g₁ t + g₂ t)) =
        fun k : ℕ ↦
          szaszWeight n k x * (∫ t in szaszKantorovichCell n k, g₁ t) +
            szaszWeight n k x * (∫ t in szaszKantorovichCell n k, g₂ t) := by
    ext k
    rw [integral_add (hi₁ k) (hi₂ k), mul_add]
  rw [hterm, hs₁.tsum_add hs₂, mul_add]

/-- Subtractivity of `szaszKantorovichFn` under cell integrability and pointwise summability. -/
theorem szaszKantorovichFn_sub (n : ℕ) {g₁ g₂ : ℝ → ℝ} {x : ℝ}
    (hi₁ : ∀ k, IntegrableOn g₁ (szaszKantorovichCell n k))
    (hi₂ : ∀ k, IntegrableOn g₂ (szaszKantorovichCell n k))
    (hs₁ : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g₁ t))
    (hs₂ : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g₂ t)) :
    szaszKantorovichFn n (fun t ↦ g₁ t - g₂ t) x =
      szaszKantorovichFn n g₁ x - szaszKantorovichFn n g₂ x := by
  have hsub : (fun t ↦ g₁ t - g₂ t) = fun t ↦ g₁ t + (-1 : ℝ) * g₂ t := by
    ext t; ring
  have hs₂' : Summable (fun k : ℕ ↦
      szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (-1 : ℝ) * g₂ t) := by
    have heq : (fun k : ℕ ↦
        szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (-1 : ℝ) * g₂ t) =
        fun k : ℕ ↦ -(szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g₂ t) := by
      ext k
      rw [integral_const_mul]
      ring
    rw [heq]
    exact hs₂.neg
  rw [hsub, szaszKantorovichFn_add n hi₁ (fun k ↦ (hi₂ k).const_mul (-1)) hs₁ hs₂',
    szaszKantorovichFn_smul]
  ring

/-- Positivity: if `0 ≤ᵐ[volume.restrict (Set.Ici 0)] g` and `0 ≤ x`, then
`0 ≤ szaszKantorovichFn n g x` (without requiring summability). -/
theorem szaszKantorovichFn_nonneg (n : ℕ) {g : ℝ → ℝ}
    (hg : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ szaszKantorovichFn n g x := by
  rw [szaszKantorovichFn_apply]
  refine mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun k ↦ ?_)
  refine mul_nonneg (szaszWeight_nonneg n k hx) (setIntegral_nonneg_of_ae_restrict ?_)
  have hg' := (ae_restrict_iff' measurableSet_Ici).mp hg
  exact (ae_restrict_iff' (measurableSet_szaszKantorovichCell n k)).mpr
    (hg'.mono fun t ht htk ↦ ht (szaszKantorovichCell_subset_Ici n k htk))

/-- Monotonicity of `szaszKantorovichFn` on `x ≥ 0` under cell integrability and summability. -/
theorem szaszKantorovichFn_mono (n : ℕ) {g₁ g₂ : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hle : g₁ ≤ᵐ[volume.restrict (Ici (0 : ℝ))] g₂)
    (hi₁ : ∀ k, IntegrableOn g₁ (szaszKantorovichCell n k))
    (hi₂ : ∀ k, IntegrableOn g₂ (szaszKantorovichCell n k))
    (hs₁ : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g₁ t))
    (hs₂ : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g₂ t)) :
    szaszKantorovichFn n g₁ x ≤ szaszKantorovichFn n g₂ x := by
  have hdiff : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] fun t ↦ g₂ t - g₁ t :=
    hle.mono fun t ht ↦ sub_nonneg.mpr ht
  have hnn := szaszKantorovichFn_nonneg n hdiff hx
  rw [szaszKantorovichFn_sub n hi₂ hi₁ hs₂ hs₁] at hnn
  linarith

/-- Pointwise modulus bound `|szaszKantorovichFn n g x| ≤ szaszKantorovichFn n |g| x` for `x ≥ 0`
when the absolute-value SMK series is summable. -/
theorem abs_szaszKantorovichFn_le (n : ℕ) {g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (habs : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, |g t|)) :
    |szaszKantorovichFn n g x| ≤ szaszKantorovichFn n (fun t ↦ |g t|) x := by
  rw [szaszKantorovichFn_apply, szaszKantorovichFn_apply, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  have hterm : ∀ k : ℕ,
      ‖szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t‖ ≤
        szaszWeight n k x * ∫ t in szaszKantorovichCell n k, |g t| := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg n k hx)]
    refine mul_le_mul_of_nonneg_left ?_ (szaszWeight_nonneg n k hx)
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
  have hsum : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t) :=
    Summable.of_norm_bounded habs hterm
  simpa [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm hsum.norm).trans
    (hsum.norm.tsum_le_tsum hterm habs)

/-- Borel measurability of `szaszKantorovichFn n g` for every `n : ℕ` and arbitrary `g : ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_szaszKantorovichFn (n : ℕ) (g : ℝ → ℝ) :
    Measurable (szaszKantorovichFn n g) := by
  unfold szaszKantorovichFn
  refine measurable_const.mul (Measurable.tsum fun k ↦ ?_)
  exact (measurable_szaszWeight n k).mul measurable_const

/-! ### Bounded functions on `[0, ∞)`: summability, uniform bound, and continuity -/

/-- If `g` is bounded in norm by `M` a.e. on `Set.Ici 0`, then for `1 ≤ n` each cell integral of
`|g|` is at most `M / n`. -/
theorem integral_abs_szaszKantorovichCell_le_of_ae_bdd {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |g t| ≤ M) (k : ℕ) :
    (∫ t in szaszKantorovichCell n k, |g t|) ≤ M / (n : ℝ) := by
  by_cases hint : IntegrableOn (fun t ↦ |g t|) (szaszKantorovichCell n k)
  · have hbdd_cell : ∀ᵐ t ∂volume.restrict (szaszKantorovichCell n k), |g t| ≤ M := by
      have h' := (ae_restrict_iff' measurableSet_Ici).mp hbdd
      exact (ae_restrict_iff' (measurableSet_szaszKantorovichCell n k)).mpr
        (h'.mono fun t ht htk ↦ ht (szaszKantorovichCell_subset_Ici n k htk))
    have hconst : IntegrableOn (fun _ : ℝ ↦ M) (szaszKantorovichCell n k) :=
      integrableOn_const (by rw [volume_szaszKantorovichCell hn k]; exact ENNReal.ofReal_ne_top)
    calc
      (∫ t in szaszKantorovichCell n k, |g t|)
          ≤ ∫ _ in szaszKantorovichCell n k, M := integral_mono_ae hint hconst hbdd_cell
      _ = M / (n : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_szaszKantorovichCell hn k]
          ring
  · rw [integral_undef hint]
    positivity

/-- Summability of the absolute SMK series for any function a.e. bounded on `Set.Ici 0`. -/
theorem summable_szaszKantorovich_abs_of_ae_bdd {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |g t| ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, |g t|) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (szaszWeight_nonneg n k hx) (integral_nonneg fun _ ↦ abs_nonneg _))
    (fun k ↦ mul_le_mul_of_nonneg_left
      (integral_abs_szaszKantorovichCell_le_of_ae_bdd hn hM hbdd k)
      (szaszWeight_nonneg n k hx))
    ((summable_szaszWeight n x).mul_right (M / (n : ℝ)))

/-- Summability of the SMK series for any function a.e. bounded on `Set.Ici 0`. -/
theorem summable_szaszKantorovich_of_ae_bdd {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |g t| ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, g t) := by
  refine Summable.of_norm_bounded (summable_szaszKantorovich_abs_of_ae_bdd hn hM hbdd hx) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg n k hx)]
  refine mul_le_mul_of_nonneg_left ?_ (szaszWeight_nonneg n k hx)
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g

/-- Uniform `L^∞` contractivity bound on `Set.Ici 0`: if `|g| ≤ M` a.e. on `Set.Ici 0` (`0 ≤ M`),
then `|szaszKantorovichFn n g x| ≤ M` for all `x ≥ 0`. -/
theorem abs_szaszKantorovichFn_le_of_ae_bdd (n : ℕ) {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |g t| ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    |szaszKantorovichFn n g x| ≤ M := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using hM
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have habs := summable_szaszKantorovich_abs_of_ae_bdd hn hM hbdd hx
    calc
      |szaszKantorovichFn n g x|
          ≤ szaszKantorovichFn n (fun t ↦ |g t|) x := abs_szaszKantorovichFn_le n hx habs
      _ = (n : ℝ) * ∑' k : ℕ, szaszWeight n k x * ∫ t in szaszKantorovichCell n k, |g t| := rfl
      _ ≤ (n : ℝ) * ∑' k : ℕ, szaszWeight n k x * (M / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
            exact habs.tsum_le_tsum
              (fun k ↦ mul_le_mul_of_nonneg_left
                (integral_abs_szaszKantorovichCell_le_of_ae_bdd hn hM hbdd k)
                (szaszWeight_nonneg n k hx))
              ((summable_szaszWeight n x).mul_right (M / (n : ℝ)))
      _ = M := by
            rw [tsum_mul_right, tsum_szaszWeight, one_mul]
            field_simp

/-- Half-line continuity: if `g` is a.e. bounded on `Set.Ici 0`, then `szaszKantorovichFn n g` is
continuous on `Set.Ici 0` (proved via the Weierstrass M-test on compact intervals `[0, R]`). -/
theorem continuousOn_szaszKantorovichFn_of_ae_bdd (n : ℕ) {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |g t| ≤ M) :
    ContinuousOn (szaszKantorovichFn n g) (Ici (0 : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : szaszKantorovichFn 0 g = 0 := funext fun x ↦ szaszKantorovichFn_zero_left g x
    rw [hzero]
    exact continuousOn_const
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    intro x₀ hx₀
    have hcont_Icc : ContinuousOn (szaszKantorovichFn n g) (Icc 0 (x₀ + 1)) := by
      unfold szaszKantorovichFn
      refine continuousOn_const.mul ?_
      refine continuousOn_tsum
        (fun k ↦ ((continuous_szaszWeight n k).mul continuous_const).continuousOn)
        ((NormedSpace.expSeries_div_hasSum_exp ((n : ℝ) * (x₀ + 1))).summable.mul_left
          (M / (n : ℝ))) ?_
      intro k x hx
      have hcell : |∫ t in szaszKantorovichCell n k, g t| ≤ M / (n : ℝ) := by
        calc
          |∫ t in szaszKantorovichCell n k, g t|
              ≤ ∫ t in szaszKantorovichCell n k, |g t| := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g
          _ ≤ M / (n : ℝ) := integral_abs_szaszKantorovichCell_le_of_ae_bdd hn hM hbdd k
      have hexp_le : Real.exp (-(n : ℝ) * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx.1
        linarith
      have hpow_le : ((n : ℝ) * x) ^ k ≤ ((n : ℝ) * (x₀ + 1)) ^ k :=
        pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n) hx.1)
          (mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg n)) k
      have hw_le : szaszWeight n k x ≤ ((n : ℝ) * (x₀ + 1)) ^ k / (Nat.factorial k : ℝ) := by
        rw [szaszWeight_def]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        calc
          Real.exp (-(n : ℝ) * x) * ((n : ℝ) * x) ^ k
              ≤ 1 * ((n : ℝ) * (x₀ + 1)) ^ k :=
                mul_le_mul hexp_le hpow_le (pow_nonneg (mul_nonneg (Nat.cast_nonneg n) hx.1) k)
                  zero_le_one
          _ = ((n : ℝ) * (x₀ + 1)) ^ k := one_mul _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (szaszWeight_nonneg n k hx.1), mul_comm]
      exact mul_le_mul hcell hw_le (szaszWeight_nonneg n k hx.1) (by positivity)
    have hnhds : Icc (0 : ℝ) (x₀ + 1) ∈ 𝓝[Ici (0 : ℝ)] x₀ := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      refine ⟨Iio (x₀ + 1), Iio_mem_nhds (by linarith [mem_Ici.mp hx₀]), ?_⟩
      intro y hy
      exact ⟨hy.2, le_of_lt hy.1⟩
    exact (hcont_Icc x₀ ⟨hx₀, by linarith [mem_Ici.mp hx₀]⟩).mono_of_mem_nhdsWithin hnhds

/-- Pointwise-bounded specialization of `continuousOn_szaszKantorovichFn_of_ae_bdd`. -/
theorem continuousOn_szaszKantorovichFn_of_bdd (n : ℕ) {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |g t| ≤ M) :
    ContinuousOn (szaszKantorovichFn n g) (Ici (0 : ℝ)) :=
  continuousOn_szaszKantorovichFn_of_ae_bdd n hM
    ((ae_restrict_mem measurableSet_Ici).mono hbdd)

/-! ### Exact Korovkin moments and quantitative pointwise convergence -/

private lemma hasSum_mul_szaszWeight (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * szaszWeight n k x) ((n : ℝ) * x) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  have hcongr :
      (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * szaszWeight n (k + 1) x) =
        fun k : ℕ ↦ ((n : ℝ) * x) * szaszWeight n k x := by
    ext k
    rw [szaszWeight_def, szaszWeight_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hcongr]
  simpa using (hasSum_szaszWeight n x).mul_left ((n : ℝ) * x)

private lemma hasSum_falling_two_szaszWeight (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * szaszWeight n k x) (((n : ℝ) * x) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  have hinit :
      (∑ i ∈ Finset.range 2, (i : ℝ) * ((i : ℝ) - 1) * szaszWeight n i x) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hinit, sub_zero]
  have hcongr :
      (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * szaszWeight n (k + 2) x) =
        fun k : ℕ ↦ (((n : ℝ) * x) ^ 2) * szaszWeight n k x := by
    ext k
    rw [szaszWeight_def, szaszWeight_def, Nat.factorial_succ (k + 1), Nat.factorial_succ k]
    push_cast
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [pow_add]
    field_simp
    ring
  rw [hcongr]
  simpa using (hasSum_szaszWeight n x).mul_left (((n : ℝ) * x) ^ 2)

private lemma hasSum_sq_szaszWeight (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (k : ℝ) ^ 2 * szaszWeight n k x) (((n : ℝ) * x) ^ 2 + (n : ℝ) * x) := by
  have heq : (fun k : ℕ ↦ (k : ℝ) ^ 2 * szaszWeight n k x) =
      fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) * szaszWeight n k x + (k : ℝ) * szaszWeight n k x := by
    ext k
    ring
  rw [heq]
  exact (hasSum_falling_two_szaszWeight n x).add (hasSum_mul_szaszWeight n x)

private lemma integral_szaszKantorovichCell_id {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∫ t in szaszKantorovichCell n k, t) = (2 * (k : ℝ) + 1) / (2 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (k : ℝ) / (n : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  rw [szaszKantorovichCell_def, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, integral_id]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp
  ring

private lemma integral_szaszKantorovichCell_sq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∫ t in szaszKantorovichCell n k, t ^ 2) =
      (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) / (3 * (n : ℝ) ^ 3) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (k : ℝ) / (n : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  rw [szaszKantorovichCell_def, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hle, integral_pow]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  norm_num
  field_simp
  ring

/-- Summability of the first-moment SMK series `k ↦ szaszWeight n k x * ∫_{I_{n, k}} t dt`
for `1 ≤ n`. -/
theorem summable_szaszKantorovich_id {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t) := by
  have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t) =
      fun k : ℕ ↦ (1 / (n : ℝ) ^ 2) * ((k : ℝ) * szaszWeight n k x) +
        (1 / (2 * (n : ℝ) ^ 2)) * szaszWeight n k x := by
    ext k
    rw [integral_szaszKantorovichCell_id hn k]
    ring
  rw [heq]
  exact ((hasSum_mul_szaszWeight n x).summable.mul_left _).add
    ((summable_szaszWeight n x).mul_left _)

/-- Summability of the second-moment SMK series `k ↦ szaszWeight n k x * ∫_{I_{n, k}} t^2 dt`
for `1 ≤ n`. -/
theorem summable_szaszKantorovich_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t ^ 2) := by
  have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t ^ 2) =
      fun k : ℕ ↦ (1 / (n : ℝ) ^ 3) * ((k : ℝ) ^ 2 * szaszWeight n k x) +
        ((1 / (n : ℝ) ^ 3) * ((k : ℝ) * szaszWeight n k x) +
          (1 / (3 * (n : ℝ) ^ 3)) * szaszWeight n k x) := by
    ext k
    rw [integral_szaszKantorovichCell_sq hn k]
    ring
  rw [heq]
  exact ((hasSum_sq_szaszWeight n x).summable.mul_left _).add
    (((hasSum_mul_szaszWeight n x).summable.mul_left _).add
      ((summable_szaszWeight n x).mul_left _))

/-- Exact first moment of the Szász–Mirakjan–Kantorovich operator (`1 ≤ n`):
`szaszKantorovichFn n id x = x + 1 / (2 * n)`. -/
@[simp, grind =]
theorem szaszKantorovichFn_id {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    szaszKantorovichFn n id x = x + 1 / (2 * (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  rw [szaszKantorovichFn_apply]
  have hsum : HasSum (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t)
      ((1 / (n : ℝ) ^ 2) * ((n : ℝ) * x) + (1 / (2 * (n : ℝ) ^ 2)) * 1) := by
    have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t) =
        fun k : ℕ ↦ (1 / (n : ℝ) ^ 2) * ((k : ℝ) * szaszWeight n k x) +
          (1 / (2 * (n : ℝ) ^ 2)) * szaszWeight n k x := by
      ext k
      rw [integral_szaszKantorovichCell_id hn k]
      ring
    rw [heq]
    exact ((hasSum_mul_szaszWeight n x).mul_left _).add ((hasSum_szaszWeight n x).mul_left _)
  rw [show (fun t : ℝ ↦ id t) = fun t ↦ t from rfl, hsum.tsum_eq]
  field_simp

/-- Exact second raw moment of the Szász–Mirakjan–Kantorovich operator (`1 ≤ n`):
`szaszKantorovichFn n (fun t ↦ t ^ 2) x = x ^ 2 + 2 * x / n + 1 / (3 * n ^ 2)`. -/
@[simp, grind =]
theorem szaszKantorovichFn_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    szaszKantorovichFn n (fun t ↦ t ^ 2) x =
      x ^ 2 + 2 * x / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  rw [szaszKantorovichFn_apply]
  have hsum : HasSum (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t ^ 2)
      ((1 / (n : ℝ) ^ 3) * (((n : ℝ) * x) ^ 2 + (n : ℝ) * x) +
        ((1 / (n : ℝ) ^ 3) * ((n : ℝ) * x) + (1 / (3 * (n : ℝ) ^ 3)) * 1)) := by
    have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t ^ 2) =
        fun k : ℕ ↦ (1 / (n : ℝ) ^ 3) * ((k : ℝ) ^ 2 * szaszWeight n k x) +
          ((1 / (n : ℝ) ^ 3) * ((k : ℝ) * szaszWeight n k x) +
            (1 / (3 * (n : ℝ) ^ 3)) * szaszWeight n k x) := by
      ext k
      rw [integral_szaszKantorovichCell_sq hn k]
      ring
    rw [heq]
    exact ((hasSum_sq_szaszWeight n x).mul_left _).add
      (((hasSum_mul_szaszWeight n x).mul_left _).add ((hasSum_szaszWeight n x).mul_left _))
  rw [hsum.tsum_eq]
  field_simp
  ring

private lemma integrableOn_szaszKantorovichCell_continuous (n : ℕ) {f : ℝ → ℝ}
    (hf : Continuous f) (k : ℕ) :
    IntegrableOn f (szaszKantorovichCell n k) :=
  hf.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self

/-- Summability of the central second-moment SMK series `k ↦ szaszWeight n k x * ∫ (t - y)^2`
for `1 ≤ n`. -/
theorem summable_szaszKantorovich_sub_sq {n : ℕ} (hn : 1 ≤ n) (y x : ℝ) :
    Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (t - y) ^ 2) := by
  have heq :
      (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (t - y) ^ 2) =
        fun k : ℕ ↦
          (szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t ^ 2) +
            ((-2 * y) * (szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t) +
              (y ^ 2 / (n : ℝ)) * szaszWeight n k x) := by
    ext k
    have hexp : (fun t : ℝ ↦ (t - y) ^ 2) = fun t ↦ t ^ 2 + ((-2 * y) * t + y ^ 2) := by
      ext t; ring
    have hi_sq :=
      integrableOn_szaszKantorovichCell_continuous n (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2) k
    have hi_lin : IntegrableOn (fun t : ℝ ↦ (-2 * y) * t) (szaszKantorovichCell n k) :=
      (integrableOn_szaszKantorovichCell_continuous n continuous_id k).const_mul (-2 * y)
    have hi_c : IntegrableOn (fun _ : ℝ ↦ y ^ 2) (szaszKantorovichCell n k) :=
      integrableOn_szaszKantorovichCell_continuous n continuous_const k
    have hi_rest : IntegrableOn (fun t : ℝ ↦ (-2 * y) * t + y ^ 2) (szaszKantorovichCell n k) :=
      hi_lin.add hi_c
    rw [hexp, integral_add hi_sq hi_rest, integral_add hi_lin hi_c, integral_const_mul,
      setIntegral_const, smul_eq_mul, volume_real_szaszKantorovichCell hn k]
    ring
  rw [heq]
  exact (summable_szaszKantorovich_sq hn x).add
    (((summable_szaszKantorovich_id hn x).mul_left (-2 * y)).add
      ((summable_szaszWeight n x).mul_left (y ^ 2 / (n : ℝ))))

/-- Exact second central moment of the Szász–Mirakjan–Kantorovich operator (`1 ≤ n`):
`szaszKantorovichFn n (fun t ↦ (t - x) ^ 2) x = x / n + 1 / (3 * n ^ 2)`. -/
@[simp]
theorem szaszKantorovichFn_sub_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    szaszKantorovichFn n (fun t ↦ (t - x) ^ 2) x =
      x / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2) := by
  have hexp : (fun t : ℝ ↦ (t - x) ^ 2) = fun t ↦ t ^ 2 + ((-2 * x) * t + x ^ 2) := by
    ext t; ring
  have hi_sq : ∀ k, IntegrableOn (fun t : ℝ ↦ t ^ 2) (szaszKantorovichCell n k) :=
    integrableOn_szaszKantorovichCell_continuous n (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2)
  have hi_lin : ∀ k, IntegrableOn (fun t : ℝ ↦ (-2 * x) * t) (szaszKantorovichCell n k) :=
    fun k ↦ (integrableOn_szaszKantorovichCell_continuous n continuous_id k).const_mul (-2 * x)
  have hi_c : ∀ k, IntegrableOn (fun _ : ℝ ↦ x ^ 2) (szaszKantorovichCell n k) :=
    integrableOn_szaszKantorovichCell_continuous n continuous_const
  have hi_rest : ∀ k, IntegrableOn (fun t : ℝ ↦ (-2 * x) * t + x ^ 2) (szaszKantorovichCell n k) :=
    fun k ↦ (hi_lin k).add (hi_c k)
  have hs_lin :
      Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (-2 * x) * t) := by
    have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (-2 * x) * t) =
        fun k : ℕ ↦ (-2 * x) * (szaszWeight n k x * ∫ t in szaszKantorovichCell n k, t) := by
      ext k; rw [integral_const_mul]; ring
    rw [heq]
    exact (summable_szaszKantorovich_id hn x).mul_left (-2 * x)
  have hs_c :
      Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ _ in szaszKantorovichCell n k, x ^ 2) := by
    have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ _ in szaszKantorovichCell n k, x ^ 2) =
        fun k : ℕ ↦ (x ^ 2 / (n : ℝ)) * szaszWeight n k x := by
      ext k
      rw [setIntegral_const, smul_eq_mul, volume_real_szaszKantorovichCell hn k]
      ring
    rw [heq]
    exact (summable_szaszWeight n x).mul_left _
  have hs_rest : Summable (fun k : ℕ ↦
      szaszWeight n k x * ∫ t in szaszKantorovichCell n k, ((-2 * x) * t + x ^ 2)) := by
    have heq : (fun k : ℕ ↦
        szaszWeight n k x * ∫ t in szaszKantorovichCell n k, ((-2 * x) * t + x ^ 2)) =
        fun k : ℕ ↦
          (szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (-2 * x) * t) +
            (szaszWeight n k x * ∫ _ in szaszKantorovichCell n k, x ^ 2) := by
      ext k
      rw [integral_add (hi_lin k) (hi_c k), mul_add]
    rw [heq]
    exact hs_lin.add hs_c
  rw [hexp, szaszKantorovichFn_add n hi_sq hi_rest (summable_szaszKantorovich_sq hn x) hs_rest,
    szaszKantorovichFn_add n hi_lin hi_c hs_lin hs_c,
    szaszKantorovichFn_sq hn x, szaszKantorovichFn_smul,
    show (fun t : ℝ ↦ t) = id from rfl, szaszKantorovichFn_id hn x,
    szaszKantorovichFn_const hn (x ^ 2) x]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  field_simp
  ring

/-- Quantitative Shisha–Mond / Chebyshev localization bound: if `g` is a.e. strongly measurable and
bounded by `M` on `Set.Ici 0`, and `|g t - g x| ≤ ε` on `Set.Ici 0 ∩ (x - δ, x + δ)`, then for all
`n ≥ 1`, `|szaszKantorovichFn n g x - g x| ≤ ε + (2 * M / δ ^ 2) * (x / n + 1 / (3 * n ^ 2))`. -/
theorem abs_szaszKantorovichFn_sub_le_of_osc {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ici (0 : ℝ)))) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |g t| ≤ M) {x : ℝ} (hx : 0 ≤ x)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hosc : ∀ t ∈ Ici (0 : ℝ), |t - x| < δ → |g t - g x| ≤ ε) :
    |szaszKantorovichFn n g x - g x| ≤
      ε + 2 * M / δ ^ 2 * (x / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2)) := by
  have hdom : ∀ t ∈ Ici (0 : ℝ), |g t - g x| ≤ ε + 2 * M / δ ^ 2 * (t - x) ^ 2 := by
    intro t ht
    by_cases hlt : |t - x| < δ
    · have hnn : 0 ≤ 2 * M / δ ^ 2 * (t - x) ^ 2 := by positivity
      linarith [hosc t ht hlt]
    · push Not at hlt
      have hsq : δ ^ 2 ≤ (t - x) ^ 2 := by
        calc
          δ ^ 2 ≤ |t - x| ^ 2 := pow_le_pow_left₀ hδ.le hlt 2
          _ = (t - x) ^ 2 := sq_abs (t - x)
      have h1 : 1 ≤ (t - x) ^ 2 / δ ^ 2 := (one_le_div (pow_pos hδ 2)).mpr hsq
      have h2M : |g t - g x| ≤ 2 * M := by
        calc
          |g t - g x| ≤ |g t| + |g x| := abs_sub (g t) (g x)
          _ ≤ M + M := add_le_add (hbdd t ht) (hbdd x hx)
          _ = 2 * M := by ring
      have hmul : 2 * M ≤ 2 * M / δ ^ 2 * (t - x) ^ 2 := by
        calc
          2 * M = 2 * M * 1 := (mul_one _).symm
          _ ≤ 2 * M * ((t - x) ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * M / δ ^ 2 * (t - x) ^ 2 := by ring
      linarith
  have habs_bdd : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |g t - g x| ≤ 2 * M := by
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    calc
      |g t - g x| ≤ |g t| + |g x| := abs_sub (g t) (g x)
      _ ≤ M + M := add_le_add (hbdd t ht) (hbdd x hx)
      _ = 2 * M := by ring
  have hg_ae : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), |g t| ≤ M :=
    (ae_restrict_mem measurableSet_Ici).mono hbdd
  have hi_g : ∀ k, IntegrableOn g (szaszKantorovichCell n k) := by
    intro k
    have hmeas_cell : AEStronglyMeasurable g (volume.restrict (szaszKantorovichCell n k)) :=
      hg_meas.mono_set (szaszKantorovichCell_subset_Ici n k)
    refine Integrable.mono'
      (integrableOn_const (by rw [volume_szaszKantorovichCell hn k]; exact ENNReal.ofReal_ne_top))
      hmeas_cell ?_
    have h' := (ae_restrict_iff' measurableSet_Ici).mp hg_ae
    exact (ae_restrict_iff' (measurableSet_szaszKantorovichCell n k)).mpr
      (h'.mono fun t ht htk ↦ by
        simpa [Real.norm_eq_abs] using ht (szaszKantorovichCell_subset_Ici n k htk))
  have hi_c : ∀ k, IntegrableOn (fun _ : ℝ ↦ g x) (szaszKantorovichCell n k) :=
    integrableOn_szaszKantorovichCell_continuous n continuous_const
  have hs_g := summable_szaszKantorovich_of_ae_bdd hn hM hg_ae hx
  have hs_c := summable_szaszKantorovich_of_ae_bdd hn (abs_nonneg (g x))
    (ae_of_all _ fun _ ↦ le_rfl) hx
  have hs_diff_abs :=
    summable_szaszKantorovich_abs_of_ae_bdd hn (by positivity : 0 ≤ 2 * M) habs_bdd hx
  have hi_diff_abs : ∀ k, IntegrableOn (fun t ↦ |g t - g x|) (szaszKantorovichCell n k) :=
    fun k ↦ ((hi_g k).sub (hi_c k)).norm
  let B : ℝ → ℝ := fun t ↦ ε + 2 * M / δ ^ 2 * (t - x) ^ 2
  have hi_B : ∀ k, IntegrableOn B (szaszKantorovichCell n k) :=
    integrableOn_szaszKantorovichCell_continuous n (by fun_prop)
  have hs_B : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, B t) := by
    have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, B t) =
        fun k : ℕ ↦ (ε / (n : ℝ)) * szaszWeight n k x +
          (2 * M / δ ^ 2) * (szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (t - x) ^ 2) := by
      ext k
      have hi1 := integrableOn_szaszKantorovichCell_continuous n (continuous_const (y := ε)) k
      have hi2 := (integrableOn_szaszKantorovichCell_continuous n
        (by fun_prop : Continuous fun t : ℝ ↦ (t - x) ^ 2) k).const_mul (2 * M / δ ^ 2)
      rw [show B = fun t ↦ ε + (2 * M / δ ^ 2) * (t - x) ^ 2 from rfl,
        integral_add hi1 hi2, setIntegral_const, smul_eq_mul,
        volume_real_szaszKantorovichCell hn k, integral_const_mul]
      ring
    rw [heq]
    exact ((summable_szaszWeight n x).mul_left _).add
      ((summable_szaszKantorovich_sub_sq hn x x).mul_left _)
  have hB_eval :
      szaszKantorovichFn n B x =
        ε + 2 * M / δ ^ 2 * (x / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2)) := by
    have hi1 : ∀ k, IntegrableOn (fun _ : ℝ ↦ ε) (szaszKantorovichCell n k) :=
      integrableOn_szaszKantorovichCell_continuous n continuous_const
    have hi2 : ∀ k,
        IntegrableOn (fun t ↦ (2 * M / δ ^ 2) * (t - x) ^ 2) (szaszKantorovichCell n k) :=
      fun k ↦ (integrableOn_szaszKantorovichCell_continuous n
        (by fun_prop : Continuous fun t : ℝ ↦ (t - x) ^ 2) k).const_mul _
    have hs1 : Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ _ in szaszKantorovichCell n k, ε) := by
      have heq : (fun k : ℕ ↦ szaszWeight n k x * ∫ _ in szaszKantorovichCell n k, ε) =
          fun k : ℕ ↦ (ε / (n : ℝ)) * szaszWeight n k x := by
        ext k
        rw [setIntegral_const, smul_eq_mul, volume_real_szaszKantorovichCell hn k]
        ring
      rw [heq]
      exact (summable_szaszWeight n x).mul_left _
    have hs2 : Summable (fun k : ℕ ↦ szaszWeight n k x *
        ∫ t in szaszKantorovichCell n k, (2 * M / δ ^ 2) * (t - x) ^ 2) := by
      have heq : (fun k : ℕ ↦ szaszWeight n k x *
          ∫ t in szaszKantorovichCell n k, (2 * M / δ ^ 2) * (t - x) ^ 2) =
          fun k : ℕ ↦ (2 * M / δ ^ 2) *
            (szaszWeight n k x * ∫ t in szaszKantorovichCell n k, (t - x) ^ 2) := by
        ext k; rw [integral_const_mul]; ring
      rw [heq]
      exact (summable_szaszKantorovich_sub_sq hn x x).mul_left _
    rw [show B = fun t ↦ ε + (2 * M / δ ^ 2) * (t - x) ^ 2 from rfl,
      szaszKantorovichFn_add n hi1 hi2 hs1 hs2,
      szaszKantorovichFn_const hn ε x, szaszKantorovichFn_smul, szaszKantorovichFn_sub_sq hn x]
  have hs_diff_abs' :
      Summable (fun k : ℕ ↦ szaszWeight n k x * ∫ t in szaszKantorovichCell n k, |g t - g x|) := by
    have heq : (fun t : ℝ ↦ |(|g t - g x|)|) = fun t ↦ |g t - g x| := by
      ext t; exact abs_abs _
    simpa [heq] using hs_diff_abs
  calc
    |szaszKantorovichFn n g x - g x|
        = |szaszKantorovichFn n (fun t ↦ g t - g x) x| := by
            rw [szaszKantorovichFn_sub n hi_g hi_c hs_g hs_c, szaszKantorovichFn_const hn (g x) x]
    _ ≤ szaszKantorovichFn n (fun t ↦ |g t - g x|) x :=
          abs_szaszKantorovichFn_le n hx hs_diff_abs
    _ ≤ szaszKantorovichFn n B x :=
          szaszKantorovichFn_mono n hx ((ae_restrict_mem measurableSet_Ici).mono hdom)
            hi_diff_abs hi_B hs_diff_abs' hs_B
    _ = ε + 2 * M / δ ^ 2 * (x / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2)) := hB_eval

/-- Pointwise convergence on `[0, ∞)`: if `g : ℝ → ℝ` is continuous and bounded on `Set.Ici 0`,
then `szaszKantorovichFn n g x → g x` as `n → ∞` for every `x ≥ 0`. -/
theorem tendsto_szaszKantorovichFn_of_continuousOn_of_bdd {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Ici (0 : ℝ))) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ t ∈ Ici (0 : ℝ), |g t| ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ szaszKantorovichFn n g x) atTop (𝓝 (g x)) := by
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ici (0 : ℝ))) :=
    hg_cont.aestronglyMeasurable measurableSet_Ici
  rw [Metric.tendsto_atTop]
  intro η hη
  have hcont_at := Metric.continuousWithinAt_iff.mp (hg_cont x hx) (η / 2) (half_pos hη)
  obtain ⟨δ, hδ, hosc_lt⟩ := hcont_at
  have hlim : Tendsto
      (fun n : ℕ ↦ 2 * M / δ ^ 2 * (x / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ x / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ 1 / (3 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ 3 * (n : ℝ) ^ 2) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0) |>.comp tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hpow
    simpa using (h1.add h2).const_mul (2 * M / δ ^ 2)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (η / 2) (half_pos hη)
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left N₀ 1) hn
  have hrem_lt : 2 * M / δ ^ 2 * (x / (n : ℝ) + 1 / (3 * (n : ℝ) ^ 2)) < η / 2 := by
    have hd := hN₀ n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  rw [Real.dist_eq]
  have hbound := abs_szaszKantorovichFn_sub_le_of_osc hn1 hg_meas hM hbdd hx
    (half_pos hη).le hδ fun t ht hdist ↦ le_of_lt (hosc_lt ht (by rwa [Real.dist_eq]))
  linarith

end MeasureTheory
