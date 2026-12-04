module

public import PaperLib.Probability.Renewal.HeavyTail.Basic
public import PaperLib.Probability.Renewal.HeavyTail.Karamata
public import TauCeti.Probability.Renewal.Lattice.Basic

import PaperLib.Analysis.Asymptotics.Karamata
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Renewal.Lattice.Renewal

/-!
# Shifted-Lattice Non-Arithmeticity, Unit-Window Regularity, and Polynomial Convolutions

This module develops coset-arithmetic (`IsShiftedLattice`) Borel laws on $\mathbb{R}$, non-lattice
criteria for absolutely continuous and atomless-mixture measures, the unit-window small-block
regularity criterion for infinite-mean interarrival laws on $[0, \infty)$ with regularly varying
right tail of index $-\gamma$ ($\gamma \in (0, 1)$), the Anderson–Athreya polynomial renewal
convolution bound conditional on fixed-window strong renewal boundedness, and lattice and
Williamson-type sharpness counterexamples in Lean with standard axioms.

## Main declarations

- **Shifted-lattice laws on $\mathbb{R}$**: `MeasureTheory.Measure.IsShiftedLattice`,
  `MeasureTheory.Measure.isShiftedLattice_def`, `MeasureTheory.Measure.isShiftedLattice_iff`,
  `MeasureTheory.Measure.IsLattice.isShiftedLattice_map_coe`,
  `MeasureTheory.Measure.not_isLattice_of_not_isShiftedLattice_map_coe`,
  `MeasureTheory.Measure.measure_singleton_zero_lt_one_of_not_isShiftedLattice_map_coe`,
  `MeasureTheory.Measure.not_isShiftedLattice_of_forall_countable_measure_lt`,
  `MeasureTheory.Measure.not_isShiftedLattice_of_noAtoms`,
  `MeasureTheory.Measure.not_isShiftedLattice_of_absolutelyContinuous`,
  `MeasureTheory.Measure.not_isShiftedLattice_add_of_noAtoms_left`,
  `MeasureTheory.Measure.not_isShiftedLattice_mixture_of_noAtoms`,
  `ProbabilityTheory.not_isShiftedLattice_paretoMeasure`.
- **Unit-window small-block regularity and Anderson–Athreya polynomial convolutions**:
  `ProbabilityTheory.exists_local_small_block_of_unit_window`,
  `ProbabilityTheory.tendsto_renewalConv_one_add_rpow_neg_of_strong_renewal_bound`.
- **Lattice and Williamson-type sharpness counterexamples**:
  `ProbabilityTheory.isShiftedLattice_evenParetoMeasure`,
  `ProbabilityTheory.isRegularlyVarying_evenParetoMeasure_tail`,
  `ProbabilityTheory.evenPareto_strong_renewal_two_mul_add_one_eq_zero`,
  `ProbabilityTheory.not_tendsto_evenPareto_strong_renewal`,
  `ProbabilityTheory.williamsonSparseMixtureMeasure`,
  `ProbabilityTheory.williamsonSparseMixtureMeasure_singleton_zero`,
  `ProbabilityTheory.not_isShiftedLattice_williamsonSparseMixtureMeasure`,
  `ProbabilityTheory.isEquivalent_williamsonSparseMixtureMeasure_tail`,
  `ProbabilityTheory.isRegularlyVarying_williamsonSparseMixtureMeasure_tail`,
  `ProbabilityTheory.not_tendsto_williamsonSparseMixture_strong_renewal`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics ENNReal NNReal

namespace MeasureTheory.Measure

/-! ### 1. Shifted-Lattice Borel Measures on `ℝ` -/

/-- A Borel measure $\mu$ on $\mathbb{R}$ is *shifted-lattice* (coset-arithmetic) if there exist a
shift $a \in \mathbb{R}$ and a positive span $h > 0$ such that $\mu$ assigns measure zero to the
complement of the affine lattice $a + h\mathbb{Z} = \{a + k h : k \in \mathbb{Z}\}$. -/
def IsShiftedLattice (μ : Measure ℝ) : Prop :=
  ∃ a : ℝ, ∃ h : ℝ, 0 < h ∧ μ (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ = 0

/-- Definitional unfolding of `MeasureTheory.Measure.IsShiftedLattice`. -/
lemma isShiftedLattice_def (μ : Measure ℝ) :
    μ.IsShiftedLattice =
      (∃ a : ℝ, ∃ h : ℝ, 0 < h ∧ μ (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ = 0) :=
  (rfl)

/-- Equivalence characterization of `MeasureTheory.Measure.IsShiftedLattice`. -/
@[simp, grind =]
lemma isShiftedLattice_iff {μ : Measure ℝ} :
    μ.IsShiftedLattice ↔
      ∃ a : ℝ, ∃ h : ℝ, 0 < h ∧ μ (Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ = 0 :=
  Iff.rfl

/-- If $F$ is a lattice measure on $\mathbb{R}_{\ge 0}$, then its canonical real pushforward is
shifted-lattice on $\mathbb{R}$ (with shift $a = 0$). -/
theorem IsLattice.isShiftedLattice_map_coe {F : Measure ℝ≥0} (hF : F.IsLattice) :
    (F.map ((↑) : ℝ≥0 → ℝ)).IsShiftedLattice := by
  obtain ⟨d, hd⟩ := isLattice_iff.mp hF
  refine ⟨0, (d : ℝ), NNReal.coe_pos.mpr hd.pos, ?_⟩
  rw [Measure.map_apply NNReal.continuous_coe.measurable
    (Set.countable_range _).measurableSet.compl]
  have hsub : ((↑) : ℝ≥0 → ℝ) ⁻¹' (Set.range fun k : ℤ ↦ (0 : ℝ) + (k : ℝ) * (d : ℝ))ᶜ ⊆
      (Set.range fun n : ℕ ↦ (n : ℝ≥0) * d)ᶜ := by
    intro x hx ⟨n, hn⟩
    refine hx ⟨(n : ℤ), ?_⟩
    rw [← hn]
    push_cast
    ring
  exact measure_mono_null hsub hd.measure_compl_range

/-- Contrapositive lattice transfer: if the real pushforward of $F$ on $\mathbb{R}_{\ge 0}$ is not
shifted-lattice on $\mathbb{R}$, then $F$ is non-lattice on $\mathbb{R}_{\ge 0}$. -/
theorem not_isLattice_of_not_isShiftedLattice_map_coe {F : Measure ℝ≥0}
    (h : ¬ (F.map ((↑) : ℝ≥0 → ℝ)).IsShiftedLattice) : ¬ F.IsLattice :=
  fun hLat ↦ h hLat.isShiftedLattice_map_coe

/-- Any probability measure $F$ on $\mathbb{R}_{\ge 0}$ whose real pushforward is not
shifted-lattice satisfies $F(\{0\}) < 1$. -/
theorem measure_singleton_zero_lt_one_of_not_isShiftedLattice_map_coe {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (h : ¬ (F.map ((↑) : ℝ≥0 → ℝ)).IsShiftedLattice) :
    F {0} < 1 := by
  by_contra hge
  push Not at hge
  have h01 : F {0} = 1 := le_antisymm prob_le_one hge
  have hcompl : F ({0} : Set ℝ≥0)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton (0 : ℝ≥0))).mpr h01
  have hsub : (Set.range fun n : ℕ ↦ (n : ℝ≥0) * 1)ᶜ ⊆ ({0} : Set ℝ≥0)ᶜ := by
    intro x hx hzero
    refine hx ⟨0, ?_⟩
    rw [mem_singleton_iff.mp hzero]
    simp
  have hspan : F.IsLatticeSpan 1 := ⟨zero_lt_one, mem_ae_iff.mpr (measure_mono_null hsub hcompl)⟩
  exact not_isLattice_of_not_isShiftedLattice_map_coe h hspan.isLattice

/-- If $\mu$ assigns strictly less mass to every countable subset of $\mathbb{R}$ than to
$\mathbb{R}$ itself, then $\mu$ is not shifted-lattice. -/
theorem not_isShiftedLattice_of_forall_countable_measure_lt {μ : Measure ℝ}
    (h : ∀ s : Set ℝ, s.Countable → μ s < μ Set.univ) : ¬ μ.IsShiftedLattice := by
  rintro ⟨a, d, _, hcompl⟩
  let L : Set ℝ := Set.range fun k : ℤ ↦ a + (k : ℝ) * d
  have hlt : μ L < μ Set.univ := h L (Set.countable_range _)
  have hle : μ Set.univ ≤ μ L := by
    calc μ Set.univ ≤ μ L + μ Lᶜ := measure_univ_le_add_compl L
      _ = μ L := by rw [hcompl, add_zero]
  exact hlt.not_ge hle

/-- Every nonzero atomless Borel measure on $\mathbb{R}$ is not shifted-lattice. -/
theorem not_isShiftedLattice_of_noAtoms {μ : Measure ℝ} [NullSingletonClass μ] (hμ : μ ≠ 0) :
    ¬ μ.IsShiftedLattice :=
  not_isShiftedLattice_of_forall_countable_measure_lt fun _ hs ↦ by
    rw [hs.measure_zero μ]
    exact Measure.measure_univ_pos.mpr hμ

/-- Every nonzero Borel measure on $\mathbb{R}$ that is absolutely continuous with respect to
Lebesgue measure is not shifted-lattice. -/
theorem not_isShiftedLattice_of_absolutelyContinuous {μ : Measure ℝ}
    (hμ : μ ≠ 0) (hac : μ ≪ volume) : ¬ μ.IsShiftedLattice :=
  not_isShiftedLattice_of_forall_countable_measure_lt fun _ hs ↦ by
    rw [hac (hs.measure_zero volume)]
    exact Measure.measure_univ_pos.mpr hμ

/-- Adding a finite Borel measure $\mu_2$ to a nonzero atomless Borel measure $\mu_1$ on
$\mathbb{R}$ produces a non-shifted-lattice measure. -/
theorem not_isShiftedLattice_add_of_noAtoms_left {μ₁ μ₂ : Measure ℝ}
    [NullSingletonClass μ₁] [IsFiniteMeasure μ₂] (hμ₁ : μ₁ ≠ 0) :
    ¬ (μ₁ + μ₂).IsShiftedLattice := by
  refine not_isShiftedLattice_of_forall_countable_measure_lt fun s hs ↦ ?_
  simp only [_root_.add_apply, hs.measure_zero μ₁, zero_add]
  have hpos : 0 < μ₁ Set.univ := Measure.measure_univ_pos.mpr hμ₁
  by_contra! hge
  have hle : μ₁ Set.univ + μ₂ Set.univ ≤ 0 + μ₂ Set.univ := by
    rw [zero_add]; exact hge.trans (measure_mono (Set.subset_univ s))
  exact hpos.not_ge ((ENNReal.add_le_add_iff_right (measure_ne_top μ₂ Set.univ)).mp hle)

/-- Any probability mixture $(1 - \varepsilon)\mu_0 + \varepsilon \nu$ on $\mathbb{R}$ with
$\varepsilon \in [0, 1)$ and $\mu_0$ atomless is not shifted-lattice. -/
theorem not_isShiftedLattice_mixture_of_noAtoms {μ₀ ν : Measure ℝ}
    [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀] [IsProbabilityMeasure ν]
    {ε : ℝ≥0} (hε : ε < 1) :
    ¬ (((1 - ε : ℝ≥0) : ℝ≥0∞) • μ₀ + (ε : ℝ≥0∞) • ν).IsShiftedLattice := by
  have : NullSingletonClass (((1 - ε : ℝ≥0) : ℝ≥0∞) • μ₀) :=
    ⟨fun x ↦ by simp [measure_singleton]⟩
  have : IsFiniteMeasure ((ε : ℝ≥0∞) • ν) :=
    ⟨by rw [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.coe_lt_top⟩
  have hne : ((1 - ε : ℝ≥0) : ℝ≥0∞) • μ₀ ≠ 0 := by
    rw [← Measure.measure_univ_pos]; simpa using hε
  exact not_isShiftedLattice_add_of_noAtoms_left hne

/-- Every Dirac point mass $\delta_a$ on $\mathbb{R}$ is shifted-lattice. -/
theorem isShiftedLattice_dirac (a : ℝ) : (Measure.dirac a).IsShiftedLattice := by
  refine ⟨a, 1, zero_lt_one, ?_⟩
  rw [Measure.dirac_apply' a (Set.countable_range _).measurableSet.compl]
  have hmem : a ∈ Set.range fun k : ℤ ↦ a + (k : ℝ) * 1 := ⟨0, by simp⟩
  exact indicator_of_notMem (Set.notMem_compl_iff.mpr hmem) _

/-- Non-vacuity witness: there exists a shifted-lattice probability measure on $\mathbb{R}$. -/
theorem exists_isProbabilityMeasure_isShiftedLattice :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.IsShiftedLattice :=
  ⟨Measure.dirac 0, inferInstance, isShiftedLattice_dirac 0⟩

/-- Non-tautology witness: there exists a non-shifted-lattice probability measure on
$\mathbb{R}$. -/
theorem exists_isProbabilityMeasure_not_isShiftedLattice :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ¬ μ.IsShiftedLattice := by
  have hprob := isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  exact ⟨paretoMeasure 1 1, hprob,
    not_isShiftedLattice_of_absolutelyContinuous hprob.ne_zero
      (withDensity_absolutelyContinuous volume _)⟩

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- For every threshold $x_0 > 0$ and shape parameter $\gamma > 0$, the Pareto probability measure
`paretoMeasure x₀ γ` on $\mathbb{R}$ is not shifted-lattice. -/
theorem not_isShiftedLattice_paretoMeasure {x₀ γ : ℝ} (hx₀ : 0 < x₀) (hγ : 0 < γ) :
    ¬ (paretoMeasure x₀ γ).IsShiftedLattice := by
  have hprob := isProbabilityMeasure_paretoMeasure hx₀ hγ
  exact Measure.not_isShiftedLattice_of_absolutelyContinuous hprob.ne_zero
    (withDensity_absolutelyContinuous volume _)

/-! ### 2. Unit-Window Small-Block Regularity and Anderson–Athreya Convolutions -/

/-- **Unit-window sufficient condition for small-block local regularity** (in Lean with standard
axioms): if the right tail $\mu((t, \infty))$ of $\mu = F.\mathrm{map}(\uparrow)$ satisfies
$\mu((t, \infty)) \sim c t^{-\gamma}$ as $t \to +\infty$ with $\gamma > 0$ and $c > 0$, and every
unit interval $(a, a + 1]$ for $a \ge 1$ satisfies $\mu((a, a + 1]) \le C_1 a^{-1 - \gamma}$, then
the small-block regularity bound holds with exponent $\alpha = 1 > 1 - 2\gamma$. -/
theorem exists_local_small_block_of_unit_window
    (F : Measure ℝ≥0) [IsFiniteMeasure F] {γ c C₁ : ℝ}
    (hγ₀ : 0 < γ) (hc : 0 < c)
    (hTail : (fun t : ℝ ↦ (F.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t)) ~[atTop]
      (fun t : ℝ ↦ c * t ^ (-γ)))
    (hUnit : ∀ a : ℝ, 1 ≤ a →
      (F.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioc a (a + 1)) ≤ C₁ * a ^ (-1 - γ)) :
    ∃ α > 1 - 2 * γ, ∃ C > 0, ∃ x₀ > 0,
      ∀ x ≥ x₀, ∀ y, 1 ≤ y → y ≤ x / 2 →
        (F.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioc (x - y) x) ≤
          C * (F.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi x) * (y / x) ^ α := by
  let μ : Measure ℝ := F.map ((↑) : ℝ≥0 → ℝ)
  have hC₁_nn : 0 ≤ C₁ := by
    have h1 := hUnit 1 le_rfl
    rw [Real.one_rpow, mul_one] at h1
    exact measureReal_nonneg.trans h1
  have hg_ne : ∀ᶠ t : ℝ in atTop, c * t ^ (-γ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_ne_zero hc.ne' (Real.rpow_pos_of_pos ht _).ne'
  have hlim1 : Tendsto (fun t : ℝ ↦ μ.real (Set.Ioi t) / (c * t ^ (-γ))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp hTail
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hlim1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  let x₀ : ℝ := max 2 T₁
  have hx₀_pos : 0 < x₀ := two_pos.trans_le (le_max_left _ _)
  let C : ℝ := max 1 (4 * C₁ * 2 ^ (1 + γ) / c)
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1, by linarith, C, hC_pos, x₀, hx₀_pos, fun x hx y hy1 hyx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := two_pos.trans_le hx2
  have hxy_pos : 0 < y / x := div_pos (zero_lt_one.trans_le hy1) hx_pos
  have htail_low : x ^ (-γ) ≤ (2 / c) * μ.real (Set.Ioi x) := by
    have hrat := hT₁ x ((le_max_right _ _).trans hx)
    have hden_pos : 0 < c * x ^ (-γ) := mul_pos hc (Real.rpow_pos_of_pos hx_pos _)
    have hmul := (lt_div_iff₀ hden_pos).mp hrat
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  let m : ℕ := ⌈y⌉₊
  have hm_le : (m : ℝ) ≤ 2 * y := by
    have hlt : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one (zero_le_one.trans hy1)
    linarith
  have hcover : Set.Ioc (x - y) x ⊆
      ⋃ ℓ ∈ Finset.range m, Set.Ioc (x - y + (ℓ : ℝ)) (x - y + (ℓ : ℝ) + 1) := by
    intro z hz
    let u : ℝ := z - (x - y)
    have hu_pos : 0 < u := sub_pos.mpr hz.1
    have hu_le_y : u ≤ y := by dsimp only [u]; linarith [hz.2]
    have hceil_pos : 1 ≤ ⌈u⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
    have hceil_le : ⌈u⌉₊ ≤ m := Nat.ceil_mono hu_le_y
    let ℓ : ℕ := ⌈u⌉₊ - 1
    have hℓ_lt_u : (ℓ : ℝ) < u := by
      by_contra hge
      have : ⌈u⌉₊ ≤ ⌈u⌉₊ - 1 := Nat.ceil_le.mpr (not_lt.mp hge)
      omega
    have hu_le_succ : u ≤ (ℓ : ℝ) + 1 :=
      (Nat.le_ceil u).trans_eq (by exact_mod_cast (show ⌈u⌉₊ = ℓ + 1 by omega))
    refine Set.mem_iUnion₂.mpr ⟨ℓ, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · dsimp only [u] at hℓ_lt_u; linarith
    · dsimp only [u] at hu_le_succ; linarith
  have hsum_le : μ.real (Set.Ioc (x - y) x) ≤
      ∑ ℓ ∈ Finset.range m, μ.real (Set.Ioc (x - y + (ℓ : ℝ)) (x - y + (ℓ : ℝ) + 1)) := by
    have hto := ENNReal.toReal_mono
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top μ _).ne
      ((measure_mono hcover).trans (measure_biUnion_finset_le (Finset.range m) _))
    rwa [ENNReal.toReal_sum fun _ _ ↦ (measure_lt_top μ _).ne] at hto
  have hterm : ∀ ℓ ∈ Finset.range m,
      μ.real (Set.Ioc (x - y + (ℓ : ℝ)) (x - y + (ℓ : ℝ) + 1)) ≤
        C₁ * 2 ^ (1 + γ) * x ^ (-γ) * x⁻¹ := fun ℓ _ ↦ by
    let a : ℝ := x - y + (ℓ : ℝ)
    have ha_ge_half : x / 2 ≤ a := by
      have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      dsimp only [a]; linarith
    have ha1 : 1 ≤ a := (by linarith : (1 : ℝ) ≤ x / 2).trans ha_ge_half
    have hpow_le : a ^ (-1 - γ) ≤ (x / 2) ^ (-1 - γ) :=
      Real.rpow_le_rpow_of_nonpos (half_pos hx_pos) ha_ge_half (by linarith)
    have hhalf_eq : (x / 2) ^ (-1 - γ) = 2 ^ (1 + γ) * x ^ (-γ) * x⁻¹ := by
      rw [Real.div_rpow hx_pos.le two_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg two_pos.le, show -(-1 - γ) = 1 + γ by ring,
        show -1 - γ = -γ + (-1) by ring, Real.rpow_add hx_pos, Real.rpow_neg_one]
      ring
    calc μ.real (Set.Ioc a (a + 1)) ≤ C₁ * a ^ (-1 - γ) := hUnit a ha1
      _ ≤ C₁ * (x / 2) ^ (-1 - γ) := mul_le_mul_of_nonneg_left hpow_le hC₁_nn
      _ = C₁ * 2 ^ (1 + γ) * x ^ (-γ) * x⁻¹ := by rw [hhalf_eq]; ring
  have hnonneg_base : 0 ≤ C₁ * 2 ^ (1 + γ) * x ^ (-γ) * x⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁_nn (by positivity))
      (Real.rpow_nonneg hx_pos.le _)) (inv_nonneg.mpr hx_pos.le)
  calc μ.real (Set.Ioc (x - y) x)
      ≤ ∑ ℓ ∈ Finset.range m, μ.real (Set.Ioc (x - y + (ℓ : ℝ)) (x - y + (ℓ : ℝ) + 1)) := hsum_le
    _ ≤ ∑ _ℓ ∈ Finset.range m, (C₁ * 2 ^ (1 + γ) * x ^ (-γ) * x⁻¹) :=
        Finset.sum_le_sum hterm
    _ = (m : ℝ) * (C₁ * 2 ^ (1 + γ) * x ^ (-γ) * x⁻¹) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * y) * (C₁ * 2 ^ (1 + γ) * ((2 / c) * μ.real (Set.Ioi x)) * x⁻¹) := by
        refine mul_le_mul hm_le ?_ hnonneg_base (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htail_low (mul_nonneg hC₁_nn (by positivity)))
          (inv_nonneg.mpr hx_pos.le)
    _ = (4 * C₁ * 2 ^ (1 + γ) / c) * μ.real (Set.Ioi x) * (y / x) := by ring
    _ ≤ C * μ.real (Set.Ioi x) * (y / x) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right 1 _) measureReal_nonneg) hxy_pos.le

private lemma sum_Icc_rpow_neg_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-p) ≤ (M : ℝ) ^ (1 - p) / (1 - p) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp [Real.zero_rpow h1p.ne']
  · have hstep : ∀ k ∈ Finset.range M,
        ((k + 1 : ℕ) : ℝ) ^ (-p) ≤ ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-p) := fun k _ ↦ by
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast k.le_succ
      have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hconst : ((k + 1 : ℕ) : ℝ) ^ (-p) =
          ∫ _u in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [intervalIntegral.integral_const, show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring,
          one_smul]
      rw [hconst, intervalIntegral.integral_of_le hk_le, intervalIntegral.integral_of_le hk_le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_const (μ := volume)).1.mono_set Ioo_subset_Ioc_self)
        (hint.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo fun u hu ↦ ?_
      exact Real.rpow_le_rpow_of_nonpos ((Nat.cast_nonneg k).trans_lt hu.1) hu.2.le
        (neg_nonpos.mpr hp₀.le)
    have hsum_eq : ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-p) =
        ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ (-p) := by
      rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) by ext; simp, Finset.sum_Ico_eq_sum_range,
        Nat.add_sub_cancel]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
      (n := M) fun k _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith) :
        IntervalIntegrable (fun u : ℝ ↦ u ^ (-p)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ))
    rw [Nat.cast_zero] at hadj
    calc ∑ m ∈ Finset.Icc 1 M, (m : ℝ) ^ (-p)
        = ∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℝ) ^ (-p) := hsum_eq
      _ ≤ ∑ k ∈ Finset.range M, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), u ^ (-p) :=
          Finset.sum_le_sum hstep
      _ = ∫ u in (0 : ℝ)..(M : ℝ), u ^ (-p) := hadj
      _ = (M : ℝ) ^ (1 - p) / (1 - p) := by
          rw [integral_rpow (Or.inl (by linarith)), show -p + 1 = 1 - p by ring,
            Real.zero_rpow h1p.ne', sub_zero]

private lemma sum_Ico_beta_kernel_le {κ₀ q : ℝ} (hκ₀_pos : 0 < κ₀) (hκ₀_lt : κ₀ < 1)
    (hq_pos : 0 < q) (hq_lt : q < 1) {K₀ N : ℕ} (hK₀ : 1 ≤ K₀) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Ico K₀ N, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q) ≤
      (2 ^ κ₀ / (1 - q) + 2 ^ q / (1 - κ₀)) * (N : ℝ) ^ (1 - q - κ₀) := by
  classical
  let S₁ : Finset ℕ := (Finset.Ico K₀ N).filter fun k : ℕ ↦ (k : ℝ) ≤ (N : ℝ) / 2
  let S₂ : Finset ℕ := (Finset.Ico K₀ N).filter fun k : ℕ ↦ ¬ ((k : ℝ) ≤ (N : ℝ) / 2)
  have hsplit : ∑ k ∈ Finset.Ico K₀ N, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q) =
      (∑ k ∈ S₁, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q)) +
        (∑ k ∈ S₂, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico K₀ N)
      (fun k : ℕ ↦ (k : ℝ) ≤ (N : ℝ) / 2) _).symm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : 0 < (N : ℝ) / 2 := half_pos hN_pos
  have hbound₁ : ∑ k ∈ S₁, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q) ≤
      (2 ^ κ₀ / (1 - q)) * (N : ℝ) ^ (1 - q - κ₀) := by
    have hterm₁ : ∀ k ∈ S₁, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q) ≤
        2 ^ κ₀ * (N : ℝ) ^ (-κ₀) * (k : ℝ) ^ (-q) := fun k hk ↦ by
      have hkle : (k : ℝ) ≤ (N : ℝ) / 2 := (Finset.mem_filter.mp hk).2
      have hrpow := Real.rpow_le_rpow_of_nonpos hhalf_pos
        (by linarith : (N : ℝ) / 2 ≤ (N : ℝ) - (k : ℝ)) (neg_nonpos.mpr hκ₀_pos.le)
      rw [Real.div_rpow hN_pos.le two_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg two_pos.le, neg_neg, mul_comm] at hrpow
      exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    have hsub₁ : S₁ ⊆ Finset.Icc 1 N := fun k hk ↦ by
      have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_Icc.mpr ⟨hK₀.trans hmem.1, hmem.2.le⟩
    calc ∑ k ∈ S₁, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q)
        ≤ ∑ k ∈ S₁, 2 ^ κ₀ * (N : ℝ) ^ (-κ₀) * (k : ℝ) ^ (-q) := Finset.sum_le_sum hterm₁
      _ = 2 ^ κ₀ * (N : ℝ) ^ (-κ₀) * ∑ k ∈ S₁, (k : ℝ) ^ (-q) := by rw [← Finset.mul_sum]
      _ ≤ 2 ^ κ₀ * (N : ℝ) ^ (-κ₀) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ (-q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub₁ fun _ _ _ ↦
            Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      _ ≤ 2 ^ κ₀ * (N : ℝ) ^ (-κ₀) * ((N : ℝ) ^ (1 - q) / (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hq_pos hq_lt N) (by positivity)
      _ = (2 ^ κ₀ / (1 - q)) * (N : ℝ) ^ (1 - q - κ₀) := by
          rw [mul_div_assoc', mul_assoc (2 ^ κ₀), ← Real.rpow_add hN_pos,
            show -κ₀ + (1 - q) = 1 - q - κ₀ by ring, mul_div_right_comm]
  have hbound₂ : ∑ k ∈ S₂, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q) ≤
      (2 ^ q / (1 - κ₀)) * (N : ℝ) ^ (1 - q - κ₀) := by
    have hterm₂ : ∀ k ∈ S₂, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q) ≤
        2 ^ q * (N : ℝ) ^ (-q) * ((N - k : ℕ) : ℝ) ^ (-κ₀) := fun k hk ↦ by
      have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have hkgt : (N : ℝ) / 2 < (k : ℝ) := not_le.mp (Finset.mem_filter.mp hk).2
      have hrpow := Real.rpow_le_rpow_of_nonpos hhalf_pos hkgt.le (neg_nonpos.mpr hq_pos.le)
      rw [Real.div_rpow hN_pos.le two_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg two_pos.le, neg_neg, mul_comm] at hrpow
      rw [(Nat.cast_sub hmem.2.le).symm, mul_comm (((N - k : ℕ) : ℝ) ^ (-κ₀))]
      exact mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hinj : ∑ k ∈ S₂, ((N - k : ℕ) : ℝ) ^ (-κ₀) ≤
        ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-κ₀) := by
      have himg : S₂.image (fun k : ℕ ↦ N - k) ⊆ Finset.Icc 1 N := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ) ^ (-κ₀)) (s := S₂)
        (g := fun k : ℕ ↦ N - k) fun k₁ hk₁ k₂ hk₂ heq ↦ by
          dsimp only at heq
          have h₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₁).1).2
          have h₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk₂).1).2
          omega]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc ∑ k ∈ S₂, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q)
        ≤ ∑ k ∈ S₂, 2 ^ q * (N : ℝ) ^ (-q) * ((N - k : ℕ) : ℝ) ^ (-κ₀) := Finset.sum_le_sum hterm₂
      _ = 2 ^ q * (N : ℝ) ^ (-q) * ∑ k ∈ S₂, ((N - k : ℕ) : ℝ) ^ (-κ₀) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 ^ q * (N : ℝ) ^ (-q) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-κ₀) :=
          mul_le_mul_of_nonneg_left hinj (by positivity)
      _ ≤ 2 ^ q * (N : ℝ) ^ (-q) * ((N : ℝ) ^ (1 - κ₀) / (1 - κ₀)) :=
          mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_le hκ₀_pos hκ₀_lt N) (by positivity)
      _ = (2 ^ q / (1 - κ₀)) * (N : ℝ) ^ (1 - q - κ₀) := by
          rw [mul_div_assoc', mul_assoc (2 ^ q), ← Real.rpow_add hN_pos,
            show -q + (1 - κ₀) = 1 - q - κ₀ by ring, mul_div_right_comm]
  rw [hsplit, add_mul]
  exact add_le_add hbound₁ hbound₂

private lemma setIntegral_Ioc_nat_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Measure ℝ≥0) {f : ℝ≥0 → E} {K₀ N : ℕ} (hKN : K₀ ≤ N)
    (hint : IntegrableOn f (Set.Ioc (K₀ : ℝ≥0) (N : ℝ≥0)) U) :
    ∫ s in Set.Ioc (K₀ : ℝ≥0) (N : ℝ≥0), f s ∂U =
      ∑ k ∈ Finset.Ico K₀ N, ∫ s in Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0), f s ∂U := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ m hKm ih =>
    have hsplit : Set.Ioc (K₀ : ℝ≥0) ((m + 1 : ℕ) : ℝ≥0) =
        Set.Ioc (K₀ : ℝ≥0) (m : ℝ≥0) ∪ Set.Ioc (m : ℝ≥0) ((m + 1 : ℕ) : ℝ≥0) :=
      (Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hKm) (by exact_mod_cast m.le_succ)).symm
    have hdisj : Disjoint (Set.Ioc (K₀ : ℝ≥0) (m : ℝ≥0))
        (Set.Ioc (m : ℝ≥0) ((m + 1 : ℕ) : ℝ≥0)) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have hint₁ : IntegrableOn f (Set.Ioc (K₀ : ℝ≥0) (m : ℝ≥0)) U :=
      hint.mono_set (hsplit ▸ subset_union_left)
    have hint₂ : IntegrableOn f (Set.Ioc (m : ℝ≥0) ((m + 1 : ℕ) : ℝ≥0)) U :=
      hint.mono_set (hsplit ▸ subset_union_right)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint₁ hint₂, ih hint₁,
      Finset.sum_Ico_succ_top hKm]

private lemma integrableOn_Iic_one_add_rpow (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF0 : F {0} < 1) (t : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    IntegrableOn (fun s : ℝ≥0 ↦ (1 + ((t - s : ℝ≥0) : ℝ)) ^ (-p)) (Set.Iic t)
      F.renewalMeasure := by
  have hmeas : Measurable (fun s : ℝ≥0 ↦ (1 + ((t - s : ℝ≥0) : ℝ)) ^ (-p)) :=
    (measurable_const.add (NNReal.continuous_coe.measurable.comp
      (continuous_const.sub continuous_id).measurable)).pow_const (-p)
  refine (integrableOn_const (C := (1 : ℝ))
    (hs := (F.renewalMeasure_Iic_lt_top hF0 t).ne) (hC := by simp)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
  have h1 : (1 : ℝ) ≤ 1 + ((t - s : ℝ≥0) : ℝ) := le_add_of_nonneg_right (NNReal.coe_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hp)

/-- **Anderson–Athreya Polynomial Renewal Convolution Negligibility** (in Lean with standard
axioms; cf. K. K. Anderson and K. B. Athreya, *Ann. Probab.* 15(1) (1987), 388–393): if $F$ is a
probability measure on $\mathbb{R}_{\ge 0}$ with $F(\{0\}) < 1$, its right tail
$t \mapsto (F.\mathrm{map}(\uparrow))((t, \infty))$ is regularly varying at $+\infty$ of index
$-\gamma$ with $\gamma \in (0, 1)$, and there exists $B > 0$ such that eventually
$m_F(t)\,U_F((t, t + 1]) \le B$, then for every $\kappa > \gamma$,
$\lim_{t \to \infty} \int_{[0, t]} (1 + t - s)^{-\kappa}\,\mathrm{d}U_F(s) = 0$. -/
theorem tendsto_renewalConv_one_add_rpow_neg_of_strong_renewal_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF0 : F {0} < 1) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hTail : Asymptotics.IsRegularlyVarying
      (fun t : ℝ ↦ (F.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t)) (-γ))
    (hBound : ∃ B > 0, ∀ᶠ t : ℝ≥0 in atTop,
      (F.map ((↑) : ℝ≥0 → ℝ)).integratedRightTail (t : ℝ) *
        F.renewalMeasure.real (Set.Ioc t (t + 1)) ≤ B)
    {κ : ℝ} (hκ : γ < κ) :
    Tendsto
      (fun t : ℝ≥0 ↦ ∫ s in Set.Iic t, (1 + ((t - s : ℝ≥0) : ℝ)) ^ (-κ) ∂F.renewalMeasure)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := F.map ((↑) : ℝ≥0 → ℝ)
  let U : Measure ℝ≥0 := F.renewalMeasure
  let κ₀ : ℝ := min κ ((γ + 1) / 2)
  have hκ₀_gt : γ < κ₀ := lt_min hκ (by linarith)
  have hκ₀_pos : 0 < κ₀ := hγ₀.trans hκ₀_gt
  have hκ₀_lt : κ₀ < 1 := (min_le_right _ _).trans_lt (by linarith)
  have hκ₀_le : κ₀ ≤ κ := min_le_left _ _
  suffices hlim₀ : Tendsto
      (fun t : ℝ≥0 ↦ ∫ s in Set.Iic t, (1 + ((t - s : ℝ≥0) : ℝ)) ^ (-κ₀) ∂U) atTop (𝓝 0) by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim₀
      (Eventually.of_forall fun t ↦ setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity)
      (Eventually.of_forall fun t ↦ setIntegral_mono_on
        (integrableOn_Iic_one_add_rpow F hF0 t (hκ₀_pos.trans_le hκ₀_le).le)
        (integrableOn_Iic_one_add_rpow F hF0 t hκ₀_pos.le) measurableSet_Iic fun s _ ↦ ?_)
    exact Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (NNReal.coe_nonneg _)) (by linarith)
  let fbar : ℝ → ℝ := fun x ↦ μ.real (Set.Ioi x)
  have hfbar_anti : Antitone fbar := fun _ _ hxy ↦ measureReal_mono (Set.Ioi_subset_Ioi hxy)
  let L : ℝ → ℝ := fun x ↦ x ^ γ * fbar x
  have hL : Asymptotics.IsSlowlyVarying L := by
    simpa only [neg_neg] using
      Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp hTail
  have hL_meas : Measurable L := (measurable_id.pow_const γ).mul hfbar_anti.measurable
  have hfbar_eq : ∀ x > 0, x ^ (-γ) * L x = fbar x := fun x hx ↦ by
    dsimp only [L]
    rw [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul]
  obtain ⟨T_K, hTK_pos, _, hkar_TK⟩ :=
    hL.exists_isEquivalent_integral_rpow_mul hL_meas (by linarith : -1 < -γ)
  have hkar_rhs_pos : ∀ᶠ x : ℝ in atTop, 0 < x ^ (-γ + 1) * L x / (-γ + 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_pos] with x hx hLx
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hx _) hLx) (by linarith)
  have hkar_rhs_top : Tendsto (fun x : ℝ ↦ x ^ (-γ + 1) * L x / (-γ + 1)) atTop atTop :=
    (hL.tendsto_rpow_mul_atTop hL_meas (by linarith : 0 < -γ + 1)).atTop_div_const (by linarith)
  have hm_lim1 : Tendsto (fun x : ℝ ↦ μ.integratedRightTail x /
      (x ^ (1 - γ) * L x / (1 - γ))) atTop (𝓝 1) := by
    have h_head : Tendsto (fun x : ℝ ↦ (∫ u in (0 : ℝ)..T_K, fbar u) /
        (x ^ (-γ + 1) * L x / (-γ + 1))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hkar_rhs_top
    have h_tail : Tendsto (fun x : ℝ ↦ (∫ u in T_K..x, u ^ (-γ) * L u) /
        (x ^ (-γ + 1) * L x / (-γ + 1))) atTop (𝓝 1) :=
      (Asymptotics.isEquivalent_iff_tendsto_one (hkar_rhs_pos.mono fun _ h ↦ h.ne')).mp hkar_TK
    have h_sum := h_head.add h_tail
    rw [zero_add] at h_sum
    refine h_sum.congr' ?_
    filter_upwards [eventually_ge_atTop T_K] with x hx
    have hcongr : ∫ u in T_K..x, u ^ (-γ) * L u = ∫ u in T_K..x, fbar u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hx] at hu
        exact hfbar_eq u (hTK_pos.trans_le hu.1)
    rw [← add_div, hcongr, intervalIntegral.integral_add_adjacent_intervals
      hfbar_anti.intervalIntegrable hfbar_anti.intervalIntegrable,
      show -γ + 1 = 1 - γ by ring, Measure.integratedRightTail_apply]
  obtain ⟨B, hB_pos, hB_ev⟩ := hBound
  obtain ⟨T_B, hT_B⟩ := eventually_atTop.mp hB_ev
  obtain ⟨T_m, hT_m⟩ := eventually_atTop.mp
    (hkar_rhs_pos.and (hm_lim1.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))))
  obtain ⟨T_P, _, hL_pos_P, hpot⟩ :=
    hL.exists_potter_bound hL_meas one_lt_two (half_pos hγ₀)
  let R₀ : ℝ := max 1 (max (T_B : ℝ) (max T_m T_P))
  let K₀ : ℕ := max 1 ⌈R₀⌉₊
  have hK₀_1 : 1 ≤ K₀ := le_max_left 1 _
  have hK₀_R₀ : R₀ ≤ (K₀ : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast le_max_right 1 ⌈R₀⌉₊)
  let C₂ : ℝ := 2 * (1 - γ) * B
  have hC₂_pos : 0 < C₂ := mul_pos (mul_pos two_pos (sub_pos.mpr hγ₁)) hB_pos
  have hU_unit : ∀ k : ℕ, K₀ ≤ k →
      U.real (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)) ≤ C₂ / ((k : ℝ) ^ (1 - γ) * L (k : ℝ)) := by
    intro k hk
    have hk_R₀ : R₀ ≤ (k : ℝ) := hK₀_R₀.trans (by exact_mod_cast hk)
    have hk_TB : T_B ≤ (k : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact ((le_max_left _ _).trans (le_max_right 1 _)).trans hk_R₀
    have hk_Tm : T_m ≤ (k : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))).trans hk_R₀
    obtain ⟨hrhs_pos, hrat_gt⟩ := hT_m (k : ℝ) hk_Tm
    rw [show -(γ : ℝ) + 1 = 1 - γ by ring] at hrhs_pos
    have hm_low : (1 / 2) * ((k : ℝ) ^ (1 - γ) * L (k : ℝ) / (1 - γ)) ≤
        μ.integratedRightTail (k : ℝ) :=
      ((lt_div_iff₀ hrhs_pos).mp hrat_gt).le
    have hm_pos : 0 < μ.integratedRightTail (k : ℝ) :=
      (mul_pos (by norm_num) hrhs_pos).trans_le hm_low
    have hBk :
        μ.integratedRightTail (k : ℝ) * U.real (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)) ≤ B := by
      simpa [Nat.cast_add, Nat.cast_one] using hT_B (k : ℝ≥0) hk_TB
    have hden_pos : 0 < (k : ℝ) ^ (1 - γ) * L (k : ℝ) :=
      (div_pos_iff_of_pos_right (sub_pos.mpr hγ₁)).mp hrhs_pos
    calc U.real (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0))
        ≤ B / μ.integratedRightTail (k : ℝ) := by
          rw [le_div_iff₀ hm_pos, mul_comm]; exact hBk
      _ ≤ B / ((1 / 2) * ((k : ℝ) ^ (1 - γ) * L (k : ℝ) / (1 - γ))) :=
          div_le_div_of_nonneg_left hB_pos.le (mul_pos (by norm_num) hrhs_pos) hm_low
      _ = C₂ / ((k : ℝ) ^ (1 - γ) * L (k : ℝ)) := by
          dsimp only [C₂]
          field_simp [hden_pos.ne', (sub_pos.mpr hγ₁).ne']
  let q : ℝ := 1 - γ / 2
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq_lt : q < 1 := by dsimp only [q]; linarith
  let C_beta : ℝ := 2 * C₂ * (2 ^ κ₀ / (1 - q) + 2 ^ q / (1 - κ₀))
  have hcoe_top : Tendsto ((↑) : ℝ≥0 → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlim_head : Tendsto
      (fun t : ℝ≥0 ↦ U.real (Set.Iic (K₀ : ℝ≥0)) * (1 + (t : ℝ) - (K₀ : ℝ)) ^ (-κ₀))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun t : ℝ≥0 ↦ 1 + (t : ℝ) - (K₀ : ℝ)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1 - (K₀ : ℝ)) hcoe_top).congr fun t ↦ by ring
    simpa only [mul_zero, Function.comp_apply] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hκ₀_pos).comp hbase)
  have hfloor_top : Tendsto (fun t : ℝ≥0 ↦ (⌊(t : ℝ)⌋₊ : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by linarith [Nat.lt_floor_add_one (t : ℝ)])
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) hcoe_top)
  have hlim_mid : Tendsto
      (fun t : ℝ≥0 ↦ C_beta * ((⌊(t : ℝ)⌋₊ : ℝ) ^ (-(κ₀ - γ)) * (L (⌊(t : ℝ)⌋₊ : ℝ))⁻¹))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((hL.inv.tendsto_rpow_neg_mul_nhds_zero hL_meas.inv (sub_pos.mpr hκ₀_gt)).comp hfloor_top)
  have hlim_last : Tendsto
      (fun t : ℝ≥0 ↦ C₂ * ((⌊(t : ℝ)⌋₊ : ℝ) ^ (-(1 - γ)) * (L (⌊(t : ℝ)⌋₊ : ℝ))⁻¹))
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((hL.inv.tendsto_rpow_neg_mul_nhds_zero hL_meas.inv (sub_pos.mpr hγ₁)).comp hfloor_top)
  have hlim_tot := (hlim_head.add hlim_mid).add hlim_last
  rw [add_zero, add_zero] at hlim_tot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_tot
    (Eventually.of_forall fun t ↦ setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop ((K₀ + 2 : ℕ) : ℝ≥0)] with t ht
  let N : ℕ := ⌊(t : ℝ)⌋₊
  have ht_ge : ((K₀ + 2 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hKN2 : K₀ + 2 ≤ N := (Nat.le_floor_iff t.coe_nonneg).mpr ht_ge
  have hKN : K₀ ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNt : (N : ℝ≥0) ≤ t := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact Nat.floor_le t.coe_nonneg
  let g : ℝ≥0 → ℝ := fun s ↦ (1 + ((t - s : ℝ≥0) : ℝ)) ^ (-κ₀)
  have hg_int : IntegrableOn g (Set.Iic t) U := integrableOn_Iic_one_add_rpow F hF0 t hκ₀_pos.le
  have hsplit_Iic : ∫ s in Set.Iic t, g s ∂U =
      (∫ s in Set.Iic (K₀ : ℝ≥0), g s ∂U) +
        (∑ k ∈ Finset.Ico K₀ N, ∫ s in Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0), g s ∂U) +
          (∫ s in Set.Ioc (N : ℝ≥0) t, g s ∂U) := by
    have hu1 : Set.Iic t = Set.Iic (N : ℝ≥0) ∪ Set.Ioc (N : ℝ≥0) t :=
      (Iic_union_Ioc_eq_Iic hNt).symm
    have hu2 : Set.Iic (N : ℝ≥0) = Set.Iic (K₀ : ℝ≥0) ∪ Set.Ioc (K₀ : ℝ≥0) (N : ℝ≥0) :=
      (Iic_union_Ioc_eq_Iic (by exact_mod_cast hKN)).symm
    have hint_N : IntegrableOn g (Set.Iic (N : ℝ≥0)) U := hg_int.mono_set (Iic_subset_Iic.mpr hNt)
    rw [hu1, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint_N
        (hg_int.mono_set (hu1 ▸ subset_union_right)),
      hu2, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint_N.mono_set (hu2 ▸ subset_union_left))
        (hint_N.mono_set (hu2 ▸ subset_union_right)),
      setIntegral_Ioc_nat_sum U hKN (hint_N.mono_set (hu2 ▸ subset_union_right))]
  have h1_le : ∫ s in Set.Iic (K₀ : ℝ≥0), g s ∂U ≤
      U.real (Set.Iic (K₀ : ℝ≥0)) * (1 + (t : ℝ) - (K₀ : ℝ)) ^ (-κ₀) := by
    have hK_le_t : (K₀ : ℝ≥0) ≤ t := (by exact_mod_cast hKN : (K₀ : ℝ≥0) ≤ N).trans hNt
    have hconst_int : IntegrableOn
        (fun _ : ℝ≥0 ↦ (1 + (t : ℝ) - (K₀ : ℝ)) ^ (-κ₀)) (Set.Iic (K₀ : ℝ≥0)) U :=
      integrableOn_const (hs := (F.renewalMeasure_Iic_lt_top hF0 (K₀ : ℝ≥0)).ne) (hC := by simp)
    have hmono := setIntegral_mono_on (hg_int.mono_set (Iic_subset_Iic.mpr hK_le_t)) hconst_int
      measurableSet_Iic fun s hs ↦ by
        have hsK : (s : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hs
        have hst : s ≤ t := hs.trans hK_le_t
        have hbase_pos : 0 < 1 + (t : ℝ) - (K₀ : ℝ) := by
          have : (K₀ : ℝ) + 2 ≤ (t : ℝ) := by exact_mod_cast ht_ge
          linarith
        have hbase_le : 1 + (t : ℝ) - (K₀ : ℝ) ≤ 1 + ((t - s : ℝ≥0) : ℝ) := by
          rw [NNReal.coe_sub hst]; linarith
        exact Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (neg_nonpos.mpr hκ₀_pos.le)
    rwa [setIntegral_const, smul_eq_mul] at hmono
  have h3_le : ∫ s in Set.Ioc (N : ℝ≥0) t, g s ∂U ≤
      C₂ * ((N : ℝ) ^ (-(1 - γ)) * (L (N : ℝ))⁻¹) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have ht_lt : t ≤ ((N + 1 : ℕ) : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one (t : ℝ)).le
    have hfin_Nt : U (Set.Ioc (N : ℝ≥0) t) ≠ ∞ :=
      ne_top_of_le_ne_top (F.renewalMeasure_Iic_lt_top hF0 t).ne (measure_mono Ioc_subset_Iic_self)
    have hmono := setIntegral_mono_on (hg_int.mono_set Ioc_subset_Iic_self)
      (integrableOn_const (C := (1 : ℝ)) (hs := hfin_Nt) (hC := by simp))
      measurableSet_Ioc fun s _ ↦
        Real.rpow_le_one_of_one_le_of_nonpos
          (le_add_of_nonneg_right (NNReal.coe_nonneg _)) (neg_nonpos.mpr hκ₀_pos.le)
    rw [setIntegral_const, smul_eq_mul, mul_one] at hmono
    have hsub_meas : U.real (Set.Ioc (N : ℝ≥0) t) ≤
        U.real (Set.Ioc (N : ℝ≥0) ((N + 1 : ℕ) : ℝ≥0)) :=
      measureReal_mono (Ioc_subset_Ioc_right ht_lt)
        (ne_top_of_le_ne_top (F.renewalMeasure_Iic_lt_top hF0 ((N + 1 : ℕ) : ℝ≥0)).ne
          (measure_mono Ioc_subset_Iic_self))
    have hUN := hU_unit N hKN
    have hrew : C₂ / ((N : ℝ) ^ (1 - γ) * L (N : ℝ)) =
        C₂ * ((N : ℝ) ^ (-(1 - γ)) * (L (N : ℝ))⁻¹) := by
      rw [Real.rpow_neg hN_pos.le, div_eq_mul_inv, mul_inv]
    exact (hmono.trans hsub_meas).trans (hUN.trans_eq hrew)
  have h2_le : ∑ k ∈ Finset.Ico K₀ N, ∫ s in Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0), g s ∂U ≤
      C_beta * ((N : ℝ) ^ (-(κ₀ - γ)) * (L (N : ℝ))⁻¹) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN_TP : T_P ≤ (N : ℝ) :=
      (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _))).trans hK₀_R₀).trans
        (by exact_mod_cast hKN)
    have hLN_pos : 0 < L (N : ℝ) := hL_pos_P (N : ℝ) hN_TP
    have hterm : ∀ k ∈ Finset.Ico K₀ N,
        ∫ s in Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0), g s ∂U ≤
          (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) *
            (((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q)) := fun k hk ↦ by
      have hk_mem := Finset.mem_Ico.mp hk
      have hk1_le_N : k + 1 ≤ N := hk_mem.2
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hK₀_1.trans hk_mem.1)
      have hk_TP : T_P ≤ (k : ℝ) :=
        (((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right 1 _))).trans hK₀_R₀).trans (by exact_mod_cast hk_mem.1)
      have hLk_pos : 0 < L (k : ℝ) := hL_pos_P (k : ℝ) hk_TP
      have hk1_le_t : ((k + 1 : ℕ) : ℝ≥0) ≤ t :=
        (by exact_mod_cast hk1_le_N : ((k + 1 : ℕ) : ℝ≥0) ≤ N).trans hNt
      have hfin_k : U (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)) ≠ ∞ :=
        ne_top_of_le_ne_top (F.renewalMeasure_Iic_lt_top hF0 ((k + 1 : ℕ) : ℝ≥0)).ne
          (measure_mono Ioc_subset_Iic_self)
      have hNk_pos : 0 < (N : ℝ) - (k : ℝ) := by
        have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk1_le_N
        linarith
      have hmono_k := setIntegral_mono_on
        (hg_int.mono_set (Ioc_subset_Iic_self.trans (Iic_subset_Iic.mpr hk1_le_t)))
        (integrableOn_const (C := ((N : ℝ) - (k : ℝ)) ^ (-κ₀)) (hs := hfin_k) (hC := by simp))
        measurableSet_Ioc fun s hs ↦ by
          have hs_le : (s : ℝ) ≤ (k : ℝ) + 1 := by
            have := NNReal.coe_le_coe.mpr hs.2
            rwa [NNReal.coe_natCast, Nat.cast_add, Nat.cast_one] at this
          have hbase_le : (N : ℝ) - (k : ℝ) ≤ 1 + ((t - s : ℝ≥0) : ℝ) := by
            rw [NNReal.coe_sub (hs.2.trans hk1_le_t)]
            linarith [Nat.floor_le t.coe_nonneg]
          exact Real.rpow_le_rpow_of_nonpos hNk_pos hbase_le (neg_nonpos.mpr hκ₀_pos.le)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono_k
      have hpot_k := hpot (k : ℝ) hk_TP (N : ℝ) hN_TP
      rw [Asymptotics.max_rpow_eq_of_one_le
        ((one_le_div hk_pos).mpr (by exact_mod_cast hk_mem.2.le)) (half_pos hγ₀),
        Real.div_rpow hN_pos.le hk_pos.le] at hpot_k
      have hinv_Lk :
          (L (k : ℝ))⁻¹ ≤ 2 * ((N : ℝ) ^ (γ / 2) / (k : ℝ) ^ (γ / 2)) / L (N : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hLk_pos, div_mul_eq_mul_div, one_le_div hLN_pos]
        exact (div_le_iff₀ hLk_pos).mp hpot_k
      have hUk : U.real (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)) ≤
          (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) * (k : ℝ) ^ (-q) := by
        calc U.real (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0))
            ≤ C₂ * (k : ℝ) ^ (γ - 1) * (L (k : ℝ))⁻¹ := by
              have h1 := hU_unit k hk_mem.1
              rwa [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hk_pos.le,
                show -(1 - γ) = γ - 1 by ring, ← mul_assoc] at h1
          _ ≤ C₂ * (k : ℝ) ^ (γ - 1) *
              (2 * ((N : ℝ) ^ (γ / 2) / (k : ℝ) ^ (γ / 2)) / L (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_Lk
                (mul_nonneg hC₂_pos.le (Real.rpow_nonneg hk_pos.le _))
          _ = (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) *
              ((k : ℝ) ^ (γ - 1) * (k : ℝ) ^ (-(γ / 2))) := by rw [Real.rpow_neg hk_pos.le]; ring
          _ = (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) * (k : ℝ) ^ (-q) := by
              rw [← Real.rpow_add hk_pos]; congr 2; dsimp only [q]; ring
      calc ∫ s in Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0), g s ∂U
          ≤ ((N : ℝ) - (k : ℝ)) ^ (-κ₀) *
              U.real (Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0)) := hmono_k
        _ ≤ ((N : ℝ) - (k : ℝ)) ^ (-κ₀) *
            ((2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) * (k : ℝ) ^ (-q)) :=
            mul_le_mul_of_nonneg_left hUk (Real.rpow_nonneg hNk_pos.le _)
        _ = (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) *
            (((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q)) := by ring
    calc ∑ k ∈ Finset.Ico K₀ N, ∫ s in Set.Ioc (k : ℝ≥0) ((k + 1 : ℕ) : ℝ≥0), g s ∂U
        ≤ ∑ k ∈ Finset.Ico K₀ N, (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) *
            (((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q)) := Finset.sum_le_sum hterm
      _ = (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) *
          ∑ k ∈ Finset.Ico K₀ N, ((N : ℝ) - (k : ℝ)) ^ (-κ₀) * (k : ℝ) ^ (-q) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C₂ * (N : ℝ) ^ (γ / 2) / L (N : ℝ)) *
          ((2 ^ κ₀ / (1 - q) + 2 ^ q / (1 - κ₀)) * (N : ℝ) ^ (1 - q - κ₀)) :=
          mul_le_mul_of_nonneg_left (sum_Ico_beta_kernel_le hκ₀_pos hκ₀_lt hq_pos hq_lt hK₀_1 hN1)
            (div_nonneg (by positivity) hLN_pos.le)
      _ = C_beta * ((N : ℝ) ^ (γ / 2) * (N : ℝ) ^ (1 - q - κ₀)) * (L (N : ℝ))⁻¹ := by
          dsimp only [C_beta]; ring
      _ = C_beta * ((N : ℝ) ^ (-(κ₀ - γ)) * (L (N : ℝ))⁻¹) := by
          rw [← Real.rpow_add hN_pos, show γ / 2 + (1 - q - κ₀) = -(κ₀ - γ) by
            dsimp only [q]; ring, mul_assoc]
  rw [hsplit_Iic]
  exact add_le_add (add_le_add h1_le h2_le) h3_le

/-! ### 3. Lattice and Williamson-Type Sharpness Counterexamples -/

private lemma measurable_evenParetoRoundNNReal_aux : Measurable evenParetoRoundNNReal := by
  rw [funext evenParetoRoundNNReal_apply]
  exact measurable_const.mul ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ≥0))).comp
    (Nat.measurable_floor.comp (measurable_id.max measurable_const)))

private lemma isLatticeSpan_evenParetoNNRealMeasure_two (γ : ℝ) :
    (evenParetoNNRealMeasure γ).IsLatticeSpan 2 := by
  refine ⟨two_pos, ?_⟩
  rw [evenParetoNNRealMeasure_def]
  exact (ae_map_iff (p := fun y ↦ y ∈ Set.range fun n : ℕ ↦ (n : ℝ≥0) * 2)
    measurable_evenParetoRoundNNReal_aux.aemeasurable (Set.countable_range _).measurableSet).mpr
    (Eventually.of_forall fun x ↦ ⟨⌊max x 1⌋₊, by rw [evenParetoRoundNNReal_apply, mul_comm]⟩)

/-- For every $\gamma \in \mathbb{R}$, the even-integer rounded Pareto law `evenParetoMeasure γ` on
$\mathbb{R}$ is shifted-lattice. -/
theorem isShiftedLattice_evenParetoMeasure (γ : ℝ) :
    (evenParetoMeasure γ).IsShiftedLattice := by
  rw [← map_coe_evenParetoNNRealMeasure γ]
  exact (isLatticeSpan_evenParetoNNRealMeasure_two γ).isLattice.isShiftedLattice_map_coe

/-- For $\gamma > 0$, the right tail of `evenParetoNNRealMeasure γ` is regularly varying at
$+\infty$ of index $-\gamma$. -/
theorem isRegularlyVarying_evenParetoMeasure_tail {γ : ℝ} (hγ : 0 < γ) :
    Asymptotics.IsRegularlyVarying
      (fun t : ℝ ↦ ((evenParetoNNRealMeasure γ).map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t))
      (-γ) := by
  obtain ⟨L, htail, _⟩ := exists_hasRegularlyVaryingRightTail_evenParetoMeasure hγ
  refine (htail.isSlowlyVarying.rpow_mul (-γ)).congr ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [map_coe_evenParetoNNRealMeasure γ, htail.measureReal_Ioi ht, mul_comm]

/-- For every $\gamma > 0$ and $n \in \mathbb{N}$, the strong-renewal product
$m_F(2n + 1)\,U_F((2n + 1, 2n + 3/2])$ of `evenParetoNNRealMeasure γ` vanishes identically. -/
theorem evenPareto_strong_renewal_two_mul_add_one_eq_zero {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ((evenParetoNNRealMeasure γ).map ((↑) : ℝ≥0 → ℝ)).integratedRightTail
        ((2 * (n : ℝ≥0) + 1 : ℝ≥0) : ℝ) *
      (evenParetoNNRealMeasure γ).renewalMeasure.real
        (Set.Ioc (2 * (n : ℝ≥0) + 1) (2 * (n : ℝ≥0) + 1 + (1 / 2 : ℝ≥0))) = 0 := by
  have : IsProbabilityMeasure (evenParetoNNRealMeasure γ) := by
    rw [evenParetoNNRealMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff
      measurable_evenParetoRoundNNReal_aux.aemeasurable).mpr
      (isProbabilityMeasure_paretoMeasure zero_lt_one hγ)
  have hU_span : (evenParetoNNRealMeasure γ).renewalMeasure.IsLatticeSpan 2 :=
    (isLatticeSpan_evenParetoNNRealMeasure_two γ).renewalMeasure
  have hsub : Set.Ioc (2 * (n : ℝ≥0) + 1) (2 * (n : ℝ≥0) + 1 + (1 / 2 : ℝ≥0)) ⊆
      (Set.range fun m : ℕ ↦ (m : ℝ≥0) * 2)ᶜ := by
    intro x hx ⟨m, hm⟩
    rw [← hm] at hx
    have hlt := NNReal.coe_lt_coe.mpr hx.1
    have hle := NNReal.coe_le_coe.mpr hx.2
    push_cast at hlt hle
    have hm_gt : n < m := by
      by_contra hmn; push Not at hmn
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hm_ge : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_gt
    linarith
  have hzero : (evenParetoNNRealMeasure γ).renewalMeasure
      (Set.Ioc (2 * (n : ℝ≥0) + 1) (2 * (n : ℝ≥0) + 1 + (1 / 2 : ℝ≥0))) = 0 :=
    measure_mono_null hsub hU_span.measure_compl_range
  rw [measureReal_def, hzero, ENNReal.toReal_zero, mul_zero]

/-- **Lattice sharpness counterexample** (in Lean with standard axioms): for $\gamma \in (1/2, 1)$,
`evenParetoNNRealMeasure γ` is a probability measure with regularly varying right tail of index
$-\gamma$, yet its strong-renewal product at window $h = 1/2$ fails to converge to
$(\Gamma(\gamma)\,\Gamma(2 - \gamma))^{-1} \cdot \frac{1}{2}$ because the law is
shifted-lattice. -/
theorem not_tendsto_evenPareto_strong_renewal {γ : ℝ} (hγhalf : 1 / 2 < γ) (hγ₁ : γ < 1) :
    ¬ Tendsto
      (fun t : ℝ≥0 ↦
        ((evenParetoNNRealMeasure γ).map ((↑) : ℝ≥0 → ℝ)).integratedRightTail (t : ℝ) *
          (evenParetoNNRealMeasure γ).renewalMeasure.real (Set.Ioc t (t + (1 / 2 : ℝ≥0))))
      atTop
      (𝓝 ((Real.Gamma γ * Real.Gamma (2 - γ))⁻¹ * ((1 / 2 : ℝ≥0) : ℝ))) := by
  intro hlim
  have hγ_pos : 0 < γ := by linarith [hγhalf]
  have hγ_lt2 : γ < 2 := by linarith [hγ₁]
  have hseq : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ≥0) + 1 : ℝ≥0)) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    have hlin : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    exact hlin.congr fun n ↦ by push_cast; rfl
  have hcomp := hlim.comp hseq
  have hzero_seq : Tendsto
      ((fun t : ℝ≥0 ↦
        ((evenParetoNNRealMeasure γ).map ((↑) : ℝ≥0 → ℝ)).integratedRightTail (t : ℝ) *
          (evenParetoNNRealMeasure γ).renewalMeasure.real (Set.Ioc t (t + (1 / 2 : ℝ≥0)))) ∘
        fun n : ℕ ↦ (2 * (n : ℝ≥0) + 1 : ℝ≥0))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦
      (evenPareto_strong_renewal_two_mul_add_one_eq_zero hγ_pos n).symm
  have heq := tendsto_nhds_unique hzero_seq hcomp
  have hpos : 0 < (Real.Gamma γ * Real.Gamma (2 - γ))⁻¹ * ((1 / 2 : ℝ≥0) : ℝ) := by
    have hc := ericksonRenewalConst_pos ⟨hγ_pos, hγ_lt2⟩
    rw [ericksonRenewalConst_apply] at hc
    exact mul_pos hc (by norm_num)
  linarith

private def williamsonBase (m : ℕ) : ℕ := 2 ^ (2 ^ m)

private def williamsonAtom (m : ℕ) : ℕ := (williamsonBase m) ^ 2

private noncomputable def williamsonWeight (m : ℕ) : ℝ≥0 := ((williamsonBase m : ℝ≥0))⁻¹

private lemma two_pow_add_ge (m j : ℕ) : 2 ^ m + j ≤ 2 ^ (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ (m + j) := Nat.one_le_pow _ 2 two_pos
    calc 2 ^ m + (j + 1) ≤ 2 ^ (m + j) + 1 := by omega
      _ ≤ 2 ^ (m + j) + 2 ^ (m + j) := by omega
      _ = 2 ^ (m + (j + 1)) := by rw [← add_assoc, pow_succ, mul_two]

private lemma williamsonBase_pos (m : ℕ) : 0 < williamsonBase m :=
  pow_pos two_pos _

private lemma williamsonBase_ge_two_pow_succ (m : ℕ) : 2 ^ (m + 1) ≤ williamsonBase m := by
  have hm : m + 1 ≤ 2 ^ m := by simpa [Nat.succ_le_iff] using m.lt_two_pow_self
  exact Nat.pow_le_pow_right two_pos hm

private lemma williamsonAtom_ge_four (m : ℕ) : 4 ≤ williamsonAtom m := by
  have hb : 2 ≤ williamsonBase m := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right two_pos (Nat.one_le_pow m 2 two_pos)
  dsimp only [williamsonAtom]
  nlinarith

private lemma summable_williamsonWeight : Summable williamsonWeight := by
  refine NNReal.summable_coe.mp (Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _)
    (fun m ↦ ?_) (summable_geometric_two.mul_left (1 / 2 : ℝ)))
  dsimp only [williamsonWeight]
  rw [NNReal.coe_inv, NNReal.coe_natCast, ← pow_succ', one_div, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  exact_mod_cast williamsonBase_ge_two_pow_succ m

private noncomputable def williamsonNorm : ℝ≥0 := ∑' m : ℕ, williamsonWeight m

private lemma williamsonNorm_pos : 0 < williamsonNorm := by
  have h0 := Summable.le_tsum summable_williamsonWeight 0 fun _ _ ↦ by positivity
  have hw0 : 0 < williamsonWeight 0 := by dsimp only [williamsonWeight, williamsonBase]; norm_num
  exact hw0.trans_le h0

private noncomputable def williamsonDiscreteMeasure : Measure ℝ≥0 :=
  Measure.sum fun m : ℕ ↦
    ((williamsonWeight m / williamsonNorm : ℝ≥0) : ℝ≥0∞) • Measure.dirac (williamsonAtom m : ℝ≥0)

private instance : IsProbabilityMeasure williamsonDiscreteMeasure := by
  refine ⟨?_⟩
  rw [williamsonDiscreteMeasure, Measure.sum_apply_of_countable]
  simp only [_root_.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.coe_tsum (summable_williamsonWeight.div_const williamsonNorm)]
  have htsum : (∑' m : ℕ, williamsonWeight m / williamsonNorm) =
      (∑' m : ℕ, williamsonWeight m) / williamsonNorm := by
    simp_rw [div_eq_mul_inv]; exact NNReal.tsum_mul_right _ _
  rw [htsum, ← williamsonNorm, div_self williamsonNorm_pos.ne', ENNReal.coe_one]

private noncomputable def paretoQuarterNNRealMeasure : Measure ℝ≥0 :=
  (paretoMeasure 1 (1 / 4 : ℝ)).map Real.toNNReal

private instance : IsProbabilityMeasure paretoQuarterNNRealMeasure := by
  have := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
  exact (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr ‹_›

private lemma map_coe_paretoQuarterNNRealMeasure :
    paretoQuarterNNRealMeasure.map ((↑) : ℝ≥0 → ℝ) = paretoMeasure 1 (1 / 4 : ℝ) := by
  rw [paretoQuarterNNRealMeasure,
    Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have hae : (((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal) =ᵐ[paretoMeasure 1 (1 / 4 : ℝ)] id := by
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / 4 : ℝ)] with x hx
    exact Real.coe_toNNReal x (zero_le_one.trans hx)
  rw [Measure.map_congr hae, Measure.map_id]

/-- **Williamson-type sparse-mixture law** $F = \frac{1}{2} F_{\mathrm{Pareto}(1, 1/4)} +
\frac{1}{2} F_D$ on $\mathbb{R}_{\ge 0}$ ($\gamma = 1/4 \in (0, 1/2]$), where $F_D$ places weights
proportional to $n_k^{-1/2}$ at the doubly exponential atoms $n_k = 2^{2^k}$ ($k \ge 1$). -/
noncomputable def williamsonSparseMixtureMeasure : Measure ℝ≥0 :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • paretoQuarterNNRealMeasure +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • williamsonDiscreteMeasure

/-- `williamsonSparseMixtureMeasure` is a probability measure on $\mathbb{R}_{\ge 0}$. -/
instance instIsProbabilityMeasureWilliamsonSparseMixtureMeasure :
    IsProbabilityMeasure williamsonSparseMixtureMeasure := by
  refine ⟨?_⟩
  simp only [williamsonSparseMixtureMeasure, _root_.add_apply, _root_.smul_apply, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.coe_add]
  norm_num

/-- `williamsonSparseMixtureMeasure` assigns zero mass to $\{0\}$. -/
@[simp]
theorem williamsonSparseMixtureMeasure_singleton_zero :
    williamsonSparseMixtureMeasure {0} = 0 := by
  have hpar0 : paretoQuarterNNRealMeasure {0} = 0 := by
    rw [paretoQuarterNNRealMeasure,
      Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0)]
    refine measure_mono_null (fun x hx ↦ ?_) (by
      have := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
      have hcdf := TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one
        (by norm_num : (0 : ℝ) < 1 / 4) 0
      rwa [ite_eq_left zero_lt_one, cdf_eq_real, measureReal_eq_zero_iff] at hcdf)
    simpa [Set.mem_preimage, Real.toNNReal_eq_zero] using hx
  have hdisc0 : williamsonDiscreteMeasure {0} = 0 := by
    rw [williamsonDiscreteMeasure, Measure.sum_apply_of_countable]
    refine tsum_eq_zero_iff.mpr fun m ↦ ?_
    have hne : (0 : ℝ≥0) ≠ (williamsonAtom m : ℝ≥0) := by
      have := williamsonAtom_ge_four m
      exact_mod_cast (by omega : 0 ≠ williamsonAtom m)
    simp [hne]
  simp [williamsonSparseMixtureMeasure, hpar0, hdisc0]

private lemma map_coe_williamsonSparseMixtureMeasure :
    williamsonSparseMixtureMeasure.map ((↑) : ℝ≥0 → ℝ) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • paretoMeasure 1 (1 / 4 : ℝ) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)) := by
  rw [williamsonSparseMixtureMeasure, Measure.map_add _ _ NNReal.continuous_coe.measurable,
    Measure.map_smul _ NNReal.continuous_coe.measurable.aemeasurable,
    Measure.map_smul _ NNReal.continuous_coe.measurable.aemeasurable,
    map_coe_paretoQuarterNNRealMeasure]

/-- The real pushforward of `williamsonSparseMixtureMeasure` is not shifted-lattice. -/
theorem not_isShiftedLattice_williamsonSparseMixtureMeasure :
    ¬ (williamsonSparseMixtureMeasure.map ((↑) : ℝ≥0 → ℝ)).IsShiftedLattice := by
  rw [map_coe_williamsonSparseMixtureMeasure]
  have := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
  have : IsProbabilityMeasure (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr
      inferInstance
  have hac : paretoMeasure 1 (1 / 4 : ℝ) ≪ volume := withDensity_absolutelyContinuous volume _
  have : NullSingletonClass (paretoMeasure 1 (1 / 4 : ℝ)) := ⟨fun x ↦ hac (measure_singleton x)⟩
  simpa using Measure.not_isShiftedLattice_mixture_of_noAtoms
    (μ₀ := paretoMeasure 1 (1 / 4 : ℝ)) (ν := williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ))
    (ε := (1 / 2 : ℝ≥0)) (by norm_num)

private lemma williamsonSparseMixtureMeasure_real_Ioi {t : ℝ} (ht : 1 ≤ t) :
    (williamsonSparseMixtureMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t) =
      (1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ)) +
        (1 / 2 : ℝ) * (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t) := by
  have := isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
  have : IsProbabilityMeasure (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr
      inferInstance
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hpar_tail : (paretoMeasure 1 (1 / 4 : ℝ)).real (Set.Ioi t) = t ^ (-(1 / 4 : ℝ)) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4) t,
      ite_eq_right (not_lt.mpr ht), sub_sub_cancel, one_div, Real.inv_rpow ht_pos.le,
      ← Real.rpow_neg ht_pos.le]
  rw [map_coe_williamsonSparseMixtureMeasure, measureReal_def, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
    ← measureReal_def, hpar_tail]
  push_cast; rfl

private lemma williamsonDiscreteMeasure_real_Ioi_le {t : ℝ} (ht : 1 ≤ t) :
    (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t) ≤
      (2 / (williamsonNorm : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hex : ∃ m : ℕ, t < (williamsonAtom m : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt t
    refine ⟨M, hM.trans_le ?_⟩
    have h1 : M < 2 ^ (M + 1) :=
      M.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos M.le_succ)
    have h2 : 2 ^ (M + 1) ≤ williamsonAtom M := by
      have hb := williamsonBase_ge_two_pow_succ M
      dsimp only [williamsonAtom]; nlinarith [Nat.one_le_pow (M + 1) 2 two_pos]
    exact_mod_cast h1.le.trans h2
  classical
  let m₀ : ℕ := Nat.find hex
  have hm₀_spec : t < (williamsonAtom m₀ : ℝ) := Nat.find_spec hex
  have hm₀_min : ∀ m < m₀, ¬ (t < (williamsonAtom m : ℝ)) := fun m hm ↦ Nat.find_min hex hm
  have hbase_sq : ((williamsonBase m₀ : ℝ)) ^ (2 : ℕ) = (williamsonAtom m₀ : ℝ) := by
    exact_mod_cast rfl
  have hbase_gt : t ^ (1 / 2 : ℝ) ≤ (williamsonBase m₀ : ℝ) := by
    have hb_nn : (0 : ℝ) ≤ williamsonBase m₀ := Nat.cast_nonneg _
    have hle : t ≤ ((williamsonBase m₀ : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two, hbase_sq]; exact hm₀_spec.le
    calc t ^ (1 / 2 : ℝ) ≤ (((williamsonBase m₀ : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow ht_pos.le hle (by norm_num)
      _ = (williamsonBase m₀ : ℝ) := by rw [← Real.rpow_mul hb_nn]; norm_num
  have hbase_inv : (williamsonBase m₀ : ℝ)⁻¹ ≤ t ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht_pos _) hbase_gt
  have hmeas_eq : (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)) (Set.Ioi t) =
      ∑' m : ℕ, if t < (williamsonAtom m : ℝ) then
        ((williamsonWeight m / williamsonNorm : ℝ≥0) : ℝ≥0∞) else 0 := by
    rw [Measure.map_apply NNReal.continuous_coe.measurable measurableSet_Ioi,
      williamsonDiscreteMeasure, Measure.sum_apply_of_countable]
    refine tsum_congr fun m ↦ ?_
    rw [_root_.smul_apply,
      Measure.dirac_apply' _ (measurableSet_Ioi.preimage NNReal.continuous_coe.measurable),
      smul_eq_mul]
    by_cases h : t < (williamsonAtom m : ℝ) <;> simp [Set.indicator, h]
  have hnn_sum : Summable (fun m : ℕ ↦
      if t < (williamsonAtom m : ℝ) then williamsonWeight m / williamsonNorm else 0) :=
    NNReal.summable_of_le (fun m ↦ by split_ifs <;> [exact le_rfl; exact by positivity])
      (summable_williamsonWeight.div_const williamsonNorm)
  have hreal_eq : (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t) =
      ((∑' m : ℕ, if t < (williamsonAtom m : ℝ) then
        williamsonWeight m / williamsonNorm else 0 : ℝ≥0) : ℝ) := by
    rw [measureReal_def, hmeas_eq]
    have h1 : (∑' m : ℕ, if t < (williamsonAtom m : ℝ) then
        ((williamsonWeight m / williamsonNorm : ℝ≥0) : ℝ≥0∞) else 0) =
        ∑' m : ℕ, (((if t < (williamsonAtom m : ℝ) then
          williamsonWeight m / williamsonNorm else 0 : ℝ≥0) : ℝ≥0∞)) :=
      tsum_congr fun m ↦ by split_ifs <;> simp
    rw [h1, ← ENNReal.coe_tsum hnn_sum, ENNReal.coe_toReal]
  rw [hreal_eq, NNReal.coe_tsum]
  have hshift := (NNReal.summable_coe.mpr hnn_sum).sum_add_tsum_nat_add m₀
  have hpre_zero : ∑ i ∈ Finset.range m₀,
      ((if t < (williamsonAtom i : ℝ) then
        williamsonWeight i / williamsonNorm else 0 : ℝ≥0) : ℝ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [hm₀_min i (Finset.mem_range.mp hi)]
  rw [← hshift, hpre_zero, zero_add]
  have hgeom : Summable (fun j : ℕ ↦ ((williamsonBase m₀ : ℝ)⁻¹ / (williamsonNorm : ℝ)) *
      (1 / 2 : ℝ) ^ j) := summable_geometric_two.mul_left _
  have hterm_le : ∀ j : ℕ,
      ((if t < (williamsonAtom (j + m₀) : ℝ) then
        williamsonWeight (j + m₀) / williamsonNorm else 0 : ℝ≥0) : ℝ) ≤
        ((williamsonBase m₀ : ℝ)⁻¹ / (williamsonNorm : ℝ)) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    split_ifs
    · rw [NNReal.coe_div]
      have hw_le : (williamsonWeight (j + m₀) : ℝ) ≤
          (williamsonBase m₀ : ℝ)⁻¹ * (1 / 2 : ℝ) ^ j := by
        dsimp only [williamsonWeight]
        rw [NNReal.coe_inv, NNReal.coe_natCast, one_div, inv_pow, ← mul_inv]
        refine inv_anti₀ (mul_pos (Nat.cast_pos.mpr (williamsonBase_pos m₀)) (by positivity)) ?_
        have hpow : williamsonBase m₀ * 2 ^ j ≤ williamsonBase (j + m₀) := by
          dsimp only [williamsonBase]; rw [← pow_add, add_comm j m₀]
          exact Nat.pow_le_pow_right two_pos (two_pow_add_ge m₀ j)
        exact_mod_cast hpow
      calc (williamsonWeight (j + m₀) : ℝ) / (williamsonNorm : ℝ)
          ≤ ((williamsonBase m₀ : ℝ)⁻¹ * (1 / 2 : ℝ) ^ j) / (williamsonNorm : ℝ) :=
            div_le_div_of_nonneg_right hw_le (NNReal.coe_nonneg _)
        _ = ((williamsonBase m₀ : ℝ)⁻¹ / (williamsonNorm : ℝ)) * (1 / 2 : ℝ) ^ j := by ring
    · rw [NNReal.coe_zero]; positivity
  calc ∑' j : ℕ, ((if t < (williamsonAtom (j + m₀) : ℝ) then
          williamsonWeight (j + m₀) / williamsonNorm else 0 : ℝ≥0) : ℝ)
      ≤ ∑' j : ℕ, ((williamsonBase m₀ : ℝ)⁻¹ / (williamsonNorm : ℝ)) * (1 / 2 : ℝ) ^ j :=
        Summable.tsum_le_tsum hterm_le
          ((NNReal.summable_coe.mpr hnn_sum).comp_injective (add_left_injective m₀)) hgeom
    _ = ((williamsonBase m₀ : ℝ)⁻¹ / (williamsonNorm : ℝ)) * 2 := by
        rw [tsum_mul_left, tsum_geometric_two]
    _ ≤ (t ^ (-(1 / 2 : ℝ)) / (williamsonNorm : ℝ)) * 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hbase_inv (NNReal.coe_nonneg _)) two_pos.le
    _ = (2 / (williamsonNorm : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by ring

/-- Asymptotic right-tail equivalence $(F.\mathrm{map}(\uparrow))((t, \infty)) \sim
\frac{1}{2} t^{-1/4}$ for `williamsonSparseMixtureMeasure`. -/
theorem isEquivalent_williamsonSparseMixtureMeasure_tail :
    (fun t : ℝ ↦ (williamsonSparseMixtureMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t)) ~[atTop]
      (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ))) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hupper : Tendsto
      (fun t : ℝ ↦ 1 + (2 / (williamsonNorm : ℝ)) * t ^ (-(1 / 4 : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
        (2 / (williamsonNorm : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    dsimp only [Pi.div_apply]
    rw [williamsonSparseMixtureMeasure_real_Ioi ht,
      le_div_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht_pos _)), one_mul]
    linarith [@measureReal_nonneg _ _ (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)) (Set.Ioi t)]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hdisc_le := williamsonDiscreteMeasure_real_Ioi_le ht
    dsimp only [Pi.div_apply]
    rw [williamsonSparseMixtureMeasure_real_Ioi ht, add_div,
      div_self (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht_pos _)).ne']
    refine add_le_add le_rfl ?_
    have hpow_split : t ^ (-(1 / 2 : ℝ)) = t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add ht_pos]; norm_num
    calc (1 / 2 : ℝ) * (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t) /
            ((1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ)))
        ≤ (1 / 2 : ℝ) * ((2 / (williamsonNorm : ℝ)) * t ^ (-(1 / 2 : ℝ))) /
            ((1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdisc_le (by norm_num))
            (by positivity)
      _ = (2 / (williamsonNorm : ℝ)) * t ^ (-(1 / 4 : ℝ)) := by
          rw [hpow_split]
          field_simp [(Real.rpow_pos_of_pos ht_pos (-(1 / 4 : ℝ))).ne']

/-- The right tail of `williamsonSparseMixtureMeasure` is regularly varying at $+\infty$ of index
$-1/4$. -/
theorem isRegularlyVarying_williamsonSparseMixtureMeasure_tail :
    Asymptotics.IsRegularlyVarying
      (fun t : ℝ ↦ (williamsonSparseMixtureMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t))
      (-(1 / 4 : ℝ)) := by
  have hbase : Asymptotics.IsRegularlyVarying
      (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ))) (-(1 / 4 : ℝ)) :=
    ((Asymptotics.isSlowlyVarying_const (by norm_num : (0 : ℝ) < 1 / 2)).rpow_mul
      (-(1 / 4 : ℝ))).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  exact hbase.of_isEquivalent isEquivalent_williamsonSparseMixtureMeasure_tail

/-- **Williamson-type small-$\gamma$ sharpness counterexample** (in Lean with standard axioms):
although `williamsonSparseMixtureMeasure` is a non-shifted-lattice probability measure with
regularly varying right tail of index $-\gamma = -1/4 \in (-1/2, 0)$, its unit-window
strong-renewal product $m_F(t)\,U_F((t, t + 1])$ diverges along $t_k = n_k - 1/2$ and hence fails
to converge to $(\Gamma(1/4)\,\Gamma(2 - 1/4))^{-1}$ when the local small-block regularity
hypothesis is omitted. -/
theorem not_tendsto_williamsonSparseMixture_strong_renewal :
    ¬ Tendsto
      (fun t : ℝ≥0 ↦
        (williamsonSparseMixtureMeasure.map ((↑) : ℝ≥0 → ℝ)).integratedRightTail (t : ℝ) *
          williamsonSparseMixtureMeasure.renewalMeasure.real (Set.Ioc t (t + 1)))
      atTop
      (𝓝 ((Real.Gamma (1 / 4 : ℝ) * Real.Gamma (2 - (1 / 4 : ℝ)))⁻¹ * (1 : ℝ))) := by
  let F := williamsonSparseMixtureMeasure
  let μ := F.map ((↑) : ℝ≥0 → ℝ)
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff NNReal.continuous_coe.measurable.aemeasurable).mpr
      inferInstance
  have hF0 : F {0} < 1 := by simp [F]
  have hm_low : ∀ t : ℝ, 1 ≤ t → (1 / 2 : ℝ) * t ^ (3 / 4 : ℝ) ≤ μ.integratedRightTail t := by
    intro t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hμ_ge : (1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ)) ≤ μ.real (Set.Ioi t) := by
      change (1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ)) ≤
        (williamsonSparseMixtureMeasure.map ((↑) : ℝ≥0 → ℝ)).real (Set.Ioi t)
      rw [williamsonSparseMixtureMeasure_real_Ioi ht]
      linarith [@measureReal_nonneg _ _ (williamsonDiscreteMeasure.map ((↑) : ℝ≥0 → ℝ))
        (Set.Ioi t)]
    have hanti : Antitone (fun x : ℝ ↦ μ.real (Set.Ioi x)) := fun _ _ hxy ↦
      measureReal_mono (Set.Ioi_subset_Ioi hxy)
    have hint : ∫ _x in (0 : ℝ)..t, μ.real (Set.Ioi t) ≤ μ.integratedRightTail t := by
      rw [Measure.integratedRightTail_apply]
      exact intervalIntegral.integral_mono_on ht_pos.le intervalIntegrable_const
        hanti.intervalIntegrable fun _ hx ↦ hanti hx.2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
    calc (1 / 2 : ℝ) * t ^ (3 / 4 : ℝ)
        = t * ((1 / 2 : ℝ) * t ^ (-(1 / 4 : ℝ))) := by
          rw [mul_left_comm, ← Real.rpow_one_add' ht_pos.le (by norm_num)]; norm_num
      _ ≤ t * μ.real (Set.Ioi t) := mul_le_mul_of_nonneg_left hμ_ge ht_pos.le
      _ ≤ μ.integratedRightTail t := hint
  let tm : ℕ → ℝ≥0 := fun m ↦ (williamsonAtom m : ℝ≥0) - (1 / 2 : ℝ≥0)
  have htm_coe : ∀ m : ℕ, (tm m : ℝ) = (williamsonAtom m : ℝ) - 1 / 2 := fun m ↦ by
    have h4 : (1 / 2 : ℝ≥0) ≤ (williamsonAtom m : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]
      have : (4 : ℝ) ≤ (williamsonAtom m : ℝ) := by exact_mod_cast williamsonAtom_ge_four m
      push_cast; linarith
    dsimp only [tm]; rw [NNReal.coe_sub h4]; push_cast; rfl
  have htm_top : Tendsto tm atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    have hbase : Tendsto (fun m : ℕ ↦ (williamsonAtom m : ℝ) - 1 / 2) atTop atTop := by
      refine (tendsto_atTop_mono (f := fun m : ℕ ↦ (m : ℝ)) (fun m ↦ ?_)
        tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
      have h1 : m ≤ 2 ^ (m + 1) :=
        m.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos m.le_succ)
      have h2 : 2 ^ (m + 1) ≤ williamsonAtom m := by
        have hb := williamsonBase_ge_two_pow_succ m
        dsimp only [williamsonAtom]; nlinarith [Nat.one_le_pow (m + 1) 2 two_pos]
      exact_mod_cast h1.trans h2
    exact hbase.congr fun m ↦ (htm_coe m).symm
  have hdiv : Tendsto
      (fun m : ℕ ↦ μ.integratedRightTail (tm m : ℝ) *
        F.renewalMeasure.real (Set.Ioc (tm m) (tm m + 1))) atTop atTop := by
    let c₀ : ℝ := (1 / 2 : ℝ) * 2 ^ (-(3 / 4 : ℝ)) / (2 * (williamsonNorm : ℝ))
    have hc₀_pos : 0 < c₀ :=
      div_pos (by positivity) (mul_pos two_pos (NNReal.coe_pos.mpr williamsonNorm_pos))
    have hbase_top :
        Tendsto (fun m : ℕ ↦ c₀ * (williamsonBase m : ℝ) ^ (1 / 2 : ℝ)) atTop atTop := by
      have hb_top : Tendsto (fun m : ℕ ↦ (williamsonBase m : ℝ)) atTop atTop :=
        tendsto_atTop_mono (fun m ↦ by
          exact_mod_cast m.lt_two_pow_self.le.trans
            ((Nat.pow_le_pow_right two_pos m.le_succ).trans (williamsonBase_ge_two_pow_succ m)))
          tendsto_natCast_atTop_atTop
      exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hb_top).const_mul_atTop
        hc₀_pos
    refine tendsto_atTop_mono (fun m ↦ ?_) hbase_top
    have h4 : (4 : ℝ) ≤ (williamsonAtom m : ℝ) := by exact_mod_cast williamsonAtom_ge_four m
    have htm_ge_half : (williamsonAtom m : ℝ) / 2 ≤ (tm m : ℝ) := by rw [htm_coe m]; linarith
    have hm_bound : (1 / 2 : ℝ) * 2 ^ (-(3 / 4 : ℝ)) * (williamsonBase m : ℝ) ^ (3 / 2 : ℝ) ≤
        μ.integratedRightTail (tm m : ℝ) := by
      have hb_pos : (0 : ℝ) < williamsonBase m := Nat.cast_pos.mpr (williamsonBase_pos m)
      have hsq : (williamsonAtom m : ℝ) = (williamsonBase m : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; exact_mod_cast rfl
      have hpow_le : ((williamsonAtom m : ℝ) / 2) ^ (3 / 4 : ℝ) ≤ (tm m : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by linarith) htm_ge_half (by norm_num)
      have hpow_eq : ((williamsonAtom m : ℝ) / 2) ^ (3 / 4 : ℝ) =
          2 ^ (-(3 / 4 : ℝ)) * (williamsonBase m : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.div_rpow (by linarith) two_pos.le, hsq, ← Real.rpow_mul hb_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg two_pos.le]; norm_num; ring
      calc (1 / 2 : ℝ) * 2 ^ (-(3 / 4 : ℝ)) * (williamsonBase m : ℝ) ^ (3 / 2 : ℝ)
          = (1 / 2 : ℝ) * ((williamsonAtom m : ℝ) / 2) ^ (3 / 4 : ℝ) := by rw [hpow_eq]; ring
        _ ≤ (1 / 2 : ℝ) * (tm m : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ ≤ μ.integratedRightTail (tm m : ℝ) := hm_low (tm m : ℝ) (by linarith)
    have hmem_Ioc : (williamsonAtom m : ℝ≥0) ∈ Set.Ioc (tm m) (tm m + 1) := by
      rw [Set.mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe]
      push_cast; rw [htm_coe m]; exact ⟨by linarith, by linarith⟩
    have hfin_Ioc : F.renewalMeasure (Set.Ioc (tm m) (tm m + 1)) ≠ ∞ :=
      ne_top_of_le_ne_top (F.renewalMeasure_Iic_lt_top hF0 (tm m + 1)).ne
        (measure_mono Ioc_subset_Iic_self)
    have hU_ge_F : F {(williamsonAtom m : ℝ≥0)} ≤ F.renewalMeasure (Set.Ioc (tm m) (tm m + 1)) :=
      (F.le_renewalMeasure _).trans (measure_mono (Set.singleton_subset_iff.mpr hmem_Ioc))
    have hF_ge_atom : ((1 / 2 : ℝ≥0) : ℝ≥0∞) *
        ((williamsonWeight m / williamsonNorm : ℝ≥0) : ℝ≥0∞) ≤ F {(williamsonAtom m : ℝ≥0)} := by
      have h1 : ((williamsonWeight m / williamsonNorm : ℝ≥0) : ℝ≥0∞) ≤
          williamsonDiscreteMeasure {(williamsonAtom m : ℝ≥0)} := by
        simpa [williamsonDiscreteMeasure] using Measure.le_sum (fun j : ℕ ↦
          ((williamsonWeight j / williamsonNorm : ℝ≥0) : ℝ≥0∞) •
            Measure.dirac (williamsonAtom j : ℝ≥0)) m {(williamsonAtom m : ℝ≥0)}
      calc ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((williamsonWeight m / williamsonNorm : ℝ≥0) : ℝ≥0∞)
          ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * williamsonDiscreteMeasure {(williamsonAtom m : ℝ≥0)} :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ F {(williamsonAtom m : ℝ≥0)} := by
            simp only [F, williamsonSparseMixtureMeasure, _root_.add_apply, _root_.smul_apply,
              smul_eq_mul]; exact le_add_self
    have hU_real_ge : (williamsonBase m : ℝ)⁻¹ / (2 * (williamsonNorm : ℝ)) ≤
        F.renewalMeasure.real (Set.Ioc (tm m) (tm m + 1)) := by
      have hto := ENNReal.toReal_mono hfin_Ioc (hF_ge_atom.trans hU_ge_F)
      rw [← measureReal_def, ← ENNReal.coe_mul, ENNReal.coe_toReal] at hto
      refine (le_of_eq ?_).trans hto
      dsimp only [williamsonWeight]; push_cast; ring
    have hb_pos : (0 : ℝ) < williamsonBase m := Nat.cast_pos.mpr (williamsonBase_pos m)
    calc c₀ * (williamsonBase m : ℝ) ^ (1 / 2 : ℝ)
        = ((1 / 2 : ℝ) * 2 ^ (-(3 / 4 : ℝ)) * (williamsonBase m : ℝ) ^ (3 / 2 : ℝ)) *
            ((williamsonBase m : ℝ)⁻¹ / (2 * (williamsonNorm : ℝ))) := by
          dsimp only [c₀]
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hb_pos, Real.rpow_one]
          field_simp [hb_pos.ne', (NNReal.coe_pos.mpr williamsonNorm_pos).ne']
      _ ≤ μ.integratedRightTail (tm m : ℝ) * F.renewalMeasure.real (Set.Ioc (tm m) (tm m + 1)) :=
          mul_le_mul hm_bound hU_real_ge (by positivity)
            ((by positivity : 0 ≤ (1 / 2 : ℝ) * 2 ^ (-(3 / 4 : ℝ)) *
              (williamsonBase m : ℝ) ^ (3 / 2 : ℝ)).trans hm_bound)
  exact fun hlim ↦ not_tendsto_atTop_of_tendsto_nhds (hlim.comp htm_top) hdiv

end ProbabilityTheory
