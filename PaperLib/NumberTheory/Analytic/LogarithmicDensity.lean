module

public import PaperLib.Combinatorics.Additive.AbstractDensity
public import PaperLib.NumberTheory.LSeries.Cahen

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.LSeries.CoefficientGrowth

/-!
# Counting Functions and Lower/Upper Logarithmic Densities on `Set ℕ+`

This module develops the asymptotic theory of the strict prefix counting function
`PaperLib.PNat.countingFn`, the lower and upper logarithmic densities
`PaperLib.PNat.lowerLogDensity` and `PaperLib.PNat.upperLogDensity` on subsets `A : Set ℕ+`, their
asymptotic `O(q^τ)` / Dirichlet-abscissa / Cahen-formula characterizations, and complementary
density rigidity:

- **Prefix counting function (`PaperLib.PNat.countingFn`)**: $\mathcal{A}(n) = \#\{a \in
  \mathcal{A} : a < n\}$ on `Set ℕ+` (strict inequality convention matching Grekos and Sanford),
  bridges to `Dynamics.prefixCard` and `Dynamics.prefixCardIcc`, monotonicity, complement identity
  `countingFn A n + countingFn Aᶜ n = n - 1`, and divergence to $+\infty$ on infinite sets.
- **Logarithmic density ratios and lower/upper logarithmic densities**: guarded ratio
  `PaperLib.PNat.logDensityRatio` taking value `0` when $\mathcal{A}(q) = 0$ or $q < 2$,
  `PaperLib.PNat.lowerLogDensity` ($\underline{\varepsilon}(\mathcal{A}) = \liminf_{q \to \infty}
  \log \mathcal{A}(q) / \log q$), and `PaperLib.PNat.upperLogDensity`
  ($\overline{\varepsilon}(\mathcal{A}) = \limsup_{q \to \infty} \log \mathcal{A}(q) / \log q$),
  all lying in $[0, 1]$, monotone, vanishing on finite sets, and equal to $1$ on $\mathbb{N}^+$.
- **Asymptotic and Dirichlet-series identities**:
  `PaperLib.PNat.upperLogDensity_eq_sInf_isBigO` ($\overline{\varepsilon}(\mathcal{A}) =
  \inf\{\tau \ge 0 : \mathcal{A}(q) = O(q^\tau)\}$),
  `PaperLib.PNat.upperLogDensity_eq_sInf_summable` ($\overline{\varepsilon}(\mathcal{A}) =
  \inf\{\nu > 0 : \sum_{a \in \mathcal{A}} a^{-\nu} < \infty\}$), and exact identification of
  `PaperLib.PNat.upperLogDensity A` (in `EReal`) with
  $\max(0, \sigma_a(\mathbf{1}_{\mathcal{A}}))$, $\max(0, \sigma_c(\mathbf{1}_{\mathcal{A}}))$,
  and $\max(0, \alpha(\mathbf{1}_{\mathcal{A}}))$ (dropping `max 0` whenever $\mathcal{A}$ is
  infinite).
- **Complement non-simultaneity and witnesses**:
  `PaperLib.PNat.lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one` and
  `PaperLib.PNat.upperLogDensity_compl_eq_one_of_lowerLogDensity_lt_one`, plus evaluation on the
  lacunary power-of-two set (`0`).

## Main declarations

- `PaperLib.PNat.countingFn`, `PaperLib.PNat.countingFn_eq_prefixCard`,
  `PaperLib.PNat.countingFn_eq_prefixCardIcc`, `PaperLib.PNat.countingFn_add_countingFn_compl`,
  `PaperLib.PNat.tendsto_countingFn_atTop_of_infinite`: prefix counting function API on `Set ℕ+`.
- `PaperLib.PNat.logDensityRatio`, `PaperLib.PNat.lowerLogDensity`,
  `PaperLib.PNat.upperLogDensity`: guarded logarithmic counting ratios and lower/upper logarithmic
  densities.
- `PaperLib.PNat.lowerLogDensity_le_upperLogDensity`,
  `PaperLib.PNat.lowerLogDensity_eq_zero_of_finite`,
  `PaperLib.PNat.upperLogDensity_eq_zero_of_finite`, `PaperLib.PNat.lowerLogDensity_univ`,
  `PaperLib.PNat.upperLogDensity_univ`: basic density bounds, finite-set vanishing, and full-set
  normalization.
- `PaperLib.PNat.isBigO_rpow_of_upperLogDensity_lt`,
  `PaperLib.PNat.upperLogDensity_le_of_isBigO_rpow`,
  `PaperLib.PNat.le_lowerLogDensity_of_rpow_isBigO`,
  `PaperLib.PNat.upperLogDensity_eq_sInf_isBigO`,
  `PaperLib.PNat.upperLogDensity_eq_sInf_isBigO_of_nonempty`: polynomial-growth characterizations.
- `PaperLib.PNat.lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one`,
  `PaperLib.PNat.upperLogDensity_compl_eq_one_of_lowerLogDensity_lt_one`: complementary density
  rigidity.
- `PaperLib.PNat.pNatIndicator`, `PaperLib.PNat.LSeriesSummable_pNatIndicator_iff`,
  `PaperLib.PNat.max_zero_abscissaOfAbsConv_pNatIndicator`,
  `PaperLib.PNat.upperLogDensity_eq_sInf_summable`,
  `PaperLib.PNat.upperLogDensity_eq_abscissaOfConv_of_infinite`,
  `PaperLib.PNat.upperLogDensity_powersOfTwo`: Dirichlet-series and Cahen-abscissa bridges with
  witnesses.
-/

public section

open Asymptotics Complex Filter Finset Real Set
open scoped ComplexOrder Topology

namespace PaperLib.PNat

open _root_.PNat

/-! ### Prefix Counting Function `countingFn` -/

section CountingFn

/-- Strict prefix counting function $\mathcal{A}(n) := \#\{a \in \mathcal{A} : a < n\}$ for
a subset $\mathcal{A} \subseteq \mathbb{N}^+$ and bound $n \in \mathbb{N}$. -/
noncomputable def countingFn (A : Set ℕ+) (n : ℕ) : ℕ :=
  (A ∩ {v : ℕ+ | (v : ℕ) < n}).ncard

/-- Definitional unfolding of `PaperLib.PNat.countingFn`. -/
theorem countingFn_def (A : Set ℕ+) (n : ℕ) :
    countingFn A n = (A ∩ {v : ℕ+ | (v : ℕ) < n}).ncard := by
  rw [countingFn]

/-- Relation between `PaperLib.PNat.countingFn` and `Dynamics.prefixCard` via `PNat.val`. -/
theorem countingFn_eq_prefixCard (A : Set ℕ+) (n : ℕ) :
    countingFn A n = Dynamics.prefixCard ((PNat.val : ℕ+ → ℕ) '' A) n := by
  have himg : (PNat.val : ℕ+ → ℕ) '' (A ∩ {v : ℕ+ | (v : ℕ) < n}) =
      ((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Iio n := by
    ext m
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · rintro ⟨a, ⟨ha, han⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, han⟩
    · rintro ⟨⟨a, ha, rfl⟩, han⟩
      exact ⟨a, ⟨ha, han⟩, rfl⟩
  rw [countingFn_def, Dynamics.prefixCard_def, ← himg,
    Set.ncard_image_of_injective _ PNat.coe_injective]

/-- Relation between `PaperLib.PNat.countingFn A n` and `Dynamics.prefixCardIcc` at $n - 1$. -/
theorem countingFn_eq_prefixCardIcc (A : Set ℕ+) (n : ℕ) :
    countingFn A n = Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) (n - 1) := by
  have himg : (PNat.val : ℕ+ → ℕ) '' (A ∩ {v : ℕ+ | (v : ℕ) < n}) =
      ((PNat.val : ℕ+ → ℕ) '' A) ∩ Set.Icc 1 (n - 1) := by
    ext m
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨a, ⟨ha, han⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, a.pos, by omega⟩
    · rintro ⟨⟨a, ha, rfl⟩, _, hm⟩
      exact ⟨a, ⟨ha, by have := a.pos; omega⟩, rfl⟩
  rw [countingFn_def, Dynamics.prefixCardIcc_def, ← himg,
    Set.ncard_image_of_injective _ PNat.coe_injective]

/-- At bound $0$, `PaperLib.PNat.countingFn A 0 = 0`. -/
@[simp, grind =]
theorem countingFn_zero (A : Set ℕ+) : countingFn A 0 = 0 := by
  rw [countingFn_def]
  have hempty : A ∩ {v : ℕ+ | (v : ℕ) < 0} = ∅ := by
    ext v; simp
  rw [hempty, Set.ncard_empty]

/-- At bound $1$, `PaperLib.PNat.countingFn A 1 = 0` since every $v \in \mathbb{N}^+$ satisfies
$1 \le v$. -/
@[simp, grind =]
theorem countingFn_one (A : Set ℕ+) : countingFn A 1 = 0 := by
  rw [countingFn_def]
  have hempty : A ∩ {v : ℕ+ | (v : ℕ) < 1} = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _
    have := v.pos
    omega
  rw [hempty, Set.ncard_empty]

/-- The empty subset has counting function identically $0$. -/
@[simp, grind =]
theorem countingFn_empty (n : ℕ) : countingFn ∅ n = 0 := by
  rw [countingFn_def, Set.empty_inter, Set.ncard_empty]

/-- The full set $\mathbb{N}^+$ has counting function $n - 1$ below $n$. -/
@[simp]
theorem countingFn_univ (n : ℕ) : countingFn Set.univ n = n - 1 := by
  rw [countingFn_eq_prefixCardIcc]
  have himg : ((PNat.val : ℕ+ → ℕ) '' (Set.univ : Set ℕ+)) ∩ Set.Icc 1 (n - 1) =
      Set.Icc 1 (n - 1) := by
    ext m
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc,
      and_iff_right_iff_imp]
    rintro ⟨hm1, _⟩
    exact ⟨⟨m, hm1⟩, rfl⟩
  rw [Dynamics.prefixCardIcc_def, himg, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- The set `{v : ℕ+ | (v : ℕ) < n}` is finite. -/
theorem finite_setOf_val_lt (n : ℕ) : {v : ℕ+ | (v : ℕ) < n}.Finite := by
  have hsub : (PNat.val : ℕ+ → ℕ) '' {v : ℕ+ | (v : ℕ) < n} ⊆ Set.Iio n := by
    rintro m ⟨v, hv, rfl⟩
    exact hv
  exact ((Set.finite_Iio n).subset hsub).of_finite_image PNat.coe_injective.injOn

/-- Monotonicity of `PaperLib.PNat.countingFn` with respect to subset inclusion
$\mathcal{A} \subseteq \mathcal{B}$. -/
theorem countingFn_mono {A B : Set ℕ+} (hAB : A ⊆ B) (n : ℕ) :
    countingFn A n ≤ countingFn B n :=
  Set.ncard_le_ncard (Set.inter_subset_inter_left _ hAB)
    ((finite_setOf_val_lt n).subset Set.inter_subset_right)

/-- Monotonicity of `PaperLib.PNat.countingFn` with respect to the threshold $m \le n$. -/
theorem countingFn_mono_right (A : Set ℕ+) {m n : ℕ} (hmn : m ≤ n) :
    countingFn A m ≤ countingFn A n :=
  Set.ncard_le_ncard
    (Set.inter_subset_inter_right _ fun _ hv ↦ lt_of_lt_of_le hv hmn)
    ((finite_setOf_val_lt n).subset Set.inter_subset_right)

/-- Universal upper bound $\mathcal{A}(n) \le n - 1$. -/
theorem countingFn_le (A : Set ℕ+) (n : ℕ) : countingFn A n ≤ n - 1 := by
  calc countingFn A n ≤ countingFn Set.univ n := countingFn_mono (Set.subset_univ A) n
    _ = n - 1 := countingFn_univ n

/-- Upper bound $\mathcal{A}(n) \le \lvert \mathcal{A} \rvert$ for finite $\mathcal{A}$. -/
theorem countingFn_le_ncard {A : Set ℕ+} (hA : A.Finite) (n : ℕ) :
    countingFn A n ≤ A.ncard :=
  Set.ncard_le_ncard Set.inter_subset_left hA

/-- Partition identity $\mathcal{A}(n) + \mathcal{A}^c(n) = n - 1$ for every
$\mathcal{A} \subseteq \mathbb{N}^+$ and $n \in \mathbb{N}$. -/
theorem countingFn_add_countingFn_compl (A : Set ℕ+) (n : ℕ) :
    countingFn A n + countingFn Aᶜ n = n - 1 := by
  let S : Set ℕ+ := {v : ℕ+ | (v : ℕ) < n}
  have hS_fin : S.Finite := finite_setOf_val_lt n
  have hunion : (A ∩ S) ∪ (Aᶜ ∩ S) = Set.univ ∩ S := by
    ext v
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_univ, true_and]
    tauto
  have hinter : (A ∩ S) ∩ (Aᶜ ∩ S) = ∅ := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    tauto
  have hcard := Set.ncard_union_add_ncard_inter (A ∩ S) (Aᶜ ∩ S)
    (hS_fin.subset Set.inter_subset_right) (hS_fin.subset Set.inter_subset_right)
  rw [hunion, hinter, Set.ncard_empty, add_zero] at hcard
  change countingFn Set.univ n = countingFn A n + countingFn Aᶜ n at hcard
  rw [← hcard, countingFn_univ]

/-- Positivity characterization $\mathcal{A}(n) > 0 \iff \exists a \in \mathcal{A}, a < n$. -/
theorem countingFn_pos_iff_exists_lt {A : Set ℕ+} {n : ℕ} :
    0 < countingFn A n ↔ ∃ a ∈ A, (a : ℕ) < n := by
  rw [countingFn_def, Set.ncard_pos ((finite_setOf_val_lt n).subset Set.inter_subset_right)]
  rfl

/-- For nonempty $\mathcal{A} \subseteq \mathbb{N}^+$, $\mathcal{A}(n) \ge 1$ eventually as
$n \to \infty$. -/
theorem eventually_countingFn_pos {A : Set ℕ+} (hA : A.Nonempty) :
    ∀ᶠ n : ℕ in atTop, 0 < countingFn A n := by
  obtain ⟨a, ha⟩ := hA
  filter_upwards [eventually_ge_atTop ((a : ℕ) + 1)] with n hn
  exact countingFn_pos_iff_exists_lt.mpr ⟨a, ha, by omega⟩

/-- For any finite $\mathcal{A} \subseteq \mathbb{N}^+$, $\mathcal{A}(n)$ stabilizes to
$\lvert \mathcal{A} \rvert$ for large $n$. -/
theorem eventually_countingFn_eq_ncard {A : Set ℕ+} (hA : A.Finite) :
    ∀ᶠ n : ℕ in atTop, countingFn A n = A.ncard := by
  classical
  let F : Finset ℕ+ := hA.toFinset
  let M : ℕ := F.sup PNat.val + 1
  filter_upwards [eventually_ge_atTop M] with n hn
  have hsub : A ∩ {v : ℕ+ | (v : ℕ) < n} = A := by
    refine Set.inter_eq_left.mpr fun a ha ↦ ?_
    have haF : a ∈ F := (Set.Finite.mem_toFinset hA).mpr ha
    have hle : (a : ℕ) ≤ F.sup PNat.val := Finset.le_sup haF
    change (a : ℕ) < n
    omega
  rw [countingFn_def, hsub]

/-- Subadditivity of `PaperLib.PNat.countingFn`: $(\mathcal{A} \cup \mathcal{B})(n) \le
\mathcal{A}(n) + \mathcal{B}(n)$. -/
theorem countingFn_union_le (A B : Set ℕ+) (n : ℕ) :
    countingFn (A ∪ B) n ≤ countingFn A n + countingFn B n := by
  rw [countingFn_def, countingFn_def, countingFn_def, Set.union_inter_distrib_right]
  exact Set.ncard_union_le _ _

/-- For an infinite subset $\mathcal{A} \subseteq \mathbb{N}^+$, $\mathcal{A}(n) \to \infty$ as
$n \to \infty$. -/
theorem tendsto_countingFn_atTop_of_infinite {A : Set ℕ+} (hA : A.Infinite) :
    Tendsto (countingFn A) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun M ↦ ?_
  obtain ⟨F, hFA, hFcard⟩ := hA.exists_subset_card_eq M
  refine ⟨F.sup PNat.val + 1, fun n hn ↦ ?_⟩
  have hsub : (F : Set ℕ+) ⊆ A ∩ {v : ℕ+ | (v : ℕ) < n} := fun a ha ↦
    ⟨hFA ha, by have hle := Finset.le_sup (f := PNat.val) ha; change (a : ℕ) < n; omega⟩
  have hle : (F : Set ℕ+).ncard ≤ countingFn A n :=
    Set.ncard_le_ncard hsub ((finite_setOf_val_lt n).subset Set.inter_subset_right)
  rwa [Set.ncard_coe_finset, hFcard] at hle

/-- Every subset $\mathcal{A} \subseteq \mathbb{N}^+$ satisfies $\mathcal{A}(q) = O(q^1)$ as
$q \to \infty$. -/
theorem isBigO_countingFn_id (A : Set ℕ+) :
    (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ (1 : ℝ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.rpow_one, one_mul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hle : countingFn A q ≤ q := (countingFn_le A q).trans (Nat.sub_le q 1)
  exact_mod_cast hle

end CountingFn

/-! ### Logarithmic Density Ratio, Lower and Upper Logarithmic Densities -/

section LogarithmicDensityDefs

/-- Guarded logarithmic counting ratio $\log \mathcal{A}(q) / \log q$ taking value $0$ when
$\mathcal{A}(q) = 0$ or $q < 2$ (avoiding $\log 0 = 0$ and division by $\log 1 = 0$). -/
noncomputable def logDensityRatio (A : Set ℕ+) (q : ℕ) : ℝ :=
  if countingFn A q = 0 ∨ q < 2 then 0 else Real.log (countingFn A q) / Real.log q

/-- Definitional unfolding of `PaperLib.PNat.logDensityRatio`. -/
theorem logDensityRatio_def (A : Set ℕ+) (q : ℕ) :
    logDensityRatio A q =
      if countingFn A q = 0 ∨ q < 2 then 0 else Real.log (countingFn A q) / Real.log q := by
  rw [logDensityRatio]

/-- Guard evaluation when $\mathcal{A}(q) = 0$. -/
@[simp, grind =]
theorem logDensityRatio_of_countingFn_eq_zero {A : Set ℕ+} {q : ℕ} (h : countingFn A q = 0) :
    logDensityRatio A q = 0 := by
  simp [logDensityRatio_def, h]

/-- Guard evaluation when $q < 2$. -/
@[simp, grind =]
theorem logDensityRatio_of_lt_two (A : Set ℕ+) {q : ℕ} (hq : q < 2) :
    logDensityRatio A q = 0 := by
  simp [logDensityRatio_def, hq]

/-- Evaluation on $q \ge 2$ when $\mathcal{A}(q) > 0$. -/
@[simp, grind =]
theorem logDensityRatio_of_pos {A : Set ℕ+} {q : ℕ} (hpos : 0 < countingFn A q) (hq : 2 ≤ q) :
    logDensityRatio A q = Real.log (countingFn A q) / Real.log q := by
  rw [logDensityRatio_def, ite_eq_right_iff]
  rintro (h | h)
  · omega
  · omega

/-- The empty subset has logarithmic density ratio identically $0$. -/
theorem logDensityRatio_empty (q : ℕ) : logDensityRatio ∅ q = 0 :=
  logDensityRatio_of_countingFn_eq_zero (countingFn_empty q)

/-- Nonnegativity of `PaperLib.PNat.logDensityRatio` for every $\mathcal{A}$ and $q$. -/
theorem logDensityRatio_nonneg (A : Set ℕ+) (q : ℕ) : 0 ≤ logDensityRatio A q := by
  by_cases h : countingFn A q = 0 ∨ q < 2
  · rcases h with h0 | hq
    · simp [h0]
    · simp [hq]
  · push Not at h
    rw [logDensityRatio_of_pos (Nat.pos_of_ne_zero h.1) h.2]
    refine div_nonneg (Real.log_nonneg ?_) (Real.log_pos ?_).le
    · exact_mod_cast Nat.pos_of_ne_zero h.1
    · exact_mod_cast (by omega : 1 < q)

/-- Universal upper bound `PaperLib.PNat.logDensityRatio A q ≤ 1` for every $\mathcal{A}$ and
$q$. -/
theorem logDensityRatio_le_one (A : Set ℕ+) (q : ℕ) : logDensityRatio A q ≤ 1 := by
  by_cases h : countingFn A q = 0 ∨ q < 2
  · rcases h with h0 | hq
    · simp [h0]
    · simp [hq]
  · push Not at h
    rw [logDensityRatio_of_pos (Nat.pos_of_ne_zero h.1) h.2]
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    rw [div_le_one hlogq]
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h.1) ?_
    have hle : countingFn A q ≤ q := (countingFn_le A q).trans (Nat.sub_le q 1)
    exact_mod_cast hle

/-- Monotonicity of `PaperLib.PNat.logDensityRatio` under set inclusion. -/
theorem logDensityRatio_mono {A B : Set ℕ+} (hAB : A ⊆ B) (q : ℕ) :
    logDensityRatio A q ≤ logDensityRatio B q := by
  by_cases h : countingFn A q = 0 ∨ q < 2
  · rcases h with h0 | hq
    · rw [logDensityRatio_of_countingFn_eq_zero h0]
      exact logDensityRatio_nonneg B q
    · rw [logDensityRatio_of_lt_two A hq, logDensityRatio_of_lt_two B hq]
  · push Not at h
    have hApos : 0 < countingFn A q := Nat.pos_of_ne_zero h.1
    have hBpos : 0 < countingFn B q := lt_of_lt_of_le hApos (countingFn_mono hAB q)
    rw [logDensityRatio_of_pos hApos h.2, logDensityRatio_of_pos hBpos h.2]
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    refine div_le_div_of_nonneg_right (Real.log_le_log ?_ ?_) hlogq.le
    · exact_mod_cast hApos
    · exact_mod_cast countingFn_mono hAB q

/-- Bounded-above guard for `Filter.limsup` of `logDensityRatio A`. -/
theorem isBoundedUnder_le_logDensityRatio (A : Set ℕ+) :
    IsBoundedUnder (· ≤ ·) atTop (logDensityRatio A) :=
  isBoundedUnder_of ⟨1, logDensityRatio_le_one A⟩

/-- Cobounded-above guard for `Filter.limsup` of `logDensityRatio A`. -/
theorem isCoboundedUnder_le_logDensityRatio (A : Set ℕ+) :
    IsCoboundedUnder (· ≤ ·) atTop (logDensityRatio A) :=
  isCoboundedUnder_le_of_le atTop (logDensityRatio_nonneg A)

/-- Bounded-below guard for `Filter.liminf` of `logDensityRatio A`. -/
theorem isBoundedUnder_ge_logDensityRatio (A : Set ℕ+) :
    IsBoundedUnder (· ≥ ·) atTop (logDensityRatio A) :=
  isBoundedUnder_of ⟨0, logDensityRatio_nonneg A⟩

/-- Cobounded-below guard for `Filter.liminf` of `logDensityRatio A`. -/
theorem isCoboundedUnder_ge_logDensityRatio (A : Set ℕ+) :
    IsCoboundedUnder (· ≥ ·) atTop (logDensityRatio A) :=
  isCoboundedUnder_ge_of_le atTop (logDensityRatio_le_one A)

/-- Lower logarithmic density $\underline{\varepsilon}(\mathcal{A}) :=
\liminf_{q \to \infty} \frac{\log \mathcal{A}(q)}{\log q}$ of $\mathcal{A} \subseteq
\mathbb{N}^+$. -/
noncomputable def lowerLogDensity (A : Set ℕ+) : ℝ :=
  Filter.liminf (logDensityRatio A) atTop

/-- Definitional unfolding of `PaperLib.PNat.lowerLogDensity`. -/
theorem lowerLogDensity_def (A : Set ℕ+) :
    lowerLogDensity A = Filter.liminf (logDensityRatio A) atTop := by
  rw [lowerLogDensity]

/-- Upper logarithmic density $\overline{\varepsilon}(\mathcal{A}) :=
\limsup_{q \to \infty} \frac{\log \mathcal{A}(q)}{\log q}$ of $\mathcal{A} \subseteq
\mathbb{N}^+$. -/
noncomputable def upperLogDensity (A : Set ℕ+) : ℝ :=
  Filter.limsup (logDensityRatio A) atTop

/-- Definitional unfolding of `PaperLib.PNat.upperLogDensity`. -/
theorem upperLogDensity_def (A : Set ℕ+) :
    upperLogDensity A = Filter.limsup (logDensityRatio A) atTop := by
  rw [upperLogDensity]

/-- Nonnegativity of `PaperLib.PNat.lowerLogDensity`. -/
theorem lowerLogDensity_nonneg (A : Set ℕ+) : 0 ≤ lowerLogDensity A :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_logDensityRatio A)
    (Eventually.of_forall (logDensityRatio_nonneg A))

/-- Universal upper bound `PaperLib.PNat.lowerLogDensity A ≤ 1`. -/
theorem lowerLogDensity_le_one (A : Set ℕ+) : lowerLogDensity A ≤ 1 :=
  Filter.liminf_le_of_frequently_le (Frequently.of_forall (logDensityRatio_le_one A))
    (isBoundedUnder_ge_logDensityRatio A)

/-- Nonnegativity of `PaperLib.PNat.upperLogDensity`. -/
theorem upperLogDensity_nonneg (A : Set ℕ+) : 0 ≤ upperLogDensity A :=
  Filter.le_limsup_of_frequently_le (Frequently.of_forall (logDensityRatio_nonneg A))
    (isBoundedUnder_le_logDensityRatio A)

/-- Universal upper bound `PaperLib.PNat.upperLogDensity A ≤ 1`. -/
theorem upperLogDensity_le_one (A : Set ℕ+) : upperLogDensity A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_logDensityRatio A)
    (Eventually.of_forall (logDensityRatio_le_one A))

/-- Ordering between lower and upper logarithmic densities:
$\underline{\varepsilon}(\mathcal{A}) \le \overline{\varepsilon}(\mathcal{A})$. -/
theorem lowerLogDensity_le_upperLogDensity (A : Set ℕ+) :
    lowerLogDensity A ≤ upperLogDensity A :=
  Filter.liminf_le_limsup (isBoundedUnder_le_logDensityRatio A)
    (isBoundedUnder_ge_logDensityRatio A)

/-- Monotonicity of `PaperLib.PNat.lowerLogDensity` under set inclusion. -/
theorem lowerLogDensity_mono {A B : Set ℕ+} (hAB : A ⊆ B) :
    lowerLogDensity A ≤ lowerLogDensity B :=
  Filter.liminf_le_liminf (Eventually.of_forall (logDensityRatio_mono hAB))
    (isBoundedUnder_ge_logDensityRatio A) (isCoboundedUnder_ge_logDensityRatio B)

/-- Monotonicity of `PaperLib.PNat.upperLogDensity` under set inclusion. -/
theorem upperLogDensity_mono {A B : Set ℕ+} (hAB : A ⊆ B) :
    upperLogDensity A ≤ upperLogDensity B :=
  Filter.limsup_le_limsup (Eventually.of_forall (logDensityRatio_mono hAB))
    (isCoboundedUnder_le_logDensityRatio A) (isBoundedUnder_le_logDensityRatio B)

/-- The empty subset has lower logarithmic density $0$. -/
@[simp]
theorem lowerLogDensity_empty : lowerLogDensity ∅ = 0 := by
  have h0 : logDensityRatio ∅ = fun _ ↦ 0 := funext logDensityRatio_empty
  rw [lowerLogDensity_def, h0]
  exact tendsto_const_nhds.liminf_eq

/-- The empty subset has upper logarithmic density $0$. -/
@[simp]
theorem upperLogDensity_empty : upperLogDensity ∅ = 0 := by
  have h0 : logDensityRatio ∅ = fun _ ↦ 0 := funext logDensityRatio_empty
  rw [upperLogDensity_def, h0]
  exact tendsto_const_nhds.limsup_eq

/-- Every finite subset $\mathcal{A} \subseteq \mathbb{N}^+$ satisfies
$\overline{\varepsilon}(\mathcal{A}) = 0$. -/
theorem upperLogDensity_eq_zero_of_finite {A : Set ℕ+} (hA : A.Finite) :
    upperLogDensity A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact upperLogDensity_empty
  · have hlim : Tendsto (logDensityRatio A) atTop (𝓝 0) := by
      have hpos : 0 < A.ncard := (Set.ncard_pos hA).mpr hne
      have hev : ∀ᶠ q : ℕ in atTop,
          logDensityRatio A q = Real.log (A.ncard : ℝ) / Real.log q := by
        filter_upwards [eventually_countingFn_eq_ncard hA, eventually_ge_atTop 2] with q hq hq2
        rw [logDensityRatio_of_pos (hq.symm ▸ hpos) hq2, hq]
      have hlog : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun q : ℕ ↦ Real.log (A.ncard : ℝ) / Real.log q) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlog
      exact hdiv.congr' (hev.mono fun _ h ↦ h.symm)
    exact hlim.limsup_eq

/-- Every finite subset $\mathcal{A} \subseteq \mathbb{N}^+$ satisfies
$\underline{\varepsilon}(\mathcal{A}) = 0$. -/
theorem lowerLogDensity_eq_zero_of_finite {A : Set ℕ+} (hA : A.Finite) :
    lowerLogDensity A = 0 :=
  le_antisymm
    ((lowerLogDensity_le_upperLogDensity A).trans_eq (upperLogDensity_eq_zero_of_finite hA))
    (lowerLogDensity_nonneg A)

/-- The full set $\mathbb{N}^+$ has lower logarithmic density $1$. -/
@[simp]
theorem lowerLogDensity_univ : lowerLogDensity Set.univ = 1 := by
  have hlim : Tendsto (logDensityRatio Set.univ) atTop (𝓝 1) := by
    have hlog : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hhalf_ratio : ∀ᶠ q : ℕ in atTop,
        1 + Real.log (1 / 2 : ℝ) / Real.log q ≤ logDensityRatio Set.univ q ∧
          logDensityRatio Set.univ q ≤ 1 := by
      filter_upwards [eventually_ge_atTop 2] with q hq
      have hpos : 0 < countingFn Set.univ q := by rw [countingFn_univ]; omega
      refine ⟨?_, logDensityRatio_le_one Set.univ q⟩
      rw [logDensityRatio_of_pos hpos hq, countingFn_univ]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
      have hhalf : (1 / 2 : ℝ) * (q : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        linarith
      have hlog_ge : Real.log (1 / 2 : ℝ) + Real.log (q : ℝ) ≤ Real.log ((q - 1 : ℕ) : ℝ) := by
        rw [← Real.log_mul (by norm_num) hq_pos.ne']
        exact Real.log_le_log (by positivity) hhalf
      rw [one_add_div hlogq.ne', add_comm (Real.log (q : ℝ))]
      exact div_le_div_of_nonneg_right hlog_ge hlogq.le
    have hlow : Tendsto (fun q : ℕ ↦ 1 + Real.log (1 / 2 : ℝ) / Real.log q) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      (hhalf_ratio.mono fun _ h ↦ h.1) (hhalf_ratio.mono fun _ h ↦ h.2)
  exact hlim.liminf_eq

/-- The full set $\mathbb{N}^+$ has upper logarithmic density $1$. -/
@[simp]
theorem upperLogDensity_univ : upperLogDensity Set.univ = 1 :=
  le_antisymm (upperLogDensity_le_one Set.univ)
    (lowerLogDensity_univ ▸ lowerLogDensity_le_upperLogDensity Set.univ)

end LogarithmicDensityDefs

/-! ### Polynomial Growth and Infimum Characterizations -/

section BigOCharacterizations

/-- If $\overline{\varepsilon}(\mathcal{A}) < \tau$, then $\mathcal{A}(q) = O(q^\tau)$ as
$q \to \infty$. -/
theorem isBigO_rpow_of_upperLogDensity_lt {A : Set ℕ+} {τ : ℝ} (hτ : upperLogDensity A < τ) :
    (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ := by
  have hτ_pos : 0 < τ := (upperLogDensity_nonneg A).trans_lt hτ
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt hτ (isBoundedUnder_le_logDensityRatio A),
    eventually_ge_atTop 2] with q hlt hq2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le τ)]
  rcases Nat.eq_zero_or_pos (countingFn A q) with hc0 | hcpos
  · simp [hc0, Real.rpow_nonneg hq_pos.le τ]
  · rw [logDensityRatio_of_pos hcpos hq2] at hlt
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    have hlog_lt : Real.log (countingFn A q : ℝ) < Real.log ((q : ℝ) ^ τ) := by
      rw [Real.log_rpow hq_pos]
      exact (div_lt_iff₀ hlogq).mp hlt
    exact ((Real.log_lt_log_iff (by exact_mod_cast hcpos)
      (Real.rpow_pos_of_pos hq_pos τ)).mp hlog_lt).le

/-- If $\tau \ge 0$ and $\mathcal{A}(q) = O(q^\tau)$, then
$\overline{\varepsilon}(\mathcal{A}) \le \tau$. -/
theorem upperLogDensity_le_of_isBigO_rpow {A : Set ℕ+} {τ : ℝ} (hτ : 0 ≤ τ)
    (hO : (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ) :
    upperLogDensity A ≤ τ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨C, _, hC⟩ := hO.exists_pos
  have hgrow : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  rw [upperLogDensity_def]
  refine Filter.limsup_le_of_le (isCoboundedUnder_le_logDensityRatio A) ?_
  filter_upwards [hC.bound, tendsto_atTop.mp hgrow C, eventually_ge_atTop 2] with q hqC hqε hq2
  rcases Nat.eq_zero_or_pos (countingFn A q) with hc0 | hcpos
  · rw [logDensityRatio_of_countingFn_eq_zero hc0]
    linarith
  · rw [logDensityRatio_of_pos hcpos hq2]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le τ)] at hqC
    have hpow_le : (countingFn A q : ℝ) ≤ (q : ℝ) ^ (τ + ε) := by
      calc (countingFn A q : ℝ) ≤ C * (q : ℝ) ^ τ := hqC
        _ ≤ (q : ℝ) ^ ε * (q : ℝ) ^ τ :=
            mul_le_mul_of_nonneg_right hqε (Real.rpow_nonneg hq_pos.le τ)
        _ = (q : ℝ) ^ (τ + ε) := by rw [← Real.rpow_add hq_pos, add_comm]
    have hlog_le : Real.log (countingFn A q : ℝ) ≤ (τ + ε) * Real.log (q : ℝ) := by
      rw [← Real.log_rpow hq_pos]
      exact Real.log_le_log (by exact_mod_cast hcpos) hpow_le
    exact (div_le_iff₀ hlogq).mpr hlog_le

/-- If $q^\tau = O(\mathcal{A}(q))$ as $q \to \infty$, then
$\tau \le \underline{\varepsilon}(\mathcal{A})$. -/
theorem le_lowerLogDensity_of_rpow_isBigO {A : Set ℕ+} {τ : ℝ}
    (hO : (fun q : ℕ ↦ (q : ℝ) ^ τ) =O[atTop] fun q : ℕ ↦ (countingFn A q : ℝ)) :
    τ ≤ lowerLogDensity A := by
  rcases le_or_gt τ 0 with hτ0 | hτ_pos
  · exact hτ0.trans (lowerLogDensity_nonneg A)
  · obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
    have hgrow : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ τ) atTop atTop :=
      (tendsto_rpow_atTop hτ_pos).comp tendsto_natCast_atTop_atTop
    have hev_err : Tendsto (fun q : ℕ ↦ τ - Real.log C / Real.log (q : ℝ)) atTop (𝓝 τ) := by
      have hlog : Tendsto (fun q : ℕ ↦ Real.log (q : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog)
    have hev_le : ∀ᶠ q : ℕ in atTop,
        τ - Real.log C / Real.log (q : ℝ) ≤ logDensityRatio A q := by
      filter_upwards [hC.bound, tendsto_atTop.mp hgrow C, eventually_ge_atTop 2]
        with q hqC hqbig hq2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le τ),
        Real.norm_of_nonneg (Nat.cast_nonneg _)] at hqC
      have hc_real_pos : (0 : ℝ) < (countingFn A q : ℝ) := by nlinarith
      have hcpos : 0 < countingFn A q := by exact_mod_cast hc_real_pos
      rw [logDensityRatio_of_pos hcpos hq2]
      have hdiv_le : (q : ℝ) ^ τ / C ≤ (countingFn A q : ℝ) := (div_le_iff₀ hCpos).mpr (by linarith)
      have hlog_le : τ * Real.log (q : ℝ) - Real.log C ≤ Real.log (countingFn A q : ℝ) := by
        rw [← Real.log_rpow hq_pos, ← Real.log_div (Real.rpow_pos_of_pos hq_pos τ).ne' hCpos.ne']
        exact Real.log_le_log (div_pos (Real.rpow_pos_of_pos hq_pos τ) hCpos) hdiv_le
      rw [le_div_iff₀ hlogq, sub_mul, div_mul_cancel₀ _ hlogq.ne']
      exact hlog_le
    rw [lowerLogDensity_def, ← hev_err.liminf_eq]
    exact Filter.liminf_le_liminf hev_le hev_err.isBoundedUnder_ge
      (isCoboundedUnder_ge_logDensityRatio A)

/-- Characterization of upper logarithmic density as the infimum growth exponent:
$\overline{\varepsilon}(\mathcal{A}) = \inf\{\tau \ge 0 : \mathcal{A}(q) = O(q^\tau)\}$. -/
theorem upperLogDensity_eq_sInf_isBigO (A : Set ℕ+) :
    upperLogDensity A =
      sInf {τ : ℝ | 0 ≤ τ ∧
        (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ} := by
  let S : Set ℝ :=
    {τ : ℝ | 0 ≤ τ ∧ (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ}
  have hSne : S.Nonempty := ⟨1, zero_le_one, isBigO_countingFn_id A⟩
  have hSbd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hSne fun τ hτ ↦ ?_
    exact upperLogDensity_le_of_isBigO_rpow hτ.1 hτ.2
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : upperLogDensity A < upperLogDensity A + ε := lt_add_of_pos_right _ hε
    have hmem : upperLogDensity A + ε ∈ S :=
      ⟨by linarith [upperLogDensity_nonneg A], isBigO_rpow_of_upperLogDensity_lt hlt⟩
    exact csInf_le hSbd hmem

/-- For a nonempty subset $\mathcal{A} \subseteq \mathbb{N}^+$, no negative exponent can satisfy
$\mathcal{A}(q) = O(q^\tau)$, so $\overline{\varepsilon}(\mathcal{A}) =
\inf\{\tau \in \mathbb{R} : \mathcal{A}(q) = O(q^\tau)\}$. -/
theorem upperLogDensity_eq_sInf_isBigO_of_nonempty {A : Set ℕ+} (hA : A.Nonempty) :
    upperLogDensity A =
      sInf {τ : ℝ | (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ} := by
  have heq :
      {τ : ℝ | 0 ≤ τ ∧ (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ} =
        {τ : ℝ | (fun q : ℕ ↦ (countingFn A q : ℝ)) =O[atTop] fun q : ℕ ↦ (q : ℝ) ^ τ} := by
    ext τ
    simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hO
    by_contra! hτ
    obtain ⟨C, _, hC⟩ := hO.exists_pos
    have hzero : Tendsto (fun q : ℕ ↦ C * (q : ℝ) ^ τ) atTop (𝓝 0) := by
      have hpow : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ τ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, neg_neg] using
          (tendsto_rpow_neg_atTop (neg_pos.mpr hτ)).comp tendsto_natCast_atTop_atTop
      simpa only [mul_zero] using hpow.const_mul C
    obtain ⟨q, hcpos, hqsmall⟩ :=
      ((eventually_countingFn_pos hA).and
        (hC.bound.and (hzero.eventually (gt_mem_nhds one_pos)))).exists
    have hq_nonneg : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
    have hc1 : (1 : ℝ) ≤ (countingFn A q : ℝ) := by exact_mod_cast hcpos
    have hbound := hqsmall.1
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hq_nonneg τ)]
      at hbound
    linarith [hqsmall.2]
  rw [upperLogDensity_eq_sInf_isBigO A, heq]

end BigOCharacterizations

/-! ### Complement Non-Simultaneity Rigidity -/

section ComplementRigidity

/-- If the complement $\mathcal{A}^c$ has upper logarithmic density strictly below $1$, then
$\mathcal{A}(q) = q - 1 - o(q)$ and hence $\underline{\varepsilon}(\mathcal{A}) = 1$. -/
theorem lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one {A : Set ℕ+}
    (h : upperLogDensity Aᶜ < 1) : lowerLogDensity A = 1 := by
  refine le_antisymm (lowerLogDensity_le_one A) ?_
  obtain ⟨u, hu_gt, hu_lt⟩ := exists_between h
  have hO := isBigO_rpow_of_upperLogDensity_lt hu_gt
  obtain ⟨C, _, hC⟩ := hO.exists_pos
  have hu_pos : 0 < u := (upperLogDensity_nonneg Aᶜ).trans_lt hu_gt
  have hdiff_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have hsub_lim : Tendsto (fun q : ℕ ↦ (countingFn Aᶜ q : ℝ) / (q : ℝ)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ q : ℕ in atTop,
        0 ≤ (countingFn Aᶜ q : ℝ) / (q : ℝ) ∧
          (countingFn Aᶜ q : ℝ) / (q : ℝ) ≤ C * (q : ℝ) ^ (-(1 - u)) := by
      filter_upwards [hC.bound, eventually_ge_atTop 1] with q hqC hq1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le u)] at hqC
      refine ⟨by positivity, ?_⟩
      calc (countingFn Aᶜ q : ℝ) / (q : ℝ)
          ≤ (C * (q : ℝ) ^ u) / (q : ℝ) := div_le_div_of_nonneg_right hqC hq_pos.le
        _ = C * ((q : ℝ) ^ u * (q : ℝ) ^ (-1 : ℝ)) := by
            rw [div_eq_mul_inv, Real.rpow_neg_one]; ring
        _ = C * (q : ℝ) ^ (-(1 - u)) := by
            rw [← Real.rpow_add hq_pos]; congr 2; ring
    have hrhs : Tendsto (fun q : ℕ ↦ C * (q : ℝ) ^ (-(1 - u))) atTop (𝓝 0) := by
      have hp := (tendsto_rpow_neg_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, mul_zero] using hp.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (hbound.mono fun _ h1 ↦ h1.1) (hbound.mono fun _ h1 ↦ h1.2)
  have hq_rpow : (fun q : ℕ ↦ (q : ℝ) ^ (1 : ℝ)) =O[atTop] fun q : ℕ ↦ (countingFn A q : ℝ) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hsub_lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_ge_atTop 4] with q hsmall hq4
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le 1), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hsplit : (countingFn A q : ℝ) + (countingFn Aᶜ q : ℝ) = (q : ℝ) - 1 := by
      have hN := countingFn_add_countingFn_compl A q
      have hcast := congrArg (Nat.cast (R := ℝ)) hN
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hcast
      exact hcast
    have hc_le : (countingFn Aᶜ q : ℝ) < (1 / 4 : ℝ) * (q : ℝ) := (div_lt_iff₀ hq_pos).mp hsmall
    have hq4_real : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    linarith
  simpa using le_lowerLogDensity_of_rpow_isBigO hq_rpow

/-- Contrapositive form: if $\underline{\varepsilon}(\mathcal{A}) < 1$, then
$\overline{\varepsilon}(\mathcal{A}^c) = 1$. Thus the lower/upper logarithmic bounds cannot be
simultaneously nontrivial. -/
theorem upperLogDensity_compl_eq_one_of_lowerLogDensity_lt_one {A : Set ℕ+}
    (h : lowerLogDensity A < 1) : upperLogDensity Aᶜ = 1 := by
  refine le_antisymm (upperLogDensity_le_one Aᶜ) ?_
  by_contra! hlt
  exact h.ne (lowerLogDensity_eq_one_of_upperLogDensity_compl_lt_one hlt)

end ComplementRigidity

/-! ### Dirichlet Series Abscissa and Cahen Formula Bridges -/

section DirichletSeriesBridge

/-- Characteristic indicator sequence `ℕ → ℂ` of a subset `A : Set ℕ+`, vanishing at `0` and
taking value `1` at `(a : ℕ)` for `a ∈ A`. -/
noncomputable def pNatIndicator (A : Set ℕ+) (n : ℕ) : ℂ :=
  Set.indicator ((PNat.val : ℕ+ → ℕ) '' A) (fun _ ↦ (1 : ℂ)) n

/-- Definitional unfolding of `PaperLib.PNat.pNatIndicator`. -/
theorem pNatIndicator_def (A : Set ℕ+) (n : ℕ) :
    pNatIndicator A n = Set.indicator ((PNat.val : ℕ+ → ℕ) '' A) (fun _ ↦ (1 : ℂ)) n := by
  rw [pNatIndicator]

/-- At `n = 0`, `PaperLib.PNat.pNatIndicator A 0 = 0`. -/
@[simp]
theorem pNatIndicator_zero (A : Set ℕ+) : pNatIndicator A 0 = 0 := by
  rw [pNatIndicator_def, Set.indicator_of_notMem]
  rintro ⟨a, _, ha⟩
  exact a.pos.ne' ha

/-- For every `n`, the norm of `PaperLib.PNat.pNatIndicator A n` is `1` on `PNat.val '' A` and `0`
otherwise. -/
theorem norm_pNatIndicator (A : Set ℕ+) (n : ℕ) :
    ‖pNatIndicator A n‖ = Set.indicator ((PNat.val : ℕ+ → ℕ) '' A) (fun _ ↦ (1 : ℝ)) n := by
  classical
  rw [pNatIndicator_def, Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Under complex ordering, every value of `PaperLib.PNat.pNatIndicator` is nonnegative. -/
theorem pNatIndicator_nonneg (A : Set ℕ+) (n : ℕ) : 0 ≤ pNatIndicator A n := by
  classical
  rw [pNatIndicator_def, Set.indicator_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Partial sum identity $\sum_{k=1}^n \lVert \mathbf{1}_{\mathcal{A}}(k) \rVert =
\mathcal{A}(n + 1)$. -/
theorem sum_Icc_norm_pNatIndicator (A : Set ℕ+) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ‖pNatIndicator A k‖ = (countingFn A (n + 1) : ℝ) := by
  classical
  have hsum : ∑ k ∈ Finset.Icc 1 n, ‖pNatIndicator A k‖ =
      (((Finset.Icc 1 n).filter fun k ↦ k ∈ (PNat.val : ℕ+ → ℕ) '' A).card : ℝ) := by
    simp_rw [norm_pNatIndicator, Set.indicator_apply, Finset.sum_boole]
  have hcard : ((Finset.Icc 1 n).filter fun k ↦ k ∈ (PNat.val : ℕ+ → ℕ) '' A).card =
      Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) n :=
    (Dynamics.prefixCardIcc_eq_card_filter ((PNat.val : ℕ+ → ℕ) '' A) n).symm
  rw [hsum, hcard, countingFn_eq_prefixCardIcc, Nat.add_sub_cancel]

/-- Partial sum identity $\sum_{k=1}^n \mathbf{1}_{\mathcal{A}}(k) = \mathcal{A}(n + 1)$ in
$\mathbb{C}$. -/
theorem sum_Icc_pNatIndicator (A : Set ℕ+) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, pNatIndicator A k = (countingFn A (n + 1) : ℂ) := by
  classical
  have hsum : ∑ k ∈ Finset.Icc 1 n, pNatIndicator A k =
      (((Finset.Icc 1 n).filter fun k ↦ k ∈ (PNat.val : ℕ+ → ℕ) '' A).card : ℂ) := by
    simp_rw [pNatIndicator_def, Set.indicator_apply, Finset.sum_boole]
  have hcard : ((Finset.Icc 1 n).filter fun k ↦ k ∈ (PNat.val : ℕ+ → ℕ) '' A).card =
      Dynamics.prefixCardIcc ((PNat.val : ℕ+ → ℕ) '' A) n :=
    (Dynamics.prefixCardIcc_eq_card_filter ((PNat.val : ℕ+ → ℕ) '' A) n).symm
  rw [hsum, hcard, countingFn_eq_prefixCardIcc, Nat.add_sub_cancel]

private lemma isBigO_rpow_shift_iff (f : ℕ → ℝ) (t : ℝ) :
    ((fun n : ℕ ↦ f (n + 1)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ t) ↔
      (f =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ t) := by
  constructor
  · intro hO
    obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
    refine IsBigO.of_bound (C * max 1 ((2 : ℝ) ^ (-t))) ?_
    filter_upwards [(tendsto_sub_atTop_nat 1).eventually hC.bound, eventually_ge_atTop 2]
      with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hn_sub : n - 1 + 1 = n := by omega
    rw [hn_sub] at hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpred_pos.le t)] at hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le t)]
    have hhalf : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hpow : ((n - 1 : ℕ) : ℝ) ^ t ≤ max 1 ((2 : ℝ) ^ (-t)) * (n : ℝ) ^ t := by
      rcases le_or_gt 0 t with ht0 | ht_neg
      · calc ((n - 1 : ℕ) : ℝ) ^ t ≤ (n : ℝ) ^ t :=
              Real.rpow_le_rpow hpred_pos.le (by exact_mod_cast Nat.sub_le n 1) ht0
          _ = 1 * (n : ℝ) ^ t := (one_mul _).symm
          _ ≤ max 1 ((2 : ℝ) ^ (-t)) * (n : ℝ) ^ t :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le t)
      · calc ((n - 1 : ℕ) : ℝ) ^ t ≤ ((1 / 2 : ℝ) * (n : ℝ)) ^ t :=
              Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hn_pos) hhalf ht_neg.le
          _ = (1 / 2 : ℝ) ^ t * (n : ℝ) ^ t := Real.mul_rpow (by norm_num) hn_pos.le
          _ = (2 : ℝ) ^ (-t) * (n : ℝ) ^ t := by
              rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
          _ ≤ max 1 ((2 : ℝ) ^ (-t)) * (n : ℝ) ^ t :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le t)
    calc ‖f n‖ ≤ C * ((n - 1 : ℕ) : ℝ) ^ t := hn
      _ ≤ C * (max 1 ((2 : ℝ) ^ (-t)) * (n : ℝ) ^ t) := mul_le_mul_of_nonneg_left hpow hCpos.le
      _ = C * max 1 ((2 : ℝ) ^ (-t)) * (n : ℝ) ^ t := by ring
  · intro hO
    obtain ⟨C, hCpos, hC⟩ := hO.exists_pos
    refine IsBigO.of_bound (C * max 1 ((2 : ℝ) ^ t)) ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hC.bound, eventually_ge_atTop 1]
      with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn1_pos.le t)] at hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le t)]
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hpow : ((n + 1 : ℕ) : ℝ) ^ t ≤ max 1 ((2 : ℝ) ^ t) * (n : ℝ) ^ t := by
      rcases le_or_gt 0 t with ht0 | ht_neg
      · calc ((n + 1 : ℕ) : ℝ) ^ t ≤ (2 * (n : ℝ)) ^ t :=
              Real.rpow_le_rpow hn1_pos.le hn1_le ht0
          _ = (2 : ℝ) ^ t * (n : ℝ) ^ t := Real.mul_rpow zero_le_two hn_pos.le
          _ ≤ max 1 ((2 : ℝ) ^ t) * (n : ℝ) ^ t :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le t)
      · calc ((n + 1 : ℕ) : ℝ) ^ t ≤ (n : ℝ) ^ t :=
              Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast Nat.le_succ n) ht_neg.le
          _ = 1 * (n : ℝ) ^ t := (one_mul _).symm
          _ ≤ max 1 ((2 : ℝ) ^ t) * (n : ℝ) ^ t :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn_pos.le t)
    calc ‖f (n + 1)‖ ≤ C * ((n + 1 : ℕ) : ℝ) ^ t := hn
      _ ≤ C * (max 1 ((2 : ℝ) ^ t) * (n : ℝ) ^ t) := mul_le_mul_of_nonneg_left hpow hCpos.le
      _ = C * max 1 ((2 : ℝ) ^ t) * (n : ℝ) ^ t := by ring

/-- Equivalence between absolute Dirichlet-series convergence of `pNatIndicator A` at `ν : ℝ`
and summability of $\sum_{a \in \mathcal{A}} a^{-\nu}$. -/
theorem LSeriesSummable_pNatIndicator_iff (A : Set ℕ+) (ν : ℝ) :
    LSeriesSummable (pNatIndicator A) (ν : ℂ) ↔
      Summable (fun a : A ↦ ((a : ℕ) : ℝ) ^ (-ν)) := by
  let S : Set ℕ := (PNat.val : ℕ+ → ℕ) '' A
  let g : ℕ → ℝ := S.indicator fun n : ℕ ↦ (n : ℝ) ^ (-ν)
  have hterm : ∀ n : ℕ, LSeries.term (pNatIndicator A) (ν : ℂ) n = (g n : ℂ) := by
    intro n
    classical
    rcases eq_or_ne n 0 with rfl | hn
    · have h0not : (0 : ℕ) ∉ S := fun ⟨a, _, ha⟩ ↦ a.pos.ne' ha
      simp [g, h0not]
    · rw [LSeries.term_of_ne_zero hn, pNatIndicator_def]
      dsimp only [g]
      rw [Set.indicator_apply, Set.indicator_apply]
      split_ifs
      · rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
          ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_inj, one_div,
          ← Real.rpow_neg (Nat.cast_nonneg n)]
      · simp
  have hsumC : LSeriesSummable (pNatIndicator A) (ν : ℂ) ↔ Summable g := by
    change Summable (fun n ↦ LSeries.term (pNatIndicator A) (ν : ℂ) n) ↔ Summable g
    simp_rw [hterm]
    exact Complex.summable_ofReal
  have hind : Summable g ↔ Summable (fun x : S ↦ ((x : ℕ) : ℝ) ^ (-ν)) :=
    summable_subtype_iff_indicator.symm
  let e : A ≃ S := Equiv.Set.image PNat.val A PNat.coe_injective
  rw [hsumC, hind, ← e.summable_iff]
  rfl

/-- Exact bridge in `EReal` between upper logarithmic density and the abscissa of absolute
convergence of $\sum_{a \in \mathcal{A}} a^{-s}$:
$\overline{\varepsilon}(\mathcal{A}) = \max(0, \sigma_a(\mathbf{1}_{\mathcal{A}}))$. -/
theorem max_zero_abscissaOfAbsConv_pNatIndicator (A : Set ℕ+) :
    (upperLogDensity A : EReal) = max 0 (_root_.LSeries.abscissaOfAbsConv (pNatIndicator A)) := by
  have hiff : ∀ r : ℝ, 0 ≤ r →
      (max 0 (_root_.LSeries.abscissaOfAbsConv (pNatIndicator A)) ≤ (r : EReal) ↔
        upperLogDensity A ≤ r) := by
    intro r hr
    rw [max_le_iff, and_iff_right (EReal.coe_nonneg.mpr hr),
      TauCeti.LSeries.abscissaOfAbsConv_le_iff_sum_norm_isBigO hr]
    simp_rw [sum_Icc_norm_pNatIndicator,
      isBigO_rpow_shift_iff (fun n ↦ (countingFn A n : ℝ))]
    constructor
    · intro hO
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact upperLogDensity_le_of_isBigO_rpow (add_nonneg hr hε.le)
        (hO (r + ε) (lt_add_of_pos_right r hε))
    · intro hle t ht
      exact isBigO_rpow_of_upperLogDensity_lt (hle.trans_lt ht)
  refine le_antisymm ?_ ?_
  · exact le_of_forall_gt_imp_ge_of_dense fun c hc ↦ by
      obtain ⟨r, hcr, hrc⟩ := EReal.exists_between_coe_real hc
      have hr0 : 0 ≤ r := EReal.coe_nonneg.mp ((le_max_left 0 _).trans hcr.le)
      exact (EReal.coe_le_coe_iff.mpr ((hiff r hr0).mp hcr.le)).trans hrc.le
  · exact (hiff (upperLogDensity A) (upperLogDensity_nonneg A)).mpr le_rfl

/-- Exact bridge in `EReal` between upper logarithmic density and the abscissa of ordinary
convergence $\sigma_c(\mathbf{1}_{\mathcal{A}})$ and Cahen abscissa
$\alpha(\mathbf{1}_{\mathcal{A}})$. -/
theorem upperLogDensity_eq_max_zero_abscissaOfConv (A : Set ℕ+) :
    (upperLogDensity A : EReal) = max 0 (TauCeti.LSeries.abscissaOfConv (pNatIndicator A)) ∧
      (upperLogDensity A : EReal) = max 0 (LSeries.cahenAbscissa (pNatIndicator A)) := by
  have hconv_eq : TauCeti.LSeries.abscissaOfConv (pNatIndicator A) =
      _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) :=
    TauCeti.LSeries.abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg fun n _ ↦
      pNatIndicator_nonneg A n
  have h1 :
      (upperLogDensity A : EReal) = max 0 (TauCeti.LSeries.abscissaOfConv (pNatIndicator A)) :=
    (max_zero_abscissaOfAbsConv_pNatIndicator A).trans (congrArg (max 0) hconv_eq.symm)
  have h2 : (upperLogDensity A : EReal) = max 0 (LSeries.cahenAbscissa (pNatIndicator A)) :=
    h1.trans (TauCeti.LSeries.max_zero_abscissaOfConv_eq_max_zero_cahenAbscissa (pNatIndicator A))
  exact ⟨h1, h2⟩

/-- Dirichlet-series characterization of upper logarithmic density:
$\overline{\varepsilon}(\mathcal{A}) = \inf\left\{\nu > 0 :
\sum_{a \in \mathcal{A}} a^{-\nu} < \infty\right\}$. -/
theorem upperLogDensity_eq_sInf_summable (A : Set ℕ+) :
    upperLogDensity A = sInf {ν : ℝ | 0 < ν ∧ Summable (fun a : A ↦ ((a : ℕ) : ℝ) ^ (-ν))} := by
  let T : Set ℝ := {ν : ℝ | 0 < ν ∧ Summable (fun a : A ↦ ((a : ℕ) : ℝ) ^ (-ν))}
  have hTne : T.Nonempty := by
    refine ⟨2, by norm_num, (LSeriesSummable_pNatIndicator_iff A 2).mp ?_⟩
    have hlt : _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) < ((2 : ℂ)).re := by
      have hle : _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) ≤ (1 : EReal) := by
        calc _root_.LSeries.abscissaOfAbsConv (pNatIndicator A)
            ≤ max 0 (_root_.LSeries.abscissaOfAbsConv (pNatIndicator A)) := le_max_right _ _
          _ = (upperLogDensity A : EReal) := (max_zero_abscissaOfAbsConv_pNatIndicator A).symm
          _ ≤ (1 : EReal) := EReal.coe_le_coe_iff.mpr (upperLogDensity_le_one A)
      have h2eq : (((2 : ℂ).re : ℝ) : EReal) = ((2 : ℝ) : EReal) := by simp
      rw [h2eq]
      exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr one_lt_two)
    exact LSeriesSummable_of_abscissaOfAbsConv_lt_re hlt
  have hTbd : BddBelow T := ⟨0, fun _ hν ↦ hν.1.le⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hTne fun ν ⟨hνpos, hνsum⟩ ↦ ?_
    have hls : LSeriesSummable (pNatIndicator A) (ν : ℂ) :=
      (LSeriesSummable_pNatIndicator_iff A ν).mpr hνsum
    have habs : _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) ≤ (ν : EReal) :=
      LSeriesSummable.abscissaOfAbsConv_le hls
    have hmax : (upperLogDensity A : EReal) ≤ (ν : EReal) := by
      rw [max_zero_abscissaOfAbsConv_pNatIndicator]
      exact max_le (EReal.coe_nonneg.mpr hνpos.le) habs
    exact EReal.coe_le_coe_iff.mp hmax
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : upperLogDensity A + ε ∈ T := by
      refine ⟨by linarith [upperLogDensity_nonneg A],
        (LSeriesSummable_pNatIndicator_iff A (upperLogDensity A + ε)).mp ?_⟩
      refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
      have hmax :
          _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) ≤ (upperLogDensity A : EReal) :=
        (le_max_right _ _).trans_eq (max_zero_abscissaOfAbsConv_pNatIndicator A).symm
      have hre : (((upperLogDensity A + ε : ℝ) : ℂ).re : EReal) =
          ((upperLogDensity A + ε : ℝ) : EReal) := by simp
      rw [hre]
      exact hmax.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε))
    exact csInf_le hTbd hmem

/-- For every infinite subset $\mathcal{A} \subseteq \mathbb{N}^+$, the Dirichlet series
$\sum_{a \in \mathcal{A}} a^{-s}$ diverges at $s = 0$, so
$\overline{\varepsilon}(\mathcal{A}) = \sigma_c(\mathbf{1}_{\mathcal{A}}) =
\sigma_a(\mathbf{1}_{\mathcal{A}}) = \alpha(\mathbf{1}_{\mathcal{A}})$ without truncation at $0$. -/
theorem upperLogDensity_eq_abscissaOfConv_of_infinite {A : Set ℕ+} (hA : A.Infinite) :
    (upperLogDensity A : EReal) = TauCeti.LSeries.abscissaOfConv (pNatIndicator A) ∧
      (upperLogDensity A : EReal) = _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) ∧
      (upperLogDensity A : EReal) = LSeries.cahenAbscissa (pNatIndicator A) := by
  have hnonneg : 0 ≤ _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) := by
    by_contra! hlt
    have hsum0 : LSeriesSummable (pNatIndicator A) (0 : ℂ) :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hlt)
    have hsub0 : Summable (fun a : A ↦ ((a : ℕ) : ℝ) ^ (-(0 : ℝ))) :=
      (LSeriesSummable_pNatIndicator_iff A 0).mp hsum0
    have hconst : Summable (fun _ : A ↦ (1 : ℝ)) := by simpa using hsub0
    have hmem : {a : A | (1 : ℝ) < 1} ∈ Filter.cofinite :=
      hconst.tendsto_cofinite_zero (gt_mem_nhds zero_lt_one)
    have hfin : (Subtype.val '' ({a : A | (1 : ℝ) < 1}ᶜ)).Finite :=
      (Filter.mem_cofinite.mp hmem).image Subtype.val
    have hAeq : Subtype.val '' ({a : A | (1 : ℝ) < 1}ᶜ) = A := by
      ext x
      refine ⟨?_, fun hx ↦ ⟨⟨x, hx⟩, by simp, rfl⟩⟩
      rintro ⟨⟨y, hy⟩, -, rfl⟩
      exact hy
    exact hA (hAeq ▸ hfin)
  have habs_eq :
      (upperLogDensity A : EReal) = _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) := by
    rw [max_zero_abscissaOfAbsConv_pNatIndicator, max_eq_right hnonneg]
  have hconv_eq : TauCeti.LSeries.abscissaOfConv (pNatIndicator A) =
      _root_.LSeries.abscissaOfAbsConv (pNatIndicator A) :=
    TauCeti.LSeries.abscissaOfConv_eq_abscissaOfAbsConv_of_nonneg fun n _ ↦
      pNatIndicator_nonneg A n
  have hcahen_eq : TauCeti.LSeries.abscissaOfConv (pNatIndicator A) =
      LSeries.cahenAbscissa (pNatIndicator A) :=
    TauCeti.LSeries.abscissaOfConv_eq_cahenAbscissa_of_nonneg (hconv_eq ▸ hnonneg)
  exact ⟨habs_eq.trans hconv_eq.symm, habs_eq, habs_eq.trans (hconv_eq.symm.trans hcahen_eq)⟩

/-- Lacunary witness: the infinite set of powers of two $\{2^k : k \in \mathbb{N}\}$ has upper
(and hence lower) logarithmic density $0$. -/
theorem upperLogDensity_powersOfTwo :
    upperLogDensity {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = 2 ^ k} = 0 ∧
      lowerLogDensity {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = 2 ^ k} = 0 := by
  let P : Set ℕ+ := {n : ℕ+ | ∃ k : ℕ, (n : ℕ) = 2 ^ k}
  have hupp0 : upperLogDensity P = 0 := by
    refine le_antisymm ?_ (upperLogDensity_nonneg P)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add, upperLogDensity_eq_sInf_summable]
    have hsum : Summable (fun a : P ↦ ((a : ℕ) : ℝ) ^ (-ε)) := by
      let f : ℕ → P := fun k ↦ ⟨⟨2 ^ k, pow_pos zero_lt_two k⟩, ⟨k, rfl⟩⟩
      have hf : Function.Bijective f := by
        constructor
        · intro k₁ k₂ h
          have hv : (2 : ℕ) ^ k₁ = 2 ^ k₂ := congrArg (fun x : P ↦ (x.1 : ℕ)) h
          exact Nat.pow_right_injective (by norm_num : 1 < 2) hv
        · rintro ⟨a, ⟨k, hk⟩⟩
          exact ⟨k, Subtype.ext (PNat.coe_injective hk.symm)⟩
      rw [← (Equiv.ofBijective f hf).summable_iff]
      have hgeom : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-ε)) ^ k) :=
        summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two (-ε))
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_iff_pos.mpr hε))
      refine hgeom.congr fun k ↦ ?_
      change (((2 : ℝ) ^ (-ε)) ^ k) = ((2 ^ k : ℕ) : ℝ) ^ (-ε)
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
    refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε, hsum⟩
  exact ⟨hupp0, le_antisymm ((lowerLogDensity_le_upperLogDensity P).trans_eq hupp0)
    (lowerLogDensity_nonneg P)⟩

end DirichletSeriesBridge

end PaperLib.PNat
