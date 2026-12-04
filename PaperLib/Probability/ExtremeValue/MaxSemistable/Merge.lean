module

public import PaperLib.Probability.Cdf.Basic

import PaperLib.Probability.Cdf.LatticeOscillation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Geometric Block Decompositions and Megyesi's Uniform Merge Theorem

This module develops deterministic geometric block decompositions along asymptotically geometric
subsequences and Megyesi's uniform merge theorem for cumulative distribution functions on `ℝ`,
upgrading subsequential pointwise max-semistable convergence to uniform supremum-norm merging along
all natural sample sizes:

1. **Geometric block decompositions and subsequential ratio compactness**:
   `PaperLib.ProbabilityTheory.geomBlockIndex` and `PaperLib.ProbabilityTheory.geomBlockRatio`
   decompose any natural number `n ≥ k 1` as `n = k (m_n) * r_n` with `k (m_n) ≤ n < k (m_n + 1)`
   and ratio `r_n ∈ [1, k (m_n + 1) / k (m_n))`. When `k (m + 1) / k m → c ≥ 1`, every strictly
   increasing subsequence of `ℕ` admits a further strictly increasing subsequence along which `r_n`
   converges to a limit in `[1, c]`
   (`PaperLib.ProbabilityTheory.exists_strictMono_tendsto_geomBlockRatio`).
2. **Floor-geometric subsequences**:
   `PaperLib.ProbabilityTheory.floorGeomSubseq` formalizes `k(n) = ⌊q⁻¹ ^ n⌋₊` for `q ∈ (0, 1)`,
   proving positivity, monotonicity, divergence to `+∞`, the asymptotic product
   `⌊q⁻¹ ^ n⌋₊ * q ^ n → 1`, consecutive ratio convergence to `q⁻¹`, eventual strict growth, and
   eventual block-index and block-ratio identities along `k(n)`.
3. **Megyesi's uniform merge theorem on `ℝ` and concrete Weibull benchmark**:
   `PaperLib.ProbabilityTheory.isCdf_rpow` and
   `PaperLib.ProbabilityTheory.isCdf_and_continuous_rpow` establish closure of continuous cumulative
   distribution functions under positive real powers;
   `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_rpow_of_tendsto` proves supremum-norm continuity
   in the exponent via Dini–Pólya convergence;
   `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_rpow_of_subseq_tendsto` proves Megyesi's uniform
   merge theorem on `ℝ` with `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_rpow_subseq_k` as its
   subsequence specialization; and
   `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_uniformMax_floorGeomSubseq` instantiates the
   full theorem on normalized Uniform`(0, 1)` block maxima with reversed-Weibull limit
   `x ↦ exp (min x 0)`.

## Main declarations

* `PaperLib.ProbabilityTheory.geomBlockIndex`, `PaperLib.ProbabilityTheory.geomBlockRatio`,
  `PaperLib.ProbabilityTheory.geomBlockIndex_spec`,
  `PaperLib.ProbabilityTheory.geomBlockIndex_eq_iff`,
  `PaperLib.ProbabilityTheory.exists_strictMono_tendsto_geomBlockRatio`.
* `PaperLib.ProbabilityTheory.floorGeomSubseq`,
  `PaperLib.ProbabilityTheory.tendsto_floorGeomSubseq_mul_pow`,
  `PaperLib.ProbabilityTheory.tendsto_floorGeomSubseq_div_succ`,
  `PaperLib.ProbabilityTheory.eventually_floorGeomSubseq_lt_succ`.
* `PaperLib.ProbabilityTheory.isCdf_rpow`, `PaperLib.ProbabilityTheory.isCdf_and_continuous_rpow`,
  `PaperLib.ProbabilityTheory.tendstoUniformly_rpow_of_tendsto`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_rpow_of_tendsto`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_rpow_of_subseq_tendsto`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_rpow_subseq_k`,
  `PaperLib.ProbabilityTheory.tendsto_sSup_abs_sub_uniformMax_floorGeomSubseq`.
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### Geometric block decomposition and subsequential ratio compactness -/

section GeomBlockDecomp

/-- Geometric block index `sup {m ∈ ℕ | 1 ≤ m ∧ k m ≤ n}` associated with a block-size sequence
`k : ℕ → ℕ` and sample size `n : ℕ`. -/
noncomputable def geomBlockIndex (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  sSup {m : ℕ | 1 ≤ m ∧ k m ≤ n}

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.geomBlockIndex`. -/
theorem geomBlockIndex_def (k : ℕ → ℕ) :
    geomBlockIndex k = fun n ↦ sSup {m : ℕ | 1 ≤ m ∧ k m ≤ n} :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.geomBlockIndex`. -/
theorem geomBlockIndex_apply (k : ℕ → ℕ) (n : ℕ) :
    geomBlockIndex k n = sSup {m : ℕ | 1 ≤ m ∧ k m ≤ n} :=
  (rfl)

/-- Geometric block ratio `(n : ℝ) / (k (geomBlockIndex k n) : ℝ)` measuring the relative position
of `n` inside the block `[k (m_n), k (m_n + 1))`. -/
noncomputable def geomBlockRatio (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) / (k (geomBlockIndex k n) : ℝ)

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.geomBlockRatio`. -/
theorem geomBlockRatio_def (k : ℕ → ℕ) :
    geomBlockRatio k = fun (n : ℕ) ↦ (n : ℝ) / (k (geomBlockIndex k n) : ℝ) :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.geomBlockRatio`. -/
theorem geomBlockRatio_apply (k : ℕ → ℕ) (n : ℕ) :
    geomBlockRatio k n = (n : ℝ) / (k (geomBlockIndex k n) : ℝ) :=
  (rfl)

private lemma bddAbove_geomBlockSet {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) (n : ℕ) :
    BddAbove {m : ℕ | 1 ≤ m ∧ k m ≤ n} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hk_top.eventually_gt_atTop n)
  refine ⟨M, fun m hm ↦ ?_⟩
  by_contra! hlt
  exact (hM m hlt.le).not_ge hm.2

/-- When `k : ℕ → ℕ` tends to `+∞` and `k 1 ≤ n`, the block index `geomBlockIndex k n` satisfies
`1 ≤ geomBlockIndex k n`, `k (geomBlockIndex k n) ≤ n`, and `n < k (geomBlockIndex k n + 1)`. -/
theorem geomBlockIndex_spec {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) {n : ℕ} (hn : k 1 ≤ n) :
    1 ≤ geomBlockIndex k n ∧
      k (geomBlockIndex k n) ≤ n ∧ n < k (geomBlockIndex k n + 1) := by
  have hne : {m : ℕ | 1 ≤ m ∧ k m ≤ n}.Nonempty := ⟨1, le_rfl, hn⟩
  have hbdd : BddAbove {m : ℕ | 1 ≤ m ∧ k m ≤ n} := bddAbove_geomBlockSet hk_top n
  have hmem : geomBlockIndex k n ∈ {m : ℕ | 1 ≤ m ∧ k m ≤ n} :=
    Nat.sSup_mem hne hbdd
  refine ⟨hmem.1, hmem.2, ?_⟩
  by_contra! hle
  have hsucc : geomBlockIndex k n + 1 ≤ geomBlockIndex k n :=
    le_csSup hbdd ⟨Nat.le_add_left 1 _, hle⟩
  omega

/-- Uniqueness characterization of `geomBlockIndex k n`: for `1 ≤ m` and `k 1 ≤ n` under
monotonicity of `k` on `[1, ∞)` and `k → +∞`, `geomBlockIndex k n = m` if and only if
`k m ≤ n` and `n < k (m + 1)`. -/
theorem geomBlockIndex_eq_iff {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Ici 1))
    (hk_top : Tendsto k atTop atTop) {m n : ℕ} (hm : 1 ≤ m) (hn : k 1 ≤ n) :
    geomBlockIndex k n = m ↔ k m ≤ n ∧ n < k (m + 1) := by
  constructor
  · rintro rfl
    exact (geomBlockIndex_spec hk_top hn).2
  · rintro ⟨hlo, hhi⟩
    have hspec := geomBlockIndex_spec hk_top hn
    have hle : m ≤ geomBlockIndex k n :=
      le_csSup (bddAbove_geomBlockSet hk_top n) ⟨hm, hlo⟩
    refine le_antisymm ?_ hle
    by_contra! hlt
    have hk_le : k (m + 1) ≤ k (geomBlockIndex k n) :=
      hk_mono (Nat.le_add_left 1 m) hspec.1 hlt
    exact hhi.not_ge (hk_le.trans hspec.2.1)

/-- Monotonicity of `geomBlockIndex k` on `{n : ℕ | k 1 ≤ n}` whenever `k` tends to `+∞`. -/
theorem geomBlockIndex_mono {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) {n₁ n₂ : ℕ}
    (hn₁ : k 1 ≤ n₁) (h12 : n₁ ≤ n₂) :
    geomBlockIndex k n₁ ≤ geomBlockIndex k n₂ :=
  csSup_le_csSup (bddAbove_geomBlockSet hk_top n₂) ⟨1, le_rfl, hn₁⟩
    fun _ hm ↦ ⟨hm.1, hm.2.trans h12⟩

/-- Whenever `k : ℕ → ℕ` tends to `+∞`, `geomBlockIndex k` also tends to `+∞`. -/
theorem tendsto_geomBlockIndex_atTop {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop) :
    Tendsto (geomBlockIndex k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  let m : ℕ := max 1 M
  refine ⟨k m, fun n hn ↦ (le_max_right 1 M).trans ?_⟩
  exact le_csSup (bddAbove_geomBlockSet hk_top n) ⟨le_max_left 1 M, hn⟩

private lemma pos_k_geomBlockIndex {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Ici 1))
    (hk_top : Tendsto k atTop atTop) (hk1 : 0 < k 1) {n : ℕ} (hn : k 1 ≤ n) :
    0 < (k (geomBlockIndex k n) : ℝ) := by
  have hspec := geomBlockIndex_spec hk_top hn
  exact Nat.cast_pos.mpr (hk1.trans_le (hk_mono (Set.mem_Ici.mpr le_rfl) hspec.1 hspec.1))

/-- Lower bound `1 ≤ geomBlockRatio k n` for `n ≥ k 1` when `k` is monotone on `[1, ∞)` with
`0 < k 1` and `k → +∞`. -/
theorem one_le_geomBlockRatio {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Ici 1))
    (hk_top : Tendsto k atTop atTop) (hk1 : 0 < k 1) {n : ℕ} (hn : k 1 ≤ n) :
    1 ≤ geomBlockRatio k n := by
  rw [geomBlockRatio_apply, one_le_div (pos_k_geomBlockIndex hk_mono hk_top hk1 hn)]
  exact Nat.cast_le.mpr (geomBlockIndex_spec hk_top hn).2.1

/-- Strict upper bound `geomBlockRatio k n < k (m_n + 1) / k (m_n)` for `n ≥ k 1` when `k` is
monotone on `[1, ∞)` with `0 < k 1` and `k → +∞`. -/
theorem geomBlockRatio_lt_div_succ {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Ici 1))
    (hk_top : Tendsto k atTop atTop) (hk1 : 0 < k 1) {n : ℕ} (hn : k 1 ≤ n) :
    geomBlockRatio k n <
      (k (geomBlockIndex k n + 1) : ℝ) / (k (geomBlockIndex k n) : ℝ) := by
  rw [geomBlockRatio_apply]
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (geomBlockIndex_spec hk_top hn).2.2)
    (pos_k_geomBlockIndex hk_mono hk_top hk1 hn)

/-- Exact multiplicative decomposition `k (geomBlockIndex k n) * geomBlockRatio k n = n` in `ℝ` for
`n ≥ k 1` when `k` is monotone on `[1, ∞)` with `0 < k 1` and `k → +∞`. -/
theorem mul_geomBlockRatio {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Ici 1))
    (hk_top : Tendsto k atTop atTop) (hk1 : 0 < k 1) {n : ℕ} (hn : k 1 ≤ n) :
    (k (geomBlockIndex k n) : ℝ) * geomBlockRatio k n = (n : ℝ) := by
  rw [geomBlockRatio_apply]
  exact mul_div_cancel₀ (n : ℝ) (pos_k_geomBlockIndex hk_mono hk_top hk1 hn).ne'

/-- At any strict jump point `k m < k (m + 1)` with `1 ≤ m`, `geomBlockIndex k (k m) = m`. -/
theorem geomBlockIndex_apply_of_lt_succ {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Ici 1))
    (hk_top : Tendsto k atTop atTop) {m : ℕ} (hm : 1 ≤ m) (hlt : k m < k (m + 1)) :
    geomBlockIndex k (k m) = m :=
  (geomBlockIndex_eq_iff hk_mono hk_top hm
    (hk_mono (Set.mem_Ici.mpr le_rfl) hm hm)).mpr ⟨le_rfl, hlt⟩

/-- At any positive strict jump point `0 < k m < k (m + 1)` with `1 ≤ m`,
`geomBlockRatio k (k m) = 1`. -/
theorem geomBlockRatio_apply_of_lt_succ {k : ℕ → ℕ} (hk_mono : MonotoneOn k (Set.Ici 1))
    (hk_top : Tendsto k atTop atTop) {m : ℕ} (hm : 1 ≤ m) (hkm : 0 < k m)
    (hlt : k m < k (m + 1)) :
    geomBlockRatio k (k m) = 1 := by
  rw [geomBlockRatio_apply, geomBlockIndex_apply_of_lt_succ hk_mono hk_top hm hlt]
  exact div_self (Nat.cast_ne_zero.mpr hkm.ne')

/-- Subsequential compactness of geometric block ratios: if `k : ℕ → ℕ` is monotone and positive on
`[1, ∞)`, tends to `+∞`, and satisfies `k (m + 1) / k m → c` with `1 ≤ c`, then every strictly
increasing subsequence `φ : ℕ → ℕ` admits a further strictly increasing extraction `ψ : ℕ → ℕ`
along which `geomBlockRatio k (φ (ψ j))` converges to some `r ∈ [1, c]`. -/
theorem exists_strictMono_tendsto_geomBlockRatio {k : ℕ → ℕ} {c : ℝ}
    (hk_mono : MonotoneOn k (Set.Ici 1)) (hk_pos : ∀ m ≥ 1, 0 < k m)
    (hk_top : Tendsto k atTop atTop) (hc : 1 ≤ c)
    (hk_ratio : Tendsto (fun m : ℕ ↦ (k (m + 1) : ℝ) / (k m : ℝ)) atTop (𝓝 c))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (r : ℝ), StrictMono ψ ∧ r ∈ Set.Icc 1 c ∧
      Tendsto (fun j ↦ geomBlockRatio k (φ (ψ j))) atTop (𝓝 r) := by
  let p : ℕ → Set.Icc (1 : ℝ) c := fun i ↦ Set.projIcc 1 c hc (geomBlockRatio k (φ i))
  obtain ⟨r₀, _, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := p) fun _ ↦ mem_univ _
  have hr_lim : Tendsto (fun j ↦ (p (ψ j) : ℝ)) atTop (𝓝 (r₀ : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hψ_lim
  have hn_top : Tendsto (fun j ↦ φ (ψ j)) atTop atTop :=
    hφ.tendsto_atTop.comp hψ_mono.tendsto_atTop
  have hm_top : Tendsto (fun j ↦ geomBlockIndex k (φ (ψ j))) atTop atTop :=
    (tendsto_geomBlockIndex_atTop hk_top).comp hn_top
  have hd_lim : Tendsto (fun j ↦
      (k (geomBlockIndex k (φ (ψ j)) + 1) : ℝ) / (k (geomBlockIndex k (φ (ψ j))) : ℝ))
      atTop (𝓝 c) :=
    hk_ratio.comp hm_top
  have hdiff : Tendsto (fun j ↦ geomBlockRatio k (φ (ψ j)) - (p (ψ j) : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hd_lim.sub_const c).abs) ?_ ?_
    · filter_upwards [hn_top.eventually_ge_atTop (k 1)] with j hj
      have h1 : 1 ≤ geomBlockRatio k (φ (ψ j)) :=
        one_le_geomBlockRatio hk_mono hk_top (hk_pos 1 le_rfl) hj
      have hp_le : (p (ψ j) : ℝ) ≤ geomBlockRatio k (φ (ψ j)) := by
        dsimp [p]
        rw [Set.coe_projIcc]
        exact max_le h1 (min_le_right c _)
      linarith
    · filter_upwards [hn_top.eventually_ge_atTop (k 1)] with j hj
      have h1 : 1 ≤ geomBlockRatio k (φ (ψ j)) :=
        one_le_geomBlockRatio hk_mono hk_top (hk_pos 1 le_rfl) hj
      have hlt : geomBlockRatio k (φ (ψ j)) <
          (k (geomBlockIndex k (φ (ψ j)) + 1) : ℝ) / (k (geomBlockIndex k (φ (ψ j))) : ℝ) :=
        geomBlockRatio_lt_div_succ hk_mono hk_top (hk_pos 1 le_rfl) hj
      have hp_eq : (p (ψ j) : ℝ) = min c (geomBlockRatio k (φ (ψ j))) := by
        dsimp [p]
        rw [Set.coe_projIcc]
        exact max_eq_right (le_min hc h1)
      rw [hp_eq]
      by_cases hle : geomBlockRatio k (φ (ψ j)) ≤ c
      · rw [min_eq_right hle, sub_self]
        exact abs_nonneg _
      · push Not at hle
        rw [min_eq_left hle.le]
        exact (sub_le_sub_right hlt.le c).trans (le_abs_self _)
  refine ⟨ψ, (r₀ : ℝ), hψ_mono, r₀.2, ?_⟩
  simpa using hr_lim.add hdiff

end GeomBlockDecomp

/-! ### Floor-geometric subsequences -/

section FloorGeomSubseq

/-- Floor-geometric subsequence `n ↦ ⌊q⁻¹ ^ n⌋₊` associated with parameter `q : ℝ`. -/
noncomputable def floorGeomSubseq (q : ℝ) (n : ℕ) : ℕ :=
  ⌊q⁻¹ ^ n⌋₊

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.floorGeomSubseq`. -/
theorem floorGeomSubseq_def (q : ℝ) :
    floorGeomSubseq q = fun n ↦ ⌊q⁻¹ ^ n⌋₊ :=
  (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.floorGeomSubseq`. -/
theorem floorGeomSubseq_apply (q : ℝ) (n : ℕ) :
    floorGeomSubseq q n = ⌊q⁻¹ ^ n⌋₊ :=
  (rfl)

/-- At `n = 0`, `floorGeomSubseq q 0 = 1`. -/
@[simp, grind =]
theorem floorGeomSubseq_zero (q : ℝ) : floorGeomSubseq q 0 = 1 := by
  simp [floorGeomSubseq_apply]

/-- For `q ∈ (0, 1)` and every `n : ℕ`, `0 < floorGeomSubseq q n`. -/
theorem floorGeomSubseq_pos {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    0 < floorGeomSubseq q n := by
  rw [floorGeomSubseq_apply]
  have h1 : ((1 : ℕ) : ℝ) ≤ q⁻¹ ^ n := by
    simpa using one_le_pow₀ ((one_lt_inv₀ hq.1).mpr hq.2).le
  exact Nat.lt_of_lt_of_le zero_lt_one (Nat.le_floor h1)

/-- For `q ∈ (0, 1)`, `floorGeomSubseq q` is monotone non-decreasing on `ℕ`. -/
theorem monotone_floorGeomSubseq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Monotone (floorGeomSubseq q) := fun _ _ hmn ↦
  Nat.floor_mono (pow_le_pow_right₀ ((one_lt_inv₀ hq.1).mpr hq.2).le hmn)

/-- For `q ∈ (0, 1)`, `floorGeomSubseq q` is monotone on `Set.Ici 1`. -/
theorem monotoneOn_floorGeomSubseq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    MonotoneOn (floorGeomSubseq q) (Set.Ici 1) :=
  (monotone_floorGeomSubseq hq).monotoneOn (Set.Ici 1)

/-- For `q ∈ (0, 1)`, `floorGeomSubseq q n → +∞` as `n → ∞`. -/
theorem tendsto_floorGeomSubseq_atTop {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (floorGeomSubseq q) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have hpow : Tendsto (fun n : ℕ ↦ q⁻¹ ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hq.1).mpr hq.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually_ge_atTop (M : ℝ))
  exact ⟨N, fun n hn ↦ Nat.le_floor (hN n hn)⟩

/-- Asymptotic normalization `(floorGeomSubseq q n : ℝ) * q ^ n → 1` as `n → ∞` for `q ∈ (0, 1)`. -/
theorem tendsto_floorGeomSubseq_mul_pow {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (floorGeomSubseq q n : ℝ) * q ^ n) atTop (𝓝 1) := by
  have hqn_zero : Tendsto (fun n : ℕ ↦ q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  have hlo_lim : Tendsto (fun n : ℕ ↦ 1 - q ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hqn_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds (fun n ↦ ?_)
    fun n ↦ ?_
  · have hsub : q⁻¹ ^ n - 1 ≤ (floorGeomSubseq q n : ℝ) :=
      (Nat.sub_one_lt_floor (q⁻¹ ^ n)).le
    have hmul := mul_le_mul_of_nonneg_right hsub (pow_nonneg hq.1.le n)
    have hcancel : q⁻¹ ^ n * q ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq.1.ne', one_pow]
    linarith
  · have hle : (floorGeomSubseq q n : ℝ) ≤ q⁻¹ ^ n :=
      Nat.floor_le (pow_nonneg (inv_nonneg.mpr hq.1.le) n)
    have hmul := mul_le_mul_of_nonneg_right hle (pow_nonneg hq.1.le n)
    have hcancel : q⁻¹ ^ n * q ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq.1.ne', one_pow]
    linarith

/-- Consecutive ratio convergence `floorGeomSubseq q (n + 1) / floorGeomSubseq q n → q⁻¹` as
`n → ∞` for `q ∈ (0, 1)`. -/
theorem tendsto_floorGeomSubseq_div_succ {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (floorGeomSubseq q (n + 1) : ℝ) / (floorGeomSubseq q n : ℝ))
      atTop (𝓝 q⁻¹) := by
  have ha := tendsto_floorGeomSubseq_mul_pow hq
  have ha1 : Tendsto (fun n : ℕ ↦ (floorGeomSubseq q (n + 1) : ℝ) * q ^ (n + 1)) atTop (𝓝 1) :=
    ha.comp (tendsto_add_atTop_nat 1)
  have hquot : Tendsto (fun n : ℕ ↦
      ((floorGeomSubseq q (n + 1) : ℝ) * q ^ (n + 1)) /
        ((floorGeomSubseq q n : ℝ) * q ^ n) * q⁻¹) atTop (𝓝 q⁻¹) := by
    simpa using (ha1.div ha one_ne_zero).mul_const q⁻¹
  refine hquot.congr fun n ↦ ?_
  have hq0 : q ≠ 0 := hq.1.ne'
  have hqn0 : q ^ n ≠ 0 := pow_ne_zero n hq0
  rw [pow_succ]
  field_simp [hq0, hqn0]

/-- Eventual strict growth `floorGeomSubseq q n < floorGeomSubseq q (n + 1)` for `q ∈ (0, 1)`. -/
theorem eventually_floorGeomSubseq_lt_succ {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, floorGeomSubseq q n < floorGeomSubseq q (n + 1) := by
  have hgt : ∀ᶠ n in atTop,
      1 < (floorGeomSubseq q (n + 1) : ℝ) / (floorGeomSubseq q n : ℝ) :=
    (tendsto_floorGeomSubseq_div_succ hq).eventually (lt_mem_nhds ((one_lt_inv₀ hq.1).mpr hq.2))
  filter_upwards [hgt] with n hn
  have hpos : 0 < (floorGeomSubseq q n : ℝ) := Nat.cast_pos.mpr (floorGeomSubseq_pos hq n)
  exact Nat.cast_lt.mp ((one_lt_div hpos).mp hn)

/-- Eventual identity `geomBlockIndex (floorGeomSubseq q) (floorGeomSubseq q n) = n` for
`q ∈ (0, 1)`. -/
theorem eventually_geomBlockIndex_floorGeomSubseq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, geomBlockIndex (floorGeomSubseq q) (floorGeomSubseq q n) = n := by
  filter_upwards [eventually_ge_atTop 1, eventually_floorGeomSubseq_lt_succ hq] with n hn hlt
  exact geomBlockIndex_apply_of_lt_succ (monotoneOn_floorGeomSubseq hq)
    (tendsto_floorGeomSubseq_atTop hq) hn hlt

/-- Eventual identity `geomBlockRatio (floorGeomSubseq q) (floorGeomSubseq q n) = 1` for
`q ∈ (0, 1)`. -/
theorem eventually_geomBlockRatio_floorGeomSubseq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, geomBlockRatio (floorGeomSubseq q) (floorGeomSubseq q n) = 1 := by
  filter_upwards [eventually_ge_atTop 1, eventually_floorGeomSubseq_lt_succ hq] with n hn hlt
  exact geomBlockRatio_apply_of_lt_succ (monotoneOn_floorGeomSubseq hq)
    (tendsto_floorGeomSubseq_atTop hq) hn (floorGeomSubseq_pos hq n) hlt

end FloorGeomSubseq

/-! ### Megyesi's uniform merge theorem on `ℝ` and concrete Weibull benchmark -/

section MegyesiUniformMerge

/-- Raising any cumulative distribution function `H` to a positive real power `p > 0` yields a
cumulative distribution function. -/
theorem isCdf_rpow {H : ℝ → ℝ} (hH : IsCdf H) {p : ℝ} (hp : 0 < p) :
    IsCdf (fun x ↦ H x ^ p) := by
  have hcont : Continuous (fun u : ℝ ↦ u ^ p) := Real.continuous_rpow_const hp.le
  refine isCdf_iff.mpr ⟨fun x y hxy ↦ Real.rpow_le_rpow (hH.nonneg x) (hH.monotone hxy) hp.le,
    fun x ↦ hcont.continuousAt.comp_continuousWithinAt (hH.continuousWithinAt_Ici x),
    by simpa [Function.comp_def, Real.zero_rpow hp.ne'] using
      (hcont.tendsto 0).comp hH.tendsto_atBot,
    by simpa [Function.comp_def, Real.one_rpow] using (hcont.tendsto 1).comp hH.tendsto_atTop⟩

/-- Raising a continuous cumulative distribution function `H` to a positive real power `p > 0`
preserves both `ProbabilityTheory.IsCdf` and continuity on `ℝ`. -/
theorem isCdf_and_continuous_rpow {H : ℝ → ℝ} (hH_cdf : IsCdf H) (hH_cont : Continuous H)
    {p : ℝ} (hp : 0 < p) :
    IsCdf (fun x ↦ H x ^ p) ∧ Continuous (fun x ↦ H x ^ p) :=
  ⟨isCdf_rpow hH_cdf hp, (Real.continuous_rpow_const hp.le).comp hH_cont⟩

/-- Uniform convergence on `ℝ` in the positive real exponent for a continuous cumulative
distribution function `H`: if `0 < θ`, `0 < r`, and `ρ j → r`, then `x ↦ H x ^ (θ * ρ j)`
converges uniformly on `ℝ` to `x ↦ H x ^ (θ * r)`. -/
theorem tendstoUniformly_rpow_of_tendsto {H : ℝ → ℝ} (hH_cdf : IsCdf H)
    (hH_cont : Continuous H) {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 r)) :
    TendstoUniformly (fun j x ↦ H x ^ (θ * ρ j)) (fun x ↦ H x ^ (θ * r)) atTop := by
  have hθr : 0 < θ * r := mul_pos hθ hr
  obtain ⟨hφ_cdf, hφ_cont⟩ := isCdf_and_continuous_rpow hH_cdf hH_cont hθr
  have hev_pos : ∀ᶠ j in atTop, 0 < θ * ρ j :=
    (hρ.eventually (lt_mem_nhds hr)).mono fun j hj ↦ mul_pos hθ hj
  refine tendstoUniformly_of_monotone_tendsto
    (hev_pos.mono fun j hj ↦ (isCdf_rpow hH_cdf hj).monotone)
    (hev_pos.mono fun j hj x ↦ (isCdf_rpow hH_cdf hj).mem_Icc x)
    hφ_cdf.monotone hφ_cont hφ_cdf.tendsto_atBot hφ_cdf.tendsto_atTop fun x ↦ ?_
  exact tendsto_const_nhds.rpow (hρ.const_mul θ) (Or.inr hθr)

/-- Uniform supremum-norm continuity in the positive real exponent for a continuous cumulative
distribution function `H`: if `0 < θ`, `0 < r`, and `ρ j → r`, then
`sup_{x ∈ ℝ} |H x ^ (θ * ρ j) - H x ^ (θ * r)| → 0`. -/
theorem tendsto_sSup_abs_sub_rpow_of_tendsto {H : ℝ → ℝ} (hH_cdf : IsCdf H)
    (hH_cont : Continuous H) {θ r : ℝ} (hθ : 0 < θ) (hr : 0 < r) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝 r)) :
    Tendsto (fun j ↦ sSup (Set.range fun x : ℝ ↦ |H x ^ (θ * ρ j) - H x ^ (θ * r)|))
      atTop (𝓝 0) := by
  have hθr : 0 < θ * r := mul_pos hθ hr
  obtain ⟨hφ_cdf, hφ_cont⟩ := isCdf_and_continuous_rpow hH_cdf hH_cont hθr
  have hev_pos : ∀ᶠ j in atTop, 0 < θ * ρ j :=
    (hρ.eventually (lt_mem_nhds hr)).mono fun j hj ↦ mul_pos hθ hj
  refine tendsto_sSup_abs_sub_of_monotone_tendsto
    (hev_pos.mono fun j hj ↦ (isCdf_rpow hH_cdf hj).monotone)
    (hev_pos.mono fun j hj x ↦ (isCdf_rpow hH_cdf hj).mem_Icc x)
    hφ_cdf.monotone hφ_cont hφ_cdf.tendsto_atBot hφ_cdf.tendsto_atTop fun x ↦ ?_
  exact tendsto_const_nhds.rpow (hρ.const_mul θ) (Or.inr hθr)

private lemma bddAbove_range_abs_sub_of_mem_Icc {f g : ℝ → ℝ}
    (hf : ∀ x : ℝ, f x ∈ Set.Icc 0 1) (hg : ∀ x : ℝ, g x ∈ Set.Icc 0 1) :
    BddAbove (Set.range fun x : ℝ ↦ |f x - g x|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact abs_sub_le_iff.mpr ⟨by linarith [(hf x).2, (hg x).1], by linarith [(hg x).2, (hf x).1]⟩

private lemma tendsto_atTop_nhds_of_strictMono_subseq {u : ℕ → ℝ} {a : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, Tendsto (fun j ↦ u (φ (ψ j))) atTop (𝓝 a)) :
    Tendsto u atTop (𝓝 a) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let step : ℕ → ℕ := fun N ↦ Classical.choose (hfreq N)
  have hstep_ge (N : ℕ) : N ≤ step N := (Classical.choose_spec (hfreq N)).1
  have hstep_dist (N : ℕ) : ε ≤ dist (u (step N)) a := (Classical.choose_spec (hfreq N)).2
  let φ : ℕ → ℕ := fun j ↦ Nat.rec (step 0) (fun _ prev ↦ step (prev + 1)) j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ j)) (hstep_ge (φ j + 1))
  have hφ_dist (j : ℕ) : ε ≤ dist (u (φ j)) a := by
    cases j with
    | zero => exact hstep_dist 0
    | succ j => exact hstep_dist (φ j + 1)
  obtain ⟨ψ, hψ_lim⟩ := h φ hφ_mono
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hψ_lim ε hε
  exact (hJ J le_rfl).not_ge (hφ_dist (ψ J))

/-- **Megyesi's Uniform Merge Theorem on `ℝ`**: let `G : ℕ → ℝ → ℝ` be eventually monotone and
valued in `[0, 1]`, `H : ℝ → ℝ` be a continuous cumulative distribution function, `0 < θ`,
`1 ≤ c`, and `k : ℕ → ℕ` be a positive monotone-on-`[1, ∞)` block sequence tending to `+∞` with
`k (m + 1) / k m → c`. If along every strictly increasing subsequence `n'` whose block ratios
`geomBlockRatio k (n' j)` converge to `r ∈ [1, c]` one has pointwise convergence
`G (n' j) x → H x ^ (θ * r)` for all `x ∈ ℝ`, then
`sup_{x ∈ ℝ} |G n x - H x ^ (θ * geomBlockRatio k n)| → 0` as `n → ∞`. -/
theorem tendsto_sSup_abs_sub_rpow_of_subseq_tendsto {G : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {k : ℕ → ℕ}
    {c θ : ℝ} (hG_mono : ∀ᶠ n in atTop, Monotone (G n))
    (hG_bdd : ∀ᶠ n in atTop, ∀ x : ℝ, G n x ∈ Set.Icc 0 1)
    (hH_cdf : IsCdf H) (hH_cont : Continuous H) (hθ : 0 < θ) (hc : 1 ≤ c)
    (hk_mono : MonotoneOn k (Set.Ici 1)) (hk_pos : ∀ m ≥ 1, 0 < k m)
    (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun m : ℕ ↦ (k (m + 1) : ℝ) / (k m : ℝ)) atTop (𝓝 c))
    (hsubseq : ∀ (n' : ℕ → ℕ) (r : ℝ), StrictMono n' → r ∈ Set.Icc 1 c →
      Tendsto (fun j ↦ geomBlockRatio k (n' j)) atTop (𝓝 r) →
      ∀ x : ℝ, Tendsto (fun j ↦ G (n' j) x) atTop (𝓝 (H x ^ (θ * r)))) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦ |G n x - H x ^ (θ * geomBlockRatio k n)|))
      atTop (𝓝 0) := by
  refine tendsto_atTop_nhds_of_strictMono_subseq fun φ hφ ↦ ?_
  obtain ⟨ψ, r, hψ, hr, hρ⟩ :=
    exists_strictMono_tendsto_geomBlockRatio hk_mono hk_pos hk_top hc hk_ratio hφ
  let n' : ℕ → ℕ := fun j ↦ φ (ψ j)
  have hn' : StrictMono n' := hφ.comp hψ
  have hr_pos : 0 < r := zero_lt_one.trans_le hr.1
  have hθr_pos : 0 < θ * r := mul_pos hθ hr_pos
  obtain ⟨hHr_cdf, hHr_cont⟩ := isCdf_and_continuous_rpow hH_cdf hH_cont hθr_pos
  have hlim₁ : Tendsto (fun j ↦ sSup (Set.range fun x : ℝ ↦ |G (n' j) x - H x ^ (θ * r)|))
      atTop (𝓝 0) :=
    tendsto_sSup_abs_sub_of_monotone_tendsto (hn'.tendsto_atTop.eventually hG_mono)
      (hn'.tendsto_atTop.eventually hG_bdd) hHr_cdf.monotone hHr_cont
      hHr_cdf.tendsto_atBot hHr_cdf.tendsto_atTop (hsubseq n' r hn' hr hρ)
  have hlim₂ : Tendsto (fun j ↦
      sSup (Set.range fun x : ℝ ↦ |H x ^ (θ * geomBlockRatio k (n' j)) - H x ^ (θ * r)|))
      atTop (𝓝 0) :=
    tendsto_sSup_abs_sub_rpow_of_tendsto hH_cdf hH_cont hθ hr_pos hρ
  refine ⟨ψ, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlim₁.add hlim₂) (Eventually.of_forall fun j ↦ Real.sSup_nonneg ?_) ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact abs_nonneg _
  · have hev_ρ : ∀ᶠ j in atTop, 0 < θ * geomBlockRatio k (n' j) :=
      (hρ.eventually (lt_mem_nhds hr_pos)).mono fun j hj ↦ mul_pos hθ hj
    filter_upwards [hn'.tendsto_atTop.eventually hG_bdd, hev_ρ] with j hj_bdd hj_pos
    have hbdd₁ : BddAbove (Set.range fun x : ℝ ↦ |G (n' j) x - H x ^ (θ * r)|) :=
      bddAbove_range_abs_sub_of_mem_Icc hj_bdd hHr_cdf.mem_Icc
    have hbdd₂ : BddAbove (Set.range fun x : ℝ ↦
        |H x ^ (θ * geomBlockRatio k (n' j)) - H x ^ (θ * r)|) :=
      bddAbove_range_abs_sub_of_mem_Icc (isCdf_rpow hH_cdf hj_pos).mem_Icc hHr_cdf.mem_Icc
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    calc
      |G (n' j) x - H x ^ (θ * geomBlockRatio k (n' j))|
        ≤ |G (n' j) x - H x ^ (θ * r)| +
            |H x ^ (θ * geomBlockRatio k (n' j)) - H x ^ (θ * r)| := by
          simpa [abs_sub_comm (H x ^ (θ * r))] using
            abs_sub_le (G (n' j) x) (H x ^ (θ * r)) (H x ^ (θ * geomBlockRatio k (n' j)))
      _ ≤ sSup (Set.range fun y : ℝ ↦ |G (n' j) y - H y ^ (θ * r)|) +
            sSup (Set.range fun y : ℝ ↦
              |H y ^ (θ * geomBlockRatio k (n' j)) - H y ^ (θ * r)|) :=
          add_le_add (le_csSup hbdd₁ ⟨x, rfl⟩) (le_csSup hbdd₂ ⟨x, rfl⟩)

/-- Along the block-boundary subsequence `k m` itself, under eventual strict growth
`k m < k (m + 1)`, Megyesi's uniform merge theorem yields uniform convergence
`sup_{x ∈ ℝ} |G (k m) x - H x ^ θ| → 0` as `m → ∞`. -/
theorem tendsto_sSup_abs_sub_rpow_subseq_k {G : ℕ → ℝ → ℝ} {H : ℝ → ℝ} {k : ℕ → ℕ}
    {c θ : ℝ} (hG_mono : ∀ᶠ n in atTop, Monotone (G n))
    (hG_bdd : ∀ᶠ n in atTop, ∀ x : ℝ, G n x ∈ Set.Icc 0 1)
    (hH_cdf : IsCdf H) (hH_cont : Continuous H) (hθ : 0 < θ) (hc : 1 ≤ c)
    (hk_mono : MonotoneOn k (Set.Ici 1)) (hk_pos : ∀ m ≥ 1, 0 < k m)
    (hk_top : Tendsto k atTop atTop)
    (hk_ratio : Tendsto (fun m : ℕ ↦ (k (m + 1) : ℝ) / (k m : ℝ)) atTop (𝓝 c))
    (hk_strict : ∀ᶠ m in atTop, k m < k (m + 1))
    (hsubseq : ∀ (n' : ℕ → ℕ) (r : ℝ), StrictMono n' → r ∈ Set.Icc 1 c →
      Tendsto (fun j ↦ geomBlockRatio k (n' j)) atTop (𝓝 r) →
      ∀ x : ℝ, Tendsto (fun j ↦ G (n' j) x) atTop (𝓝 (H x ^ (θ * r)))) :
    Tendsto (fun m : ℕ ↦ sSup (Set.range fun x : ℝ ↦ |G (k m) x - H x ^ θ|))
      atTop (𝓝 0) := by
  have hmerge := (tendsto_sSup_abs_sub_rpow_of_subseq_tendsto hG_mono hG_bdd hH_cdf hH_cont hθ hc
    hk_mono hk_pos hk_top hk_ratio hsubseq).comp hk_top
  refine hmerge.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hk_strict] with m hm hlt
  dsimp only [Function.comp_apply]
  rw [geomBlockRatio_apply_of_lt_succ hk_mono hk_top hm (hk_pos m hm) hlt, mul_one]

private lemma isCdf_exp_min_zero : IsCdf (fun x : ℝ ↦ Real.exp (min x 0)) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (min x 0)) :=
    Real.continuous_exp.comp (continuous_id.min continuous_const)
  refine isCdf_iff.mpr ⟨fun x y hxy ↦ Real.exp_le_exp.mpr (min_le_min_right 0 hxy),
    fun x ↦ hcont.continuousWithinAt, ?_, ?_⟩
  · refine Real.tendsto_exp_atBot.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [min_eq_left hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [min_eq_right hx, Real.exp_zero]

private lemma tendsto_log_one_add_div_zero :
    Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hlog : HasDerivAt Real.log (1 + (0 : ℝ))⁻¹ (1 + 0) :=
    Real.hasDerivAt_log (by norm_num)
  simpa [Function.comp_def, Real.log_one, div_eq_inv_mul] using
    (hlog.comp (0 : ℝ) h1).tendsto_slope_zero

/-- Concrete intended-domain non-vacuity benchmark for Megyesi's uniform merge theorem: for every
`q ∈ (0, 1)` and `k = floorGeomSubseq q`, the normalized Uniform`(0, 1)` block-maximum cumulative
distribution functions `x ↦ (min (max (1 + q ^ m_n * x) 0) 1) ^ n` (`m_n = geomBlockIndex k n`)
merge uniformly on `ℝ` with `x ↦ exp (min x 0) ^ geomBlockRatio k n`. -/
theorem tendsto_sSup_abs_sub_uniformMax_floorGeomSubseq {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |(min (max (1 + q ^ geomBlockIndex (floorGeomSubseq q) n * x) 0) 1) ^ n -
        Real.exp (min x 0) ^ geomBlockRatio (floorGeomSubseq q) n|)) atTop (𝓝 0) := by
  let k : ℕ → ℕ := floorGeomSubseq q
  let G : ℕ → ℝ → ℝ := fun n x ↦ (min (max (1 + q ^ geomBlockIndex k n * x) 0) 1) ^ n
  let H : ℝ → ℝ := fun x ↦ Real.exp (min x 0)
  have hG_mono : ∀ᶠ n in atTop, Monotone (G n) := Eventually.of_forall fun n x y hxy ↦ by
    have hq_nn : 0 ≤ q ^ geomBlockIndex k n := pow_nonneg hq.1.le _
    have h1 : 1 + q ^ geomBlockIndex k n * x ≤ 1 + q ^ geomBlockIndex k n * y := by
      linarith [mul_le_mul_of_nonneg_left hxy hq_nn]
    exact pow_le_pow_left₀ (le_min (le_max_right _ _) zero_le_one)
      (min_le_min_right 1 (max_le_max_right 0 h1)) n
  have hG_bdd : ∀ᶠ n in atTop, ∀ x : ℝ, G n x ∈ Set.Icc 0 1 := Eventually.of_forall fun n x ↦
    ⟨pow_nonneg (le_min (le_max_right _ _) zero_le_one) n,
      pow_le_one₀ (le_min (le_max_right _ _) zero_le_one) (min_le_right _ _)⟩
  have hH_cont : Continuous H := Real.continuous_exp.comp (continuous_id.min continuous_const)
  have hc : 1 ≤ q⁻¹ := ((one_lt_inv₀ hq.1).mpr hq.2).le
  have hmerge := tendsto_sSup_abs_sub_rpow_of_subseq_tendsto (G := G) (H := H) (k := k)
    (c := q⁻¹) (θ := 1) hG_mono hG_bdd isCdf_exp_min_zero hH_cont zero_lt_one hc
    (monotoneOn_floorGeomSubseq hq) (fun m _ ↦ floorGeomSubseq_pos hq m)
    (tendsto_floorGeomSubseq_atTop hq) (tendsto_floorGeomSubseq_div_succ hq) ?_
  · simpa [G, H, k, one_mul] using hmerge
  · intro n' r hn' _ hρ x
    rw [one_mul]
    by_cases hx : 0 ≤ x
    · refine tendsto_const_nhds.congr fun j ↦ ?_
      have hge1 : 1 ≤ 1 + q ^ geomBlockIndex k (n' j) * x :=
        le_add_of_nonneg_right (mul_nonneg (pow_nonneg hq.1.le _) hx)
      have hclamp : min (max (1 + q ^ geomBlockIndex k (n' j) * x) 0) 1 = 1 :=
        min_eq_right (hge1.trans (le_max_left _ _))
      simp [G, H, hclamp, min_eq_right hx]
    · push Not at hx
      let m' : ℕ → ℕ := fun j ↦ geomBlockIndex k (n' j)
      have hm'_top : Tendsto m' atTop atTop :=
        (tendsto_geomBlockIndex_atTop (tendsto_floorGeomSubseq_atTop hq)).comp hn'.tendsto_atTop
      let u : ℕ → ℝ := fun j ↦ q ^ m' j * x
      have hu_lim : Tendsto u atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).comp hm'_top).mul_const x
      have hu_nhds : Tendsto u atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim <|
          Eventually.of_forall fun j ↦ mul_ne_zero (pow_ne_zero _ hq.1.ne') hx.ne
      have hslope : Tendsto (fun j ↦ Real.log (1 + u j) / u j) atTop (𝓝 1) :=
        tendsto_log_one_add_div_zero.comp hu_nhds
      have hnu_lim : Tendsto (fun j ↦ (n' j : ℝ) * u j) atTop (𝓝 (r * x)) := by
        have hprod : Tendsto (fun j ↦
            ((k (m' j) : ℝ) * q ^ m' j) * geomBlockRatio k (n' j) * x) atTop (𝓝 (r * x)) := by
          simpa using
            (((tendsto_floorGeomSubseq_mul_pow hq).comp hm'_top).mul hρ).mul_const x
        refine hprod.congr' ?_
        filter_upwards [hn'.tendsto_atTop.eventually_ge_atTop (k 1)] with j hj
        dsimp [u, m']
        have hmul_eq := mul_geomBlockRatio (monotoneOn_floorGeomSubseq hq)
          (tendsto_floorGeomSubseq_atTop hq) (floorGeomSubseq_pos hq 1) hj
        calc
          (k (geomBlockIndex k (n' j)) : ℝ) * q ^ geomBlockIndex k (n' j) *
              geomBlockRatio k (n' j) * x
            = ((k (geomBlockIndex k (n' j)) : ℝ) * geomBlockRatio k (n' j)) *
                (q ^ geomBlockIndex k (n' j) * x) := by ring
          _ = (n' j : ℝ) * (q ^ geomBlockIndex k (n' j) * x) := by rw [hmul_eq]
      have hexp_lim : Tendsto (fun j ↦ Real.exp ((n' j : ℝ) * Real.log (1 + u j)))
          atTop (𝓝 (Real.exp (r * x))) := by
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        have hprod := (hnu_lim.mul hslope)
        rw [mul_one] at hprod
        refine hprod.congr fun j ↦ ?_
        have hu_ne : u j ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.1.ne') hx.ne
        exact mul_div_cancel₀ _ hu_ne |> fun h ↦ by
          calc
            (n' j : ℝ) * u j * (Real.log (1 + u j) / u j)
              = (n' j : ℝ) * (u j * (Real.log (1 + u j) / u j)) := by ring
            _ = (n' j : ℝ) * Real.log (1 + u j) := by rw [h]
      have hHr_eq : H x ^ r = Real.exp (r * x) := by
        dsimp [H]
        rw [min_eq_left hx.le, ← Real.exp_mul, mul_comm]
      rw [hHr_eq]
      refine hexp_lim.congr' ?_
      filter_upwards [hu_lim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with j hj
      have hu_neg : u j < 0 := mul_neg_of_pos_of_neg (pow_pos hq.1 _) hx
      have hpos : 0 < 1 + u j := by linarith
      have hlt1 : 1 + u j < 1 := by linarith
      have hclamp : min (max (1 + u j) 0) 1 = 1 + u j := by
        rw [max_eq_left hpos.le, min_eq_left hlt1.le]
      have hpow_eq : Real.exp ((n' j : ℝ) * Real.log (1 + u j)) = (1 + u j) ^ n' j := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
      dsimp [G, u, m'] at hclamp hpow_eq ⊢
      rw [hclamp, hpow_eq]

end MegyesiUniformMerge

end PaperLib.ProbabilityTheory
