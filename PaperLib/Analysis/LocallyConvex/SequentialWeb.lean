module

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import Mathlib.Analysis.LocallyConvex.Bounded

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Mackey Convergence Condition, Strictly Barrelled Spaces, and Sequential Webs

This module formalizes Robertson webs, tight (strict) webs, De Wilde réseaux webs, strict
réseaux, the Mackey convergence condition, strictly barrelled spaces, and Gilsdorf's sequential
webs, including Gilsdorf's
characterization of sequential webs via strict webs, local completeness, and Mackey convergence
(`HasSequentialWeb.of_tightWeb_of_convenientSpace_of_mackeyConvergence`).

## Main declarations

- `HasMackeyConvergenceCondition`: spaces in which every null sequence is Mackey null.
- `RobertsonWeb`, `RobertsonWeb.strand`, `RobertsonWeb.IsOrdered`, `RobertsonWeb.IsTypeC`,
  `RobertsonWeb.IsTight`, `RobertsonWeb.IsCompatible`, `RobertsonWeb.IsSequential`,
  `HasSequentialWeb`, `StrictlyBarrelledSpace`: Robertson webs, tight/compatible/sequential webs,
  and strictly barrelled spaces.
- `ReseauWeb`, `ReseauWeb.strand`, `ReseauWeb.IsOrdered`, `ReseauWeb.IsTypeC`,
  `ReseauWeb.IsStrict`: De Wilde réseaux webs and strict réseaux.
- `RobertsonWeb.IsTight.isCompatible`, `HasMackeyConvergenceCondition.of_hasSequentialWeb`,
  `RobertsonWeb.isSequential_of_isTight`,
  `HasSequentialWeb.of_tightWeb_of_convenientSpace_of_mackeyConvergence`: Gilsdorf's necessary and
  sufficient conditions for sequential webs.
-/

public section

open Bornology Filter Function Set Topology
open scoped BigOperators Pointwise

section InternalHelpers

private lemma absConvex_half_smul_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Set E} (hs : AbsConvex ℝ s) : (1 / 2 : ℝ) • s + (1 / 2 : ℝ) • s ⊆ s := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  exact hs.2 hx hy (by positivity) (by positivity) (by norm_num)

private lemma absConvex_pow_half_smul_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : ℕ → Set E} (hstep : ∀ k, W (k + 1) ⊆ (1 / 2 : ℝ) • W k) (k d : ℕ) :
    W (k + d) ⊆ ((1 / 2 : ℝ) ^ d) • W k := by
  induction d with
  | zero => simp
  | succ d ih =>
    refine (hstep (k + d)).trans ((smul_set_mono ih).trans ?_)
    rw [smul_smul, pow_succ']

private lemma exists_closedAbsConvexHull_banachDisk_of_mackeyNull {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T1Space E] [ConvenientSpace E]
    {x : ℕ → E} (hx : MackeyTendsto x atTop 0) :
    ∃ B : Set E, IsBanachDisk B ∧
      ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ n, x n ∈ r n • B := by
  rcases hx with ⟨B₀, hB₀, lam, hlam, hev⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let S : Set E := B₀ ∪ (Finset.range N : Set ℕ).image (fun n ↦ (2 : ℝ) ^ n • x n)
  have hS_bdd : IsVonNBounded ℝ S :=
    hB₀.isVonNBounded.union
      ((Finset.finite_toSet (Finset.range N)).image (fun n ↦ (2 : ℝ) ^ n • x n)).isVonNBounded
  obtain ⟨B, hBc, hSB⟩ := exists_isClosedBoundedDisk_superset hS_bdd
  have hB_banach : IsBanachDisk B := ConvenientSpace.isBanachDisk_of_isClosedBoundedDisk hBc
  let r : ℕ → ℝ := fun n ↦ |lam n| + (1 / 2 : ℝ) ^ n
  refine ⟨B, hB_banach, r, fun n ↦ by positivity, ?_, fun n ↦ ?_⟩
  · simpa [r] using hlam.abs.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
  · by_cases hn : n < N
    · have h2x : (2 : ℝ) ^ n • x n ∈ B :=
        hSB (Or.inr (mem_image_of_mem _ (Finset.mem_coe.mpr (Finset.mem_range.mpr hn))))
      have hx_half : x n ∈ ((1 / 2 : ℝ) ^ n) • B :=
        ⟨(2 : ℝ) ^ n • x n, h2x, by
          dsimp only
          rw [smul_smul, one_div, inv_pow, inv_mul_cancel₀ (by positivity), one_smul]⟩
      refine hB_banach.balanced.smul_mono ?_ hx_half
      have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      simp only [r, Real.norm_eq_abs, abs_of_nonneg hnonneg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |lam n| + (1 / 2 : ℝ) ^ n)]
      linarith [abs_nonneg (lam n)]
    · have hmem : x n ∈ lam n • B := by
        simpa using smul_set_mono (subset_union_left.trans hSB) (hN n (not_lt.mp hn))
      refine hB_banach.balanced.smul_mono ?_ hmem
      simp only [r, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |lam n| + (1 / 2 : ℝ) ^ n)]
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]

private noncomputable def lastLeIndex {M : ℕ → ℕ} (hM : StrictMono M) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM.id_le (n + 1))⟩ :
    ∃ k, n < M (k + 1))

private lemma lastLeIndex_le {M : ℕ → ℕ} (hM : StrictMono M) {n : ℕ} (h0 : M 0 ≤ n) :
    M (lastLeIndex hM n) ≤ n := by
  classical
  cases h : lastLeIndex hM n with
  | zero => exact h0
  | succ j =>
    by_contra! hlt
    exact Nat.find_min _ (show j < Nat.find _ by change j < lastLeIndex hM n; omega) hlt

private lemma le_lastLeIndex {M : ℕ → ℕ} (hM : StrictMono M) {K n : ℕ} (hK : M K ≤ n) :
    K ≤ lastLeIndex hM n := by
  classical
  have hspec : n < M (lastLeIndex hM n + 1) :=
    Nat.find_spec (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM.id_le (n + 1))⟩ :
      ∃ k, n < M (k + 1))
  exact Nat.lt_succ_iff.mp (hM.lt_iff_lt.mp (hK.trans_lt hspec))

end InternalHelpers

section MackeyConvergenceCondition

/-- A real topological vector space `E` satisfies the **Mackey convergence condition**
(`HasMackeyConvergenceCondition E`) if every topological null sequence in `E` Mackey-converges
to `0`. -/
class HasMackeyConvergenceCondition (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : Prop where
  /-- Every null sequence in `E` Mackey-converges to `0`. -/
  mackeyTendsto_of_tendsto_zero : ∀ u : ℕ → E, Tendsto u atTop (𝓝 0) → MackeyTendsto u atTop 0

/-- Characterization of `HasMackeyConvergenceCondition`. -/
theorem hasMackeyConvergenceCondition_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] :
    HasMackeyConvergenceCondition E ↔
      ∀ u : ℕ → E, Tendsto u atTop (𝓝 0) → MackeyTendsto u atTop 0 :=
  ⟨fun h ↦ h.mackeyTendsto_of_tendsto_zero, fun h ↦ ⟨h⟩⟩

/-- In a first-countable locally convex real TVS, every null sequence Mackey-converges to `0`. -/
instance HasMackeyConvergenceCondition.of_firstCountableTopology {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] :
    HasMackeyConvergenceCondition E := by
  classical
  refine ⟨fun u hu ↦ ?_⟩
  obtain ⟨U, hU_basis, -⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero E
  let W : ℕ → Set E := fun k ↦ balancedCore ℝ (U k)
  have hW_mem : ∀ k, W k ∈ 𝓝 (0 : E) := fun k ↦
    balancedCore_mem_nhds_zero (hU_basis.mem_of_mem trivial)
  have hW_anti : Antitone W := fun i j hij ↦ balancedCore_mono (hU_basis.antitone hij)
  have hW_sub : ∀ k, W k ⊆ U k := fun k ↦ balancedCore_subset (U k)
  have hN_ex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, u n ∈ ((1 / ((k : ℝ) + 1)) : ℝ) • W k := fun k ↦
    eventually_atTop.mp (hu.eventually_mem
      ((set_smul_mem_nhds_zero_iff (by positivity : (1 / ((k : ℝ) + 1) : ℝ) ≠ 0)).mpr (hW_mem k)))
  choose N hN using hN_ex
  let M : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ by
    change M k < max (M k + 1) (N (k + 1)); omega
  have hM_ge : ∀ k, N k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let kOf : ℕ → ℕ := lastLeIndex hM_strict
  let lam : ℕ → ℝ := fun n ↦ 1 / ((kOf n : ℝ) + 1)
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨M K, fun n hn ↦ ?_⟩
    have hlam_pos : 0 < lam n := by simp only [lam]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (le_lastLeIndex hM_strict hn) 1)) hK
  let b : ℕ → E := fun n ↦ (lam n)⁻¹ • u n
  have hb_mem : ∀ n, M 0 ≤ n → b n ∈ W (kOf n) := fun n hn0 ↦ by
    obtain ⟨w, hw, hwu⟩ := hN (kOf n) n ((hM_ge _).trans (lastLeIndex_le hM_strict hn0))
    dsimp only at hwu
    change (lam n)⁻¹ • u n ∈ W (kOf n)
    rw [← hwu, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    exact hw
  have hb_bdd : IsVonNBounded ℝ (Set.range b) := by
    rw [(nhds_basis_balanced ℝ E).isVonNBounded_iff]
    rintro V ⟨hV_mem, hV_bal⟩
    obtain ⟨K, hKV⟩ := hU_basis.mem_iff.mp hV_mem
    have hfin_bdd : IsVonNBounded ℝ ((Finset.range (M K) : Set ℕ).image b) :=
      ((Finset.finite_toSet (Finset.range (M K))).image b).isVonNBounded
    obtain ⟨r₁, _, hr₁⟩ := (hfin_bdd hV_mem).exists_pos
    refine Absorbs.of_norm ⟨max r₁ 1, fun c hc z hz ↦ ?_⟩
    rcases hz with ⟨n, rfl⟩
    rcases lt_or_ge n (M K) with hn | hn
    · exact hr₁ c ((le_max_left r₁ 1).trans hc)
        (mem_image_of_mem b (Finset.mem_coe.mpr (Finset.mem_range.mpr hn)))
    · have hK_le : K ≤ kOf n := le_lastLeIndex hM_strict hn
      have hn0 : M 0 ≤ n := (hM_strict.monotone (Nat.zero_le K)).trans hn
      have hc1 : 1 ≤ ‖c‖ := (le_max_right r₁ 1).trans hc
      have hbn : b n ∈ V := hKV (hW_sub K (hW_anti hK_le (hb_mem n hn0)))
      have hc0 : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hc1)
      exact ⟨c⁻¹ • b n, hV_bal.smul_mem (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hc1) hbn,
        smul_inv_smul₀ hc0 (b n)⟩
  refine ⟨absConvexHull ℝ (insert (0 : E) (Set.range b)),
    ⟨subset_absConvexHull (mem_insert 0 _), balanced_absConvexHull, convex_absConvexHull,
      (hb_bdd.insert 0).absConvexHull⟩,
    lam, hlam_tendsto, Eventually.of_forall fun n ↦ ?_⟩
  have hlam_pos : 0 < lam n := by simp only [lam]; positivity
  refine ⟨b n, subset_absConvexHull (mem_insert_of_mem 0 (mem_range_self n)), ?_⟩
  simp [b, smul_smul, mul_inv_cancel₀ hlam_pos.ne']

end MackeyConvergenceCondition

section WebDefinitions

/-- A subset `B` of a real vector space `E` **absorbs `A`** (`AbsorbsIn E A B`) if every
element of `A` is absorbed by `B`. -/
@[expose] def AbsorbsIn (E : Type*) [AddCommGroup E] [Module ℝ E] (A B : Set E) : Prop :=
  ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ ∀ c : ℝ, r ≤ ‖c‖ → x ∈ c • B

/-- `B` is absorbent in `E` iff `B` absorbs `Set.univ`. -/
theorem absorbent_iff_absorbsIn_univ {E : Type*} [AddCommGroup E] [Module ℝ E] {B : Set E} :
    Absorbent ℝ B ↔ AbsorbsIn E univ B := by
  refine ⟨fun hB x _ ↦ ?_, fun hB x ↦ ?_⟩
  · obtain ⟨r, hr_pos, hr⟩ := (hB x).exists_pos
    exact ⟨r, hr_pos, fun c hc ↦ hr c hc rfl⟩
  · obtain ⟨r, _, hr⟩ := hB x (mem_univ x)
    exact Absorbs.of_norm ⟨r, fun c hc z hz ↦ (mem_singleton_iff.mp hz) ▸ hr c hc⟩

/-- An absolutely convex **Robertson web** (`RobertsonWeb E`) on a real topological vector space
`E` consists of layers `sets k : (Fin (k + 1) → ℕ) → Set E` of absolutely convex subsets
satisfying `W_{n₁⋯n_{k+1}} + W_{n₁⋯n_{k+1}} ⊆ W_{n₁⋯n_k}`, top-level absorption of `E`,
and stepwise absorption of `W_{n₁⋯n_k}` by `⋃ n, W_{n₁⋯n_k n}`. -/
structure RobertsonWeb (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] where
  /-- Web set assigned to each tuple `t : Fin (k + 1) → ℕ` of length `k + 1`. -/
  sets : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set E
  /-- Every web set is absolutely convex over `ℝ`. -/
  absConvex : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), AbsConvex ℝ (sets k t)
  /-- Stepwise halving inclusion `W_{n₁⋯n_{k+1}} + W_{n₁⋯n_{k+1}} ⊆ W_{n₁⋯n_k}`. -/
  add_subset : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ) (n : ℕ),
    sets (k + 1) (Fin.snoc t n) + sets (k + 1) (Fin.snoc t n) ⊆ sets k t
  /-- Top-level union `⋃ n₀, W_{n₀}` is absorbing in `E`. -/
  absorbent_zero : Absorbent ℝ (⋃ n₀ : ℕ, sets 0 (fun _ ↦ n₀))
  /-- Stepwise union `⋃ n, W_{n₁⋯n_{k+1}}` is absorbing in `W_{n₁⋯n_k}`. -/
  absorbsIn_succ : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ),
    AbsorbsIn E (sets k t) (⋃ n : ℕ, sets (k + 1) (Fin.snoc t n))

namespace RobertsonWeb
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The `k`-th **strand** set `W.strand s k = W.sets k (fun i ↦ s i)` along `s : ℕ → ℕ`. -/
@[expose] def strand (W : RobertsonWeb E) (s : ℕ → ℕ) (k : ℕ) : Set E :=
  W.sets k (fun i ↦ s i)

/-- Evaluation of `W.strand s k`. -/
@[simp, grind =] lemma strand_apply (W : RobertsonWeb E) (s : ℕ → ℕ) (k : ℕ) :
    W.strand s k = W.sets k (fun i ↦ s i) := rfl

/-- Along any strand of an absolutely convex Robertson web, `W_{k+1}(s) ⊆ (1 / 2) • W_k(s)`. -/
theorem strand_succ_subset_half_smul (W : RobertsonWeb E) (s : ℕ → ℕ) (k : ℕ) :
    W.strand s (k + 1) ⊆ (1 / 2 : ℝ) • W.strand s k := by
  intro x hx
  have h1 : x + x ∈ W.strand s k := by
    have heq : Fin.snoc (fun i : Fin (k + 1) ↦ s i) (s (k + 1)) =
        fun i : Fin (k + 2) ↦ s i :=
      funext (Fin.lastCases (by simp) fun j ↦ by simp)
    refine W.add_subset k (fun i ↦ s i) (s (k + 1)) ?_
    rw [heq]; exact add_mem_add hx hx
  refine ⟨x + x, h1, ?_⟩
  dsimp only
  rw [← two_smul ℝ x, smul_smul]; norm_num

/-- Iterated dyadic nesting along any strand: `W_{k+d}(s) ⊆ (1 / 2) ^ d • W_k(s)`. -/
theorem strand_add_subset_pow_half_smul (W : RobertsonWeb E) (s : ℕ → ℕ) (k d : ℕ) :
    W.strand s (k + d) ⊆ ((1 / 2 : ℝ) ^ d) • W.strand s k :=
  absConvex_pow_half_smul_subset (W.strand_succ_subset_half_smul s) k d

/-- A Robertson web `W` is **ordered** (`W.IsOrdered`) if componentwise `r ≤ s` on `Fin (k + 1)`
implies `W.sets k r ⊆ W.sets k s`. -/
@[expose] def IsOrdered (W : RobertsonWeb E) : Prop :=
  ∀ (k : ℕ) (r s : Fin (k + 1) → ℕ), (∀ i, r i ≤ s i) → W.sets k r ⊆ W.sets k s

/-- A Robertson web `W` is of **type (c)** (`W.IsTypeC`) if for every strand `s` and every choice
`x k ∈ W.strand s k`, the series `∑' k, x k` converges in `E`. -/
@[expose] def IsTypeC (W : RobertsonWeb E) : Prop :=
  ∀ (s : ℕ → ℕ) (x : ℕ → E), (∀ k, x k ∈ W.strand s k) → Summable x

/-- A Robertson web `W` is **tight** (`W.IsTight`) if for every strand `s` and every choice
`x k ∈ W.strand s k`, the series `∑' k, x k` converges in `E` and for every `k ≥ 1`, the tail
sum `∑' r, x (k + 1 + r)` belongs to `W.strand s (k - 1)` (matching `[WR, p. 715]` where
1-indexed `∑_{r = k + 1}^∞ x_r ∈ W_{k - 1}` for `k ≥ 2` corresponds to `k - 1 ≥ 0` in 0-based
indexing, and in particular `∑_{r = k + 2}^∞ x_r ∈ W_k` for all `k : ℕ`). -/
@[expose] def IsTight (W : RobertsonWeb E) : Prop :=
  ∀ (s : ℕ → ℕ) (x : ℕ → E), (∀ k, x k ∈ W.strand s k) →
    ∃ v : ℕ → E, (∀ m, HasSum (fun r ↦ x (m + r)) (v m)) ∧ ∀ k : ℕ, v (k + 2) ∈ W.strand s k

/-- A tight Robertson web is of type (c). -/
theorem IsTight.isTypeC {W : RobertsonWeb E} (hW : W.IsTight) : W.IsTypeC := fun s x hx ↦
  let ⟨v, hv, _⟩ := hW s x hx
  ⟨v 0, by simpa using hv 0⟩

/-- A Robertson web `W` is **compatible** with the topology of `E` (`W.IsCompatible`) if every
`0`-neighborhood `V` contains `W.strand s K` for some `K` (and hence for all `k ≥ K`). -/
@[expose] def IsCompatible (W : RobertsonWeb E) : Prop :=
  ∀ (V : Set E), V ∈ 𝓝 (0 : E) → ∀ s : ℕ → ℕ, ∃ K : ℕ, W.strand s K ⊆ V

/-- In a compatible Robertson web over a TVS with continuous scalar multiplication, every strand is
eventually contained in any `0`-neighborhood. -/
theorem IsCompatible.eventually_subset [ContinuousSMul ℝ E] {W : RobertsonWeb E}
    (hW : W.IsCompatible) {V : Set E} (hV : V ∈ 𝓝 (0 : E)) (s : ℕ → ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, W.strand s k ⊆ V := by
  obtain ⟨V₀, ⟨hV₀_mem, hV₀_bal⟩, hV₀_sub⟩ := (nhds_basis_balanced ℝ E).mem_iff.mp hV
  obtain ⟨K, hK⟩ := hW V₀ hV₀_mem s
  refine ⟨K, fun k hk x hx ↦ hV₀_sub ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rcases W.strand_add_subset_pow_half_smul s K d hx with ⟨y, hy, rfl⟩
  have hmem : ((1 / 2 : ℝ) ^ d) • y ∈ W.strand s K :=
    (W.absConvex K _).1.smul_mem
      (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_one₀ (by positivity) (by norm_num)) hy
  exact hK hmem

/-- A Robertson web `W` is **sequential** (`W.IsSequential`) if it is compatible and for every
null sequence `x : ℕ → E`, there exists a strand `s` such that for each `k`, `x n ∈ W.strand s k`
eventually in `n`. -/
@[expose] def IsSequential (W : RobertsonWeb E) : Prop :=
  W.IsCompatible ∧
    ∀ x : ℕ → E, Tendsto x atTop (𝓝 0) → ∃ s : ℕ → ℕ, ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, x n ∈ W.strand s k

end RobertsonWeb

/-- A real topological vector space `E` **has a sequential web** (`HasSequentialWeb E`) if it
admits an absolutely convex sequential Robertson web. -/
class HasSequentialWeb (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : Prop where
  /-- Existence of an absolutely convex sequential Robertson web on `E`. -/
  nonempty_sequentialWeb : ∃ W : RobertsonWeb E, W.IsSequential

/-- Characterization of `HasSequentialWeb E`. -/
theorem hasSequentialWeb_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :
    HasSequentialWeb E ↔ ∃ W : RobertsonWeb E, W.IsSequential :=
  ⟨fun h ↦ h.nonempty_sequentialWeb, fun h ↦ ⟨h⟩⟩

/-- A real topological vector space `E` is **strictly barrelled** (`StrictlyBarrelledSpace E`,
Valdivia `[QLB, p. 160]`) if for every ordered absolutely convex Robertson web `W` on `E`,
there exists a strand `s` such that `closure (W.strand s k)` is a `0`-neighborhood in `E` for
every `k : ℕ`. -/
class StrictlyBarrelledSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] : Prop where
  /-- Every ordered absolutely convex Robertson web has a strand whose closures are
  `0`-neighborhoods. -/
  exists_strand_closure_mem_nhds :
    ∀ W : RobertsonWeb E, W.IsOrdered → ∃ s : ℕ → ℕ, ∀ k : ℕ, closure (W.strand s k) ∈ 𝓝 (0 : E)

/-- Characterization of `StrictlyBarrelledSpace E`. -/
theorem strictlyBarrelledSpace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] :
    StrictlyBarrelledSpace E ↔
      ∀ W : RobertsonWeb E, W.IsOrdered →
        ∃ s : ℕ → ℕ, ∀ k : ℕ, closure (W.strand s k) ∈ 𝓝 (0 : E) :=
  ⟨fun h ↦ h.exists_strand_closure_mem_nhds, fun h ↦ ⟨h⟩⟩

/-- An absolutely convex **De Wilde réseaux web** (`ReseauWeb E`) on `E`: `⋃ n₀, A_{n₀} = univ`
and `⋃ n, A_{n₁⋯n_{k+1}} = A_{n₁⋯n_k}` with each `A_{n₁⋯n_k}` absolutely convex over `ℝ`. -/
structure ReseauWeb (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] where
  /-- Réseau set assigned to each tuple `t : Fin (k + 1) → ℕ` of length `k + 1`. -/
  sets : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set E
  /-- Every réseau set is absolutely convex over `ℝ`. -/
  absConvex : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), AbsConvex ℝ (sets k t)
  /-- Top-level equality `⋃ n₀, A_{n₀} = univ`. -/
  iUnion_zero : (⋃ n₀ : ℕ, sets 0 (fun _ ↦ n₀)) = univ
  /-- Stepwise equality `⋃ n, A_{n₁⋯n_{k+1}} = A_{n₁⋯n_k}`. -/
  iUnion_succ : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ),
    (⋃ n : ℕ, sets (k + 1) (Fin.snoc t n)) = sets k t

namespace ReseauWeb
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The `k`-th **strand** set `R.strand s k = R.sets k (fun i ↦ s i)` along `s : ℕ → ℕ`. -/
@[expose] def strand (R : ReseauWeb E) (s : ℕ → ℕ) (k : ℕ) : Set E :=
  R.sets k (fun i ↦ s i)

/-- Evaluation of `R.strand s k`. -/
@[simp, grind =] lemma strand_apply (R : ReseauWeb E) (s : ℕ → ℕ) (k : ℕ) :
    R.strand s k = R.sets k (fun i ↦ s i) := rfl

/-- Stepwise nesting along any strand of a réseaux web: `R.strand s (k + 1) ⊆ R.strand s k`. -/
theorem strand_succ_subset (R : ReseauWeb E) (s : ℕ → ℕ) (k : ℕ) :
    R.strand s (k + 1) ⊆ R.strand s k := by
  rw [strand_apply, strand_apply, ← R.iUnion_succ k (fun i ↦ s i)]
  refine subset_iUnion_of_subset (s (k + 1)) ?_
  have heq : Fin.snoc (fun i : Fin (k + 1) ↦ s i) (s (k + 1)) = fun i : Fin (k + 2) ↦ s i :=
    funext (Fin.lastCases (by simp) fun j ↦ by simp)
  rw [heq]

/-- A réseaux web `R` is **ordered** (`R.IsOrdered`) if componentwise `r ≤ s` on `Fin (k + 1)`
implies `R.sets k r ⊆ R.sets k s`. -/
@[expose] def IsOrdered (R : ReseauWeb E) : Prop :=
  ∀ (k : ℕ) (r s : Fin (k + 1) → ℕ), (∀ i, r i ≤ s i) → R.sets k r ⊆ R.sets k s

/-- A réseaux web `R` is **strict** (`R.IsStrict`) if for every strand `s`, there exists a
sequence `lam : ℕ → ℝ` with `∀ k, 0 < lam k` such that for any `x : ℕ → E` with
`∀ k, x k ∈ R.strand s k` and `μ : ℕ → ℝ` with `∀ k, |μ k| ≤ lam k`, the series
`∑' k, μ k • x k` converges in `E` and every tail sum `∑' r, μ (p + r) • x (p + r)` belongs
to `R.strand s p`. -/
@[expose] def IsStrict (R : ReseauWeb E) : Prop :=
  ∀ s : ℕ → ℕ, ∃ lam : ℕ → ℝ, (∀ k, 0 < lam k) ∧
    ∀ (x : ℕ → E) (μ : ℕ → ℝ),
      (∀ k, x k ∈ R.strand s k) → (∀ k, |μ k| ≤ lam k) →
        ∃ v : ℕ → E, (∀ p, HasSum (fun r ↦ μ (p + r) • x (p + r)) (v p)) ∧
          ∀ p : ℕ, v p ∈ R.strand s p

end ReseauWeb

end WebDefinitions

section TightAndSequentialTheorems

/-- Every tight Robertson web on a TVS is compatible with the topology. -/
theorem RobertsonWeb.IsTight.isCompatible {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {W : RobertsonWeb E} (hW : W.IsTight) :
    W.IsCompatible := by
  intro V hV s
  by_contra! hnot
  choose y hy_mem hy_not using fun k ↦ not_subset.mp (hnot k)
  obtain ⟨v, hv, _⟩ := hW s y hy_mem
  have hsum : Summable y := ⟨v 0, by simpa using hv 0⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hsum.tendsto_atTop_zero.eventually_mem hV)
  exact hy_not K (hK K le_rfl)

/-- **Gilsdorf's Necessary Condition (`[TG, Thm. 12, p. 477]`)**: every Hausdorff locally convex
space with a sequential web satisfies the Mackey convergence condition. -/
instance HasMackeyConvergenceCondition.of_hasSequentialWeb {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [HasSequentialWeb E] :
    HasMackeyConvergenceCondition E := by
  classical
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨W, hW_comp, hW_seq⟩ := HasSequentialWeb.nonempty_sequentialWeb (E := E)
  obtain ⟨s, hs⟩ := hW_seq x hx
  choose N hN using hs
  let M : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hM_strict : StrictMono M := strictMono_nat_of_lt_succ fun k ↦ by
    change M k < max (M k + 1) (N (k + 1)); omega
  have hM_ge : ∀ k, N k ≤ M k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hM2_strict : StrictMono (fun k ↦ M (2 * k)) := fun a b hab ↦ hM_strict (by omega)
  let kOf : ℕ → ℕ := lastLeIndex hM2_strict
  let lam : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (kOf n)
  let z : ℕ → E := fun n ↦ (2 : ℝ) ^ (kOf n) • x n
  have hz_mem : ∀ n, M 0 ≤ n → z n ∈ W.strand s (kOf n) := fun n hn ↦ by
    have hxn_2k : x n ∈ W.strand s (2 * kOf n) :=
      hN (2 * kOf n) n ((hM_ge _).trans (lastLeIndex_le hM2_strict (by simpa using hn)))
    have h2k : 2 * kOf n = kOf n + kOf n := by omega
    rw [h2k] at hxn_2k
    rcases W.strand_add_subset_pow_half_smul s (kOf n) (kOf n) hxn_2k with ⟨w, hw, hwx⟩
    have hzw : z n = w := by
      dsimp only [z]
      rw [← hwx, one_div, inv_pow, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rwa [hzw]
  have hz_tendsto : Tendsto z atTop (𝓝 0) := by
    rw [(nhds_basis_balanced ℝ E).tendsto_right_iff]
    rintro V ⟨hV_mem, _⟩
    obtain ⟨K, hK⟩ := hW_comp V hV_mem s
    refine eventually_atTop.mpr ⟨M (2 * K), fun n hn ↦ hK ?_⟩
    have hn0 : M 0 ≤ n := (hM_strict.monotone (by omega : 0 ≤ 2 * K)).trans hn
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_lastLeIndex hM2_strict hn)
    have hzn : z n ∈ W.strand s (K + d) := hd ▸ hz_mem n hn0
    rcases W.strand_add_subset_pow_half_smul s K d hzn with ⟨w, hw, hzw⟩
    rw [← hzw]
    exact (W.absConvex K (fun i ↦ s i)).1.smul_mem
      (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_one₀ (by positivity) (by norm_num)) hw
  have hz_bdd : IsVonNBounded ℝ (insert (0 : E) (Set.range z)) := by
    have hcpt : IsCompact (insert (0 : E) (Set.range z)) := by
      simpa [Set.range_eq_iff] using hz_tendsto.isCompact_insert_range
    exact hcpt.isVonNBounded (𝕜 := ℝ)
  have hlam_tendsto : Tendsto lam atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M (2 * K), fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_lastLeIndex hM2_strict hn)) hK
  refine ⟨absConvexHull ℝ (insert (0 : E) (Set.range z)),
    ⟨subset_absConvexHull (mem_insert 0 _), balanced_absConvexHull, convex_absConvexHull,
      hz_bdd.absConvexHull⟩,
    lam, hlam_tendsto, Eventually.of_forall fun n ↦ ?_⟩
  refine ⟨z n, subset_absConvexHull (mem_insert_of_mem 0 (mem_range_self n)), ?_⟩
  simp [lam, z, one_div, inv_pow, smul_smul]

private lemma closure_mem_nhds_zero_of_absConvex_not_isMeagre_real {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    {A : Set X} (hA_abs : AbsConvex ℝ A) (hA_nm : ¬ IsMeagre A) :
    closure A ∈ 𝓝 (0 : X) := by
  have hne : (interior (closure A)).Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hA_nm (isMeagre_iff_countable_union_isNowhereDense.mpr
      ⟨{A}, by simp [IsNowhereDense, h], countable_singleton A, by simp⟩)
  obtain ⟨y, hy⟩ := hne
  have hy_cl : y ∈ closure A := interior_subset hy
  have hneg_cl : -y ∈ closure A := by
    simpa using hA_abs.1.closure.smul_mem (a := (-1 : ℝ)) (by simp) hy_cl
  have h0_int : (0 : X) ∈ interior (closure A) := by
    have hmid := hA_abs.2.closure.combo_interior_closure_mem_interior
      hy (subset_closure hneg_cl) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hzero : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rwa [hzero] at hmid
  exact mem_interior_iff_mem_nhds.mp h0_int

private lemma homeomorph_isMeagre_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {s : Set X} (hs : IsMeagre s) : IsMeagre (h '' s) := by
  rcases isMeagre_iff_countable_union_isNowhereDense.mp hs with ⟨S, hS_nd, hS_cnt, hs_sub⟩
  refine isMeagre_iff_countable_union_isNowhereDense.mpr
    ⟨(fun t ↦ h '' t) '' S, ?_, hS_cnt.image _, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht_empty : interior (closure t) = ∅ := hS_nd t ht
    rw [IsNowhereDense, ← h.image_closure, ← h.image_interior, ht_empty, image_empty]
  · rw [sUnion_image]
    exact image_subset_iff.mpr (hs_sub.trans fun x hx ↦
      let ⟨t, ht, hxt⟩ := mem_sUnion.mp hx
      mem_biUnion ht (mem_image_of_mem h hxt))

private lemma exists_nonmeagre_strand_robertson {X E : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [ContinuousSMul ℝ X] [BaireSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (W : RobertsonWeb E) (T : X →ₗ[ℝ] E) :
    ∃ s : ℕ → ℕ, ∀ k : ℕ, ¬ IsMeagre (T ⁻¹' W.strand s k) := by
  classical
  have h0_ex : ∃ n₀ : ℕ, ¬ IsMeagre (T ⁻¹' W.sets 0 (fun _ ↦ n₀)) := by
    by_contra! hall
    have : Nonempty X := ⟨0⟩
    refine not_isMeagre_of_isOpen (isOpen_univ (X := X)) univ_nonempty ?_
    have hcov : (⋃ p : ℕ × ℕ,
        (((p.1 : ℝ) + 1) • (T ⁻¹' W.sets 0 (fun _ ↦ p.2)))) = univ := by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨r, _, hr⟩ := (absorbent_iff_absorbsIn_univ.mp W.absorbent_zero) (T x) (mem_univ (T x))
      obtain ⟨m, hm⟩ := exists_nat_ge r
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      obtain ⟨y, hy, hyx⟩ := hr ((m : ℝ) + 1) (by simp [abs_of_pos hm_pos]; linarith)
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨⟨m, n₀⟩, ⟨((m : ℝ) + 1)⁻¹ • x, ?_, ?_⟩⟩
      · simpa [Set.mem_preimage, map_smul, ← hyx, smul_smul,
          inv_mul_cancel₀ hm_pos.ne', one_smul] using hn₀
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
    have hmeag : ∀ p : ℕ × ℕ,
        IsMeagre (((p.1 : ℝ) + 1) • (T ⁻¹' W.sets 0 (fun _ ↦ p.2))) := fun p ↦ by
      have hm_ne : ((p.1 : ℝ) + 1) ≠ 0 := by positivity
      have himg : ((p.1 : ℝ) + 1) • (T ⁻¹' W.sets 0 (fun _ ↦ p.2)) =
          Homeomorph.smulOfNeZero ((p.1 : ℝ) + 1) hm_ne '' (T ⁻¹' W.sets 0 (fun _ ↦ p.2)) := by
        ext z; simp [Homeomorph.smulOfNeZero_apply]
      rw [himg]
      exact homeomorph_isMeagre_image (Homeomorph.smulOfNeZero ((p.1 : ℝ) + 1) hm_ne) (hall p.2)
    exact hcov ▸ isMeagre_iUnion hmeag
  have hstep : ∀ (k : ℕ) (t : Fin (k + 1) → ℕ), ¬ IsMeagre (T ⁻¹' W.sets k t) →
      ∃ n : ℕ, ¬ IsMeagre (T ⁻¹' W.sets (k + 1) (Fin.snoc t n)) := fun k t hnm ↦ by
    by_contra! hall
    have hsub : T ⁻¹' W.sets k t ⊆
        ⋃ p : ℕ × ℕ, (((p.1 : ℝ) + 1) • (T ⁻¹' W.sets (k + 1) (Fin.snoc t p.2))) := by
      intro x hx
      obtain ⟨r, _, hr⟩ := W.absorbsIn_succ k t (T x) hx
      obtain ⟨m, hm⟩ := exists_nat_ge r
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      obtain ⟨y, hy, hyx⟩ := hr ((m : ℝ) + 1) (by simp [abs_of_pos hm_pos]; linarith)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨⟨m, n⟩, ⟨((m : ℝ) + 1)⁻¹ • x, ?_, ?_⟩⟩
      · simpa [Set.mem_preimage, map_smul, ← hyx, smul_smul,
          inv_mul_cancel₀ hm_pos.ne', one_smul] using hn
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
    have hmeag : IsMeagre (⋃ p : ℕ × ℕ,
        (((p.1 : ℝ) + 1) • (T ⁻¹' W.sets (k + 1) (Fin.snoc t p.2)))) := by
      refine isMeagre_iUnion fun p ↦ ?_
      have hm_ne : ((p.1 : ℝ) + 1) ≠ 0 := by positivity
      have himg : ((p.1 : ℝ) + 1) • (T ⁻¹' W.sets (k + 1) (Fin.snoc t p.2)) =
          Homeomorph.smulOfNeZero ((p.1 : ℝ) + 1) hm_ne ''
            (T ⁻¹' W.sets (k + 1) (Fin.snoc t p.2)) := by
        ext z; simp [Homeomorph.smulOfNeZero_apply]
      rw [himg]
      exact homeomorph_isMeagre_image (Homeomorph.smulOfNeZero ((p.1 : ℝ) + 1) hm_ne) (hall p.2)
    exact hnm (hmeag.mono hsub)
  let build : ∀ k : ℕ, {t : Fin (k + 1) → ℕ // ¬ IsMeagre (T ⁻¹' W.sets k t)} :=
    Nat.rec ⟨fun _ ↦ h0_ex.choose, h0_ex.choose_spec⟩ fun k prev ↦
      ⟨Fin.snoc prev.1 (hstep k prev.1 prev.2).choose, (hstep k prev.1 prev.2).choose_spec⟩
  let s : ℕ → ℕ := fun k ↦ (build k).1 (Fin.last k)
  have hbuild_eq : ∀ (k : ℕ) (i : Fin (k + 1)), (build k).1 i = s i := fun k ↦ by
    induction k with
    | zero => intro i; fin_cases i; rfl
    | succ k ih =>
      refine Fin.lastCases rfl fun j ↦ ?_
      change Fin.snoc (α := fun _ ↦ ℕ) (build k).1 _ j.castSucc = s j
      rw [Fin.snoc_castSucc, ih j]
  refine ⟨s, fun k ↦ ?_⟩
  have hfun : (fun i : Fin (k + 1) ↦ s i) = (build k).1 := funext fun i ↦ (hbuild_eq k i).symm
  rw [W.strand_apply, hfun]; exact (build k).2

private lemma hasSum_eq_head_add_tail {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] {f : ℕ → E} {s t : E}
    (hs : HasSum f s) (ht : HasSum (fun r ↦ f (r + 1)) t) : s = f 0 + t := by
  have h1 : HasSum (fun r ↦ f (r + 1)) (s - f 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs
  exact sub_eq_iff_eq_add'.mp (h1.unique ht)

/-- **Gilsdorf's Sufficient Condition (`[TG, Thm. 18, p. 481]`)**: every Hausdorff locally
convex convenient space satisfying the Mackey convergence condition and admitting a tight
Robertson web `W` has `W` itself as a sequential web. -/
theorem RobertsonWeb.isSequential_of_isTight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] [ConvenientSpace E] [HasMackeyConvergenceCondition E]
    {W : RobertsonWeb E} (hW : W.IsTight) :
    W.IsSequential := by
  refine ⟨hW.isCompatible, fun x hx ↦ ?_⟩
  obtain ⟨B, hB_banach, r, hr_pos, hr_tendsto, hx_mem⟩ :=
    exists_closedAbsConvexHull_banachDisk_of_mackeyNull
      (HasMackeyConvergenceCondition.mackeyTendsto_of_tendsto_zero x hx)
  have : IsBoundedDisk B := hB_banach.isBoundedDisk
  have : CompleteSpace (DiskSpan B) := hB_banach.completeSpace
  let ι : DiskSpan B →L[ℝ] E := diskSpanInclusion B
  have hx_span : ∀ n, x n ∈ Submodule.span ℝ B := fun n ↦ by
    rcases hx_mem n with ⟨b, hbB, hbn⟩
    rw [← hbn]; exact (Submodule.span ℝ B).smul_mem _ (Submodule.subset_span hbB)
  let xB : ℕ → DiskSpan B := fun n ↦ DiskSpan.ofMem B (hx_span n)
  have hxB_tendsto : Tendsto xB atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        simpa [xB] using DiskSpan.norm_le_of_mem_smul (hr_pos n).le
          (show (xB n : E) ∈ r n • B from hx_mem n))
      hr_tendsto)
  obtain ⟨s, hs_nm⟩ := exists_nonmeagre_strand_robertson W ι.toLinearMap
  refine ⟨s, fun k ↦ ?_⟩
  let A : ℕ → Set (DiskSpan B) := fun m ↦ ι ⁻¹' W.strand s m
  have hA_abs : ∀ m, AbsConvex ℝ (A m) := fun m ↦
    ⟨(W.absConvex m _).1.mulActionHom_preimage ι.toLinearMap.toMulActionHom,
      (W.absConvex m _).2.linear_preimage ι.toLinearMap⟩
  have hclA_nhds : ∀ m, closure (A m) ∈ 𝓝 (0 : DiskSpan B) := fun m ↦
    closure_mem_nhds_zero_of_absConvex_not_isMeagre_real (hA_abs m) (hs_nm m)
  have hclA_sub : ∀ m, closure (A m) ⊆ (3 : ℝ) • A m := fun m z hz ↦ by
    have hstep : ∀ (j : ℕ) (w : DiskSpan B), w ∈ closure (A (m + j)) →
        ∃ a ∈ A (m + j),
          w - a ∈ closure (A (m + j + 1)) ∩ Metric.ball (0 : DiskSpan B) ((1 / 2 : ℝ) ^ j) :=
      fun j w hw ↦ by
        have hnhds : (fun u ↦ w - u) ⁻¹'
            (closure (A (m + j + 1)) ∩ Metric.ball (0 : DiskSpan B) ((1 / 2 : ℝ) ^ j)) ∈ 𝓝 w := by
          refine (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds ?_
          change closure (A (m + j + 1)) ∩ Metric.ball (0 : DiskSpan B) ((1 / 2 : ℝ) ^ j) ∈
            𝓝 (w - w)
          rw [sub_self]
          exact Filter.inter_mem (hclA_nhds (m + j + 1))
            (Metric.ball_mem_nhds (0 : DiskSpan B) (by positivity))
        obtain ⟨a, hmem_inter, haA⟩ := mem_closure_iff_nhds.mp hw _ hnhds
        exact ⟨a, haA, hmem_inter⟩
    let recSeq : ∀ j : ℕ, {w : DiskSpan B // w ∈ closure (A (m + j))} :=
      Nat.rec ⟨z, by simpa using hz⟩ fun j prev ↦
        ⟨prev.1 - (hstep j prev.1 prev.2).choose, (hstep j prev.1 prev.2).choose_spec.2.1⟩
    let a : ℕ → DiskSpan B := fun j ↦ (hstep j (recSeq j).1 (recSeq j).2).choose
    have ha_mem : ∀ j, a j ∈ A (m + j) :=
      fun j ↦ (hstep j (recSeq j).1 (recSeq j).2).choose_spec.1
    have htele : ∀ n : ℕ, z - ∑ j ∈ Finset.range n, a j = (recSeq n).1 :=
      Nat.rec (by simp [recSeq]) fun n ih ↦ by rw [Finset.sum_range_succ, ← sub_sub, ih]
    have ha_sum_X : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, a j) atTop (𝓝 z) := by
      have hdiff : Tendsto (fun j ↦ z - ∑ i ∈ Finset.range (j + 1), a i) atTop (𝓝 0) := by
        simp_rw [htele]
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨K, fun j hj ↦ ?_⟩
        have hball := (hstep j (recSeq j).1 (recSeq j).2).choose_spec.2.2
        rw [Metric.mem_ball, dist_zero_right] at hball
        change ‖(recSeq j).1 - a j‖ < (1 / 2 : ℝ) ^ j at hball
        change dist ((recSeq j).1 - a j) 0 < ε
        rw [dist_zero_right]
        exact (hball.trans_le
          (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
            hj)).trans hK
      have h1 : Tendsto (fun j ↦ z - (z - ∑ i ∈ Finset.range (j + 1), a i))
          atTop (𝓝 (z - 0)) := tendsto_const_nhds.sub hdiff
      simp only [sub_sub_cancel, sub_zero] at h1
      exact (tendsto_add_atTop_iff_nat 1).mp h1
    have ha_sum_E : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ι (a j)) atTop (𝓝 (ι z)) := by
      simpa [Function.comp_def, map_sum] using ι.continuous.continuousAt.tendsto.comp ha_sum_X
    let y : ℕ → E := fun q ↦ if h : m ≤ q then ι (a (q - m)) else 0
    have hy_mem : ∀ q, y q ∈ W.strand s q := fun q ↦ by
      by_cases hq : m ≤ q
      · simp only [y, hq, ↓reduceDIte]
        have h1 : ι (a (q - m)) ∈ W.strand s (m + (q - m)) := ha_mem (q - m)
        have hidx : m + (q - m) = q := by omega
        rwa [hidx] at h1
      · simp only [y, hq, ↓reduceDIte]
        obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr
          (show (ι ⁻¹' W.strand s q) ≠ ∅ from fun he ↦ by
            have hnm : ¬ IsMeagre ((ι : DiskSpan B → E) ⁻¹' W.strand s q) := hs_nm q
            rw [he] at hnm
            exact hnm IsMeagre.empty)
        exact (W.absConvex q _).1.zero_mem ⟨ι w, hw⟩
    obtain ⟨v, hv_sum, hv_tight⟩ := hW s y hy_mem
    have hvm_sum : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ι (a j)) atTop (𝓝 (v m)) := by
      have hzero_init : ∑ i ∈ Finset.range m, y i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [y, not_le.mpr (Finset.mem_range.mp hi)]
      have hy_full : HasSum y (v m) := by
        rw [← hasSum_nat_add_iff' m, hzero_init, sub_zero]
        exact (hv_sum m).congr_fun fun r ↦ by rw [add_comm]
      have hshift : Tendsto (fun d ↦ ∑ i ∈ Finset.range (m + d), y i) atTop (𝓝 (v m)) := by
        simpa [add_comm] using (tendsto_add_atTop_iff_nat m).mpr hy_full.tendsto_sum_nat
      refine hshift.congr fun d ↦ ?_
      rw [Finset.sum_range_add, hzero_init, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [y, dite_eq_left (Nat.le_add_right m j), add_tsub_cancel_left]
    have hιz_eq : ι z = v m := tendsto_nhds_unique ha_sum_E hvm_sum
    have hsplit1 : v m = y m + v (m + 1) := hasSum_eq_head_add_tail (hv_sum m)
      ((hv_sum (m + 1)).congr_fun fun r ↦ by congr 1; omega)
    have hsplit2 : v (m + 1) = y (m + 1) + v (m + 2) := hasSum_eq_head_add_tail (hv_sum (m + 1))
      ((hv_sum (m + 2)).congr_fun fun r ↦ by congr 1; omega)
    have hym_mem : y m ∈ W.strand s m := hy_mem m
    have hym1_mem : y (m + 1) ∈ W.strand s m := by
      rcases W.strand_succ_subset_half_smul s m (hy_mem (m + 1)) with ⟨w, hw, hyw⟩
      rw [← hyw]
      exact (W.absConvex m _).1.smul_mem (by norm_num) hw
    have hvm2_mem : v (m + 2) ∈ W.strand s m := hv_tight m
    have hconv3 : (1 / 3 : ℝ) • ι z ∈ W.strand s m := by
      have h12 : (1 / 3 : ℝ) • y m + (1 / 3 : ℝ) • y (m + 1) ∈ (2 / 3 : ℝ) • W.strand s m := by
        have hconv : (1 / 2 : ℝ) • y m + (1 / 2 : ℝ) • y (m + 1) ∈ W.strand s m :=
          (W.absConvex m _).2 hym_mem hym1_mem (by positivity) (by positivity) (by norm_num)
        refine ⟨(1 / 2 : ℝ) • y m + (1 / 2 : ℝ) • y (m + 1), hconv, ?_⟩
        dsimp only
        rw [smul_add, smul_smul, smul_smul]; norm_num
      rcases h12 with ⟨u12, hu12, hu12_eq⟩
      dsimp only at hu12_eq
      have h3_eq : (1 / 3 : ℝ) • ι z = (2 / 3 : ℝ) • u12 + (1 / 3 : ℝ) • v (m + 2) := by
        rw [hιz_eq, hsplit1, hsplit2, smul_add, smul_add, ← add_assoc, ← hu12_eq]
      rw [h3_eq]
      exact (W.absConvex m _).2 hu12 hvm2_mem (by positivity) (by positivity) (by norm_num)
    refine ⟨(1 / 3 : ℝ) • z, hconv3, ?_⟩
    dsimp only; rw [smul_smul]; norm_num
  have hAk_nhds : A k ∈ 𝓝 (0 : DiskSpan B) := by
    have h3 : (3 : ℝ) • A k ∈ 𝓝 (0 : DiskSpan B) := mem_of_superset (hclA_nhds k) (hclA_sub k)
    exact (set_smul_mem_nhds_zero_iff (by norm_num : (3 : ℝ) ≠ 0)).mp h3
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hxB_tendsto.eventually_mem hAk_nhds)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmem : ι (xB n) ∈ W.strand s k := hN n hn
  rwa [diskSpanInclusion_apply, DiskSpan.coe_ofMem] at hmem

/-- Typeclass form of Gilsdorf's Theorem 18 (`[TG, Thm. 18, p. 481]`): any Hausdorff locally
convex convenient space with the Mackey convergence condition and a tight Robertson web has a
sequential web. -/
theorem HasSequentialWeb.of_tightWeb_of_convenientSpace_of_mackeyConvergence {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] [ConvenientSpace E]
    [HasMackeyConvergenceCondition E] (W : RobertsonWeb E) (hW : W.IsTight) :
    HasSequentialWeb E :=
  ⟨⟨W, RobertsonWeb.isSequential_of_isTight hW⟩⟩

end TightAndSequentialTheorems

end
