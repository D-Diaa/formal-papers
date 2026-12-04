module

public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Weak Chebyshev Greedy Algorithm in Banach Spaces and the Uniform Norm

This module formalizes the functional-analytic and real-analytic foundations of the Weak Chebyshev
Greedy Algorithm (WCGA) in Banach spaces and its uniform-norm specialization on `C(K, ℝ)` for
compact spaces `K`.

1. **Norming functionals and duality-set / Singer bridges**: defines `IsNormingFunctional` for
   unit-norm functionals attaining `‖u‖`, proves Hahn--Banach existence on normed spaces, builds
   exact scaling bridges to `TauCeti.dualitySet`, and derives annihilating norming functionals at
   best approximations via Singer's theorem from `PaperLib.Analysis.Normed.BestApproximation`.
2. **Abstract WCGA in real Banach spaces**: defines `IsWeakGreedyStep`, `IsSymmWeakGreedyStep`,
   `IsWCGASeq`, and `IsSymmWCGASeq`; proves step and sequence existence on bounded nonempty
   dictionaries (for symmetric dictionaries in the signed case, and unconditionally in the symmetric
   case), a negative sharpness obstruction when every dictionary functional evaluation is bounded
   away from zero below zero, existence of finite-dimensional best approximations via
   `Submodule.isProximinal_of_finiteDimensional`, and monotone non-increase of residual norms
   `Antitone (fun k ↦ ‖f - φ k‖)` across all indices `m ≤ n` (including `k = 0 → 1`).
3. **Extremal norming functionals on `C(K, ℝ)` and pole-window characterization**: defines
   `evalNormingFunctional`, proves its exact operator norm `|s|`, attainment of `‖u‖` on compact
   nonempty `K`, construction of `evalNormingFunctional z (Real.sign (u z))` as an extremal norming
   functional, the exact dual-norm quotient supremum characterization, and the exact greedy
   pole-window equivalence on `[p_l, p_r]` for shifted reciprocal atoms `(z_star - p)⁻¹`.
4. **Concrete examples on `C([0, 1], ℝ)`**: illustrates `IsNormingFunctional` on the coordinate
   function `x ↦ (x : ℝ)` and exhibits a concrete negative-pole rational dictionary on `[0, 1]`
   where `IsWeakGreedyStep` fails while `IsSymmWeakGreedyStep` succeeds.

## Main declarations

* `Approximation.IsNormingFunctional`, `Approximation.isNormingFunctional_def`,
  `Approximation.isNormingFunctional_iff`, `Approximation.exists_isNormingFunctional`,
  `Approximation.smul_mem_dualitySet_of_isNormingFunctional`,
  `Approximation.inv_smul_isNormingFunctional_of_mem_dualitySet`,
  `Approximation.exists_isNormingFunctional_annihilating_of_mem_metricProjSet`:
  norming functionals, `TauCeti.dualitySet` bridges, and Singer orthogonality.
* `Approximation.IsWeakGreedyStep`, `Approximation.IsSymmWeakGreedyStep`,
  `Approximation.exists_isSymmWeakGreedyStep`, `Approximation.exists_isWeakGreedyStep_of_symm`,
  `Approximation.not_exists_isWeakGreedyStep_of_neg`: weak greedy steps, existence, and negative
  sharpness obstruction.
* `Approximation.IsWCGASeq`, `Approximation.IsSymmWCGASeq`,
  `Approximation.exists_mem_metricProjSet_span`,
  `Approximation.norm_sub_antitone_of_mem_metricProjSet_span`,
  `Approximation.IsWCGASeq.norm_sub_antitone`, `Approximation.IsSymmWCGASeq.norm_sub_antitone`,
  `Approximation.exists_isSymmWCGASeq`, `Approximation.exists_isWCGASeq_of_symm`:
  WCGA sequences, existence, and monotone residual norm decay.
* `Approximation.evalNormingFunctional`, `Approximation.norm_evalNormingFunctional`,
  `Approximation.exists_norm_eq_abs_eval`,
  `Approximation.isNormingFunctional_evalNormingFunctional`,
  `Approximation.exists_isNormingFunctional_evalNormingFunctional`,
  `Approximation.opNorm_eq_sSup_div_norm`, `Approximation.norm_evalNormingFunctional_eq_sSup_div`,
  `Approximation.sSup_div_evalNormingFunctional_eq_one`:
  extremal evaluation functionals on `C(K, ℝ)` and dual-norm supremum formulas.
* `Approximation.sSup_abs_inv_sub_Icc`, `Approximation.sSup_abs_mul_inv_sub_Icc`,
  `Approximation.greedy_pole_window_iff`, `Approximation.greedy_pole_window_nonempty`,
  `Approximation.greedy_pole_window_properties`,
  `Approximation.mem_Icc_and_isSymmWeakGreedyStep_evalNormingFunctional_iff`:
  greedy pole-window equivalence, nonemptiness, containment, and pole bound.
* `Approximation.isNormingFunctional_subtypeVal_Icc_zero_one`,
  `Approximation.not_isNormingFunctional_subtypeVal_Icc_zero_one`,
  `Approximation.not_exists_isWeakGreedyStep_ratDict_neg`,
  `Approximation.exists_isSymmWeakGreedyStep_ratDict_neg`:
  concrete examples and counterexamples on `C(Set.Icc (0 : ℝ) 1, ℝ)`.
-/

public section

namespace Approximation

/-! ### Norming Functionals & Duality-Set / Singer Bridges -/

section NormingFunctional

/-- A continuous linear functional `F : StrongDual 𝕜 E` is a **norming functional** for `u : E`
if `‖F‖ = 1` and `F u = (‖u‖ : 𝕜)`. -/
@[expose]
def IsNormingFunctional {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (u : E) (F : StrongDual 𝕜 E) : Prop :=
  ‖F‖ = 1 ∧ F u = (‖u‖ : 𝕜)

/-- Defining equivalence for `Approximation.IsNormingFunctional`. -/
theorem isNormingFunctional_def {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (u : E) (F : StrongDual 𝕜 E) :
    IsNormingFunctional u F ↔ ‖F‖ = 1 ∧ F u = (‖u‖ : 𝕜) :=
  Iff.rfl

/-- Unfolding characterization of `Approximation.IsNormingFunctional`. -/
@[simp, grind =]
theorem isNormingFunctional_iff {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {u : E} {F : StrongDual 𝕜 E} :
    IsNormingFunctional u F ↔ ‖F‖ = 1 ∧ F u = (‖u‖ : 𝕜) :=
  Iff.rfl

/-- A norming functional has operator norm `1`. -/
theorem IsNormingFunctional.norm_eq_one {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {u : E} {F : StrongDual 𝕜 E} (hF : IsNormingFunctional u F) : ‖F‖ = 1 :=
  hF.1

/-- A norming functional for `u` evaluates at `u` to `(‖u‖ : 𝕜)`. -/
theorem IsNormingFunctional.apply_self {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {u : E} {F : StrongDual 𝕜 E} (hF : IsNormingFunctional u F) :
    F u = (‖u‖ : 𝕜) :=
  hF.2

/-- If `F` is a norming functional for `u`, then `-F` is a norming functional for `-u`. -/
theorem IsNormingFunctional.neg {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {u : E} {F : StrongDual 𝕜 E} (hF : IsNormingFunctional u F) :
    IsNormingFunctional (-u) (-F) := by
  refine ⟨by simp [hF.norm_eq_one], ?_⟩
  simp [hF.apply_self]

/-- **Hahn--Banach existence of norming functionals**: every nonzero vector `u` in a normed space
over `RCLike 𝕜` admits a norming functional `F : StrongDual 𝕜 E`. -/
theorem exists_isNormingFunctional (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {u : E} (hu : u ≠ 0) :
    ∃ F : StrongDual 𝕜 E, IsNormingFunctional u F := by
  obtain ⟨F, hFn, hFu⟩ := exists_dual_vector 𝕜 u (norm_ne_zero_iff.mpr hu)
  exact ⟨F, hFn, hFu⟩

/-- Rescaling a norming functional `F` for `u` by `‖u‖` produces an element of `TauCeti.dualitySet
𝕜 u`. -/
theorem smul_mem_dualitySet_of_isNormingFunctional {𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] {u : E} {F : StrongDual 𝕜 E}
    (hF : IsNormingFunctional u F) :
    (‖u‖ : 𝕜) • F ∈ TauCeti.dualitySet 𝕜 u :=
  TauCeti.smul_mem_dualitySet hF.norm_eq_one.le hF.apply_self

/-- Rescaling any element `G ∈ TauCeti.dualitySet 𝕜 u` at a nonzero vector `u ≠ 0` by `‖u‖⁻¹`
yields a norming functional for `u`. -/
theorem inv_smul_isNormingFunctional_of_mem_dualitySet {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {u : E} {G : StrongDual 𝕜 E}
    (hu : u ≠ 0) (hG : G ∈ TauCeti.dualitySet 𝕜 u) :
    IsNormingFunctional u ((‖u‖⁻¹ : 𝕜) • G) := by
  obtain ⟨hGu, hGn⟩ := TauCeti.mem_dualitySet_iff.mp hG
  have hnorm_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hk_ne : (‖u‖ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hnorm_ne
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, hGn, inv_mul_cancel₀ hnorm_ne]
  · rw [smul_apply, smul_eq_mul, hGu, sq, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]

/-- **Singer orthogonality for norming functionals**: if `φ` is a best approximation to `f` from
a subspace `M : Submodule 𝕜 E` and `f - φ ≠ 0`, then there exists a norming functional for
`f - φ` annihilating `M`. -/
theorem exists_isNormingFunctional_annihilating_of_mem_metricProjSet {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {M : Submodule 𝕜 E} {f φ : E}
    (hφ : φ ∈ NormedSpace.metricProjSet (M : Set E) f) (hne : f - φ ≠ 0) :
    ∃ F : StrongDual 𝕜 E, IsNormingFunctional (f - φ) F ∧ ∀ m ∈ M, F m = 0 := by
  have hφM : φ ∈ M := NormedSpace.metricProjSet_subset (M : Set E) f hφ
  obtain ⟨G, hG_dual, hG_ann⟩ := (M.mem_metricProjSet_iff_exists_dualitySet f hφM).mp hφ
  refine ⟨(‖f - φ‖⁻¹ : 𝕜) • G, inv_smul_isNormingFunctional_of_mem_dualitySet hne hG_dual, ?_⟩
  intro m hm
  simp [hG_ann m hm]

end NormingFunctional

/-! ### Abstract Weak Chebyshev Greedy Algorithm in Banach Spaces -/

section AbstractWCGA

variable {E : Type*}

/-- One-sided **weak greedy selection step** relative to a dictionary `dict : Set E`, continuous
linear functional `F : StrongDual ℝ E`, and weakness parameter `t : ℝ`: `g ∈ dict` and
`t * sSup ((fun v ↦ F v) '' dict) ≤ F g`. -/
@[expose]
def IsWeakGreedyStep [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (F : StrongDual ℝ E) (t : ℝ) (g : E) : Prop :=
  g ∈ dict ∧ t * sSup ((fun v ↦ F v) '' dict) ≤ F g

/-- Defining equivalence for `Approximation.IsWeakGreedyStep`. -/
theorem isWeakGreedyStep_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (F : StrongDual ℝ E) (t : ℝ) (g : E) :
    IsWeakGreedyStep dict F t g ↔ g ∈ dict ∧ t * sSup ((fun v ↦ F v) '' dict) ≤ F g :=
  Iff.rfl

/-- Unfolding characterization of `Approximation.IsWeakGreedyStep`. -/
@[simp, grind =]
theorem isWeakGreedyStep_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} {F : StrongDual ℝ E} {t : ℝ} {g : E} :
    IsWeakGreedyStep dict F t g ↔ g ∈ dict ∧ t * sSup ((fun v ↦ F v) '' dict) ≤ F g :=
  Iff.rfl

/-- Symmetric **weak greedy selection step** relative to a dictionary `dict : Set E`, functional
`F : StrongDual ℝ E`, and weakness parameter `t : ℝ`: `g ∈ dict` and
`t * sSup ((fun v ↦ |F v|) '' dict) ≤ |F g|`. -/
@[expose]
def IsSymmWeakGreedyStep [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (F : StrongDual ℝ E) (t : ℝ) (g : E) : Prop :=
  g ∈ dict ∧ t * sSup ((fun v ↦ |F v|) '' dict) ≤ |F g|

/-- Defining equivalence for `Approximation.IsSymmWeakGreedyStep`. -/
theorem isSymmWeakGreedyStep_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (F : StrongDual ℝ E) (t : ℝ) (g : E) :
    IsSymmWeakGreedyStep dict F t g ↔ g ∈ dict ∧ t * sSup ((fun v ↦ |F v|) '' dict) ≤ |F g| :=
  Iff.rfl

/-- Unfolding characterization of `Approximation.IsSymmWeakGreedyStep`. -/
@[simp, grind =]
theorem isSymmWeakGreedyStep_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} {F : StrongDual ℝ E} {t : ℝ} {g : E} :
    IsSymmWeakGreedyStep dict F t g ↔ g ∈ dict ∧ t * sSup ((fun v ↦ |F v|) '' dict) ≤ |F g| :=
  Iff.rfl

private lemma bddAbove_abs_image_of_isBounded [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} (hbdd : Bornology.IsBounded dict) (F : StrongDual ℝ E) :
    BddAbove ((fun v ↦ |F v|) '' dict) := by
  obtain ⟨R, hR⟩ := hbdd.exists_norm_le
  refine ⟨‖F‖ * R, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  calc |F v| = ‖F v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖F‖ * ‖v‖ := F.le_opNorm v
    _ ≤ ‖F‖ * R := mul_le_mul_of_nonneg_left (hR v hv) (norm_nonneg F)

private lemma bddAbove_image_of_isBounded [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} (hbdd : Bornology.IsBounded dict) (F : StrongDual ℝ E) :
    BddAbove ((fun v ↦ F v) '' dict) := by
  obtain ⟨M, hM⟩ := bddAbove_abs_image_of_isBounded hbdd F
  refine ⟨M, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (le_abs_self (F v)).trans (hM ⟨v, hv, rfl⟩)

/-- For any bounded symmetric dictionary `dict`, the suprema of `F` and `|F|` over `dict`
coincide. -/
theorem sSup_dual_image_eq_sSup_abs_of_symm [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} (hbdd : Bornology.IsBounded dict) (hsymm : ∀ v ∈ dict, -v ∈ dict)
    (F : StrongDual ℝ E) :
    sSup ((fun v ↦ F v) '' dict) = sSup ((fun v ↦ |F v|) '' dict) := by
  rcases dict.eq_empty_or_nonempty with rfl | hne
  · simp
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (le_abs_self (F v)).trans
      (le_csSup (bddAbove_abs_image_of_isBounded hbdd F) ⟨v, hv, rfl⟩)
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rcases abs_choice (F v) with hpos | hneg
    · rw [hpos]
      exact le_csSup (bddAbove_image_of_isBounded hbdd F) ⟨v, hv, rfl⟩
    · rw [hneg, ← map_neg]
      exact le_csSup (bddAbove_image_of_isBounded hbdd F) ⟨-v, hsymm v hv, rfl⟩

/-- On a bounded symmetric dictionary, every one-sided weak greedy step is also a symmetric weak
greedy step. -/
theorem IsWeakGreedyStep.isSymmWeakGreedyStep_of_symm [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {dict : Set E} (hbdd : Bornology.IsBounded dict)
    (hsymm : ∀ v ∈ dict, -v ∈ dict) {F : StrongDual ℝ E} {t : ℝ} {g : E}
    (hg : IsWeakGreedyStep dict F t g) :
    IsSymmWeakGreedyStep dict F t g := by
  refine ⟨hg.1, ?_⟩
  rw [← sSup_dual_image_eq_sSup_abs_of_symm hbdd hsymm F]
  exact hg.2.trans (le_abs_self _)

/-- **Existence of a symmetric weak greedy step**: for any nonempty bounded dictionary `dict`,
continuous linear functional `F`, and weakness parameter `t < 1`, there exists `g ∈ dict`
satisfying `IsSymmWeakGreedyStep dict F t g`. -/
theorem exists_isSymmWeakGreedyStep [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} (hdict : dict.Nonempty) (hbdd : Bornology.IsBounded dict)
    (F : StrongDual ℝ E) {t : ℝ} (ht : t < 1) :
    ∃ g, IsSymmWeakGreedyStep dict F t g := by
  set S : Set ℝ := (fun v ↦ |F v|) '' dict
  have hS_ne : S.Nonempty := hdict.image _
  have hS_bdd : BddAbove S := bddAbove_abs_image_of_isBounded hbdd F
  obtain ⟨v₀, hv₀⟩ := hdict
  have hS_nonneg : 0 ≤ sSup S := (abs_nonneg (F v₀)).trans (le_csSup hS_bdd ⟨v₀, hv₀, rfl⟩)
  rcases eq_or_lt_of_le hS_nonneg with hzero | hpos
  · refine ⟨v₀, hv₀, ?_⟩
    rw [← hzero, mul_zero]
    exact abs_nonneg _
  · have hlt : t * sSup S < sSup S := by nlinarith
    obtain ⟨_, ⟨g, hg, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨g, hg, hgt.le⟩

/-- **Existence of a one-sided weak greedy step on symmetric dictionaries**: if `dict` is
nonempty, bounded, and symmetric (`v ∈ dict → -v ∈ dict`), and `t < 1`, then there exists
`g ∈ dict` satisfying `IsWeakGreedyStep dict F t g`. -/
theorem exists_isWeakGreedyStep_of_symm [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} (hdict : dict.Nonempty) (hbdd : Bornology.IsBounded dict)
    (hsymm : ∀ v ∈ dict, -v ∈ dict) (F : StrongDual ℝ E) {t : ℝ} (ht : t < 1) :
    ∃ g, IsWeakGreedyStep dict F t g := by
  obtain ⟨g, hg_dict, hg_ineq⟩ := exists_isSymmWeakGreedyStep hdict hbdd F ht
  rw [← sSup_dual_image_eq_sSup_abs_of_symm hbdd hsymm F] at hg_ineq
  rcases abs_choice (F g) with hpos | hneg
  · exact ⟨g, hg_dict, by rwa [← hpos]⟩
  · exact ⟨-g, hsymm g hg_dict, by rwa [map_neg, ← hneg]⟩

/-- **Sharpness obstruction for one-sided weak greedy steps**: if `dict` is nonempty, `t < 1`, and
`F v ≤ -c` for some `c > 0` across all `v ∈ dict`, then no element of `dict` satisfies
`IsWeakGreedyStep dict F t g`. -/
theorem not_exists_isWeakGreedyStep_of_neg [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} (hdict : dict.Nonempty) {F : StrongDual ℝ E} {t c : ℝ}
    (ht : t < 1) (hc : 0 < c) (hneg : ∀ v ∈ dict, F v ≤ -c) :
    ¬ ∃ g, IsWeakGreedyStep dict F t g := by
  rintro ⟨g, hg_dict, hg_ineq⟩
  have hS_bdd : BddAbove ((fun v ↦ F v) '' dict) := ⟨-c, by
    rintro _ ⟨v, hv, rfl⟩
    exact hneg v hv⟩
  have hsup_le : sSup ((fun v ↦ F v) '' dict) ≤ -c := csSup_le (hdict.image _) (by
    rintro _ ⟨v, hv, rfl⟩
    exact hneg v hv)
  have hsup_neg : sSup ((fun v ↦ F v) '' dict) < 0 := lt_of_le_of_lt hsup_le (neg_lt_zero.mpr hc)
  have hFg_le : F g ≤ sSup ((fun v ↦ F v) '' dict) :=
    le_csSup hS_bdd ⟨g, hg_dict, rfl⟩
  nlinarith

/-- A sequence `(g, φ) : ℕ → E` is a **Weak Chebyshev Greedy Algorithm (WCGA) sequence** for target
`f : E`, dictionary `dict : Set E`, and weakness schedule `t : ℕ → ℝ` (1-indexed at `t (k + 1)`)
if `φ 0 = 0`, each `g k` is a weak greedy selection for a norming functional of the residual
`f - φ k`, and each `φ (k + 1)` is a best approximation to `f` from `span {g 0, ..., g k}`. -/
@[expose]
def IsWCGASeq [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (f : E) (t : ℕ → ℝ) (g φ : ℕ → E) : Prop :=
  φ 0 = 0 ∧
    ∀ k, (∃ F, IsNormingFunctional (f - φ k) F ∧ IsWeakGreedyStep dict F (t (k + 1)) (g k)) ∧
      φ (k + 1) ∈ NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio (k + 1)) : Set E) f

/-- Defining equivalence for `Approximation.IsWCGASeq`. -/
theorem isWCGASeq_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (f : E) (t : ℕ → ℝ) (g φ : ℕ → E) :
    IsWCGASeq dict f t g φ ↔
      φ 0 = 0 ∧
        ∀ k, (∃ F, IsNormingFunctional (f - φ k) F ∧
            IsWeakGreedyStep dict F (t (k + 1)) (g k)) ∧
          φ (k + 1) ∈
            NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio (k + 1)) : Set E) f :=
  Iff.rfl

/-- Unfolding characterization of `Approximation.IsWCGASeq`. -/
theorem isWCGASeq_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} {f : E} {t : ℕ → ℝ} {g φ : ℕ → E} :
    IsWCGASeq dict f t g φ ↔
      φ 0 = 0 ∧
        ∀ k, (∃ F, IsNormingFunctional (f - φ k) F ∧
            IsWeakGreedyStep dict F (t (k + 1)) (g k)) ∧
          φ (k + 1) ∈
            NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio (k + 1)) : Set E) f :=
  Iff.rfl

/-- A sequence `(g, φ) : ℕ → E` is a **symmetric WCGA sequence** if `φ 0 = 0`, each `g k` is a
symmetric weak greedy selection (`IsSymmWeakGreedyStep`) for a norming functional of `f - φ k`,
and each `φ (k + 1)` is a best approximation to `f` from `span {g 0, ..., g k}`. -/
@[expose]
def IsSymmWCGASeq [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (f : E) (t : ℕ → ℝ) (g φ : ℕ → E) : Prop :=
  φ 0 = 0 ∧
    ∀ k, (∃ F, IsNormingFunctional (f - φ k) F ∧
        IsSymmWeakGreedyStep dict F (t (k + 1)) (g k)) ∧
      φ (k + 1) ∈ NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio (k + 1)) : Set E) f

/-- Defining equivalence for `Approximation.IsSymmWCGASeq`. -/
theorem isSymmWCGASeq_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (dict : Set E) (f : E) (t : ℕ → ℝ) (g φ : ℕ → E) :
    IsSymmWCGASeq dict f t g φ ↔
      φ 0 = 0 ∧
        ∀ k, (∃ F, IsNormingFunctional (f - φ k) F ∧
            IsSymmWeakGreedyStep dict F (t (k + 1)) (g k)) ∧
          φ (k + 1) ∈
            NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio (k + 1)) : Set E) f :=
  Iff.rfl

/-- Unfolding characterization of `Approximation.IsSymmWCGASeq`. -/
theorem isSymmWCGASeq_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} {f : E} {t : ℕ → ℝ} {g φ : ℕ → E} :
    IsSymmWCGASeq dict f t g φ ↔
      φ 0 = 0 ∧
        ∀ k, (∃ F, IsNormingFunctional (f - φ k) F ∧
            IsSymmWeakGreedyStep dict F (t (k + 1)) (g k)) ∧
          φ (k + 1) ∈
            NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio (k + 1)) : Set E) f :=
  Iff.rfl

/-- On a bounded symmetric dictionary, every WCGA sequence is a symmetric WCGA sequence. -/
theorem IsWCGASeq.isSymmWCGASeq_of_symm [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} (hbdd : Bornology.IsBounded dict) (hsymm : ∀ v ∈ dict, -v ∈ dict)
    {f : E} {t : ℕ → ℝ} {g φ : ℕ → E} (h : IsWCGASeq dict f t g φ) :
    IsSymmWCGASeq dict f t g φ := by
  refine ⟨h.1, fun k ↦ ?_⟩
  obtain ⟨⟨F, hF, hg⟩, hφ⟩ := h.2 k
  exact ⟨⟨F, hF, hg.isSymmWeakGreedyStep_of_symm hbdd hsymm⟩, hφ⟩

/-- **Existence of WCGA best-approximation steps**: for any dictionary sequence `g : ℕ → E`, index
`k : ℕ`, and target `f : E` in a real normed space, the finite-dimensional span
`Submodule.span ℝ (g '' Set.Iio k)` admits a best approximation to `f`. -/
theorem exists_mem_metricProjSet_span [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℕ → E) (k : ℕ) (f : E) :
    ∃ φ : E, φ ∈ NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio k) : Set E) f := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (g '' Set.Iio k)) :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio k).image g)
  exact (Submodule.span ℝ (g '' Set.Iio k)).isProximinal_of_finiteDimensional f

/-- **Monotonicity of best-approximation residual norms over nested WCGA spans**: whenever `m ≤ n`,
any best approximation `φ_m` from `span (g '' Iio m)` and `φ_n` from `span (g '' Iio n)` satisfy
`‖f - φ_n‖ ≤ ‖f - φ_m‖` (covering `0 → 1` as well as `k → k + 1`). -/
theorem norm_sub_antitone_of_mem_metricProjSet_span [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℕ → E} {f : E} {m n : ℕ} (hmn : m ≤ n) {φ_m φ_n : E}
    (hm : φ_m ∈ NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio m) : Set E) f)
    (hn : φ_n ∈ NormedSpace.metricProjSet (Submodule.span ℝ (g '' Set.Iio n) : Set E) f) :
    ‖f - φ_n‖ ≤ ‖f - φ_m‖ := by
  have hm_mem : φ_m ∈ (Submodule.span ℝ (g '' Set.Iio m) : Set E) :=
    NormedSpace.metricProjSet_subset _ f hm
  have hsub : Submodule.span ℝ (g '' Set.Iio m) ≤ Submodule.span ℝ (g '' Set.Iio n) :=
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  have hne : (Submodule.span ℝ (g '' Set.Iio n) : Set E).Nonempty := ⟨0, Submodule.zero_mem _⟩
  exact ((NormedSpace.mem_metricProjSet_iff_forall_norm_sub_le hne).mp hn).2 φ_m (hsub hm_mem)

/-- Every WCGA sequence has monotonically non-increasing residual norms across all indices
`m ≤ n` (including `0 → 1`). -/
theorem IsWCGASeq.norm_sub_antitone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} {f : E} {t : ℕ → ℝ} {g φ : ℕ → E}
    (h : IsWCGASeq dict f t g φ) : Antitone (fun k ↦ ‖f - φ k‖) := by
  have hproj : ∀ k, φ k ∈ NormedSpace.metricProjSet
      (Submodule.span ℝ (g '' Set.Iio k) : Set E) f := by
    intro k
    cases k with
    | zero => simp [h.1]
    | succ k => exact (h.2 k).2
  intro m n hmn
  exact norm_sub_antitone_of_mem_metricProjSet_span hmn (hproj m) (hproj n)

/-- Every symmetric WCGA sequence has monotonically non-increasing residual norms across all
indices `m ≤ n` (including `0 → 1`). -/
theorem IsSymmWCGASeq.norm_sub_antitone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {dict : Set E} {f : E} {t : ℕ → ℝ} {g φ : ℕ → E}
    (h : IsSymmWCGASeq dict f t g φ) : Antitone (fun k ↦ ‖f - φ k‖) := by
  have hproj : ∀ k, φ k ∈ NormedSpace.metricProjSet
      (Submodule.span ℝ (g '' Set.Iio k) : Set E) f := by
    intro k
    cases k with
    | zero => simp [h.1]
    | succ k => exact (h.2 k).2
  intro m n hmn
  exact norm_sub_antitone_of_mem_metricProjSet_span hmn (hproj m) (hproj n)

private lemma exists_isNormingFunctional_of_nontrivial [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (u : E) :
    ∃ F : StrongDual ℝ E, IsNormingFunctional u F := by
  obtain ⟨F, hFn, hFu⟩ := exists_dual_vector' ℝ u
  exact ⟨F, hFn, hFu⟩

/-- **Existence of a symmetric WCGA sequence**: in a nontrivial real normed space, any nonempty
bounded dictionary `dict`, target `f`, and weakness schedule `t` with `t (k + 1) < 1` admit a
symmetric WCGA sequence `(g, φ)`. -/
theorem exists_isSymmWCGASeq [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {dict : Set E} (hdict : dict.Nonempty) (hbdd : Bornology.IsBounded dict)
    (f : E) {t : ℕ → ℝ} (ht : ∀ k, t (k + 1) < 1) :
    ∃ g φ : ℕ → E, IsSymmWCGASeq dict f t g φ := by
  classical
  have step : ∀ k (φk : E) (gPrev : ℕ → E),
      ∃ gk : E, (∃ F, IsNormingFunctional (f - φk) F ∧
          IsSymmWeakGreedyStep dict F (t (k + 1)) gk) ∧
        ∃ φnext : E, φnext ∈ NormedSpace.metricProjSet
          (Submodule.span ℝ ((fun i ↦ if i = k then gk else gPrev i) '' Set.Iio (k + 1)) :
            Set E) f := by
    intro k φk gPrev
    obtain ⟨F, hF⟩ := exists_isNormingFunctional_of_nontrivial (f - φk)
    obtain ⟨gk, hgk⟩ := exists_isSymmWeakGreedyStep hdict hbdd F (ht k)
    obtain ⟨φnext, hφnext⟩ :=
      exists_mem_metricProjSet_span (fun i ↦ if i = k then gk else gPrev i) (k + 1) f
    exact ⟨gk, ⟨F, hF, hgk⟩, φnext, hφnext⟩
  let state : ℕ → E × (ℕ → E) :=
    Nat.rec (0, fun _ ↦ 0) fun k ih ↦
      ((step k ih.1 ih.2).choose_spec.2.choose,
        fun i ↦ if i = k then (step k ih.1 ih.2).choose else ih.2 i)
  have state_snd_prefix : ∀ k m, m < k → (state k).2 m = (state (m + 1)).2 m := by
    intro k
    induction k with
    | zero => intro m hm; exact (Nat.not_lt_zero _ hm).elim
    | succ k ih =>
      intro m hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
      · have hne : m ≠ k := hlt.ne
        have hstep_eq : (state (k + 1)).2 m = (state k).2 m := by
          change (if m = k then _ else (state k).2 m) = (state k).2 m
          simp [hne]
        exact hstep_eq.trans (ih m hlt)
      · subst heq
        rfl
  let g : ℕ → E := fun k ↦ (state (k + 1)).2 k
  let φ : ℕ → E := fun k ↦ (state k).1
  have himg_eq : ∀ k, (state (k + 1)).2 '' Set.Iio (k + 1) = g '' Set.Iio (k + 1) := by
    intro k
    refine Set.image_congr fun i hi ↦ ?_
    exact state_snd_prefix (k + 1) i hi
  refine ⟨g, φ, rfl, fun k ↦ ⟨?_, ?_⟩⟩
  · have hgk : g k = (step k (state k).1 (state k).2).choose := by
      dsimp only [g, state]
      split_ifs with hkk
      · rfl
      · exact (hkk rfl).elim
    rw [hgk]
    exact (step k (state k).1 (state k).2).choose_spec.1
  · have hmem := (step k (state k).1 (state k).2).choose_spec.2.choose_spec
    change φ (k + 1) ∈ NormedSpace.metricProjSet
      (Submodule.span ℝ ((state (k + 1)).2 '' Set.Iio (k + 1)) : Set E) f at hmem
    rwa [himg_eq k] at hmem

/-- **Existence of a one-sided WCGA sequence on symmetric dictionaries**: in a nontrivial real
normed space, any nonempty bounded symmetric dictionary `dict`, target `f`, and weakness schedule
`t` with `t (k + 1) < 1` admit a WCGA sequence `(g, φ)`. -/
theorem exists_isWCGASeq_of_symm [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {dict : Set E} (hdict : dict.Nonempty) (hbdd : Bornology.IsBounded dict)
    (hsymm : ∀ v ∈ dict, -v ∈ dict) (f : E) {t : ℕ → ℝ} (ht : ∀ k, t (k + 1) < 1) :
    ∃ g φ : ℕ → E, IsWCGASeq dict f t g φ := by
  classical
  obtain ⟨g, φ, hφ0, hstep⟩ := exists_isSymmWCGASeq hdict hbdd f ht
  have hex : ∀ k, ∃ F, IsNormingFunctional (f - φ k) F ∧
      (IsWeakGreedyStep dict F (t (k + 1)) (g k) ∨
        IsWeakGreedyStep dict F (t (k + 1)) (-g k)) := by
    intro k
    obtain ⟨F, hF, hg_dict, hg_ineq⟩ := (hstep k).1
    rw [← sSup_dual_image_eq_sSup_abs_of_symm hbdd hsymm F] at hg_ineq
    rcases abs_choice (F (g k)) with hpos | hneg
    · exact ⟨F, hF, Or.inl ⟨hg_dict, by rwa [← hpos]⟩⟩
    · exact ⟨F, hF, Or.inr ⟨hsymm (g k) hg_dict, by rwa [map_neg, ← hneg]⟩⟩
  let g' : ℕ → E := fun k ↦
    if IsWeakGreedyStep dict (hex k).choose (t (k + 1)) (g k) then g k else -g k
  have hspan_eq : ∀ n, Submodule.span ℝ (g' '' Set.Iio n) =
      Submodule.span ℝ (g '' Set.Iio n) := by
    intro n
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      dsimp only [g']
      split_ifs
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      · exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rintro _ ⟨j, hj, rfl⟩
      by_cases hcond : IsWeakGreedyStep dict (hex j).choose (t (j + 1)) (g j)
      · refine Submodule.subset_span ⟨j, hj, ?_⟩
        dsimp only [g']
        split_ifs
        rfl
      · have hmem : -g j ∈ Submodule.span ℝ (g' '' Set.Iio n) := by
          refine Submodule.subset_span ⟨j, hj, ?_⟩
          dsimp only [g']
          split_ifs
          rfl
        simpa using Submodule.neg_mem _ hmem
  refine ⟨g', φ, hφ0, fun k ↦ ⟨⟨(hex k).choose, (hex k).choose_spec.1, ?_⟩, ?_⟩⟩
  · dsimp only [g']
    split_ifs with hpos
    · exact hpos
    · exact (hex k).choose_spec.2.resolve_left hpos
  · rw [hspan_eq (k + 1)]
    exact (hstep k).2

end AbstractWCGA

/-! ### Extremal Norming Functionals on `C(K, ℝ)` & Pole-Window Characterization -/

section UniformNorm

/-- Point-evaluation functional `v ↦ s * v z` on `C(K, ℝ)` for a topological space `K`. -/
@[expose]
noncomputable def evalNormingFunctional {K : Type*} [TopologicalSpace K]
    (z : K) (s : ℝ) : StrongDual ℝ C(K, ℝ) :=
  s • ContinuousMap.evalCLM ℝ z

/-- Defining formula for `Approximation.evalNormingFunctional`. -/
theorem evalNormingFunctional_def {K : Type*} [TopologicalSpace K]
    (z : K) (s : ℝ) :
    ⇑(evalNormingFunctional z s) = fun v : C(K, ℝ) ↦ s * v z :=
  rfl

/-- Evaluation formula for `Approximation.evalNormingFunctional`. -/
@[simp, grind =]
theorem evalNormingFunctional_apply {K : Type*} [TopologicalSpace K]
    (z : K) (s : ℝ) (v : C(K, ℝ)) :
    evalNormingFunctional z s v = s * v z :=
  rfl

/-- Operator norm of `Approximation.evalNormingFunctional z s` on `C(K, ℝ)`. -/
@[simp]
theorem norm_evalNormingFunctional {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (z : K) (s : ℝ) :
    ‖evalNormingFunctional z s‖ = |s| := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg s) fun v ↦ ?_
    rw [Real.norm_eq_abs, evalNormingFunctional_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs (v z)).symm.trans_le (v.norm_coe_le_norm z)) (abs_nonneg s)
  · have : Nonempty K := ⟨z⟩
    have hle := (evalNormingFunctional z s).le_opNorm (1 : C(K, ℝ))
    simpa [Real.norm_eq_abs] using hle

/-- Every continuous real-valued function on a nonempty compact space attains its uniform norm at
some point `z : K`. -/
theorem exists_norm_eq_abs_eval {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (u : C(K, ℝ)) : ∃ z : K, |u z| = ‖u‖ := by
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty u.continuous.abs.continuousOn
  refine ⟨z, le_antisymm ?_ ?_⟩
  · exact (Real.norm_eq_abs (u z)).symm.trans_le (u.norm_coe_le_norm z)
  · exact (u.norm_le (abs_nonneg (u z))).mpr fun x ↦ hz (Set.mem_univ x)

private lemma abs_sign_of_ne_zero {r : ℝ} (hr : r ≠ 0) : |Real.sign r| = 1 := by
  rcases Real.sign_apply_eq_of_ne_zero r hr with h | h <;> simp [h]

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  obtain hn | rfl | hp := lt_trichotomy r 0
  · rw [Real.sign_of_neg hn, neg_one_mul, abs_of_neg hn]
  · simp
  · rw [Real.sign_of_pos hp, one_mul, abs_of_pos hp]

/-- Whenever `u ≠ 0` attains its uniform norm at `z : K`,
`evalNormingFunctional z (Real.sign (u z))` is a norming functional for `u`. -/
theorem isNormingFunctional_evalNormingFunctional {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {u : C(K, ℝ)} (hu : u ≠ 0) {z : K} (hz : |u z| = ‖u‖) :
    IsNormingFunctional u (evalNormingFunctional z (Real.sign (u z))) := by
  have huz : u z ≠ 0 := by
    intro h0
    apply hu
    rw [← norm_eq_zero, ← hz, h0, abs_zero]
  refine ⟨?_, ?_⟩
  · rw [norm_evalNormingFunctional, abs_sign_of_ne_zero huz]
  · rw [evalNormingFunctional_apply, sign_mul_self_eq_abs, hz]
    rfl

/-- Every nonzero function `u : C(K, ℝ)` on a nonempty compact space admits an extremal
point-evaluation norming functional. -/
theorem exists_isNormingFunctional_evalNormingFunctional {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] {u : C(K, ℝ)} (hu : u ≠ 0) :
    ∃ z : K, IsNormingFunctional u (evalNormingFunctional z (Real.sign (u z))) := by
  obtain ⟨z, hz⟩ := exists_norm_eq_abs_eval u
  exact ⟨z, isNormingFunctional_evalNormingFunctional hu hz⟩

/-- **Dual-norm quotient supremum characterization** in a nontrivial real normed space:
`‖F‖ = sSup {F v / ‖v‖ | v ≠ 0}`. -/
theorem opNorm_eq_sSup_div_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (F : StrongDual ℝ E) :
    ‖F‖ = sSup {F v / ‖v‖ | v ≠ 0} := by
  set S : Set ℝ := {F v / ‖v‖ | v ≠ 0}
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hS_ne : S.Nonempty := ⟨F v₀ / ‖v₀‖, v₀, hv₀, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖F‖, by
    rintro _ ⟨v, hv, rfl⟩
    exact div_le_of_le_mul₀ (norm_nonneg v) (norm_nonneg F)
      ((le_abs_self (F v)).trans (by simpa [Real.norm_eq_abs] using F.le_opNorm v))⟩
  refine le_antisymm ?_ (csSup_le hS_ne ?_)
  · by_contra! hlt
    rcases lt_or_ge (sSup S) 0 with hneg | hnonneg
    · rcases le_total 0 (F v₀) with hv_pos | hv_neg
      · have hle := le_csSup hS_bdd ⟨v₀, hv₀, rfl⟩
        linarith [div_nonneg hv_pos (norm_nonneg v₀)]
      · have hle := le_csSup hS_bdd ⟨-v₀, neg_ne_zero.mpr hv₀, rfl⟩
        have hpos : 0 ≤ F (-v₀) / ‖-v₀‖ :=
          div_nonneg (by simpa [map_neg] using neg_nonneg.mpr hv_neg) (norm_nonneg _)
        linarith
    · obtain ⟨v, hv_lt⟩ := F.exists_mul_lt_of_lt_opNorm hnonneg hlt
      have hv_ne : v ≠ 0 := by
        rintro rfl
        simp at hv_lt
      have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      rw [Real.norm_eq_abs] at hv_lt
      rcases abs_choice (F v) with hpos | hneg
      · rw [hpos] at hv_lt
        have hle := le_csSup hS_bdd ⟨v, hv_ne, rfl⟩
        linarith [(lt_div_iff₀ hv_norm_pos).mpr hv_lt]
      · rw [hneg, ← map_neg] at hv_lt
        rw [← norm_neg v] at hv_lt hv_norm_pos
        have hle := le_csSup hS_bdd ⟨-v, neg_ne_zero.mpr hv_ne, rfl⟩
        linarith [(lt_div_iff₀ hv_norm_pos).mpr hv_lt]
  · rintro _ ⟨v, hv, rfl⟩
    exact div_le_of_le_mul₀ (norm_nonneg v) (norm_nonneg F)
      ((le_abs_self (F v)).trans (by simpa [Real.norm_eq_abs] using F.le_opNorm v))

/-- Exact dual-norm quotient supremum formula for `Approximation.evalNormingFunctional` over
`C(K, ℝ)`. -/
theorem norm_evalNormingFunctional_eq_sSup_div {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (z : K) (s : ℝ) :
    ‖evalNormingFunctional z s‖ = sSup {evalNormingFunctional z s v / ‖v‖ | v ≠ 0} := by
  have : Nonempty K := ⟨z⟩
  exact opNorm_eq_sSup_div_norm (evalNormingFunctional z s)

/-- When `u ≠ 0` attains its uniform norm at `z : K`, the dual-norm quotient supremum of
`evalNormingFunctional z (Real.sign (u z))` equals `1`. -/
theorem sSup_div_evalNormingFunctional_eq_one {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {u : C(K, ℝ)} (hu : u ≠ 0) {z : K} (hz : |u z| = ‖u‖) :
    sSup {evalNormingFunctional z (Real.sign (u z)) v / ‖v‖ | v ≠ 0} = 1 := by
  rw [← norm_evalNormingFunctional_eq_sSup_div,
    (isNormingFunctional_evalNormingFunctional hu hz).norm_eq_one]

end UniformNorm

/-! ### Greedy Pole-Window Characterization -/

section PoleWindow

private lemma abs_inv_sub_le_of_mem_Icc {p_l p_r z_star p : ℝ}
    (hp_z : p_r < z_star) (hp : p ∈ Set.Icc p_l p_r) :
    |(z_star - p)⁻¹| ≤ (z_star - p_r)⁻¹ := by
  have hpos_r : 0 < z_star - p_r := sub_pos.mpr hp_z
  have hpos_p : 0 < z_star - p := sub_pos.mpr (lt_of_le_of_lt hp.2 hp_z)
  rw [abs_of_pos (inv_pos.mpr hpos_p)]
  exact inv_anti₀ hpos_r (sub_le_sub_left hp.2 z_star)

/-- Exact supremum of `|(z_star - p)⁻¹|` over `p ∈ Set.Icc p_l p_r` when `p_l ≤ p_r < z_star`. -/
theorem sSup_abs_inv_sub_Icc {p_l p_r z_star : ℝ}
    (hp_lr : p_l ≤ p_r) (hp_z : p_r < z_star) :
    sSup ((fun p ↦ |(z_star - p)⁻¹|) '' Set.Icc p_l p_r) = (z_star - p_r)⁻¹ := by
  have hpos_r : 0 < z_star - p_r := sub_pos.mpr hp_z
  have hbdd : BddAbove ((fun p ↦ |(z_star - p)⁻¹|) '' Set.Icc p_l p_r) :=
    ⟨(z_star - p_r)⁻¹, by rintro _ ⟨p, hp, rfl⟩; exact abs_inv_sub_le_of_mem_Icc hp_z hp⟩
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hp_lr).image _) ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact abs_inv_sub_le_of_mem_Icc hp_z hp
  · refine le_csSup hbdd ⟨p_r, ⟨hp_lr, le_rfl⟩, ?_⟩
    dsimp only
    rw [abs_of_pos (inv_pos.mpr hpos_r)]

/-- Exact supremum of `|s * (z_star - p)⁻¹|` over `p ∈ Set.Icc p_l p_r` when
`p_l ≤ p_r < z_star`. -/
theorem sSup_abs_mul_inv_sub_Icc {p_l p_r z_star : ℝ}
    (hp_lr : p_l ≤ p_r) (hp_z : p_r < z_star) (s : ℝ) :
    sSup ((fun p ↦ |s * (z_star - p)⁻¹|) '' Set.Icc p_l p_r) = |s| * (z_star - p_r)⁻¹ := by
  have hpos_r : 0 < z_star - p_r := sub_pos.mpr hp_z
  have hle : ∀ y ∈ (fun p ↦ |s * (z_star - p)⁻¹|) '' Set.Icc p_l p_r,
      y ≤ |s| * (z_star - p_r)⁻¹ := by
    rintro _ ⟨p, hp, rfl⟩
    dsimp only
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_inv_sub_le_of_mem_Icc hp_z hp) (abs_nonneg s)
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr hp_lr).image _) hle) ?_
  refine le_csSup ⟨|s| * (z_star - p_r)⁻¹, hle⟩ ⟨p_r, ⟨hp_lr, le_rfl⟩, ?_⟩
  dsimp only
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos_r)]

/-- **Pole-window equivalence** for the symmetric weak greedy step on shifted reciprocal atoms
`p ↦ (z_star - p)⁻¹`: for `p_l ≤ p_r < z_star`, `0 < t`, and `s ∈ {-1, 1}`, a pole `p ∈ [p_l, p_r]`
satisfies the weak greedy threshold `t * sup_{p'} |s * (z_star - p')⁻¹| ≤ |s * (z_star - p)⁻¹|` if
and only if `p ∈ [max p_l (z_star - (z_star - p_r) / t), p_r]`. -/
theorem greedy_pole_window_iff {p_l p_r z_star t s p : ℝ}
    (hp_lr : p_l ≤ p_r) (hp_z : p_r < z_star) (ht0 : 0 < t)
    (hs : s ∈ ({-1, 1} : Set ℝ)) :
    (p ∈ Set.Icc p_l p_r ∧
      t * sSup ((fun p' ↦ |s * (z_star - p')⁻¹|) '' Set.Icc p_l p_r) ≤
        |s * (z_star - p)⁻¹|) ↔
      p ∈ Set.Icc (max p_l (z_star - (z_star - p_r) / t)) p_r := by
  have hs_abs : |s| = 1 := by
    rcases hs with rfl | rfl <;> simp
  rw [sSup_abs_mul_inv_sub_Icc hp_lr hp_z s, hs_abs, one_mul]
  have hpos_r : 0 < z_star - p_r := sub_pos.mpr hp_z
  constructor
  · rintro ⟨⟨hpl, hpr⟩, hineq⟩
    have hpos_p : 0 < z_star - p := sub_pos.mpr (lt_of_le_of_lt hpr hp_z)
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (inv_pos.mpr hpos_p)] at hineq
    have hmul : t * (z_star - p) ≤ z_star - p_r := by
      have h1 : t * (z_star - p_r)⁻¹ * ((z_star - p_r) * (z_star - p)) ≤
          (z_star - p)⁻¹ * ((z_star - p_r) * (z_star - p)) :=
        mul_le_mul_of_nonneg_right hineq (mul_pos hpos_r hpos_p).le
      calc t * (z_star - p)
          = t * (z_star - p_r)⁻¹ * ((z_star - p_r) * (z_star - p)) := by
            field_simp [hpos_r.ne']
        _ ≤ (z_star - p)⁻¹ * ((z_star - p_r) * (z_star - p)) := h1
        _ = z_star - p_r := by field_simp [hpos_p.ne']
    have hdiv : z_star - p ≤ (z_star - p_r) / t := (le_div_iff₀ ht0).mpr (by linarith)
    exact ⟨max_le hpl (by linarith), hpr⟩
  · rintro ⟨hmax, hpr⟩
    have hpl : p_l ≤ p := (le_max_left _ _).trans hmax
    have hwin : z_star - (z_star - p_r) / t ≤ p := (le_max_right _ _).trans hmax
    have hpos_p : 0 < z_star - p := sub_pos.mpr (lt_of_le_of_lt hpr hp_z)
    have hmul : t * (z_star - p) ≤ z_star - p_r := by
      have h1 : z_star - p ≤ (z_star - p_r) / t := by linarith
      rw [le_div_iff₀ ht0] at h1
      linarith
    refine ⟨⟨hpl, hpr⟩, ?_⟩
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (inv_pos.mpr hpos_p)]
    calc t * (z_star - p_r)⁻¹
        = (t * (z_star - p)) / ((z_star - p_r) * (z_star - p)) := by
          field_simp [hpos_r.ne', hpos_p.ne']
      _ ≤ (z_star - p_r) / ((z_star - p_r) * (z_star - p)) :=
          div_le_div_of_nonneg_right hmul (mul_pos hpos_r hpos_p).le
      _ = (z_star - p)⁻¹ := by field_simp [hpos_r.ne', hpos_p.ne']

/-- When `p_l ≤ p_r < z_star` and `0 < t ≤ 1`, the greedy pole window
`Set.Icc (max p_l (z_star - (z_star - p_r) / t)) p_r` is always nonempty. -/
theorem greedy_pole_window_nonempty {p_l p_r z_star t : ℝ}
    (hp_lr : p_l ≤ p_r) (hp_z : p_r < z_star) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (Set.Icc (max p_l (z_star - (z_star - p_r) / t)) p_r).Nonempty := by
  refine Set.nonempty_Icc.mpr (max_le hp_lr ?_)
  have hpos_r : 0 < z_star - p_r := sub_pos.mpr hp_z
  have hle : z_star - p_r ≤ (z_star - p_r) / t :=
    (le_div_iff₀ ht0).mpr (mul_le_of_le_one_right hpos_r.le ht1)
  linarith

/-- Structural properties of the greedy pole window when `p_l ≤ p_r < a ≤ z_star` and `0 < t ≤ 1`:
the window is nonempty, contained in `Set.Icc p_l p_r`, and bounded strictly below `a`. -/
theorem greedy_pole_window_properties {a p_l p_r z_star t : ℝ}
    (hp_lr : p_l ≤ p_r) (hp_a : p_r < a) (ha_z : a ≤ z_star) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (Set.Icc (max p_l (z_star - (z_star - p_r) / t)) p_r).Nonempty ∧
      Set.Icc (max p_l (z_star - (z_star - p_r) / t)) p_r ⊆ Set.Icc p_l p_r ∧
      ∀ p ∈ Set.Icc (max p_l (z_star - (z_star - p_r) / t)) p_r, p < a := by
  refine ⟨greedy_pole_window_nonempty hp_lr (lt_of_lt_of_le hp_a ha_z) ht0 ht1,
    Set.Icc_subset_Icc (le_max_left _ _) le_rfl, fun p hp ↦ lt_of_le_of_lt hp.2 hp_a⟩

/-- Bridge from abstract `IsSymmWeakGreedyStep` on `C(Set.Icc a b, ℝ)` for any family of shifted
reciprocal atoms `φ` to the explicit greedy pole window. -/
theorem mem_Icc_and_isSymmWeakGreedyStep_evalNormingFunctional_iff
    {a b p_l p_r t s p : ℝ} {z_star : Set.Icc a b}
    (hp_lr : p_l ≤ p_r) (hp_a : p_r < a) (ht0 : 0 < t) (hs : s ∈ ({-1, 1} : Set ℝ))
    {φ : ℝ → C(Set.Icc a b, ℝ)}
    (hφ : ∀ p' ∈ Set.Icc p_l p_r, φ p' z_star = ((z_star : ℝ) - p')⁻¹) :
    (p ∈ Set.Icc p_l p_r ∧
      IsSymmWeakGreedyStep (φ '' Set.Icc p_l p_r) (evalNormingFunctional z_star s) t (φ p)) ↔
      p ∈ Set.Icc (max p_l ((z_star : ℝ) - ((z_star : ℝ) - p_r) / t)) p_r := by
  have hp_z : p_r < (z_star : ℝ) := lt_of_lt_of_le hp_a z_star.2.1
  have himg : (fun v : C(Set.Icc a b, ℝ) ↦ |evalNormingFunctional z_star s v|) ''
        (φ '' Set.Icc p_l p_r) =
      (fun p' ↦ |s * ((z_star : ℝ) - p')⁻¹|) '' Set.Icc p_l p_r := by
    rw [Set.image_image]
    refine Set.image_congr fun p' hp' ↦ ?_
    simp [hφ p' hp']
  rw [← greedy_pole_window_iff hp_lr hp_z ht0 hs]
  constructor
  · rintro ⟨hp, _, hineq⟩
    rw [himg, evalNormingFunctional_apply, hφ p hp] at hineq
    exact ⟨hp, hineq⟩
  · rintro ⟨hp, hineq⟩
    refine ⟨hp, ⟨p, hp, rfl⟩, ?_⟩
    rw [himg, evalNormingFunctional_apply, hφ p hp]
    exact hineq

end PoleWindow

/-! ### Concrete Examples on `C(Set.Icc (0 : ℝ) 1, ℝ)` -/

section Examples

/-- On `C(Set.Icc (0 : ℝ) 1, ℝ)`, `evalNormingFunctional` at `z = 1` with sign `1` is a norming
functional for the coordinate function `x ↦ (x : ℝ)`. -/
theorem isNormingFunctional_subtypeVal_Icc_zero_one :
    IsNormingFunctional
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))
      (evalNormingFunctional ⟨1, zero_le_one, le_rfl⟩ 1) := by
  let u : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hnorm : ‖u‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (u.norm_le zero_le_one).mpr fun x ↦ ?_
      simpa [u, Real.norm_eq_abs] using abs_le.mpr ⟨by linarith [x.2.1], x.2.2⟩
    · simpa [u, z₁, Real.norm_eq_abs] using u.norm_coe_le_norm z₁
  refine ⟨by simp, ?_⟩
  simp [u, hnorm]

/-- On `C(Set.Icc (0 : ℝ) 1, ℝ)`, `evalNormingFunctional` at `z = 0` with sign `1` is not a
norming functional for the coordinate function `x ↦ (x : ℝ)`. -/
theorem not_isNormingFunctional_subtypeVal_Icc_zero_one :
    ¬ IsNormingFunctional
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))
      (evalNormingFunctional ⟨0, le_rfl, zero_le_one⟩ 1) := by
  intro hF
  have happly : (1 : ℝ) * (0 : ℝ) =
      ‖(⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))‖ := hF.apply_self
  have hnorm1 : ‖(⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ))‖ = 1 := by
    have h1 := isNormingFunctional_subtypeVal_Icc_zero_one.apply_self
    simpa using h1.symm
  linarith

private lemma continuous_inv_sub_Icc_zero_one {p : ℝ} (hp : p ≤ -1) :
    Continuous fun x : Set.Icc (0 : ℝ) 1 ↦ ((x : ℝ) - p)⁻¹ :=
  (continuous_subtype_val.sub continuous_const).inv₀ fun x hx ↦ by
    change (x : ℝ) - p = 0 at hx
    linarith [x.2.1]

/-- On `C(Set.Icc (0 : ℝ) 1, ℝ)`, for the negative-pole rational dictionary
`{(x - p)⁻¹ | p ∈ [-2, -1]}` and the evaluation functional `evalNormingFunctional ⟨1, ...⟩ (-1)`,
no one-sided weak greedy step exists at `t = 1 / 2`. -/
theorem not_exists_isWeakGreedyStep_ratDict_neg :
    ¬ ∃ g, IsWeakGreedyStep
      {v : C(Set.Icc (0 : ℝ) 1, ℝ) | ∃ p ∈ Set.Icc (-2 : ℝ) (-1),
        ∀ x : Set.Icc (0 : ℝ) 1, v x = ((x : ℝ) - p)⁻¹}
      (evalNormingFunctional ⟨1, zero_le_one, le_rfl⟩ (-1)) (1 / 2) g := by
  let z₁ : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  let dict : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
    {v | ∃ p ∈ Set.Icc (-2 : ℝ) (-1), ∀ x : Set.Icc (0 : ℝ) 1, v x = ((x : ℝ) - p)⁻¹}
  have hne : dict.Nonempty :=
    ⟨⟨fun x ↦ ((x : ℝ) - (-1))⁻¹, continuous_inv_sub_Icc_zero_one le_rfl⟩,
      -1, ⟨by norm_num, le_rfl⟩, fun _ ↦ rfl⟩
  refine not_exists_isWeakGreedyStep_of_neg hne (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3) ?_
  rintro v ⟨p, hp, hv⟩
  rw [evalNormingFunctional_apply, hv z₁]
  have hpos : 0 < (1 : ℝ) - p := by linarith [hp.2]
  have hle3 : (1 : ℝ) - p ≤ 3 := by linarith [hp.1]
  have hinv : (1 / 3 : ℝ) ≤ (1 - p)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hpos hle3
  change -1 * (1 - p)⁻¹ ≤ -(1 / 3 : ℝ)
  linarith

/-- On the same negative-pole rational dictionary and evaluation functional as in
`not_exists_isWeakGreedyStep_ratDict_neg`, a symmetric weak greedy step exists at `t = 1 / 2`. -/
theorem exists_isSymmWeakGreedyStep_ratDict_neg :
    ∃ g, IsSymmWeakGreedyStep
      {v : C(Set.Icc (0 : ℝ) 1, ℝ) | ∃ p ∈ Set.Icc (-2 : ℝ) (-1),
        ∀ x : Set.Icc (0 : ℝ) 1, v x = ((x : ℝ) - p)⁻¹}
      (evalNormingFunctional ⟨1, zero_le_one, le_rfl⟩ (-1)) (1 / 2) g := by
  let dict : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
    {v | ∃ p ∈ Set.Icc (-2 : ℝ) (-1), ∀ x : Set.Icc (0 : ℝ) 1, v x = ((x : ℝ) - p)⁻¹}
  have hne : dict.Nonempty :=
    ⟨⟨fun x ↦ ((x : ℝ) - (-1))⁻¹, continuous_inv_sub_Icc_zero_one le_rfl⟩,
      -1, ⟨by norm_num, le_rfl⟩, fun _ ↦ rfl⟩
  have hbdd : Bornology.IsBounded dict := by
    rw [_root_.isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro v ⟨p, hp, hv⟩
    refine (v.norm_le zero_le_one).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs, hv x]
    have hge1 : 1 ≤ (x : ℝ) - p := by linarith [x.2.1, hp.2]
    rw [abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hge1
  exact exists_isSymmWeakGreedyStep hne hbdd _ (by norm_num)

end Examples

end Approximation
