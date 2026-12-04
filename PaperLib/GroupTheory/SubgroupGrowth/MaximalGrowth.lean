module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import PaperLib.GroupTheory.Finite.Gaschutz.EulerianFunction
public import PaperLib.GroupTheory.SubgroupGrowth.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Maximal Subgroup Growth, Growth Exponent, and Probabilistic Generation

Maximal-subgroup index slices (`Group.maximalSubgroupsOfIndex`), the maximal-subgroup counting
function $m_s(G)$ (`Group.maximalSubgroupGrowth`), the maximal-subgroup growth exponent
$\mathcal{M}(G)$ (`Group.maxSubgroupGrowthExponent`), the $k$-tuple random generation probability
$P_G(k)$ (`Group.probGen`), and the probabilistic generation thresholds $\nu_\eta(G)$
(`Group.probGenThreshold`) and $\nu(G) = \nu_e(G)$ (`Group.probGenThresholdExp`).

Building on `PaperLib.GroupTheory.SubgroupGrowth.Defs`,
`PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree`,
`PaperLib.GroupTheory.Finite.Gaschutz.EulerianFunction`, and `PaperLib.GroupTheory.PGroup.Frattini`,
this module establishes:
1. Maximal-subgroup slice and count API: inclusion into `subgroupsOfIndex`, boundary evaluations
   at indices `0`, `1`, below `Group.minimalProperIndex G`, and above `Nat.card G`, attainment of
   `Group.minimalProperIndex G` by a maximal subgroup, isomorphism equivalences, surjective
   pullback embeddings, and exact Huppert geometric-sum evaluations for finite $p$-groups.
2. Maximal-subgroup growth exponent $\mathcal{M}(G)$: nonnegativity, pointwise power upper bound
   $m_s(G) \le s^{\mathcal{M}(G)}$, universal characterization, attainment at a finite index for
   nontrivial finite groups, isomorphism invariance, surjective monotonicity, vanishing for cyclic
   groups, and exact formula plus $\mathrm{rank}(G) - 1 \le \mathcal{M}(G) < \mathrm{rank}(G)$ for
   nontrivial finite $p$-groups.
3. Probabilistic generation $P_G(k)$ and thresholds $\nu_\eta(G)$, $\nu(G)$: bounds in $[0, 1]$,
   monotonicity in $k$, exact rank positivity threshold, the maximal-subgroup union bound
   $1 - P_G(k) \le \sum_{s=2}^{|G|} m_s(G) s^{-k}$, the elementary telescoping exponential bound
   $1 - P_G(k) \le 2^{\mathcal{M}(G) + 2 - k}$ for $k \ge \mathcal{M}(G) + 2$, existence and
   quantitative upper bounds on $\nu_\eta(G)$ and $\nu(G)$ in terms of $\mathcal{M}(G)$, isomorphism
   invariance, and Gaschütz surjective monotonicity.
4. Concrete `[Nontrivial]` evaluations on `Multiplicative (ZMod 4)` and
   `Multiplicative (ZMod 2 × ZMod 2)`.

## Main declarations

- `Group.maximalSubgroupsOfIndex`, `Group.maximalSubgroupGrowth`,
  `Group.maximalSubgroupsOfIndex_subset_subgroupsOfIndex`,
  `Group.maximalSubgroupGrowth_le_subgroupGrowth`,
  `Group.maximalSubgroupsOfIndex_zero`, `Group.maximalSubgroupsOfIndex_one`,
  `Group.maximalSubgroupGrowth_zero`, `Group.maximalSubgroupGrowth_one`,
  `Group.maximalSubgroupGrowth_eq_zero_of_lt_minimalProperIndex`,
  `Group.exists_isCoatom_index_eq_minimalProperIndex`,
  `Group.maximalSubgroupGrowth_minimalProperIndex_pos`,
  `Group.minimalProperIndex_eq_sInf_maximalSubgroupGrowth_pos`,
  `MulEquiv.maximalSubgroupsOfIndexEquiv`, `MulEquiv.maximalSubgroupGrowth_eq`,
  `Group.comapMaximalSubgroupsOfIndexEmb`, `Group.maximalSubgroupGrowth_le_of_surjective`,
  `Group.maximalSubgroupGrowth_eq_zero_of_card_lt`,
  `Group.maximalSubgroupGrowth_isPGroup_ne`, `Group.maximalSubgroupGrowth_isPGroup_prime`.
- `Group.maxSubgroupGrowthExponent`, `Group.maxSubgroupGrowthExponent_nonneg`,
  `Group.le_maxSubgroupGrowthExponent_of_pos`,
  `Group.maximalSubgroupGrowth_le_rpow_maxSubgroupGrowthExponent`,
  `Group.maxSubgroupGrowthExponent_le_iff`,
  `Group.exists_index_eq_maxSubgroupGrowthExponent`,
  `MulEquiv.maxSubgroupGrowthExponent_eq`,
  `Group.maxSubgroupGrowthExponent_le_of_surjective`,
  `Group.maxSubgroupGrowthExponent_isPGroup`,
  `Group.rank_sub_one_le_maxSubgroupGrowthExponent_isPGroup`,
  `Group.maxSubgroupGrowthExponent_lt_rank_isPGroup`,
  `Group.maxSubgroupGrowthExponent_eq_zero_of_isCyclic`.
- `Group.probGen`, `Group.probGenThreshold`, `Group.probGenThresholdExp`,
  `Group.probGen_nonneg`, `Group.probGen_le_one`, `Group.probGen_mono`,
  `Group.probGen_pos_iff_rank_le`, `Group.probGen_eq_zero_iff_lt_rank`,
  `Group.probGen_eq_zero_of_lt_rank`,
  `Group.one_sub_probGen_le_sum_maximalSubgroupGrowth`,
  `Group.one_sub_probGen_le_of_maxSubgroupGrowthExponent`,
  `Group.exists_probGen_ge_of_lt_one`, `Group.exists_probGen_ge_one_div`,
  `Group.one_le_probGenThreshold`, `Group.one_div_le_probGen_probGenThreshold`,
  `Group.probGenThreshold_le_of_le`, `Group.rank_le_probGenThreshold`,
  `Group.probGenThreshold_anti_on`,
  `Group.probGenThreshold_le_ceil_maxSubgroupGrowthExponent`,
  `Group.probGenThreshold_le_maxSubgroupGrowthExponent_add`,
  `Group.one_le_probGenThresholdExp`, `Group.one_div_exp_le_probGen_probGenThresholdExp`,
  `Group.rank_le_probGenThresholdExp`,
  `Group.probGenThresholdExp_le_ceil_maxSubgroupGrowthExponent`,
  `Group.probGenThresholdExp_le_maxSubgroupGrowthExponent_add`,
  `MulEquiv.probGen_eq`, `MulEquiv.probGenThreshold_eq`, `MulEquiv.probGenThresholdExp_eq`,
  `Group.probGen_le_of_surjective`, `Group.probGenThreshold_le_of_surjective`,
  `Group.probGenThresholdExp_le_of_surjective`.
- `Group.maximalSubgroupGrowth_multiplicative_zmod_four_two`,
  `Group.maxSubgroupGrowthExponent_multiplicative_zmod_four`,
  `Group.probGen_multiplicative_zmod_four_one`,
  `Group.maximalSubgroupGrowth_multiplicative_zmod_two_prod_two`,
  `Group.maxSubgroupGrowthExponent_multiplicative_zmod_two_prod`,
  `Group.probGen_multiplicative_zmod_two_prod_one`.
-/

public section

namespace Group

/-! ### 1. Maximal Subgroup Slices and Counting Function -/

section MaximalSlices
variable (G : Type*) [Group G]

/-- Maximal proper subgroups of `G` whose `Subgroup.index` equals `s`. -/
def maximalSubgroupsOfIndex (s : ℕ) : Set (Subgroup G) :=
  {M : Subgroup G | IsCoatom M ∧ M.index = s}

/-- Definitional unfolding of `Group.maximalSubgroupsOfIndex`. -/
theorem maximalSubgroupsOfIndex_def (s : ℕ) :
    maximalSubgroupsOfIndex G s = {M : Subgroup G | IsCoatom M ∧ M.index = s} := by
  rw [maximalSubgroupsOfIndex]

/-- The number $m_s(G)$ of maximal proper subgroups of `G` of finite index `s`, guarded to `0`
at `s = 0`. -/
noncomputable def maximalSubgroupGrowth (s : ℕ) : ℕ :=
  if s = 0 then 0 else Nat.card (maximalSubgroupsOfIndex G s)

/-- Definitional unfolding of `Group.maximalSubgroupGrowth`. -/
theorem maximalSubgroupGrowth_def (s : ℕ) :
    maximalSubgroupGrowth G s = if s = 0 then 0 else Nat.card (maximalSubgroupsOfIndex G s) := by
  rw [maximalSubgroupGrowth]

end MaximalSlices

section MaximalSliceAPI
variable {G : Type*} [Group G]

/-- A subgroup `M` belongs to `maximalSubgroupsOfIndex G s` iff `M` is maximal of index `s`. -/
@[simp, grind =]
theorem mem_maximalSubgroupsOfIndex_iff {s : ℕ} {M : Subgroup G} :
    M ∈ maximalSubgroupsOfIndex G s ↔ IsCoatom M ∧ M.index = s := by
  rw [maximalSubgroupsOfIndex_def]; rfl

/-- Every maximal subgroup of index `s` belongs to `subgroupsOfIndex G s`. -/
theorem maximalSubgroupsOfIndex_subset_subgroupsOfIndex (s : ℕ) :
    maximalSubgroupsOfIndex G s ⊆ subgroupsOfIndex G s :=
  fun _ hM ↦ mem_subgroupsOfIndex_iff.mpr (mem_maximalSubgroupsOfIndex_iff.mp hM).2

/-- Distinct maximal-subgroup index slices `maximalSubgroupsOfIndex G s` are pairwise disjoint. -/
theorem pairwiseDisjoint_maximalSubgroupsOfIndex :
    (Set.univ : Set ℕ).PairwiseDisjoint (maximalSubgroupsOfIndex G) :=
  fun _ _ _ _ hmn ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hmn ((mem_maximalSubgroupsOfIndex_iff.mp h₁).2.symm.trans
      (mem_maximalSubgroupsOfIndex_iff.mp h₂).2)

/-- Under `HasFiniteSubgroupGrowth G`, `maximalSubgroupsOfIndex G s` is finite for `s ≠ 0`. -/
theorem HasFiniteSubgroupGrowth.finite_maximalSubgroupsOfIndex [HasFiniteSubgroupGrowth G] {s : ℕ}
    (hs : s ≠ 0) : (maximalSubgroupsOfIndex G s).Finite :=
  (HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hs).subset
    (maximalSubgroupsOfIndex_subset_subgroupsOfIndex s)

/-- For `s ≠ 0`, `maximalSubgroupGrowth G s` equals `Nat.card (maximalSubgroupsOfIndex G s)`. -/
theorem maximalSubgroupGrowth_of_ne_zero {s : ℕ} (hs : s ≠ 0) :
    maximalSubgroupGrowth G s = Nat.card (maximalSubgroupsOfIndex G s) := by
  simp [maximalSubgroupGrowth_def, hs]

/-- Under `HasFiniteSubgroupGrowth G`, maximal subgroup growth is at most subgroup growth. -/
theorem maximalSubgroupGrowth_le_subgroupGrowth [HasFiniteSubgroupGrowth G] (s : ℕ) :
    maximalSubgroupGrowth G s ≤ subgroupGrowth G s := by
  by_cases hs : s = 0
  · simp [maximalSubgroupGrowth_def, hs]
  · rw [maximalSubgroupGrowth_of_ne_zero hs, subgroupGrowth_of_ne_zero hs, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (maximalSubgroupsOfIndex_subset_subgroupsOfIndex s)
      (HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hs)

/-- In a finite group `G`, no maximal subgroup has index `0`. -/
@[simp, grind =]
theorem maximalSubgroupsOfIndex_zero [Finite G] : maximalSubgroupsOfIndex G 0 = ∅ := by
  ext M
  simp only [mem_maximalSubgroupsOfIndex_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h0⟩
  exact Subgroup.index_ne_zero h0

/-- No maximal subgroup has index `1`, since index `1` characterizes `⊤`. -/
@[simp, grind =]
theorem maximalSubgroupsOfIndex_one : maximalSubgroupsOfIndex G 1 = ∅ := by
  ext M
  simp only [mem_maximalSubgroupsOfIndex_iff, Subgroup.index_eq_one, Set.mem_empty_iff_false,
    iff_false]
  rintro ⟨hM, rfl⟩
  exact hM.1 rfl

/-- At index `0`, the guarded maximal-subgroup count `maximalSubgroupGrowth G 0` vanishes. -/
@[simp, grind =]
theorem maximalSubgroupGrowth_zero : maximalSubgroupGrowth G 0 = 0 := by
  simp [maximalSubgroupGrowth_def]

/-- Every group `G` has `maximalSubgroupGrowth G 1 = 0`. -/
@[simp, grind =]
theorem maximalSubgroupGrowth_one : maximalSubgroupGrowth G 1 = 0 := by
  rw [maximalSubgroupGrowth_of_ne_zero one_ne_zero, maximalSubgroupsOfIndex_one,
    Nat.card_coe_set_eq, Set.ncard_empty]

/-- For every `s < minimalProperIndex G`, `maximalSubgroupGrowth G s = 0`. -/
theorem maximalSubgroupGrowth_eq_zero_of_lt_minimalProperIndex {s : ℕ}
    (hs : s < minimalProperIndex G) : maximalSubgroupGrowth G s = 0 := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · rw [maximalSubgroupGrowth_of_ne_zero hs0]
    have hemp : maximalSubgroupsOfIndex G s = ∅ := by
      ext M
      simp only [mem_maximalSubgroupsOfIndex_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hM, hidx⟩
      have : M.FiniteIndex := ⟨hidx.symm ▸ hs0⟩
      have hle : minimalProperIndex G ≤ M.index := minimalProperIndex_le_index hM.lt_top
      omega
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

/-- In a finite group `G`, `maximalSubgroupGrowth G s = 0` whenever `Nat.card G < s`. -/
theorem maximalSubgroupGrowth_eq_zero_of_card_lt [Finite G] {s : ℕ} (hs : Nat.card G < s) :
    maximalSubgroupGrowth G s = 0 := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · rw [maximalSubgroupGrowth_of_ne_zero hs0]
    have hemp : maximalSubgroupsOfIndex G s = ∅ := by
      ext M
      simp only [mem_maximalSubgroupsOfIndex_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hidx⟩
      have hle : M.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos M.index_dvd_card
      omega
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

end MaximalSliceAPI

section MinimalProperIndexMaximal
variable (G : Type*) [Group G] [Finite G] [Nontrivial G]

/-- Every nontrivial finite group admits a maximal subgroup attaining `Group.minimalProperIndex G`.
-/
theorem exists_isCoatom_index_eq_minimalProperIndex :
    ∃ M : Subgroup G, IsCoatom M ∧ M.index = minimalProperIndex G := by
  obtain ⟨H, hHlt, hHidx⟩ := exists_lt_top_index_eq_minimalProperIndex G
  have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
  obtain ⟨M, hM, hHM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom H).resolve_left hHlt.ne
  have hdvd : M.index ∣ H.index := Subgroup.index_dvd_of_le hHM
  have hle : M.index ≤ minimalProperIndex G :=
    hHidx ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero) hdvd
  have hge : minimalProperIndex G ≤ M.index := minimalProperIndex_le_index hM.lt_top
  exact ⟨M, hM, le_antisymm hle hge⟩

/-- For every nontrivial finite group `G`, `0 < maximalSubgroupGrowth G (minimalProperIndex G)`. -/
theorem maximalSubgroupGrowth_minimalProperIndex_pos :
    0 < maximalSubgroupGrowth G (minimalProperIndex G) := by
  have h2 : 2 ≤ minimalProperIndex G := two_le_minimalProperIndex G
  rw [maximalSubgroupGrowth_of_ne_zero (by omega), Nat.card_pos_iff]
  obtain ⟨M, hM, hidx⟩ := exists_isCoatom_index_eq_minimalProperIndex G
  have : Finite ↥(maximalSubgroupsOfIndex G (minimalProperIndex G)) :=
    HasFiniteSubgroupGrowth.finite_maximalSubgroupsOfIndex (by omega)
  exact ⟨⟨⟨M, mem_maximalSubgroupsOfIndex_iff.mpr ⟨hM, hidx⟩⟩⟩, inferInstance⟩

/-- For every nontrivial finite group `G`, `Group.minimalProperIndex G` is the least integer
`s ≥ 2` with `0 < maximalSubgroupGrowth G s`. -/
theorem minimalProperIndex_eq_sInf_maximalSubgroupGrowth_pos :
    minimalProperIndex G = sInf {s : ℕ | 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s} := by
  let S : Set ℕ := {s : ℕ | 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s}
  have hmem : minimalProperIndex G ∈ S :=
    ⟨two_le_minimalProperIndex G, maximalSubgroupGrowth_minimalProperIndex_pos G⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem)
  refine le_csInf ⟨minimalProperIndex G, hmem⟩ fun s hs ↦ ?_
  by_contra hlt
  push Not at hlt
  exact hs.2.ne' (maximalSubgroupGrowth_eq_zero_of_lt_minimalProperIndex hlt)

end MinimalProperIndexMaximal

section MaximalFunctoriality

section Isomorphism
variable {G H : Type*} [Group G] [Group H]

/-- A group isomorphism `e : G ≃* H` induces a bijection between maximal-subgroup slices of
index `s`. -/
def _root_.MulEquiv.maximalSubgroupsOfIndexEquiv (e : G ≃* H) (s : ℕ) :
    ↥(maximalSubgroupsOfIndex G s) ≃ ↥(maximalSubgroupsOfIndex H s) where
  toFun M := ⟨M.1.map (e : G →* H), mem_maximalSubgroupsOfIndex_iff.mpr
    ⟨(OrderIso.isCoatom_iff e.mapSubgroup M.1).mpr (mem_maximalSubgroupsOfIndex_iff.mp M.2).1,
      by simp [(mem_maximalSubgroupsOfIndex_iff.mp M.2).2]⟩⟩
  invFun K := ⟨K.1.map (e.symm : H →* G), mem_maximalSubgroupsOfIndex_iff.mpr
    ⟨(OrderIso.isCoatom_iff e.symm.mapSubgroup K.1).mpr (mem_maximalSubgroupsOfIndex_iff.mp K.2).1,
      by simp [(mem_maximalSubgroupsOfIndex_iff.mp K.2).2]⟩⟩
  left_inv M := by ext x; simp [Subgroup.map_map]
  right_inv K := by ext y; simp [Subgroup.map_map]

/-- Definitional unfolding of `MulEquiv.maximalSubgroupsOfIndexEquiv`. -/
theorem _root_.MulEquiv.maximalSubgroupsOfIndexEquiv_def (e : G ≃* H) (s : ℕ) :
    e.maximalSubgroupsOfIndexEquiv s =
      { toFun := fun M ↦ ⟨M.1.map (e : G →* H), mem_maximalSubgroupsOfIndex_iff.mpr
          ⟨(OrderIso.isCoatom_iff e.mapSubgroup M.1).mpr
              (mem_maximalSubgroupsOfIndex_iff.mp M.2).1,
            by simp [(mem_maximalSubgroupsOfIndex_iff.mp M.2).2]⟩⟩
        invFun := fun K ↦ ⟨K.1.map (e.symm : H →* G), mem_maximalSubgroupsOfIndex_iff.mpr
          ⟨(OrderIso.isCoatom_iff e.symm.mapSubgroup K.1).mpr
              (mem_maximalSubgroupsOfIndex_iff.mp K.2).1,
            by simp [(mem_maximalSubgroupsOfIndex_iff.mp K.2).2]⟩⟩
        left_inv := fun M ↦ by ext x; simp [Subgroup.map_map]
        right_inv := fun K ↦ by ext y; simp [Subgroup.map_map] } := by
  rw [MulEquiv.maximalSubgroupsOfIndexEquiv]

/-- Underlying subgroup image under `MulEquiv.maximalSubgroupsOfIndexEquiv`. -/
@[simp, grind =]
theorem _root_.MulEquiv.maximalSubgroupsOfIndexEquiv_apply (e : G ≃* H) (s : ℕ)
    (M : ↥(maximalSubgroupsOfIndex G s)) :
    (e.maximalSubgroupsOfIndexEquiv s M : Subgroup H) = M.1.map (e : G →* H) := by
  rw [MulEquiv.maximalSubgroupsOfIndexEquiv_def]; rfl

/-- Underlying subgroup image under `(MulEquiv.maximalSubgroupsOfIndexEquiv e s).symm`. -/
@[simp, grind =]
theorem _root_.MulEquiv.maximalSubgroupsOfIndexEquiv_symm_apply (e : G ≃* H) (s : ℕ)
    (K : ↥(maximalSubgroupsOfIndex H s)) :
    ((e.maximalSubgroupsOfIndexEquiv s).symm K : Subgroup G) = K.1.map (e.symm : H →* G) := by
  rw [MulEquiv.maximalSubgroupsOfIndexEquiv_def]; rfl

/-- Compatibility of `MulEquiv.maximalSubgroupsOfIndexEquiv` with inversion of isomorphisms. -/
theorem _root_.MulEquiv.maximalSubgroupsOfIndexEquiv_symm (e : G ≃* H) (s : ℕ) :
    (e.maximalSubgroupsOfIndexEquiv s).symm = e.symm.maximalSubgroupsOfIndexEquiv s := by
  ext K x; simp

/-- Isomorphic groups have identical maximal subgroup growth at every index `s`. -/
theorem _root_.MulEquiv.maximalSubgroupGrowth_eq (e : G ≃* H) (s : ℕ) :
    maximalSubgroupGrowth G s = maximalSubgroupGrowth H s := by
  by_cases hs : s = 0
  · simp [hs]
  · rw [maximalSubgroupGrowth_of_ne_zero hs, maximalSubgroupGrowth_of_ne_zero hs]
    exact Nat.card_congr (e.maximalSubgroupsOfIndexEquiv s)

end Isomorphism

/-- On `MulEquiv.refl G`, `maximalSubgroupsOfIndexEquiv` is `Equiv.refl`. -/
@[simp]
theorem _root_.MulEquiv.maximalSubgroupsOfIndexEquiv_refl (G : Type*) [Group G] (s : ℕ) :
    (MulEquiv.refl G).maximalSubgroupsOfIndexEquiv s = Equiv.refl _ := by
  ext M x; simp

/-- Compatibility of `MulEquiv.maximalSubgroupsOfIndexEquiv` with composition of isomorphisms. -/
theorem _root_.MulEquiv.maximalSubgroupsOfIndexEquiv_trans {G H K : Type*} [Group G] [Group H]
    [Group K] (e₁ : G ≃* H) (e₂ : H ≃* K) (s : ℕ) :
    (e₁.trans e₂).maximalSubgroupsOfIndexEquiv s =
      (e₁.maximalSubgroupsOfIndexEquiv s).trans (e₂.maximalSubgroupsOfIndexEquiv s) := by
  ext M x; simp [Subgroup.map_map]

section SurjectivePullback
variable {G Q : Type*} [Group G] [Group Q]

/-- Pullback along a surjective homomorphism `f : G →* Q` embeds `maximalSubgroupsOfIndex Q s` into
`maximalSubgroupsOfIndex G s`. -/
def comapMaximalSubgroupsOfIndexEmb (f : G →* Q) (hf : Function.Surjective f) (s : ℕ) :
    ↥(maximalSubgroupsOfIndex Q s) ↪ ↥(maximalSubgroupsOfIndex G s) where
  toFun M := ⟨M.1.comap f, mem_maximalSubgroupsOfIndex_iff.mpr
    ⟨Subgroup.isCoatom_comap_of_surjective hf (mem_maximalSubgroupsOfIndex_iff.mp M.2).1,
      by simpa [Subgroup.index_comap_of_surjective M.1 hf] using
        (mem_maximalSubgroupsOfIndex_iff.mp M.2).2⟩⟩
  inj' _ _ h := Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h))

/-- Definitional unfolding of `Group.comapMaximalSubgroupsOfIndexEmb`. -/
theorem comapMaximalSubgroupsOfIndexEmb_def (f : G →* Q) (hf : Function.Surjective f) (s : ℕ) :
    comapMaximalSubgroupsOfIndexEmb f hf s =
      { toFun := fun M ↦ ⟨M.1.comap f, mem_maximalSubgroupsOfIndex_iff.mpr
          ⟨Subgroup.isCoatom_comap_of_surjective hf (mem_maximalSubgroupsOfIndex_iff.mp M.2).1,
            by simpa [Subgroup.index_comap_of_surjective M.1 hf] using
              (mem_maximalSubgroupsOfIndex_iff.mp M.2).2⟩⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h)) } :=
  by rw [comapMaximalSubgroupsOfIndexEmb]

/-- Underlying subgroup image under `Group.comapMaximalSubgroupsOfIndexEmb`. -/
@[simp, grind =]
theorem coe_comapMaximalSubgroupsOfIndexEmb_apply (f : G →* Q) (hf : Function.Surjective f)
    (s : ℕ) (M : ↥(maximalSubgroupsOfIndex Q s)) :
    (comapMaximalSubgroupsOfIndexEmb f hf s M : Subgroup G) = M.1.comap f := by
  rw [comapMaximalSubgroupsOfIndexEmb_def]; rfl

/-- Maximal subgroup growth is nonincreasing along surjective homomorphisms: `m_s(Q) ≤ m_s(G)`. -/
theorem maximalSubgroupGrowth_le_of_surjective [HasFiniteSubgroupGrowth G] (f : G →* Q)
    (hf : Function.Surjective f) (s : ℕ) :
    maximalSubgroupGrowth Q s ≤ maximalSubgroupGrowth G s := by
  by_cases hs : s = 0
  · simp [hs]
  · have : Finite ↥(maximalSubgroupsOfIndex G s) :=
      HasFiniteSubgroupGrowth.finite_maximalSubgroupsOfIndex hs
    rw [maximalSubgroupGrowth_of_ne_zero hs, maximalSubgroupGrowth_of_ne_zero hs]
    exact Nat.card_le_card_of_injective _ (comapMaximalSubgroupsOfIndexEmb f hf s).injective

end SurjectivePullback

end MaximalFunctoriality

section MaximalPGroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- In a finite $p$-group ($p$ prime), there are no maximal subgroups of index `s ≠ p`. -/
theorem maximalSubgroupGrowth_isPGroup_ne (hG : IsPGroup p G) {s : ℕ} (hs : s ≠ p) :
    maximalSubgroupGrowth G s = 0 := by
  by_cases hs0 : s = 0
  · simp [hs0]
  · have : Group.IsNilpotent G := hG.isNilpotent
    rw [maximalSubgroupGrowth_of_ne_zero hs0]
    have hemp : maximalSubgroupsOfIndex G s = ∅ := by
      ext M
      simp only [mem_maximalSubgroupsOfIndex_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hM, hidx⟩
      exact hs (hidx.symm.trans (hG.normal_and_index_eq_prime_of_isCoatom hM).2)
    rw [hemp, Nat.card_coe_set_eq, Set.ncard_empty]

/-- In a finite $p$-group ($p$ prime), the number of maximal subgroups of index $p$ equals
$\sum_{i < \mathrm{rank}(G)} p^i$. -/
theorem maximalSubgroupGrowth_isPGroup_prime (hG : IsPGroup p G) :
    maximalSubgroupGrowth G p = ∑ i ∈ Finset.range (Group.rank G), p ^ i := by
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hG.isNilpotent
  rw [maximalSubgroupGrowth_of_ne_zero hp.ne_zero]
  have hset : maximalSubgroupsOfIndex G p = {M : Subgroup G | IsCoatom M} := by
    ext M
    simp only [mem_maximalSubgroupsOfIndex_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hM ↦ (hG.normal_and_index_eq_prime_of_isCoatom hM).2
  rw [hset, hG.natCard_isCoatom_eq_geom_sum]

end MaximalPGroup

/-! ### 2. Maximal Subgroup Growth Exponent -/

section GrowthExponent

/-- The maximal-subgroup growth exponent
$\mathcal{M}(G) = \sup (\{0\} \cup \{\log m_s(G) / \log s : s \ge 2,\; m_s(G) > 0\})$. -/
noncomputable def maxSubgroupGrowthExponent (G : Type*) [Group G] : ℝ :=
  sSup (insert (0 : ℝ) {x : ℝ | ∃ s : ℕ, 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s ∧
    x = Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ)})

/-- Definitional unfolding of `Group.maxSubgroupGrowthExponent`. -/
theorem maxSubgroupGrowthExponent_def (G : Type*) [Group G] :
    maxSubgroupGrowthExponent G =
      sSup (insert (0 : ℝ) {x : ℝ | ∃ s : ℕ, 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s ∧
        x = Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ)}) := by
  rw [maxSubgroupGrowthExponent]

private lemma maxSubgroupGrowthExponentSet_finite (G : Type*) [Group G] [Finite G] :
    (insert (0 : ℝ) {x : ℝ | ∃ s : ℕ, 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s ∧
      x = Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ)}).Finite := by
  refine Set.Finite.insert 0 ?_
  let f : ℕ → ℝ := fun s ↦ Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ)
  refine ((Finset.finite_toSet (Finset.Icc 2 (Nat.card G))).image f).subset ?_
  rintro x ⟨s, hs2, hpos, rfl⟩
  refine ⟨s, ?_, rfl⟩
  rw [Finset.mem_coe, Finset.mem_Icc]
  refine ⟨hs2, ?_⟩
  by_contra hgt
  push Not at hgt
  exact hpos.ne' (maximalSubgroupGrowth_eq_zero_of_card_lt hgt)

/-- For every finite group `G`, `0 ≤ Group.maxSubgroupGrowthExponent G`. -/
theorem maxSubgroupGrowthExponent_nonneg (G : Type*) [Group G] [Finite G] :
    0 ≤ maxSubgroupGrowthExponent G :=
  le_csSup (maxSubgroupGrowthExponentSet_finite G).bddAbove (Set.mem_insert 0 _)

/-- For a finite group `G` and any index `s ≥ 2` with `0 < maximalSubgroupGrowth G s`,
$\log m_s(G) / \log s \le \mathcal{M}(G)$. -/
theorem le_maxSubgroupGrowthExponent_of_pos {G : Type*} [Group G] [Finite G] {s : ℕ} (hs : 2 ≤ s)
    (hpos : 0 < maximalSubgroupGrowth G s) :
    Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ) ≤
      maxSubgroupGrowthExponent G :=
  le_csSup (maxSubgroupGrowthExponentSet_finite G).bddAbove
    (Set.mem_insert_of_mem 0 ⟨s, hs, hpos, rfl⟩)

/-- For a finite group `G` and every `s ≥ 2`, `m_s(G) ≤ s ^ maxSubgroupGrowthExponent G`. -/
theorem maximalSubgroupGrowth_le_rpow_maxSubgroupGrowthExponent {G : Type*} [Group G] [Finite G]
    {s : ℕ} (hs : 2 ≤ s) :
    (maximalSubgroupGrowth G s : ℝ) ≤ (s : ℝ) ^ maxSubgroupGrowthExponent G := by
  by_cases h0 : maximalSubgroupGrowth G s = 0
  · rw [h0, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg s) _
  · have hpos : 0 < maximalSubgroupGrowth G s := Nat.pos_of_ne_zero h0
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hlog_pos : 0 < Real.log (s : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < s by omega))
    have hle := le_maxSubgroupGrowthExponent_of_pos hs hpos
    rw [div_le_iff₀ hlog_pos] at hle
    have hm_pos : (0 : ℝ) < (maximalSubgroupGrowth G s : ℝ) := Nat.cast_pos.mpr hpos
    rw [← Real.exp_log hm_pos, Real.rpow_def_of_pos hs_pos]
    exact Real.exp_le_exp.mpr (by linarith)

/-- For a finite group `G` and `0 ≤ c`, `maxSubgroupGrowthExponent G ≤ c` holds if and only if
`m_s(G) ≤ s ^ c` for all `s ≥ 2`. -/
theorem maxSubgroupGrowthExponent_le_iff {G : Type*} [Group G] [Finite G] {c : ℝ} (hc : 0 ≤ c) :
    maxSubgroupGrowthExponent G ≤ c ↔
      ∀ s : ℕ, 2 ≤ s → (maximalSubgroupGrowth G s : ℝ) ≤ (s : ℝ) ^ c := by
  refine ⟨fun hle s hs ↦ ?_, fun hall ↦ ?_⟩
  · exact (maximalSubgroupGrowth_le_rpow_maxSubgroupGrowthExponent hs).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ s by omega)) hle)
  · rw [maxSubgroupGrowthExponent_def]
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro x (rfl | ⟨s, hs, hpos, rfl⟩)
    · exact hc
    · have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
      have hlog_pos : 0 < Real.log (s : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < s by omega))
      rw [div_le_iff₀ hlog_pos]
      have hbound := hall s hs
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos) hbound
      rwa [Real.log_rpow hs_pos] at hlog

/-- For every nontrivial finite group `G`, `Group.maxSubgroupGrowthExponent G` is attained at some
index `s ≥ 2` with `0 < maximalSubgroupGrowth G s`. -/
theorem exists_index_eq_maxSubgroupGrowthExponent (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    ∃ s : ℕ, 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s ∧
      Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ) =
        maxSubgroupGrowthExponent G := by
  let S : Set ℝ := insert (0 : ℝ) {x : ℝ | ∃ s : ℕ, 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s ∧
    x = Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ)}
  have hmem : sSup S ∈ S :=
    (Set.insert_nonempty _ _).csSup_mem (maxSubgroupGrowthExponentSet_finite G)
  rcases hmem with h0 | ⟨s, hs, hpos, heq⟩
  · let q := minimalProperIndex G
    have hq2 : 2 ≤ q := two_le_minimalProperIndex G
    have hqpos : 0 < maximalSubgroupGrowth G q := maximalSubgroupGrowth_minimalProperIndex_pos G
    have hle : Real.log (maximalSubgroupGrowth G q : ℝ) / Real.log (q : ℝ) ≤
        maxSubgroupGrowthExponent G := le_maxSubgroupGrowthExponent_of_pos hq2 hqpos
    have hnonneg : 0 ≤ Real.log (maximalSubgroupGrowth G q : ℝ) / Real.log (q : ℝ) :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast hqpos))
        (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
    have hM0 : maxSubgroupGrowthExponent G = 0 := by rw [maxSubgroupGrowthExponent_def]; exact h0
    exact ⟨q, hq2, hqpos, le_antisymm hle (hM0.symm ▸ hnonneg)⟩
  · exact ⟨s, hs, hpos, heq.symm⟩

/-- Isomorphism invariance of `Group.maxSubgroupGrowthExponent`. -/
theorem _root_.MulEquiv.maxSubgroupGrowthExponent_eq {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : maxSubgroupGrowthExponent G = maxSubgroupGrowthExponent H := by
  simp_rw [maxSubgroupGrowthExponent_def, e.maximalSubgroupGrowth_eq]

/-- `Group.maxSubgroupGrowthExponent` is nonincreasing along surjective homomorphisms from a finite
group: $\mathcal{M}(Q) \le \mathcal{M}(G)$. -/
theorem maxSubgroupGrowthExponent_le_of_surjective {G Q : Type*} [Group G] [Group Q] [Finite G]
    (f : G →* Q) (hf : Function.Surjective f) :
    maxSubgroupGrowthExponent Q ≤ maxSubgroupGrowthExponent G := by
  have : Finite Q := Finite.of_surjective f hf
  rw [maxSubgroupGrowthExponent_le_iff (maxSubgroupGrowthExponent_nonneg G)]
  intro s hs
  exact (Nat.cast_le.mpr (maximalSubgroupGrowth_le_of_surjective f hf s)).trans
    (maximalSubgroupGrowth_le_rpow_maxSubgroupGrowthExponent hs)

/-- For a nontrivial finite $p$-group ($p$ prime),
$\mathcal{M}(G) = \log\bigl(\sum_{i < \mathrm{rank}(G)} p^i\bigr) / \log p$. -/
theorem maxSubgroupGrowthExponent_isPGroup {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    maxSubgroupGrowthExponent G =
      Real.log (∑ i ∈ Finset.range (Group.rank G), (p : ℝ) ^ i) / Real.log (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hrank : 0 < Group.rank G := Group.rank_pos G
  have hsum_cast : (maximalSubgroupGrowth G p : ℝ) =
      ∑ i ∈ Finset.range (Group.rank G), (p : ℝ) ^ i := by
    rw [maximalSubgroupGrowth_isPGroup_prime hG]; push_cast; rfl
  have hmp_pos : 0 < maximalSubgroupGrowth G p := by
    rw [maximalSubgroupGrowth_isPGroup_prime hG]
    exact lt_of_lt_of_le (by positivity : 0 < p ^ 0)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hrank))
  have hnonneg : 0 ≤ Real.log (maximalSubgroupGrowth G p : ℝ) / Real.log (p : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hmp_pos))
      (Real.log_nonneg (by exact_mod_cast hp.one_le))
  rw [← hsum_cast]
  refine le_antisymm ?_ (le_maxSubgroupGrowthExponent_of_pos hp.two_le hmp_pos)
  rw [maxSubgroupGrowthExponent_def]
  refine csSup_le (Set.insert_nonempty _ _) ?_
  rintro x (rfl | ⟨s, _, hspos, rfl⟩)
  · exact hnonneg
  · have hsp : s = p := by
      by_contra hne
      exact hspos.ne' (maximalSubgroupGrowth_isPGroup_ne hG hne)
    subst hsp; exact le_rfl

/-- For a nontrivial finite $p$-group ($p$ prime),
$\mathrm{rank}(G) - 1 \le \mathcal{M}(G)$. -/
theorem rank_sub_one_le_maxSubgroupGrowthExponent_isPGroup {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (Group.rank G : ℝ) - 1 ≤ maxSubgroupGrowthExponent G := by
  have hp : p.Prime := Fact.out
  have hrank : 1 ≤ Group.rank G := Group.rank_pos G
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [maxSubgroupGrowthExponent_isPGroup hG, le_div_iff₀ hlog_pos]
  have hterm : (p : ℝ) ^ (Group.rank G - 1) ≤
      ∑ i ∈ Finset.range (Group.rank G), (p : ℝ) ^ i :=
    Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ (Group.rank G - 1)) hterm
  rw [Real.log_pow, Nat.cast_sub hrank, Nat.cast_one] at hlog
  exact hlog

/-- For a nontrivial finite $p$-group ($p$ prime), $\mathcal{M}(G) < \mathrm{rank}(G)$. -/
theorem maxSubgroupGrowthExponent_lt_rank_isPGroup {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    maxSubgroupGrowthExponent G < (Group.rank G : ℝ) := by
  have hp : p.Prime := Fact.out
  have hrank : 0 < Group.rank G := Group.rank_pos G
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [maxSubgroupGrowthExponent_isPGroup hG, div_lt_iff₀ hlog_pos]
  have hsum_nat : (∑ i ∈ Finset.range (Group.rank G), p ^ i) < p ^ Group.rank G := by
    have hident := hG.pred_prime_mul_natCard_isCoatom_add_one
    rw [hG.natCard_isCoatom_eq_geom_sum] at hident
    have hmul_le : 1 * ∑ i ∈ Finset.range (Group.rank G), p ^ i ≤
        (p - 1) * ∑ i ∈ Finset.range (Group.rank G), p ^ i :=
      Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le hp.two_le)
    omega
  have hsum_pos : (0 : ℝ) < ∑ i ∈ Finset.range (Group.rank G), (p : ℝ) ^ i :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (p : ℝ) ^ 0)
      (Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hrank))
  have hsum_lt : (∑ i ∈ Finset.range (Group.rank G), (p : ℝ) ^ i) < (p : ℝ) ^ Group.rank G := by
    exact_mod_cast hsum_nat
  have hlog := Real.log_lt_log hsum_pos hsum_lt
  rwa [Real.log_pow] at hlog

/-- Every cyclic group `G` has `Group.maxSubgroupGrowthExponent G = 0`, because it has at most one
subgroup of any given index. -/
theorem maxSubgroupGrowthExponent_eq_zero_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    maxSubgroupGrowthExponent G = 0 := by
  have hle1 : ∀ s : ℕ, maximalSubgroupGrowth G s ≤ 1 := fun s ↦ by
    by_cases hs : s = 0
    · simp [hs]
    · rw [maximalSubgroupGrowth_of_ne_zero hs]
      have hsub : Subsingleton ↥(maximalSubgroupsOfIndex G s) :=
        ⟨fun M₁ M₂ ↦ Subtype.ext <| IsCyclic.subgroup_eq_iff_index_eq.mpr
          ((mem_maximalSubgroupsOfIndex_iff.mp M₁.2).2.trans
            (mem_maximalSubgroupsOfIndex_iff.mp M₂.2).2.symm)⟩
      exact (Nat.card_le_card_of_injective (fun _ : ↥(maximalSubgroupsOfIndex G s) ↦ ())
        (fun _ _ _ ↦ hsub.elim _ _)).trans_eq Nat.card_unique
  have hset : insert (0 : ℝ) {x : ℝ | ∃ s : ℕ, 2 ≤ s ∧ 0 < maximalSubgroupGrowth G s ∧
      x = Real.log (maximalSubgroupGrowth G s : ℝ) / Real.log (s : ℝ)} = {0} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro ⟨s, _, hpos, rfl⟩
    have h1 : maximalSubgroupGrowth G s = 1 := le_antisymm (hle1 s) hpos
    simp [h1]
  rw [maxSubgroupGrowthExponent_def, hset, csSup_singleton]

end GrowthExponent

/-! ### 3. Probabilistic Generation and Thresholds -/

section ProbabilisticGeneration

open PaperLib.Group (eulerianRank eulerianRank_def eulerianCard_def eulerianRank_pos_iff_rank_le
  eulerianRank_eq_zero_iff_lt_rank eulerianRank_congr)

/-- The $k$-tuple random generation probability $P_G(k) = \varphi_k(G) / |G|^k$ of a group `G`. -/
noncomputable def probGen (G : Type*) [Group G] (k : ℕ) : ℝ :=
  (PaperLib.Group.eulerianRank G k : ℝ) / (Nat.card G : ℝ) ^ k

/-- Definitional unfolding of `Group.probGen`. -/
theorem probGen_def (G : Type*) [Group G] (k : ℕ) :
    probGen G k = (PaperLib.Group.eulerianRank G k : ℝ) / (Nat.card G : ℝ) ^ k := by
  rw [probGen]

/-- The probabilistic generation threshold $\nu_\eta(G) = \min\{k \ge 1 : P_G(k) \ge 1 / \eta\}$. -/
noncomputable def probGenThreshold (G : Type*) [Group G] (η : ℝ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ 1 / η ≤ probGen G k}

/-- Definitional unfolding of `Group.probGenThreshold`. -/
theorem probGenThreshold_def (G : Type*) [Group G] (η : ℝ) :
    probGenThreshold G η = sInf {k : ℕ | 1 ≤ k ∧ 1 / η ≤ probGen G k} := by
  rw [probGenThreshold]

/-- The canonical probabilistic generation threshold $\nu(G) = \nu_e(G)$. -/
noncomputable def probGenThresholdExp (G : Type*) [Group G] : ℕ :=
  probGenThreshold G (Real.exp 1)

/-- Definitional unfolding of `Group.probGenThresholdExp`. -/
theorem probGenThresholdExp_def (G : Type*) [Group G] :
    probGenThresholdExp G = probGenThreshold G (Real.exp 1) := by
  rw [probGenThresholdExp]

/-- `Group.probGen G k` is always nonnegative. -/
theorem probGen_nonneg (G : Type*) [Group G] (k : ℕ) : 0 ≤ probGen G k := by
  rw [probGen_def]; positivity

/-- For every finite group `G`, `Group.probGen G k ≤ 1`. -/
theorem probGen_le_one (G : Type*) [Group G] [Finite G] (k : ℕ) : probGen G k ≤ 1 := by
  rw [probGen_def]
  have hpos : (0 : ℝ) < (Nat.card G : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr Nat.card_pos) k
  rw [div_le_one hpos]
  have hle : eulerianRank G k ≤ Nat.card G ^ k := by
    rw [eulerianRank_def, eulerianCard_def]
    calc Nat.card {x : Fin k → G // Subgroup.closure (Set.range x) = ⊤}
        ≤ Nat.card (Fin k → G) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.card G ^ k := by rw [Nat.card_fun, Nat.card_fin]
  exact_mod_cast hle

/-- For every finite group `G`, `Group.probGen G` is monotone in `k`. -/
theorem probGen_mono (G : Type*) [Group G] [Finite G] : Monotone (probGen G) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have hcard : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hpow : (0 : ℝ) < (Nat.card G : ℝ) ^ k := pow_pos hcard k
  have hmul : eulerianRank G k * Nat.card G ≤ eulerianRank G (k + 1) := by
    rw [eulerianRank_def, eulerianRank_def, eulerianCard_def, eulerianCard_def, ← Nat.card_prod]
    let ι : {x : Fin k → G // Subgroup.closure (Set.range x) = ⊤} × G →
        {y : Fin (k + 1) → G // Subgroup.closure (Set.range y) = ⊤} :=
      fun ⟨⟨x, hx⟩, g⟩ ↦ ⟨Fin.snoc x g, top_le_iff.mp <| by
        rw [← hx]
        exact Subgroup.closure_mono (by rintro y ⟨i, rfl⟩; exact ⟨i.castSucc, by simp⟩)⟩
    have hinj : Function.Injective ι := by
      rintro ⟨⟨x₁, hx₁⟩, g₁⟩ ⟨⟨x₂, hx₂⟩, g₂⟩ h
      have hfun := congrFun (congrArg Subtype.val h)
      refine Prod.ext (Subtype.ext (funext fun i ↦ ?_)) ?_
      · simpa [ι, Fin.snoc_castSucc] using hfun i.castSucc
      · simpa [ι, Fin.snoc_last] using hfun (Fin.last k)
    exact Nat.card_le_card_of_injective ι hinj
  rw [probGen_def, probGen_def, pow_succ, div_le_div_iff₀ hpow (mul_pos hpow hcard)]
  have hmulR : (eulerianRank G k : ℝ) * (Nat.card G : ℝ) ≤ (eulerianRank G (k + 1) : ℝ) := by
    exact_mod_cast hmul
  nlinarith

/-- For a finite group `G`, `0 < probGen G k` if and only if `Group.rank G ≤ k`. -/
theorem probGen_pos_iff_rank_le (G : Type*) [Group G] [Finite G] {k : ℕ} :
    0 < probGen G k ↔ Group.rank G ≤ k := by
  have hpow : (0 : ℝ) < (Nat.card G : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr Nat.card_pos) k
  rw [probGen_def, div_pos_iff_of_pos_right hpow, Nat.cast_pos, eulerianRank_pos_iff_rank_le]

/-- For a finite group `G`, `probGen G k = 0` if and only if `k < Group.rank G`. -/
theorem probGen_eq_zero_iff_lt_rank (G : Type*) [Group G] [Finite G] {k : ℕ} :
    probGen G k = 0 ↔ k < Group.rank G := by
  have hpow : (0 : ℝ) < (Nat.card G : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr Nat.card_pos) k
  rw [probGen_def, div_eq_zero_iff, or_iff_left hpow.ne', Nat.cast_eq_zero,
    eulerianRank_eq_zero_iff_lt_rank]

/-- For a finite group `G`, `probGen G k = 0` whenever `k < Group.rank G`. -/
theorem probGen_eq_zero_of_lt_rank (G : Type*) [Group G] [Finite G] {k : ℕ}
    (hk : k < Group.rank G) : probGen G k = 0 :=
  (probGen_eq_zero_iff_lt_rank G).mpr hk

/-- **Maximal-subgroup union bound**: for every finite group `G` and `k : ℕ`,
$1 - P_G(k) \le \sum_{s=2}^{|G|} m_s(G)\, s^{-k}$. -/
theorem one_sub_probGen_le_sum_maximalSubgroupGrowth (G : Type*) [Group G] [Finite G] (k : ℕ) :
    1 - probGen G k ≤
      ∑ s ∈ Finset.Icc 2 (Nat.card G), (maximalSubgroupGrowth G s : ℝ) * (s : ℝ) ^ (-(k : ℝ)) := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (Subgroup G) := .ofInjective _ SetLike.coe_injective
  have : IsCoatomic (Subgroup G) := PaperLib.Group.FG.isCoatomic_subgroup G
  have hGpos : (0 : ℝ) < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hpow : (0 : ℝ) < (Nat.card G : ℝ) ^ k := pow_pos hGpos k
  let genFin : Finset (Fin k → G) :=
    Finset.univ.filter fun x : Fin k → G ↦ Subgroup.closure (Set.range x) = ⊤
  let badFin : Finset (Fin k → G) :=
    Finset.univ.filter fun x : Fin k → G ↦ ¬ Subgroup.closure (Set.range x) = ⊤
  have hgen_card : genFin.card = eulerianRank G k := by
    rw [eulerianRank_def, eulerianCard_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpart : genFin.card + badFin.card = Nat.card G ^ k := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Nat.card_eq_fintype_card]
  have hone_sub : 1 - probGen G k = (badFin.card : ℝ) / (Nat.card G : ℝ) ^ k := by
    rw [probGen_def, ← hgen_card]
    have hpartR : (genFin.card : ℝ) + (badFin.card : ℝ) = (Nat.card G : ℝ) ^ k := by
      exact_mod_cast hpart
    rw [sub_eq_iff_eq_add, ← add_div, add_comm, hpartR, div_self hpow.ne']
  let maxFin : Finset (Subgroup G) := Finset.univ.filter fun M : Subgroup G ↦ IsCoatom M
  have hsub : badFin ⊆ maxFin.biUnion fun M ↦
      Finset.univ.filter fun x : Fin k → G ↦ ∀ i : Fin k, x i ∈ M := by
    intro x hx
    have hne : Subgroup.closure (Set.range x) ≠ ⊤ := (Finset.mem_filter.mp hx).2
    obtain ⟨M, hM, hle⟩ :=
      (IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.closure (Set.range x))).resolve_left hne
    refine Finset.mem_biUnion.mpr ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    exact hle (Subgroup.subset_closure (Set.mem_range_self i))
  have hcard_M : ∀ M : Subgroup G,
      (Finset.univ.filter fun x : Fin k → G ↦ ∀ i : Fin k, x i ∈ M).card = Nat.card M ^ k := by
    intro M
    rw [← Fintype.card_coe]
    have heq : {x : Fin k → G // x ∈ Finset.univ.filter fun x : Fin k → G ↦ ∀ i, x i ∈ M} ≃
        (Fin k → M) :=
      { toFun := fun x i ↦ ⟨x.1 i, (Finset.mem_filter.mp x.2).2 i⟩
        invFun := fun y ↦ ⟨fun i ↦ (y i : G),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (y i).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr heq, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
  have hbad_le : badFin.card ≤ ∑ M ∈ maxFin, Nat.card M ^ k := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    exact Finset.sum_le_sum fun M _ ↦ (hcard_M M).le
  have hbad_div : (badFin.card : ℝ) / (Nat.card G : ℝ) ^ k ≤
      ∑ M ∈ maxFin, (M.index : ℝ) ^ (-(k : ℝ)) := by
    calc (badFin.card : ℝ) / (Nat.card G : ℝ) ^ k
        ≤ (∑ M ∈ maxFin, (Nat.card M : ℝ) ^ k) / (Nat.card G : ℝ) ^ k := by
          gcongr; exact_mod_cast hbad_le
      _ = ∑ M ∈ maxFin, ((Nat.card M : ℝ) / (Nat.card G : ℝ)) ^ k := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          rw [← div_eq_mul_inv, div_pow]
      _ = ∑ M ∈ maxFin, (M.index : ℝ) ^ (-(k : ℝ)) := by
          refine Finset.sum_congr rfl fun M _ ↦ ?_
          have hmul : (Nat.card M : ℝ) * (M.index : ℝ) = (Nat.card G : ℝ) := by
            exact_mod_cast M.card_mul_index
          have hidx_pos : (0 : ℝ) < (M.index : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero Subgroup.index_ne_zero)
          have hM_pos : (0 : ℝ) < (Nat.card M : ℝ) := Nat.cast_pos.mpr Nat.card_pos
          have hrat : (Nat.card M : ℝ) / (Nat.card G : ℝ) = (M.index : ℝ)⁻¹ := by
            rw [← hmul, div_mul_eq_div_div, div_self hM_pos.ne', one_div]
          rw [hrat, inv_pow, Real.rpow_neg hidx_pos.le, Real.rpow_natCast]
  have hmaps : ∀ M ∈ maxFin, M.index ∈ Finset.Icc 2 (Nat.card G) := by
    intro M hM
    have hMc : IsCoatom M := (Finset.mem_filter.mp hM).2
    have hne0 : M.index ≠ 0 := Subgroup.index_ne_zero
    have hne1 : M.index ≠ 1 := fun h1 ↦ hMc.1 (Subgroup.index_eq_one.mp h1)
    have hle : M.index ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos M.index_dvd_card
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun M : Subgroup G ↦ (M.index : ℝ) ^ (-(k : ℝ)))
  rw [hone_sub]
  refine hbad_div.trans_eq ?_
  rw [← hfib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : s ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
  have hsum_eq : ∑ M ∈ maxFin.filter (fun M : Subgroup G ↦ M.index = s),
      (M.index : ℝ) ^ (-(k : ℝ)) =
      ((maxFin.filter (fun M : Subgroup G ↦ M.index = s)).card : ℝ) * (s : ℝ) ^ (-(k : ℝ)) := by
    calc ∑ M ∈ maxFin.filter (fun M : Subgroup G ↦ M.index = s), (M.index : ℝ) ^ (-(k : ℝ))
        = ∑ _ ∈ maxFin.filter (fun M : Subgroup G ↦ M.index = s), (s : ℝ) ^ (-(k : ℝ)) := by
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          rw [(Finset.mem_filter.mp hM).2]
      _ = ((maxFin.filter (fun M : Subgroup G ↦ M.index = s)).card : ℝ) *
            (s : ℝ) ^ (-(k : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  congr 2
  rw [maximalSubgroupGrowth_of_ne_zero hs0, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun M ↦ ⟨M.1, mem_maximalSubgroupsOfIndex_iff.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp M.2).1).2, (Finset.mem_filter.mp M.2).2⟩⟩
      invFun := fun M ↦ ⟨M.1, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_maximalSubgroupsOfIndex_iff.mp M.2).1⟩,
          (mem_maximalSubgroupsOfIndex_iff.mp M.2).2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma sum_Icc_two_inv_sub_inv_le_one (M : ℕ) :
    ∑ s ∈ Finset.Icc 2 M, (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) ≤ 1 := by
  have heq : ∀ n : ℕ, 1 ≤ n →
      ∑ s ∈ Finset.Icc 2 n, (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rcases Nat.eq_zero_or_pos M with rfl | hpos
  · simp
  · rw [heq M hpos]
    have : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    linarith

private lemma sum_Icc_two_rpow_neg_le {M : ℕ} {α : ℝ} (hα : 2 ≤ α) :
    ∑ s ∈ Finset.Icc 2 M, (s : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (2 - α) := by
  have hterm : ∀ s ∈ Finset.Icc 2 M,
      (s : ℝ) ^ (-α) ≤ (2 : ℝ) ^ (2 - α) * (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) := by
    intro s hs
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hsm1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < s - 1 by omega)
    have hsplit : (s : ℝ) ^ (-α) = (s : ℝ) ^ (2 - α) * ((s : ℝ) ^ (2 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast (s : ℝ) 2, ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]
      congr 1; push_cast; ring
    have hpow_le : (s : ℝ) ^ (2 - α) ≤ (2 : ℝ) ^ (2 - α) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hs2) (by linarith)
    have hinv_le : ((s : ℝ) ^ (2 : ℕ))⁻¹ ≤ ((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹ := by
      have hsub : ((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹ = (((s - 1 : ℕ) : ℝ) * (s : ℝ))⁻¹ := by
        have h1 : (s : ℝ) - ((s - 1 : ℕ) : ℝ) = 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]; ring
        rw [inv_sub_inv hsm1_pos.ne' hs_pos.ne', h1, one_div]
      rw [hsub]
      refine inv_anti₀ (mul_pos hsm1_pos hs_pos) ?_
      have hsm1_le : ((s - 1 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s 1
      rw [sq]
      exact mul_le_mul_of_nonneg_right hsm1_le hs_pos.le
    rw [hsplit]
    exact mul_le_mul hpow_le hinv_le (by positivity) (Real.rpow_nonneg (by norm_num) _)
  calc ∑ s ∈ Finset.Icc 2 M, (s : ℝ) ^ (-α)
      ≤ ∑ s ∈ Finset.Icc 2 M, (2 : ℝ) ^ (2 - α) * (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ (2 - α) * ∑ s ∈ Finset.Icc 2 M, (((s - 1 : ℕ) : ℝ)⁻¹ - (s : ℝ)⁻¹) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (2 - α) * 1 :=
        mul_le_mul_of_nonneg_left (sum_Icc_two_inv_sub_inv_le_one M)
          (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (2 - α) := mul_one _

/-- **Exponential tail bound from the maximal-subgroup growth exponent**: for every finite group
`G` and every `k : ℕ` with `maxSubgroupGrowthExponent G + 2 ≤ k`,
$1 - P_G(k) \le 2^{\mathcal{M}(G) + 2 - k}$. -/
theorem one_sub_probGen_le_of_maxSubgroupGrowthExponent (G : Type*) [Group G] [Finite G] {k : ℕ}
    (hk : maxSubgroupGrowthExponent G + 2 ≤ (k : ℝ)) :
    1 - probGen G k ≤ (2 : ℝ) ^ (maxSubgroupGrowthExponent G + 2 - (k : ℝ)) := by
  refine (one_sub_probGen_le_sum_maximalSubgroupGrowth G k).trans ?_
  have hsum : ∑ s ∈ Finset.Icc 2 (Nat.card G),
      (maximalSubgroupGrowth G s : ℝ) * (s : ℝ) ^ (-(k : ℝ)) ≤
      ∑ s ∈ Finset.Icc 2 (Nat.card G),
        (s : ℝ) ^ (-((k : ℝ) - maxSubgroupGrowthExponent G)) := by
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    calc (maximalSubgroupGrowth G s : ℝ) * (s : ℝ) ^ (-(k : ℝ))
        ≤ (s : ℝ) ^ maxSubgroupGrowthExponent G * (s : ℝ) ^ (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (maximalSubgroupGrowth_le_rpow_maxSubgroupGrowthExponent hs2)
            (Real.rpow_nonneg hs_pos.le _)
      _ = (s : ℝ) ^ (-((k : ℝ) - maxSubgroupGrowthExponent G)) := by
          rw [← Real.rpow_add hs_pos]; congr 1; ring
  refine hsum.trans ?_
  have hα : 2 ≤ (k : ℝ) - maxSubgroupGrowthExponent G := by linarith
  have htel := sum_Icc_two_rpow_neg_le (M := Nat.card G) hα
  convert htel using 2
  ring

/-- For every finite group `G` and every threshold `p < 1`, there exists `k ≥ 1` with
`p ≤ probGen G k`. -/
theorem exists_probGen_ge_of_lt_one (G : Type*) [Group G] [Finite G] {p : ℝ} (hp : p < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ p ≤ probGen G k := by
  let ε : ℝ := 1 - p
  have hε : 0 < ε := sub_pos.mpr hp
  let x : ℝ := maxSubgroupGrowthExponent G + 2 + max 0 (Real.logb 2 (1 / ε))
  let k : ℕ := Nat.ceil x
  have hM : 0 ≤ maxSubgroupGrowthExponent G := maxSubgroupGrowthExponent_nonneg G
  have hx2 : 2 ≤ x := by
    have : 0 ≤ max 0 (Real.logb 2 (1 / ε)) := le_max_left _ _
    dsimp only [x]; linarith
  have hxk : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hkM : maxSubgroupGrowthExponent G + 2 ≤ (k : ℝ) := by
    have : 0 ≤ max 0 (Real.logb 2 (1 / ε)) := le_max_left _ _
    dsimp only [x] at hxk; linarith
  have hexp : maxSubgroupGrowthExponent G + 2 - (k : ℝ) ≤ Real.logb 2 ε := by
    have hlog : Real.logb 2 (1 / ε) ≤ max 0 (Real.logb 2 (1 / ε)) := le_max_right _ _
    have hinv : Real.logb 2 (1 / ε) = -Real.logb 2 ε := by rw [one_div, Real.logb_inv]
    dsimp only [x] at hxk; linarith
  have htail := one_sub_probGen_le_of_maxSubgroupGrowthExponent G hkM
  have h2pow : (2 : ℝ) ^ (maxSubgroupGrowthExponent G + 2 - (k : ℝ)) ≤ ε := by
    calc (2 : ℝ) ^ (maxSubgroupGrowthExponent G + 2 - (k : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 ε) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ε := Real.rpow_logb (by norm_num) (by norm_num) hε
  exact ⟨k, hk1, by linarith⟩

/-- For every finite group `G` and every `η > 1`, there exists `k ≥ 1` with
`1 / η ≤ probGen G k`. -/
theorem exists_probGen_ge_one_div (G : Type*) [Group G] [Finite G] {η : ℝ} (hη : 1 < η) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 / η ≤ probGen G k :=
  exists_probGen_ge_of_lt_one G ((div_lt_one (by linarith)).mpr hη)

/-- For every finite group `G` and `η > 1`, `1 ≤ Group.probGenThreshold G η`. -/
theorem one_le_probGenThreshold (G : Type*) [Group G] [Finite G] {η : ℝ} (hη : 1 < η) :
    1 ≤ probGenThreshold G η := by
  rw [probGenThreshold_def]
  exact (Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ 1 / η ≤ probGen G k})
    (exists_probGen_ge_one_div G hη)).1

/-- For every finite group `G` and `η > 1`, `1 / η ≤ probGen G (probGenThreshold G η)`. -/
theorem one_div_le_probGen_probGenThreshold (G : Type*) [Group G] [Finite G] {η : ℝ} (hη : 1 < η) :
    1 / η ≤ probGen G (probGenThreshold G η) := by
  rw [probGenThreshold_def]
  exact (Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ 1 / η ≤ probGen G k})
    (exists_probGen_ge_one_div G hη)).2

/-- Any `k ≥ 1` with `1 / η ≤ probGen G k` bounds `Group.probGenThreshold G η` from above. -/
theorem probGenThreshold_le_of_le (G : Type*) [Group G] {η : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hprob : 1 / η ≤ probGen G k) : probGenThreshold G η ≤ k := by
  rw [probGenThreshold_def]
  exact Nat.sInf_le ⟨hk, hprob⟩

/-- For every finite group `G` and `η > 1`, `Group.rank G ≤ Group.probGenThreshold G η`. -/
theorem rank_le_probGenThreshold (G : Type*) [Group G] [Finite G] {η : ℝ} (hη : 1 < η) :
    Group.rank G ≤ probGenThreshold G η := by
  have hpos : 0 < probGen G (probGenThreshold G η) :=
    lt_of_lt_of_le (by positivity) (one_div_le_probGen_probGenThreshold G hη)
  exact (probGen_pos_iff_rank_le G).mp hpos

/-- For every finite group `G`, `Group.probGenThreshold G` is antitone on `(1, ∞)`. -/
theorem probGenThreshold_anti_on (G : Type*) [Group G] [Finite G] {η₁ η₂ : ℝ} (hη₁ : 1 < η₁)
    (hle : η₁ ≤ η₂) : probGenThreshold G η₂ ≤ probGenThreshold G η₁ :=
  probGenThreshold_le_of_le G (one_le_probGenThreshold G hη₁)
    ((one_div_le_one_div_of_le (by linarith) hle).trans
      (one_div_le_probGen_probGenThreshold G hη₁))

/-- Quantitative ceiling bound on `Group.probGenThreshold G η` for finite `G` and `η > 1`:
$\nu_\eta(G) \le \lceil \mathcal{M}(G) + 2 + \log_2(\eta / (\eta - 1)) \rceil$. -/
theorem probGenThreshold_le_ceil_maxSubgroupGrowthExponent (G : Type*) [Group G] [Finite G]
    {η : ℝ} (hη : 1 < η) :
    probGenThreshold G η ≤
      Nat.ceil (maxSubgroupGrowthExponent G + 2 + Real.logb 2 (η / (η - 1))) := by
  have hη_pos : 0 < η := by linarith
  have hη1 : 0 < η - 1 := by linarith
  have hratio_gt : 1 < η / (η - 1) := (one_lt_div hη1).mpr (by linarith)
  have hlog_pos : 0 < Real.logb 2 (η / (η - 1)) := Real.logb_pos one_lt_two hratio_gt
  have hM : 0 ≤ maxSubgroupGrowthExponent G := maxSubgroupGrowthExponent_nonneg G
  let x : ℝ := maxSubgroupGrowthExponent G + 2 + Real.logb 2 (η / (η - 1))
  let k : ℕ := Nat.ceil x
  have hxk : x ≤ (k : ℝ) := Nat.le_ceil x
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by dsimp only [x] at hxk; linarith
    exact_mod_cast this
  have hkM : maxSubgroupGrowthExponent G + 2 ≤ (k : ℝ) := by
    dsimp only [x] at hxk; linarith
  have hexp : maxSubgroupGrowthExponent G + 2 - (k : ℝ) ≤ Real.logb 2 ((η - 1) / η) := by
    have hinv : Real.logb 2 ((η - 1) / η) = -Real.logb 2 (η / (η - 1)) := by
      rw [← inv_div η (η - 1), Real.logb_inv]
    rw [hinv]; dsimp only [x] at hxk; linarith
  have htail := one_sub_probGen_le_of_maxSubgroupGrowthExponent G hkM
  have h2pow : (2 : ℝ) ^ (maxSubgroupGrowthExponent G + 2 - (k : ℝ)) ≤ (η - 1) / η := by
    calc (2 : ℝ) ^ (maxSubgroupGrowthExponent G + 2 - (k : ℝ))
        ≤ (2 : ℝ) ^ (Real.logb 2 ((η - 1) / η)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = (η - 1) / η := Real.rpow_logb (by norm_num) (by norm_num) (div_pos hη1 hη_pos)
  have hsub : (η - 1) / η = 1 - 1 / η := by rw [sub_div, div_self hη_pos.ne']
  exact probGenThreshold_le_of_le G hk1 (by linarith)

/-- Real upper bound on `Group.probGenThreshold G η` for finite `G` and `η > 1`:
$\nu_\eta(G) \le \mathcal{M}(G) + 3 + \log_2(\eta / (\eta - 1))$. -/
theorem probGenThreshold_le_maxSubgroupGrowthExponent_add (G : Type*) [Group G] [Finite G]
    {η : ℝ} (hη : 1 < η) :
    (probGenThreshold G η : ℝ) ≤
      maxSubgroupGrowthExponent G + 3 + Real.logb 2 (η / (η - 1)) := by
  have hη1 : 0 < η - 1 := by linarith
  have hlog_pos : 0 < Real.logb 2 (η / (η - 1)) :=
    Real.logb_pos one_lt_two ((one_lt_div hη1).mpr (by linarith))
  have hM : 0 ≤ maxSubgroupGrowthExponent G := maxSubgroupGrowthExponent_nonneg G
  have hceil : (probGenThreshold G η : ℝ) ≤
      (Nat.ceil (maxSubgroupGrowthExponent G + 2 + Real.logb 2 (η / (η - 1))) : ℝ) := by
    exact_mod_cast probGenThreshold_le_ceil_maxSubgroupGrowthExponent G hη
  have hlt := Nat.ceil_lt_add_one
    (show 0 ≤ maxSubgroupGrowthExponent G + 2 + Real.logb 2 (η / (η - 1)) by linarith)
  linarith

/-- For every finite group `G`, `1 ≤ Group.probGenThresholdExp G`. -/
theorem one_le_probGenThresholdExp (G : Type*) [Group G] [Finite G] :
    1 ≤ probGenThresholdExp G := by
  rw [probGenThresholdExp_def]
  exact one_le_probGenThreshold G (Real.one_lt_exp_iff.mpr zero_lt_one)

/-- For every finite group `G`, $1 / e \le P_G(\nu(G))$. -/
theorem one_div_exp_le_probGen_probGenThresholdExp (G : Type*) [Group G] [Finite G] :
    1 / Real.exp 1 ≤ probGen G (probGenThresholdExp G) := by
  rw [probGenThresholdExp_def]
  exact one_div_le_probGen_probGenThreshold G (Real.one_lt_exp_iff.mpr zero_lt_one)

/-- For every finite group `G`, `Group.rank G ≤ Group.probGenThresholdExp G`. -/
theorem rank_le_probGenThresholdExp (G : Type*) [Group G] [Finite G] :
    Group.rank G ≤ probGenThresholdExp G := by
  rw [probGenThresholdExp_def]
  exact rank_le_probGenThreshold G (Real.one_lt_exp_iff.mpr zero_lt_one)

/-- Ceiling bound on the canonical threshold $\nu(G) = \nu_e(G)$ for finite `G`:
$\nu(G) \le \lceil \mathcal{M}(G) + 3 \rceil$. -/
theorem probGenThresholdExp_le_ceil_maxSubgroupGrowthExponent (G : Type*) [Group G] [Finite G] :
    probGenThresholdExp G ≤ Nat.ceil (maxSubgroupGrowthExponent G + 3) := by
  rw [probGenThresholdExp_def]
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1 : (1 : ℝ) < Real.exp 1 := by linarith
  have hratio : Real.exp 1 / (Real.exp 1 - 1) < 2 :=
    (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have hlog : Real.logb 2 (Real.exp 1 / (Real.exp 1 - 1)) < 1 := by
    calc Real.logb 2 (Real.exp 1 / (Real.exp 1 - 1))
        < Real.logb 2 2 :=
          Real.logb_lt_logb one_lt_two (div_pos (by linarith) (by linarith)) hratio
      _ = 1 := Real.logb_self_eq_one one_lt_two
  exact (probGenThreshold_le_ceil_maxSubgroupGrowthExponent G he1).trans
    (Nat.ceil_mono (by linarith))

/-- Real upper bound on the canonical threshold $\nu(G) = \nu_e(G)$ for finite `G`:
$\nu(G) \le \mathcal{M}(G) + 4$. -/
theorem probGenThresholdExp_le_maxSubgroupGrowthExponent_add (G : Type*) [Group G] [Finite G] :
    (probGenThresholdExp G : ℝ) ≤ maxSubgroupGrowthExponent G + 4 := by
  have hM : 0 ≤ maxSubgroupGrowthExponent G := maxSubgroupGrowthExponent_nonneg G
  have hceil : (probGenThresholdExp G : ℝ) ≤
      (Nat.ceil (maxSubgroupGrowthExponent G + 3) : ℝ) := by
    exact_mod_cast probGenThresholdExp_le_ceil_maxSubgroupGrowthExponent G
  have hlt := Nat.ceil_lt_add_one (show 0 ≤ maxSubgroupGrowthExponent G + 3 by linarith)
  linarith

section ProbGenFunctoriality

/-- Isomorphism invariance of `Group.probGen`. -/
theorem _root_.MulEquiv.probGen_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    probGen G k = probGen H k := by
  rw [probGen_def, probGen_def, eulerianRank_congr e k, Nat.card_congr e.toEquiv]

/-- Isomorphism invariance of `Group.probGenThreshold`. -/
theorem _root_.MulEquiv.probGenThreshold_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (η : ℝ) : probGenThreshold G η = probGenThreshold H η := by
  simp_rw [probGenThreshold_def, e.probGen_eq]

/-- Isomorphism invariance of `Group.probGenThresholdExp`. -/
theorem _root_.MulEquiv.probGenThresholdExp_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    probGenThresholdExp G = probGenThresholdExp H := by
  rw [probGenThresholdExp_def, probGenThresholdExp_def, e.probGenThreshold_eq]

/-- Along a surjective homomorphism `f : G →* Q` from a finite group `G`, random generation
probability satisfies `probGen G k ≤ probGen Q k`. -/
theorem probGen_le_of_surjective {G Q : Type*} [Group G] [Group Q] [Finite G] (f : G →* Q)
    (hf : Function.Surjective f) (k : ℕ) : probGen G k ≤ probGen Q k := by
  have : Finite Q := Finite.of_surjective f hf
  by_cases h0 : eulerianRank Q k = 0
  · have hG0 : eulerianRank G k = 0 := by
      have hdvd : eulerianRank Q k ∣ eulerianRank G k := by
        rw [eulerianRank_def, eulerianRank_def]
        exact PaperLib.MonoidHom.eulerianCard_dvd_of_surjective (ι := Fin k) f hf
      rw [h0, zero_dvd_iff] at hdvd
      exact hdvd
    rw [probGen_def, probGen_def, hG0, h0, Nat.cast_zero, zero_div, zero_div]
  · have hpos : 0 < eulerianRank Q k := Nat.pos_of_ne_zero h0
    rw [eulerianRank_def, eulerianCard_def] at hpos
    obtain ⟨⟨h, hh⟩, -⟩ := Nat.card_pos_iff.mp hpos
    have hprod := PaperLib.MonoidHom.eulerianCard_eq_mul_generatingLiftCard (ι := Fin k) f hf hh
    have hlift := PaperLib.MonoidHom.generatingLiftCard_le_card_ker_pow (ι := Fin k) f hf h
    rw [Nat.card_fin] at hlift
    have hle_nat : eulerianRank G k ≤ eulerianRank Q k * Nat.card f.ker ^ k := by
      rw [eulerianRank_def, eulerianRank_def, hprod]
      exact Nat.mul_le_mul_left _ hlift
    have hcard_mul : Nat.card G = Nat.card f.ker * Nat.card Q := by
      rw [← f.ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective f hf,
        Subgroup.card_top]
    have hker_pos : (0 : ℝ) < (Nat.card f.ker : ℝ) ^ k :=
      pow_pos (Nat.cast_pos.mpr Nat.card_pos) k
    have hQ_pos : (0 : ℝ) < (Nat.card Q : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr Nat.card_pos) k
    rw [probGen_def, probGen_def, hcard_mul, Nat.cast_mul, mul_pow]
    have hleR : (eulerianRank G k : ℝ) ≤ (eulerianRank Q k : ℝ) * (Nat.card f.ker : ℝ) ^ k := by
      exact_mod_cast hle_nat
    calc (eulerianRank G k : ℝ) / ((Nat.card f.ker : ℝ) ^ k * (Nat.card Q : ℝ) ^ k)
        ≤ ((eulerianRank Q k : ℝ) * (Nat.card f.ker : ℝ) ^ k) /
            ((Nat.card f.ker : ℝ) ^ k * (Nat.card Q : ℝ) ^ k) :=
          div_le_div_of_nonneg_right hleR (mul_pos hker_pos hQ_pos).le
      _ = (eulerianRank Q k : ℝ) / (Nat.card Q : ℝ) ^ k := by
          rw [mul_comm ((Nat.card f.ker : ℝ) ^ k) ((Nat.card Q : ℝ) ^ k),
            mul_div_mul_right _ _ hker_pos.ne']

/-- Along a surjective homomorphism `f : G →* Q` from a finite group `G`, for every `η > 1`,
`probGenThreshold Q η ≤ probGenThreshold G η`. -/
theorem probGenThreshold_le_of_surjective {G Q : Type*} [Group G] [Group Q] [Finite G]
    (f : G →* Q) (hf : Function.Surjective f) {η : ℝ} (hη : 1 < η) :
    probGenThreshold Q η ≤ probGenThreshold G η :=
  probGenThreshold_le_of_le Q (one_le_probGenThreshold G hη)
    ((one_div_le_probGen_probGenThreshold G hη).trans (probGen_le_of_surjective f hf _))

/-- Along a surjective homomorphism `f : G →* Q` from a finite group `G`,
`probGenThresholdExp Q ≤ probGenThresholdExp G`. -/
theorem probGenThresholdExp_le_of_surjective {G Q : Type*} [Group G] [Group Q] [Finite G]
    (f : G →* Q) (hf : Function.Surjective f) :
    probGenThresholdExp Q ≤ probGenThresholdExp G := by
  rw [probGenThresholdExp_def, probGenThresholdExp_def]
  exact probGenThreshold_le_of_surjective f hf (Real.one_lt_exp_iff.mpr zero_lt_one)

end ProbGenFunctoriality

end ProbabilisticGeneration

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `Multiplicative (ZMod 4)` has a unique maximal subgroup of index `2`. -/
theorem maximalSubgroupGrowth_multiplicative_zmod_four_two :
    maximalSubgroupGrowth (Multiplicative (ZMod 4)) 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [maximalSubgroupGrowth_isPGroup_prime isPGroup_two_multiplicative_zmod_four,
    rank_multiplicative_zmod_four]
  rfl

/-- The nontrivial cyclic group `Multiplicative (ZMod 4)` has
`Group.maxSubgroupGrowthExponent = 0`. -/
theorem maxSubgroupGrowthExponent_multiplicative_zmod_four :
    maxSubgroupGrowthExponent (Multiplicative (ZMod 4)) = 0 := by
  have : IsCyclic (Multiplicative (ZMod 4)) :=
    isCyclic_iff_rank_le_one.mpr (by rw [rank_multiplicative_zmod_four])
  exact maxSubgroupGrowthExponent_eq_zero_of_isCyclic _

/-- The `1`-tuple generation probability of `Multiplicative (ZMod 4)` equals `1 / 2`. -/
theorem probGen_multiplicative_zmod_four_one :
    probGen (Multiplicative (ZMod 4)) 1 = 1 / 2 := by
  rw [probGen_def, PaperLib.Group.eulerianRank_multiplicative_zmod_four_one,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  norm_num

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` has `3` maximal subgroups of index `2`.
-/
theorem maximalSubgroupGrowth_multiplicative_zmod_two_prod_two :
    maximalSubgroupGrowth (Multiplicative (ZMod 2 × ZMod 2)) 2 = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [maximalSubgroupGrowth_isPGroup_prime isPGroup_two_multiplicative_zmod_two_prod,
    rank_multiplicative_zmod_two_prod]
  rfl

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` has positive maximal-subgroup growth
exponent $\log 3 / \log 2$. -/
theorem maxSubgroupGrowthExponent_multiplicative_zmod_two_prod :
    maxSubgroupGrowthExponent (Multiplicative (ZMod 2 × ZMod 2)) =
      Real.log 3 / Real.log 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  rw [maxSubgroupGrowthExponent_isPGroup isPGroup_two_multiplicative_zmod_two_prod,
    rank_multiplicative_zmod_two_prod]
  norm_num

/-- The `1`-tuple generation probability of `Multiplicative (ZMod 2 × ZMod 2)` equals `0`. -/
theorem probGen_multiplicative_zmod_two_prod_one :
    probGen (Multiplicative (ZMod 2 × ZMod 2)) 1 = 0 := by
  rw [probGen_def, PaperLib.Group.eulerianRank_multiplicative_zmod_two_prod_one, Nat.cast_zero,
    zero_div]

end Witnesses

end Group

end
