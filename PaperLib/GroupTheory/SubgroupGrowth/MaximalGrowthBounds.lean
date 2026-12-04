module

public import PaperLib.GroupTheory.SubgroupGrowth.MaximalGrowth

import PaperLib.GroupTheory.FiniteSimpleGroup.DirectPowerMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.Perm.AlternatingEmbedding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Maximal-Subgroup Growth Bounds and Generation-Threshold Comparison

Under standard Lean axioms, maximal-subgroup growth bound predicates, algebraic constant bounds,
unconditional positive
witnesses across cyclic groups, $p$-groups, and non-nilpotent solvable groups, and hypothesis
sharpness counterexamples on elementary abelian $2$-groups and factorial direct powers of
alternating groups.

Building on `PaperLib.GroupTheory.SubgroupGrowth.MaximalGrowth`,
`PaperLib.GroupTheory.PGroup.Frattini`, and
`PaperLib.GroupTheory.FiniteSimpleGroup.DirectPowerMaximal`, this module establishes:
1. **Lucchini–Moscatiello generation-threshold bound predicates**
   (`Group.SatisfiesLucchiniMoscatielloBoundAt` and `Group.SatisfiesLucchiniMoscatielloBound`):
   $\mathcal{M}(G) \le \nu_\eta(G) + 2 + \log_2 \eta$ for $\eta > 1$, isomorphism invariance,
   unconditional verification for every finite nontrivial $p$-group and every finite cyclic group,
   degenerate threshold vanishing for $0 < \eta \le 1$, exact generation probabilities and threshold
   $\nu_2(V_4) = 3$ on the Klein four-group $V_4 = (\mathbb{Z} / 2\mathbb{Z})^2$, failure of the
   pointwise bound at $\eta = 1 / 4$, and additive-constant sharpness at $\eta = 2$.
2. **Lubotzky's maximal-subgroup growth bound predicates** (`Group.SatisfiesLubotzkyGrowthBound`
   and `Group.SatisfiesLubotzkyGrowthBoundBaseTwo`): natural-logarithm and base-$2$ double-logarithm
   bounds $\mathcal{M}(G) \le \mathrm{rk}(G) + 2 \log(\log |G|) + 2$ and
   $\mathcal{M}(G) \le \mathrm{rk}(G) + 2 \log_2(\log_2 |G|) + 2$, isomorphism invariance,
   base-$e$ to base-$2$ implication for $|G| \ge 4$, unconditional verification of both forms for
   every finite nontrivial $p$-group and every finite nontrivial cyclic group, and sharpness of the
   linear $\mathrm{rk}(G)$ term on $(\mathbb{Z} / 2\mathbb{Z})^9$.
3. **Lucchini–Menegazzo–Morigi solvable maximal-subgroup growth bound**
   (`Group.solvableMaximalGrowthConst` and `Group.SatisfiesSolvableMaximalGrowthBound`): exact
   constant $c_3 = 1 + \log_9 48 + \frac{1}{3} \log_9 24$ satisfying $3 < c_3 < 13 / 4$,
   isomorphism invariance, Mann linear corollary
   $\mathcal{M}(G) \le \frac{13}{4} \mathrm{rk}(G) + 2$, unconditional verification for every
   finite nontrivial $p$-group, every finite cyclic group, and the non-nilpotent solvable symmetric
   group $\mathfrak{S}_3$ (`Equiv.Perm (Fin 3)`), and a (under standard Lean axioms) non-solvable
   counterexample on
   $\mathfrak{A}_{20}^{20!}$ (`Fin (Nat.factorial 20) → alternatingGroup (Fin 20)`), which has rank
   $3$ yet satisfies $\mathcal{M}(\mathfrak{A}_{20}^{20!}) > 12 > c_3 \cdot 3 + 2$.

## Main declarations

- `Group.SatisfiesLucchiniMoscatielloBoundAt`, `Group.satisfiesLucchiniMoscatielloBoundAt_def`,
  `Group.satisfiesLucchiniMoscatielloBoundAt_iff`, `Group.SatisfiesLucchiniMoscatielloBound`,
  `Group.satisfiesLucchiniMoscatielloBound_def`, `Group.satisfiesLucchiniMoscatielloBound_iff`,
  `MulEquiv.satisfiesLucchiniMoscatielloBoundAt_iff`,
  `MulEquiv.satisfiesLucchiniMoscatielloBound_iff`,
  `Group.satisfiesLucchiniMoscatielloBound_of_isPGroup`,
  `Group.satisfiesLucchiniMoscatielloBound_of_isCyclic`,
  `Group.probGen_lt_one`, `Group.probGenThreshold_eq_zero_of_le_one`,
  `Group.probGen_multiplicative_zmod_two_prod_two`,
  `Group.probGen_multiplicative_zmod_two_prod_three`,
  `Group.probGenThreshold_multiplicative_zmod_two_prod_two`,
  `Group.not_satisfiesLucchiniMoscatielloBoundAt_multiplicative_zmod_two_prod_quarter`,
  `Group.lucchiniMoscatiello_additive_constant_sharpness_multiplicative_zmod_two_prod`.
- `Group.SatisfiesLubotzkyGrowthBound`, `Group.satisfiesLubotzkyGrowthBound_def`,
  `Group.satisfiesLubotzkyGrowthBound_iff`, `Group.SatisfiesLubotzkyGrowthBoundBaseTwo`,
  `Group.satisfiesLubotzkyGrowthBoundBaseTwo_def`, `Group.satisfiesLubotzkyGrowthBoundBaseTwo_iff`,
  `MulEquiv.satisfiesLubotzkyGrowthBound_iff`, `MulEquiv.satisfiesLubotzkyGrowthBoundBaseTwo_iff`,
  `Group.SatisfiesLubotzkyGrowthBound.to_satisfiesLubotzkyGrowthBoundBaseTwo_of_four_le_card`,
  `Group.satisfiesLubotzkyGrowthBound_of_isPGroup`,
  `Group.satisfiesLubotzkyGrowthBoundBaseTwo_of_isPGroup`,
  `Group.satisfiesLubotzkyGrowthBound_of_isCyclic`,
  `Group.satisfiesLubotzkyGrowthBoundBaseTwo_of_isCyclic`,
  `Group.lubotzky_linear_rank_term_sharpness_elemAbelian_nine`.
- `Group.solvableMaximalGrowthConst`, `Group.solvableMaximalGrowthConst_def`,
  `Group.three_lt_solvableMaximalGrowthConst`,
  `Group.solvableMaximalGrowthConst_lt_thirteen_div_four`,
  `Group.SatisfiesSolvableMaximalGrowthBound`, `Group.satisfiesSolvableMaximalGrowthBound_def`,
  `Group.satisfiesSolvableMaximalGrowthBound_iff`,
  `MulEquiv.satisfiesSolvableMaximalGrowthBound_iff`,
  `Group.SatisfiesSolvableMaximalGrowthBound.maxSubgroupGrowthExponent_le_thirteen_div_four`,
  `Group.satisfiesSolvableMaximalGrowthBound_of_isPGroup`,
  `Group.satisfiesSolvableMaximalGrowthBound_of_isCyclic`,
  `Group.satisfiesSolvableMaximalGrowthBound_perm_fin_three`,
  `Group.not_satisfiesSolvableMaximalGrowthBound_finPi_factorial_alternating_twenty`.
-/

@[expose] public section

namespace Group

private lemma two_le_natCard_of_nontrivial (G : Type*) [Finite G] [Nontrivial G] :
    2 ≤ Nat.card G :=
  Nat.lt_of_le_of_ne (Nat.succ_le_of_lt Nat.card_pos) fun h1 ↦
    not_subsingleton G (Finite.card_le_one_iff_subsingleton.mp h1.symm.le)

/-! ### 1. Lucchini–Moscatiello Generation-Threshold Bound -/

section LucchiniMoscatielloBound

/-- Pointwise Lucchini–Moscatiello generation-threshold bound at parameter `η : ℝ`:
$\mathcal{M}(G) \le \nu_\eta(G) + 2 + \log_2 \eta$. -/
def SatisfiesLucchiniMoscatielloBoundAt (G : Type*) [Group G] (η : ℝ) : Prop :=
  maxSubgroupGrowthExponent G ≤ (probGenThreshold G η : ℝ) + 2 + Real.logb 2 η

theorem satisfiesLucchiniMoscatielloBoundAt_def (G : Type*) [Group G] (η : ℝ) :
    SatisfiesLucchiniMoscatielloBoundAt G η =
      (maxSubgroupGrowthExponent G ≤ (probGenThreshold G η : ℝ) + 2 + Real.logb 2 η) := rfl

@[simp, grind =]
theorem satisfiesLucchiniMoscatielloBoundAt_iff {G : Type*} [Group G] {η : ℝ} :
    SatisfiesLucchiniMoscatielloBoundAt G η ↔
      maxSubgroupGrowthExponent G ≤ (probGenThreshold G η : ℝ) + 2 + Real.logb 2 η := Iff.rfl

/-- Uniform Lucchini–Moscatiello generation-threshold bound across all thresholds `η > 1`:
$\forall \eta > 1,\; \mathcal{M}(G) \le \nu_\eta(G) + 2 + \log_2 \eta$. -/
def SatisfiesLucchiniMoscatielloBound (G : Type*) [Group G] : Prop :=
  ∀ η : ℝ, 1 < η → SatisfiesLucchiniMoscatielloBoundAt G η

theorem satisfiesLucchiniMoscatielloBound_def (G : Type*) [Group G] :
    SatisfiesLucchiniMoscatielloBound G =
      (∀ η : ℝ, 1 < η → SatisfiesLucchiniMoscatielloBoundAt G η) := rfl

@[simp, grind =]
theorem satisfiesLucchiniMoscatielloBound_iff {G : Type*} [Group G] :
    SatisfiesLucchiniMoscatielloBound G ↔
      ∀ η : ℝ, 1 < η → maxSubgroupGrowthExponent G ≤
        (probGenThreshold G η : ℝ) + 2 + Real.logb 2 η := Iff.rfl

/-- `Group.SatisfiesLucchiniMoscatielloBoundAt` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesLucchiniMoscatielloBoundAt_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (η : ℝ) :
    SatisfiesLucchiniMoscatielloBoundAt G η ↔ SatisfiesLucchiniMoscatielloBoundAt H η := by
  rw [Group.satisfiesLucchiniMoscatielloBoundAt_iff, Group.satisfiesLucchiniMoscatielloBoundAt_iff,
    e.maxSubgroupGrowthExponent_eq, e.probGenThreshold_eq]

/-- `Group.SatisfiesLucchiniMoscatielloBound` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesLucchiniMoscatielloBound_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    SatisfiesLucchiniMoscatielloBound G ↔ SatisfiesLucchiniMoscatielloBound H := by
  simp only [Group.satisfiesLucchiniMoscatielloBound_def, e.satisfiesLucchiniMoscatielloBoundAt_iff]

/-- Every finite nontrivial $p$-group ($p$ prime) unconditionally satisfies
`Group.SatisfiesLucchiniMoscatielloBound`. -/
theorem satisfiesLucchiniMoscatielloBound_of_isPGroup {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    SatisfiesLucchiniMoscatielloBound G := by
  rw [satisfiesLucchiniMoscatielloBound_iff]
  intro η hη
  have hexp : maxSubgroupGrowthExponent G < (Group.rank G : ℝ) :=
    maxSubgroupGrowthExponent_lt_rank_isPGroup hG
  have hrk : (Group.rank G : ℝ) ≤ (probGenThreshold G η : ℝ) := by
    exact_mod_cast rank_le_probGenThreshold G hη
  have hlog : 0 < Real.logb 2 η := Real.logb_pos one_lt_two hη
  linarith

/-- Every finite cyclic group unconditionally satisfies
`Group.SatisfiesLucchiniMoscatielloBound`. -/
theorem satisfiesLucchiniMoscatielloBound_of_isCyclic (G : Type*) [Group G] [Finite G]
    [IsCyclic G] : SatisfiesLucchiniMoscatielloBound G := by
  rw [satisfiesLucchiniMoscatielloBound_iff]
  intro η hη
  rw [maxSubgroupGrowthExponent_eq_zero_of_isCyclic G]
  have hthr : (1 : ℝ) ≤ (probGenThreshold G η : ℝ) := by
    exact_mod_cast one_le_probGenThreshold G hη
  have hlog : 0 < Real.logb 2 η := Real.logb_pos one_lt_two hη
  linarith

/-- In any finite nontrivial group `G`, `probGen G k < 1` for every `k ≥ 1`, because the constant
identity tuple `(1, ..., 1)` generates `⊥ ≠ ⊤`. -/
theorem probGen_lt_one (G : Type*) [Group G] [Finite G] [Nontrivial G] {k : ℕ} (hk : 1 ≤ k) :
    probGen G k < 1 := by
  classical
  cases nonempty_fintype G
  have hpow : (0 : ℝ) < (Nat.card G : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr Nat.card_pos) k
  rw [probGen_def, div_lt_one hpow]
  have hlt : PaperLib.Group.eulerianRank G k < Nat.card G ^ k := by
    rw [PaperLib.Group.eulerianRank_def, PaperLib.Group.eulerianCard_def,
      Nat.card_eq_fintype_card]
    have hpow_eq : Fintype.card (Fin k → G) = Nat.card G ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]
    rw [← hpow_eq]
    refine Fintype.card_lt_of_injective_of_notMem
      (f := (Subtype.val : {x : Fin k → G // Subgroup.closure (Set.range x) = ⊤} → Fin k → G))
      Subtype.val_injective (b := fun _ : Fin k ↦ (1 : G)) ?_
    rintro ⟨⟨_, hx⟩, heq⟩
    change _ = _ at heq
    subst heq
    have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    rw [Set.range_const, Subgroup.closure_singleton_one] at hx
    exact bot_ne_top hx
  exact_mod_cast hlt

/-- For any finite nontrivial group `G` and any parameter `0 < η ≤ 1`, the threshold set
`{k : ℕ | 1 ≤ k ∧ 1 / η ≤ probGen G k}` is empty and `probGenThreshold G η = 0`. -/
theorem probGenThreshold_eq_zero_of_le_one (G : Type*) [Group G] [Finite G] [Nontrivial G]
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    {k : ℕ | 1 ≤ k ∧ 1 / η ≤ probGen G k} = ∅ ∧ probGenThreshold G η = 0 := by
  have hemp : {k : ℕ | 1 ≤ k ∧ 1 / η ≤ probGen G k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hk hle
    have h1 : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1
    linarith [probGen_lt_one G hk]
  refine ⟨hemp, ?_⟩
  rw [probGenThreshold_def, hemp, Nat.sInf_empty]

private lemma eulerianRank_multiplicative_zmod_two_prod {k : ℕ} (hk : 1 ≤ k) :
    PaperLib.Group.eulerianRank (Multiplicative (ZMod 2 × ZMod 2)) k = 4 ^ k - (3 * 2 ^ k - 2) := by
  classical
  let V := Multiplicative (ZMod 2 × ZMod 2)
  have hcardV : Nat.card V = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have _ : Nontrivial V :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  let a₁ : V := Multiplicative.ofAdd (1, 0)
  let a₂ : V := Multiplicative.ofAdd (0, 1)
  let a₃ : V := Multiplicative.ofAdd (1, 1)
  have hall : ∀ v : V, v = 1 ∨ v = a₁ ∨ v = a₂ ∨ v = a₃ := fun v ↦ by
    rcases (by decide : ∀ p : ZMod 2 × ZMod 2,
        p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1)) (Multiplicative.toAdd v) with
      h | h | h | h
    · exact Or.inl (Multiplicative.toAdd.injective h)
    · exact Or.inr (Or.inl (Multiplicative.toAdd.injective h))
    · exact Or.inr (Or.inr (Or.inl (Multiplicative.toAdd.injective h)))
    · exact Or.inr (Or.inr (Or.inr (Multiplicative.toAdd.injective h)))
  have hgen_iff : ∀ x : Fin k → V, Subgroup.closure (Set.range x) = ⊤ ↔
      ¬ ((∀ i, x i = 1 ∨ x i = a₁) ∨ (∀ i, x i = 1 ∨ x i = a₂) ∨ (∀ i, x i = 1 ∨ x i = a₃)) := by
    intro x
    refine ⟨fun htop hbad ↦ ?_, fun hgood ↦ ?_⟩
    · rcases hbad with h1 | h2 | h3
      · have hle : Subgroup.closure (Set.range x) ≤ Subgroup.zpowers a₁ := by
          rw [Subgroup.closure_le, Set.range_subset_iff]
          intro i; rcases h1 i with hi | hi <;> rw [hi]
          · exact Subgroup.one_mem _
          · exact Subgroup.mem_zpowers _
        rw [htop] at hle
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_top a₂))
        have hadd : m • ((1 : ZMod 2), (0 : ZMod 2)) = (0, 1) :=
          congrArg Multiplicative.toAdd hm
        have hsnd : (m • ((1 : ZMod 2), (0 : ZMod 2))).2 = 0 := by simp
        rw [hadd] at hsnd
        exact absurd hsnd (by decide)
      · have hle : Subgroup.closure (Set.range x) ≤ Subgroup.zpowers a₂ := by
          rw [Subgroup.closure_le, Set.range_subset_iff]
          intro i; rcases h2 i with hi | hi <;> rw [hi]
          · exact Subgroup.one_mem _
          · exact Subgroup.mem_zpowers _
        rw [htop] at hle
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_top a₁))
        have hadd : m • ((0 : ZMod 2), (1 : ZMod 2)) = (1, 0) :=
          congrArg Multiplicative.toAdd hm
        have hfst : (m • ((0 : ZMod 2), (1 : ZMod 2))).1 = 0 := by simp
        rw [hadd] at hfst
        exact absurd hfst (by decide)
      · have hle : Subgroup.closure (Set.range x) ≤ Subgroup.zpowers a₃ := by
          rw [Subgroup.closure_le, Set.range_subset_iff]
          intro i; rcases h3 i with hi | hi <;> rw [hi]
          · exact Subgroup.one_mem _
          · exact Subgroup.mem_zpowers _
        rw [htop] at hle
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hle (Subgroup.mem_top a₁))
        have hadd : m • ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) :=
          congrArg Multiplicative.toAdd hm
        have heq : (m • ((1 : ZMod 2), (1 : ZMod 2))).1 =
            (m • ((1 : ZMod 2), (1 : ZMod 2))).2 := rfl
        rw [hadd] at heq
        exact absurd heq (by decide)
    · push Not at hgood
      obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, ⟨i₃, hi₃⟩⟩ := hgood
      rw [eq_top_iff]
      have hmul12 : a₁ * a₂ = a₃ := Multiplicative.toAdd.injective (by decide)
      have hmul23 : a₂ * a₃ = a₁ := Multiplicative.toAdd.injective (by decide)
      have hmul13 : a₁ * a₃ = a₂ := Multiplicative.toAdd.injective (by decide)
      have hmem1 : a₂ ∈ Subgroup.closure (Set.range x) ∨ a₃ ∈ Subgroup.closure (Set.range x) := by
        rcases hall (x i₁) with h | h | h | h
        · exact (hi₁.1 h).elim
        · exact (hi₁.2 h).elim
        · exact Or.inl (h ▸ Subgroup.subset_closure (Set.mem_range_self i₁))
        · exact Or.inr (h ▸ Subgroup.subset_closure (Set.mem_range_self i₁))
      have hmem2 : a₁ ∈ Subgroup.closure (Set.range x) ∨ a₃ ∈ Subgroup.closure (Set.range x) := by
        rcases hall (x i₂) with h | h | h | h
        · exact (hi₂.1 h).elim
        · exact Or.inl (h ▸ Subgroup.subset_closure (Set.mem_range_self i₂))
        · exact (hi₂.2 h).elim
        · exact Or.inr (h ▸ Subgroup.subset_closure (Set.mem_range_self i₂))
      have hmem3 : a₁ ∈ Subgroup.closure (Set.range x) ∨ a₂ ∈ Subgroup.closure (Set.range x) := by
        rcases hall (x i₃) with h | h | h | h
        · exact (hi₃.1 h).elim
        · exact Or.inl (h ▸ Subgroup.subset_closure (Set.mem_range_self i₃))
        · exact Or.inr (h ▸ Subgroup.subset_closure (Set.mem_range_self i₃))
        · exact (hi₃.2 h).elim
      have hall_mem : a₁ ∈ Subgroup.closure (Set.range x) ∧
          a₂ ∈ Subgroup.closure (Set.range x) ∧ a₃ ∈ Subgroup.closure (Set.range x) := by
        rcases hmem1 with h2x | h3x
        · rcases hmem2 with h1x | h3x
          · exact ⟨h1x, h2x, hmul12 ▸ (Subgroup.closure _).mul_mem h1x h2x⟩
          · exact ⟨hmul23 ▸ (Subgroup.closure _).mul_mem h2x h3x, h2x, h3x⟩
        · rcases hmem3 with h1x | h2x
          · exact ⟨h1x, hmul13 ▸ (Subgroup.closure _).mul_mem h1x h3x, h3x⟩
          · exact ⟨hmul23 ▸ (Subgroup.closure _).mul_mem h2x h3x, h2x, h3x⟩
      intro v _
      rcases hall v with rfl | rfl | rfl | rfl
      · exact Subgroup.one_mem _
      · exact hall_mem.1
      · exact hall_mem.2.1
      · exact hall_mem.2.2
  let S₁ : Finset (Fin k → V) := Finset.univ.filter fun x ↦ ∀ i, x i = 1 ∨ x i = a₁
  let S₂ : Finset (Fin k → V) := Finset.univ.filter fun x ↦ ∀ i, x i = 1 ∨ x i = a₂
  let S₃ : Finset (Fin k → V) := Finset.univ.filter fun x ↦ ∀ i, x i = 1 ∨ x i = a₃
  have hcard_S : ∀ a : V, a ≠ 1 →
      (Finset.univ.filter fun x : Fin k → V ↦ ∀ i, x i = 1 ∨ x i = a).card = 2 ^ k := by
    intro a ha
    rw [← Fintype.card_coe]
    have heq : {x : Fin k → V // x ∈ Finset.univ.filter fun x : Fin k → V ↦
        ∀ i, x i = 1 ∨ x i = a} ≃ (Fin k → Bool) :=
      { toFun := fun x i ↦ decide (x.1 i = a)
        invFun := fun b ↦ ⟨fun i ↦ if b i = true then a else 1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ by
            by_cases hb : b i = true
            · simp [hb]
            · simp [hb]⟩⟩
        left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ by
          rcases (Finset.mem_filter.mp x.2).2 i with h1 | ha'
          · simp [h1, ha.symm]
          · simp [ha']
        right_inv := fun b ↦ funext fun i ↦ by
          by_cases hb : b i = true
          · simp [hb]
          · rw [Bool.not_eq_true] at hb
            simp [hb, ha.symm] }
    rw [Fintype.card_congr heq, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have ha1_ne : a₁ ≠ 1 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have ha2_ne : a₂ ≠ 1 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have ha3_ne : a₃ ≠ 1 := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have ha12 : a₁ ≠ a₂ := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have ha13 : a₁ ≠ a₃ := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have ha23 : a₂ ≠ a₃ := fun h ↦ absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hinter : ∀ u v : V, u ≠ v →
      (Finset.univ.filter fun x : Fin k → V ↦ ∀ i, x i = 1 ∨ x i = u) ∩
        (Finset.univ.filter fun x : Fin k → V ↦ ∀ i, x i = 1 ∨ x i = v) = {1} := by
    intro u v huv
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    refine ⟨fun ⟨hu, hv⟩ ↦ funext fun i ↦ ?_, fun hx ↦ ?_⟩
    · rcases hu i with h1 | h1
      · exact h1
      · rcases hv i with h2 | h2
        · exact h2
        · exact (huv (h1.symm.trans h2)).elim
    · subst hx; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl rfl⟩
  have hS12 : S₁ ∩ S₂ = {1} := hinter a₁ a₂ ha12
  have hS13 : S₁ ∩ S₃ = {1} := hinter a₁ a₃ ha13
  have hS23 : S₂ ∩ S₃ = {1} := hinter a₂ a₃ ha23
  have hcard12 : (S₁ ∪ S₂).card = 2 ^ k + 2 ^ k - 1 := by
    have h := Finset.card_union_add_card_inter S₁ S₂
    rw [hS12, Finset.card_singleton, hcard_S a₁ ha1_ne, hcard_S a₂ ha2_ne] at h
    omega
  have hinter12_3 : (S₁ ∪ S₂) ∩ S₃ = {1} := by
    rw [Finset.union_inter_distrib_right, hS13, hS23, Finset.union_idempotent]
  have hpow2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hcard123 : (S₁ ∪ S₂ ∪ S₃).card = 3 * 2 ^ k - 2 := by
    have h := Finset.card_union_add_card_inter (S₁ ∪ S₂) S₃
    rw [hinter12_3, Finset.card_singleton, hcard12, hcard_S a₃ ha3_ne] at h
    omega
  have huniv : (Finset.univ : Finset (Fin k → V)).card = 4 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardV]
  have hgen_eq : PaperLib.Group.eulerianRank V k =
      ((Finset.univ : Finset (Fin k → V)) \ (S₁ ∪ S₂ ∪ S₃)).card := by
    rw [PaperLib.Group.eulerianRank_def, PaperLib.Group.eulerianCard_def,
      Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
          rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union]
          refine ⟨Finset.mem_univ _, ?_⟩
          have h := (hgen_iff x).mp hx
          simpa [S₁, S₂, S₃, Finset.mem_filter, or_assoc] using h⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, by
          rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hx
          exact (hgen_iff x).mpr (by simpa [S₁, S₂, S₃, Finset.mem_filter, or_assoc] using hx.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hgen_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), huniv, hcard123]

/-- The `2`-tuple generation probability of the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`
equals `3 / 8`. -/
theorem probGen_multiplicative_zmod_two_prod_two :
    probGen (Multiplicative (ZMod 2 × ZMod 2)) 2 = 3 / 8 := by
  rw [probGen_def, eulerianRank_multiplicative_zmod_two_prod (by decide),
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  norm_num

/-- The `3`-tuple generation probability of the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`
equals `21 / 32`. -/
theorem probGen_multiplicative_zmod_two_prod_three :
    probGen (Multiplicative (ZMod 2 × ZMod 2)) 3 = 21 / 32 := by
  rw [probGen_def, eulerianRank_multiplicative_zmod_two_prod (by decide),
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  norm_num

/-- At parameter `η = 2`, the probabilistic generation threshold of the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` equals `3`. -/
theorem probGenThreshold_multiplicative_zmod_two_prod_two :
    probGenThreshold (Multiplicative (ZMod 2 × ZMod 2)) 2 = 3 := by
  set t := probGenThreshold (Multiplicative (ZMod 2 × ZMod 2)) 2
  have hle : t ≤ 3 :=
    probGenThreshold_le_of_le (Multiplicative (ZMod 2 × ZMod 2)) (by decide)
      (by rw [probGen_multiplicative_zmod_two_prod_three]; norm_num)
  have h1 : 1 ≤ t := one_le_probGenThreshold (Multiplicative (ZMod 2 × ZMod 2)) one_lt_two
  have hprob : (1 / 2 : ℝ) ≤ probGen (Multiplicative (ZMod 2 × ZMod 2)) t :=
    one_div_le_probGen_probGenThreshold (Multiplicative (ZMod 2 × ZMod 2)) one_lt_two
  by_contra hne
  have hcases : t = 1 ∨ t = 2 := by omega
  rcases hcases with hEq | hEq
  · rw [hEq, probGen_multiplicative_zmod_two_prod_one] at hprob
    linarith
  · rw [hEq, probGen_multiplicative_zmod_two_prod_two] at hprob
    linarith

/-- **Hypothesis sharpness (`1 < η` vs `0 < η`)**: at `η = 1 / 4 > 0`, the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` fails `Group.SatisfiesLucchiniMoscatielloBoundAt`. -/
theorem not_satisfiesLucchiniMoscatielloBoundAt_multiplicative_zmod_two_prod_quarter :
    ¬ SatisfiesLucchiniMoscatielloBoundAt (Multiplicative (ZMod 2 × ZMod 2)) (1 / 4) := by
  let V := Multiplicative (ZMod 2 × ZMod 2)
  have _ : Nontrivial V :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0), by decide⟩⟩
  rw [satisfiesLucchiniMoscatielloBoundAt_iff]
  have hthr : probGenThreshold V (1 / 4) = 0 :=
    (probGenThreshold_eq_zero_of_le_one V (by norm_num) (by norm_num)).2
  have hlog : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℤ)) by norm_num,
      ← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [hthr, Nat.cast_zero, hlog, maxSubgroupGrowthExponent_multiplicative_zmod_two_prod]
  have hpos : 0 < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  linarith

/-- **Additive-constant sharpness at genuine threshold `η = 2 > 1`**: on the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)`, $\nu_2(V_4) = 3$ and $\mathcal{M}(V_4) = \log 3 / \log 2 > 1$,
so replacing the additive constant `+ 2` in `SatisfiesLucchiniMoscatielloBoundAt` by `- 3` (making
the right-hand side $\nu_2(V_4) - 3 + \log_2 2 = 1$) fails strictly. -/
theorem lucchiniMoscatiello_additive_constant_sharpness_multiplicative_zmod_two_prod :
    ¬ (maxSubgroupGrowthExponent (Multiplicative (ZMod 2 × ZMod 2)) ≤
      (probGenThreshold (Multiplicative (ZMod 2 × ZMod 2)) 2 : ℝ) - 3 + Real.logb 2 2) := by
  rw [probGenThreshold_multiplicative_zmod_two_prod_two, Nat.cast_ofNat,
    Real.logb_self_eq_one one_lt_two, maxSubgroupGrowthExponent_multiplicative_zmod_two_prod]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgt1 : 1 < Real.log 3 / Real.log 2 :=
    (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  linarith

end LucchiniMoscatielloBound

/-! ### 2. Lubotzky's Maximal-Subgroup Growth Bounds -/

section LubotzkyGrowthBound

/-- **Lubotzky's maximal-subgroup growth bound (natural-logarithm form)**:
$\mathcal{M}(G) \le \mathrm{rk}(G) + 2 \log(\log |G|) + 2$. -/
def SatisfiesLubotzkyGrowthBound (G : Type*) [Group G] [FG G] : Prop :=
  maxSubgroupGrowthExponent G ≤
    (Group.rank G : ℝ) + 2 * Real.log (Real.log (Nat.card G : ℝ)) + 2

theorem satisfiesLubotzkyGrowthBound_def (G : Type*) [Group G] [FG G] :
    SatisfiesLubotzkyGrowthBound G =
      (maxSubgroupGrowthExponent G ≤
        (Group.rank G : ℝ) + 2 * Real.log (Real.log (Nat.card G : ℝ)) + 2) := rfl

@[simp, grind =]
theorem satisfiesLubotzkyGrowthBound_iff {G : Type*} [Group G] [FG G] :
    SatisfiesLubotzkyGrowthBound G ↔
      maxSubgroupGrowthExponent G ≤
        (Group.rank G : ℝ) + 2 * Real.log (Real.log (Nat.card G : ℝ)) + 2 := Iff.rfl

/-- **Lubotzky's maximal-subgroup growth bound (base-$2$ double-logarithm form)**:
$\mathcal{M}(G) \le \mathrm{rk}(G) + 2 \log_2(\log_2 |G|) + 2$. -/
def SatisfiesLubotzkyGrowthBoundBaseTwo (G : Type*) [Group G] [FG G] : Prop :=
  maxSubgroupGrowthExponent G ≤
    (Group.rank G : ℝ) + 2 * Real.logb 2 (Real.logb 2 (Nat.card G : ℝ)) + 2

theorem satisfiesLubotzkyGrowthBoundBaseTwo_def (G : Type*) [Group G] [FG G] :
    SatisfiesLubotzkyGrowthBoundBaseTwo G =
      (maxSubgroupGrowthExponent G ≤
        (Group.rank G : ℝ) + 2 * Real.logb 2 (Real.logb 2 (Nat.card G : ℝ)) + 2) := rfl

@[simp, grind =]
theorem satisfiesLubotzkyGrowthBoundBaseTwo_iff {G : Type*} [Group G] [FG G] :
    SatisfiesLubotzkyGrowthBoundBaseTwo G ↔
      maxSubgroupGrowthExponent G ≤
        (Group.rank G : ℝ) + 2 * Real.logb 2 (Real.logb 2 (Nat.card G : ℝ)) + 2 := Iff.rfl

/-- `Group.SatisfiesLubotzkyGrowthBound` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesLubotzkyGrowthBound_iff {G H : Type*} [Group G] [Group H]
    [FG G] [FG H] (e : G ≃* H) :
    SatisfiesLubotzkyGrowthBound G ↔ SatisfiesLubotzkyGrowthBound H := by
  rw [Group.satisfiesLubotzkyGrowthBound_iff, Group.satisfiesLubotzkyGrowthBound_iff,
    e.maxSubgroupGrowthExponent_eq, Group.rank_congr e, Nat.card_congr e.toEquiv]

/-- `Group.SatisfiesLubotzkyGrowthBoundBaseTwo` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesLubotzkyGrowthBoundBaseTwo_iff {G H : Type*} [Group G] [Group H]
    [FG G] [FG H] (e : G ≃* H) :
    SatisfiesLubotzkyGrowthBoundBaseTwo G ↔ SatisfiesLubotzkyGrowthBoundBaseTwo H := by
  rw [Group.satisfiesLubotzkyGrowthBoundBaseTwo_iff, Group.satisfiesLubotzkyGrowthBoundBaseTwo_iff,
    e.maxSubgroupGrowthExponent_eq, Group.rank_congr e, Nat.card_congr e.toEquiv]

/-- When `4 ≤ Nat.card G`, the natural-logarithm form `Group.SatisfiesLubotzkyGrowthBound G`
implies the base-$2$ form `Group.SatisfiesLubotzkyGrowthBoundBaseTwo G`. -/
theorem SatisfiesLubotzkyGrowthBound.to_satisfiesLubotzkyGrowthBoundBaseTwo_of_four_le_card
    {G : Type*} [Group G] [FG G] (hcard : 4 ≤ Nat.card G) (h : SatisfiesLubotzkyGrowthBound G) :
    SatisfiesLubotzkyGrowthBoundBaseTwo G := by
  rw [satisfiesLubotzkyGrowthBoundBaseTwo_iff]
  rw [satisfiesLubotzkyGrowthBound_iff] at h
  have hc4 : (4 : ℝ) ≤ (Nat.card G : ℝ) := by exact_mod_cast hcard
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlogG_gt1 : 1 < Real.log (Nat.card G : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  have hle_logb : ∀ x : ℝ, 0 ≤ Real.log x → Real.log x ≤ Real.logb 2 x := fun x hx ↦ by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hlog_le_logb : Real.log (Nat.card G : ℝ) ≤ Real.logb 2 (Nat.card G : ℝ) :=
    hle_logb _ (by linarith)
  have h1 : Real.log (Real.log (Nat.card G : ℝ)) ≤ Real.log (Real.logb 2 (Nat.card G : ℝ)) :=
    Real.log_le_log (by linarith) hlog_le_logb
  have h2 : Real.log (Real.logb 2 (Nat.card G : ℝ)) ≤
      Real.logb 2 (Real.logb 2 (Nat.card G : ℝ)) :=
    hle_logb _ (Real.log_nonneg (by linarith))
  linarith

private lemma neg_one_lt_log_log_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    -1 < Real.log (Real.log (n : ℝ)) := by
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_neg : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) he2
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlt : Real.exp (-1) < Real.log (n : ℝ) := lt_of_lt_of_le (lt_trans hexp_neg hlog2) hlogn
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt

private lemma zero_le_logb_two_logb_two_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  by_cases hn2 : n = 2
  · subst hn2
    simp
  · have hn3 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    have hgt1 : 1 < Real.logb 2 (n : ℝ) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_lt_logb one_lt_two (by norm_num) hn3
    exact Real.logb_nonneg one_lt_two hgt1.le

/-- Every finite nontrivial $p$-group ($p$ prime) unconditionally satisfies
`Group.SatisfiesLubotzkyGrowthBound`. -/
theorem satisfiesLubotzkyGrowthBound_of_isPGroup {G : Type*} [Group G] [Finite G] [Nontrivial G]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    SatisfiesLubotzkyGrowthBound G := by
  rw [satisfiesLubotzkyGrowthBound_iff]
  have hexp : maxSubgroupGrowthExponent G < (Group.rank G : ℝ) :=
    maxSubgroupGrowthExponent_lt_rank_isPGroup hG
  have hlog : -1 < Real.log (Real.log (Nat.card G : ℝ)) :=
    neg_one_lt_log_log_of_two_le (two_le_natCard_of_nontrivial G)
  linarith

/-- Every finite nontrivial $p$-group ($p$ prime) unconditionally satisfies
`Group.SatisfiesLubotzkyGrowthBoundBaseTwo`. -/
theorem satisfiesLubotzkyGrowthBoundBaseTwo_of_isPGroup {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    SatisfiesLubotzkyGrowthBoundBaseTwo G := by
  rw [satisfiesLubotzkyGrowthBoundBaseTwo_iff]
  have hexp : maxSubgroupGrowthExponent G < (Group.rank G : ℝ) :=
    maxSubgroupGrowthExponent_lt_rank_isPGroup hG
  have hlog : 0 ≤ Real.logb 2 (Real.logb 2 (Nat.card G : ℝ)) :=
    zero_le_logb_two_logb_two_of_two_le (two_le_natCard_of_nontrivial G)
  linarith

/-- Every finite nontrivial cyclic group unconditionally satisfies
`Group.SatisfiesLubotzkyGrowthBound`. -/
theorem satisfiesLubotzkyGrowthBound_of_isCyclic (G : Type*) [Group G] [Finite G] [Nontrivial G]
    [IsCyclic G] : SatisfiesLubotzkyGrowthBound G := by
  rw [satisfiesLubotzkyGrowthBound_iff, maxSubgroupGrowthExponent_eq_zero_of_isCyclic G]
  have hrk : (1 : ℝ) ≤ (Group.rank G : ℝ) := by exact_mod_cast Group.rank_pos G
  have hlog : -1 < Real.log (Real.log (Nat.card G : ℝ)) :=
    neg_one_lt_log_log_of_two_le (two_le_natCard_of_nontrivial G)
  linarith

/-- Every finite nontrivial cyclic group unconditionally satisfies
`Group.SatisfiesLubotzkyGrowthBoundBaseTwo`. -/
theorem satisfiesLubotzkyGrowthBoundBaseTwo_of_isCyclic (G : Type*) [Group G] [Finite G]
    [Nontrivial G] [IsCyclic G] : SatisfiesLubotzkyGrowthBoundBaseTwo G := by
  rw [satisfiesLubotzkyGrowthBoundBaseTwo_iff, maxSubgroupGrowthExponent_eq_zero_of_isCyclic G]
  have hrk : (1 : ℝ) ≤ (Group.rank G : ℝ) := by exact_mod_cast Group.rank_pos G
  have hlog : 0 ≤ Real.logb 2 (Real.logb 2 (Nat.card G : ℝ)) :=
    zero_le_logb_two_logb_two_of_two_le (two_le_natCard_of_nontrivial G)
  linarith

/-- **Linear rank-term sharpness in Lubotzky's bound**: on the elementary abelian $2$-group
`Fin 9 → Multiplicative (ZMod 2)` of order $512 = 2^9$ and rank $9$, omitting the linear
`Group.rank G` term fails both $2 \log_2(\log_2 |G|) + 1$ and $2 \log(\log |G|) + 2$. -/
theorem lubotzky_linear_rank_term_sharpness_elemAbelian_nine :
    let G := Fin 9 → Multiplicative (ZMod 2)
    ¬ (maxSubgroupGrowthExponent G ≤
        2 * Real.logb 2 (Real.logb 2 (Nat.card G : ℝ)) + 1) ∧
      ¬ (maxSubgroupGrowthExponent G ≤
        2 * Real.log (Real.log (Nat.card G : ℝ)) + 2) := by
  let G := Fin 9 → Multiplicative (ZMod 2)
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card G = 512 := by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    norm_num
  have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  have hpg : IsPGroup 2 G := IsPGroup.of_card (p := 2) (n := 9) hcard
  have hrk : Group.rank G = 9 := by
    have hfrat : frattini G = ⊥ :=
      (hpg.frattini_eq_bot_iff).mpr ⟨inferInstance, fun g ↦ by
        ext i
        change Multiplicative.ofAdd ((2 : ℕ) • Multiplicative.toAdd (g i)) = 1
        have h0 : (2 : ℕ) • Multiplicative.toAdd (g i) = 0 := by
          rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (Multiplicative.toAdd (g i)) with h | h
          · rw [h]; decide
          · rw [h]; decide
        rw [h0]; rfl⟩
    have hpow := hpg.index_frattini_eq_pow_rank
    rw [hfrat, Subgroup.index_bot, hcard] at hpow
    exact Nat.pow_right_injective (by decide) (show 2 ^ Group.rank G = 2 ^ 9 by omega)
  have hexp_ge : (8 : ℝ) ≤ maxSubgroupGrowthExponent G := by
    have h := rank_sub_one_le_maxSubgroupGrowthExponent_isPGroup hpg
    rw [hrk] at h; norm_num at h; exact h
  have hlogb512 : Real.logb 2 (512 : ℝ) = 9 := by
    rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, ← Real.rpow_natCast,
      Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  have hlogb9_lt : Real.logb 2 (9 : ℝ) < 7 / 2 := by
    have hlt : (9 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hlog := Real.logb_lt_logb one_lt_two (by positivity) hlt
    rw [← Real.rpow_natCast (9 : ℝ) 2, ← Real.rpow_natCast (2 : ℝ) 7,
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    norm_num at hlog; linarith
  have hlog512_lt : Real.log (Real.log (512 : ℝ)) < 3 := by
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h512 : Real.log (512 : ℝ) < 9 := by
      have hlt : (512 : ℝ) < Real.exp 9 := by
        have hpow : (2 : ℝ) ^ (9 : ℕ) < (Real.exp 1) ^ (9 : ℕ) :=
          pow_lt_pow_left₀ he2 (by norm_num) (by decide)
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; exact hpow
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hlt
    have h9 : (9 : ℝ) < Real.exp 3 := by
      have he27 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hp3 : (27 / 10 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ he27 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hp3; norm_num at hp3; linarith
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.log_pos (by norm_num)) (lt_trans h512 h9)
  refine ⟨?_, ?_⟩
  · rw [hcard, Nat.cast_ofNat, hlogb512]; linarith
  · rw [hcard, Nat.cast_ofNat]; linarith

end LubotzkyGrowthBound

/-! ### 3. Lucchini–Menegazzo–Morigi Solvable Maximal-Subgroup Growth Bound -/

section SolvableMaximalGrowthBound

/-- The Lucchini–Menegazzo–Morigi prosolvable maximal-subgroup growth constant
$c_3 = 1 + \log_9 48 + \frac{1}{3} \log_9 24 \approx 3.243991$. -/
noncomputable def solvableMaximalGrowthConst : ℝ :=
  1 + Real.logb 9 48 + (1 / 3 : ℝ) * Real.logb 9 24

theorem solvableMaximalGrowthConst_def :
    solvableMaximalGrowthConst = 1 + Real.logb 9 48 + (1 / 3 : ℝ) * Real.logb 9 24 := rfl

private lemma solvableMaximalGrowthConst_eq_div :
    solvableMaximalGrowthConst = 1 + Real.log (48 ^ (3 : ℕ) * 24) / (3 * Real.log 9) := by
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  rw [solvableMaximalGrowthConst_def, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  simp only [Real.logb]; push_cast; field_simp [hlog9.ne']; ring

/-- Strict lower bound `3 < Group.solvableMaximalGrowthConst`. -/
theorem three_lt_solvableMaximalGrowthConst : 3 < solvableMaximalGrowthConst := by
  have hlog9 : 0 < Real.log 9 := Real.log_pos (by norm_num)
  rw [solvableMaximalGrowthConst_eq_div]
  have hlog_gt := Real.log_lt_log (by positivity)
    (by norm_num : (9 : ℝ) ^ (6 : ℕ) < (48 : ℝ) ^ (3 : ℕ) * 24)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog_gt
  linarith [(lt_div_iff₀ (by positivity : 0 < 3 * Real.log 9)).mpr (by linarith :
    2 * (3 * Real.log 9) < Real.log (48 ^ (3 : ℕ) * 24))]

/-- Strict upper bound `Group.solvableMaximalGrowthConst < 13 / 4` (recovering Mann's constant
$13 / 4 = 3.25$). -/
theorem solvableMaximalGrowthConst_lt_thirteen_div_four :
    solvableMaximalGrowthConst < 13 / 4 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog9_eq : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [solvableMaximalGrowthConst_eq_div, hlog9_eq]
  have hlog_lt := Real.log_lt_log (by positivity)
    (by norm_num : ((48 : ℝ) ^ (3 : ℕ) * 24) ^ (2 : ℕ) < (3 : ℝ) ^ (27 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlog_lt; norm_num at hlog_lt
  linarith [(div_lt_iff₀ (by positivity : 0 < 3 * (2 * Real.log 3))).mpr (by linarith :
    Real.log (48 ^ (3 : ℕ) * 24) < 9 / 4 * (3 * (2 * Real.log 3)))]

/-- **Lucchini–Menegazzo–Morigi solvable maximal-subgroup growth bound predicate**:
$\mathcal{M}(G) \le c_3 \, \mathrm{rk}(G) + 2$. -/
def SatisfiesSolvableMaximalGrowthBound (G : Type*) [Group G] [FG G] : Prop :=
  maxSubgroupGrowthExponent G ≤ solvableMaximalGrowthConst * (Group.rank G : ℝ) + 2

theorem satisfiesSolvableMaximalGrowthBound_def (G : Type*) [Group G] [FG G] :
    SatisfiesSolvableMaximalGrowthBound G =
      (maxSubgroupGrowthExponent G ≤ solvableMaximalGrowthConst * (Group.rank G : ℝ) + 2) := rfl

@[simp, grind =]
theorem satisfiesSolvableMaximalGrowthBound_iff {G : Type*} [Group G] [FG G] :
    SatisfiesSolvableMaximalGrowthBound G ↔
      maxSubgroupGrowthExponent G ≤ solvableMaximalGrowthConst * (Group.rank G : ℝ) + 2 := Iff.rfl

/-- `Group.SatisfiesSolvableMaximalGrowthBound` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesSolvableMaximalGrowthBound_iff {G H : Type*} [Group G] [Group H]
    [FG G] [FG H] (e : G ≃* H) :
    SatisfiesSolvableMaximalGrowthBound G ↔ SatisfiesSolvableMaximalGrowthBound H := by
  rw [Group.satisfiesSolvableMaximalGrowthBound_iff, Group.satisfiesSolvableMaximalGrowthBound_iff,
    e.maxSubgroupGrowthExponent_eq, Group.rank_congr e]

/-- Any finitely generated group satisfying `Group.SatisfiesSolvableMaximalGrowthBound` also
satisfies Mann's rational bound $\mathcal{M}(G) \le \frac{13}{4} \mathrm{rk}(G) + 2$. -/
theorem SatisfiesSolvableMaximalGrowthBound.maxSubgroupGrowthExponent_le_thirteen_div_four
    {G : Type*} [Group G] [FG G] (h : SatisfiesSolvableMaximalGrowthBound G) :
    maxSubgroupGrowthExponent G ≤ (13 / 4 : ℝ) * (Group.rank G : ℝ) + 2 := by
  rw [satisfiesSolvableMaximalGrowthBound_iff] at h
  have hrk : (0 : ℝ) ≤ (Group.rank G : ℝ) := Nat.cast_nonneg _
  nlinarith [solvableMaximalGrowthConst_lt_thirteen_div_four]

/-- Every finite nontrivial $p$-group ($p$ prime) unconditionally satisfies
`Group.SatisfiesSolvableMaximalGrowthBound`. -/
theorem satisfiesSolvableMaximalGrowthBound_of_isPGroup {G : Type*} [Group G] [Finite G]
    [Nontrivial G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    SatisfiesSolvableMaximalGrowthBound G := by
  rw [satisfiesSolvableMaximalGrowthBound_iff]
  have hexp : maxSubgroupGrowthExponent G < (Group.rank G : ℝ) :=
    maxSubgroupGrowthExponent_lt_rank_isPGroup hG
  have hrk : (1 : ℝ) ≤ (Group.rank G : ℝ) := by exact_mod_cast Group.rank_pos G
  nlinarith [three_lt_solvableMaximalGrowthConst]

/-- Every finite cyclic group unconditionally satisfies
`Group.SatisfiesSolvableMaximalGrowthBound`. -/
theorem satisfiesSolvableMaximalGrowthBound_of_isCyclic (G : Type*) [Group G] [Finite G]
    [IsCyclic G] : SatisfiesSolvableMaximalGrowthBound G := by
  rw [satisfiesSolvableMaximalGrowthBound_iff, maxSubgroupGrowthExponent_eq_zero_of_isCyclic G]
  have hrk : (0 : ℝ) ≤ (Group.rank G : ℝ) := Nat.cast_nonneg _
  nlinarith [three_lt_solvableMaximalGrowthConst]

/-- **Non-nilpotent solvable witness**: the symmetric group `Equiv.Perm (Fin 3)` (non-abelian
solvable of order `6`) unconditionally satisfies `Group.SatisfiesSolvableMaximalGrowthBound`. -/
theorem satisfiesSolvableMaximalGrowthBound_perm_fin_three :
    Group.IsSolvable (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
      SatisfiesSolvableMaximalGrowthBound (Equiv.Perm (Fin 3)) := by
  let S₃ := Equiv.Perm (Fin 3)
  have hsolv : Group.IsSolvable S₃ := Equiv.Perm.isSolvable (by simp)
  have hnot_nilp : ¬ Group.IsNilpotent S₃ := fun _ ↦ by
    have hcenter := Group.IsNilpotent.center_ne_bot S₃
    refine hcenter (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_)
    have hcomm1 := Subgroup.mem_center_iff.mp hx (Equiv.swap 0 1)
    have hcomm2 := Subgroup.mem_center_iff.mp hx (Equiv.swap 0 2)
    revert x hcomm1 hcomm2; decide
  refine ⟨hsolv, hnot_nilp, ?_⟩
  rw [satisfiesSolvableMaximalGrowthBound_iff]
  have hc3 : 3 < solvableMaximalGrowthConst := three_lt_solvableMaximalGrowthConst
  have hrk : (1 : ℝ) ≤ (Group.rank S₃ : ℝ) := by exact_mod_cast Group.rank_pos S₃
  have hbound : 0 ≤ solvableMaximalGrowthConst * (Group.rank S₃ : ℝ) + 2 := by nlinarith
  rw [maxSubgroupGrowthExponent_le_iff hbound]
  intro s hs
  have hcard_le : maximalSubgroupGrowth S₃ s ≤ 32 := by
    classical
    rw [maximalSubgroupGrowth_of_ne_zero (by omega)]
    let φ : ↥(maximalSubgroupsOfIndex S₃ s) → {x : S₃ // x ≠ 1} → Bool :=
      fun M x ↦ decide ((x : S₃) ∈ M.1)
    have hφ_inj : Function.Injective φ := fun M₁ M₂ h ↦ Subtype.ext <| SetLike.ext fun g ↦ by
      by_cases hg : g = 1
      · subst hg; exact ⟨fun _ ↦ M₂.1.one_mem, fun _ ↦ M₁.1.one_mem⟩
      · exact decide_eq_decide.mp (congrFun h ⟨g, hg⟩)
    have h32 : Nat.card ({x : S₃ // x ≠ 1} → Bool) = 32 := by
      rw [Nat.card_eq_fintype_card]; decide
    exact (Nat.card_le_card_of_injective φ hφ_inj).trans_eq h32
  have h5_lt : 5 < solvableMaximalGrowthConst * (Group.rank S₃ : ℝ) + 2 := by nlinarith
  calc (maximalSubgroupGrowth S₃ s : ℝ)
      ≤ 32 := by exact_mod_cast hcard_le
    _ = (2 : ℝ) ^ (5 : ℝ) := by norm_num
    _ ≤ (s : ℝ) ^ (5 : ℝ) :=
        Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hs) (by norm_num)
    _ ≤ (s : ℝ) ^ (solvableMaximalGrowthConst * (Group.rank S₃ : ℝ) + 2) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ s by omega)) h5_lt.le

/-- **Non-solvable sharpness counterexample (`IsSolvable G` cannot be dropped)**: the factorial
direct power $G = \mathfrak{A}_{20}^{20!}$ (`Fin (Nat.factorial 20) → alternatingGroup (Fin 20)`)
is finite, nontrivial, and non-solvable of generating rank `3`, and fails
`Group.SatisfiesSolvableMaximalGrowthBound`. -/
theorem not_satisfiesSolvableMaximalGrowthBound_finPi_factorial_alternating_twenty :
    let G := Fin (Nat.factorial 20) → alternatingGroup (Fin 20)
    Nontrivial G ∧ ¬ Group.IsSolvable G ∧ Group.rank G = 3 ∧
      ¬ SatisfiesSolvableMaximalGrowthBound G := by
  let A := alternatingGroup (Fin 20)
  let m := Nat.factorial 20
  let G := Fin m → A
  have hsimple : IsNonabelianSimple A := alternatingGroup.isNonabelianSimple_fin (by decide)
  have _ : Nontrivial A := hsimple.toIsSimpleGroup.toNontrivial
  have hm_pos : 0 < m := Nat.factorial_pos 20
  let i₀ : Fin m := ⟨0, hm_pos⟩
  have _ : Nontrivial G := by
    obtain ⟨x, hx⟩ := exists_ne (1 : A)
    exact ⟨⟨Pi.mulSingle i₀ x, 1, fun h ↦ hx (by
      have hi := congrFun h i₀
      rwa [Pi.mulSingle_eq_same, Pi.one_apply] at hi)⟩⟩
  have hns : ¬ Group.IsSolvable G := fun _ ↦ by
    have hsurj : Function.Surjective (Pi.evalMonoidHom (fun _ : Fin m ↦ A) i₀) :=
      fun a ↦ ⟨Pi.mulSingle i₀ a, by simp⟩
    have : Group.IsSolvable A := Group.isSolvable_of_surjective hsurj
    exact hsimple.not_isSolvable this
  have hrk : Group.rank G = 3 := rank_finPi_factorial_alternatingGroup (by decide)
  refine ⟨inferInstance, hns, hrk, ?_⟩
  change ¬ SatisfiesSolvableMaximalGrowthBound G
  rw [satisfiesSolvableMaximalGrowthBound_iff, hrk]
  let x₀ : Fin 20 := 0
  let S := MulAction.stabilizer A x₀
  have _ : MulAction.IsPretransitive A (Fin 20) := by
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact ⟨1, rfl⟩
    · obtain ⟨z, hzx, hzy⟩ : ∃ z : Fin 20, z ≠ x ∧ z ≠ y := by
        have hne : ({x, y} : Finset (Fin 20))ᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
          intro huniv
          have hc := congrArg Finset.card huniv
          rw [Finset.card_pair hxy, Finset.card_univ, Fintype.card_fin] at hc
          omega
        obtain ⟨z, hz⟩ := hne
        simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz.1, hz.2⟩
      let σ : Equiv.Perm (Fin 20) := Equiv.swap y z * Equiv.swap x z
      have hσA : σ ∈ A := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul,
          Equiv.Perm.sign_swap (Ne.symm hzy), Equiv.Perm.sign_swap (Ne.symm hzx)]
        decide
      refine ⟨⟨σ, hσA⟩, ?_⟩
      change (Equiv.swap y z * Equiv.swap x z) x = y
      rw [Equiv.Perm.mem_alternatingGroup] at hσA
      exact (Equiv.Perm.mul_apply _ _ _).trans (by
        rw [Equiv.swap_apply_left, Equiv.swap_apply_right])
  have hS_idx : S.index = 20 := by
    rw [MulAction.index_stabilizer_of_transitive, Nat.card_fin]
  have hS_lt : S < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, Subgroup.index_top] at hS_idx; omega
  let q := minimalProperIndex A
  have hq2 : 2 ≤ q := two_le_minimalProperIndex A
  have hq20 : q ≤ 20 := hS_idx ▸ minimalProperIndex_le_index hS_lt
  obtain ⟨K, hK_coat, hK_idx⟩ := exists_isCoatom_index_eq_minimalProperIndex A
  have hm_le_mq : m ≤ maximalSubgroupGrowth G q := by
    let ι : Fin m → ↥(maximalSubgroupsOfIndex G q) := fun i ↦
      ⟨Subgroup.productTypeMaximal i K, mem_maximalSubgroupsOfIndex_iff.mpr
        ⟨Subgroup.isCoatom_productTypeMaximal_iff.mpr hK_coat,
          (Subgroup.index_productTypeMaximal i K).trans hK_idx⟩⟩
    have hι_inj : Function.Injective ι := fun i₁ i₂ h ↦
      (Subgroup.productTypeMaximal_inj hK_coat.lt_top (congrArg Subtype.val h)).1
    calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
      _ ≤ Nat.card ↥(maximalSubgroupsOfIndex G q) := Nat.card_le_card_of_injective ι hι_inj
      _ = maximalSubgroupGrowth G q := (maximalSubgroupGrowth_of_ne_zero (by omega)).symm
  have hpow_lt : 20 ^ 12 < m := by
    dsimp [m]; norm_num
  have hq_pow_lt : (q : ℝ) ^ (12 : ℝ) < (maximalSubgroupGrowth G q : ℝ) := by
    have hnat : q ^ 12 < maximalSubgroupGrowth G q :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hq20 12) (lt_of_lt_of_le hpow_lt hm_le_mq)
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hnat
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hexp_gt12 : 12 < maxSubgroupGrowthExponent G := by
    have hle := le_maxSubgroupGrowthExponent_of_pos (G := G) hq2 (lt_of_lt_of_le hm_pos hm_le_mq)
    have h12_lt : 12 < Real.log (maximalSubgroupGrowth G q : ℝ) / Real.log (q : ℝ) := by
      rw [lt_div_iff₀ hlogq]
      have hlog := Real.log_lt_log (by positivity) hq_pow_lt
      rwa [Real.log_rpow (by exact_mod_cast (show 0 < q by omega))] at hlog
    linarith
  have hrhs_lt12 : solvableMaximalGrowthConst * (3 : ℝ) + 2 < 12 := by
    linarith [solvableMaximalGrowthConst_lt_thirteen_div_four]
  push_cast
  linarith

end SolvableMaximalGrowthBound

end Group

end
