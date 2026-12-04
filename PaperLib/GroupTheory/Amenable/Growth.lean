module

public import PaperLib.GroupTheory.Amenable.Elementary
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import Mathlib.Analysis.Subadditive

import TauCeti.GroupTheory.Amenable.FreeGroup

/-!
# Word-Ball Growth, Subexponential Growth Amenability, and Baumslag–Solitar Separation

Combinatorial word-ball growth (`Group.wordBall`, `Group.wordGrowth`), Fekete exponential growth
rate (`Group.growthRate`), subexponential word growth (`Group.HasSubexponentialGrowth`), the
Adel'son-Vel'skii–Shreider amenability theorem, and the exponential-growth separation on the
metabelian Baumslag–Solitar group `BaumslagSolitarOne 2` ($\mathrm{BS}(1, 2) \cong
\mathbb{Z}[1/2] \rtimes_2 \mathbb{Z}$).

We connect `Finset` word balls over finite subsets $S \subseteq G$ to `Group.symmUnit` and
`Group.wordLength` from `PaperLib.GroupTheory.GeometricGroupTheory.WordMetric`, establish
submultiplicativity and Fekete's limit $\lim_{n \to \infty} \gamma_S(n)^{1/n} = \omega(S)$ via
`Submultiplicative.tendsto_lim`, prove generator invariance of subexponential growth $\omega(S) = 1$
together with permanence under group isomorphisms, surjective homomorphisms, quotients, finite
groups, and finitely generated commutative groups, prove the Adel'son-Vel'skii–Shreider theorem
that subexponential word growth implies `TauCeti.HasFoelnerSets` and `TauCeti.Amenable` in every
topological group topology, and reuse `BaumslagSolitarOne 2` from
`PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar` and
`Group.IsElementaryAmenable` from `PaperLib.GroupTheory.Amenable.Elementary` to prove
$\gamma_{\{a, t\}}(2 m) \ge 2^m$ and $\omega(\{a, t\}) \ge \sqrt{2} > 1$, strictly separating
subexponential word growth from solvability, elementary amenability, and amenability.

## Main declarations

* `Group.symmUnitFinset`, `Group.symmUnitFinset_def`, `Group.coe_symmUnitFinset`,
  `Group.mem_symmUnitFinset_iff`, `Group.wordBall`, `Group.wordBall_def`, `Group.wordBall_zero`,
  `Group.coe_wordBall`, `Group.mem_wordBall_iff`, `Group.wordBall_mono`, `Group.wordBall_add`,
  `Group.wordGrowth`, `Group.wordGrowth_def`, `Group.card_wordBall`, `Group.wordGrowth_zero`,
  `Group.one_le_wordGrowth`, `Group.wordGrowth_pos`, `Group.wordGrowth_mono`,
  `Group.wordGrowth_add_le`, `Group.submultiplicative_wordGrowth`.
* `Group.growthRate`, `Group.growthRate_def`, `Group.growthRate_eq_submultiplicative_lim`,
  `Group.growthRate_le_rpow`, `Group.one_le_growthRate`, `Group.growthRate_le_wordGrowth_one`,
  `Group.tendsto_wordGrowth_rpow_inv`, `Group.wordGrowth_le_of_subset_symmUnit_pow`,
  `Group.growthRate_le_pow_of_subset_symmUnit_pow`,
  `Group.growthRate_eq_one_iff_of_closure_eq_top`.
* `Group.HasSubexponentialGrowth`, `Group.hasSubexponentialGrowth_iff`,
  `Group.hasSubexponentialGrowth_iff_exists`,
  `Group.growthRate_map_le`, `Group.HasSubexponentialGrowth.of_surjective`,
  `Group.instHasSubexponentialGrowthQuotient`, `Group.hasSubexponentialGrowth_congr`,
  `Group.instHasSubexponentialGrowthOfFinite`,
  `Group.instHasSubexponentialGrowthOfIsMulCommutativeOfFG`,
  `Group.HasSubexponentialGrowth.of_commGroup_fg`.
* `Group.HasSubexponentialGrowth.hasFoelnerSets`, `Group.HasSubexponentialGrowth.amenable`,
  `Group.not_hasSubexponentialGrowth_freeGroup`.
* `BaumslagSolitarOne.bs12GenFinset`, `BaumslagSolitarOne.bs12GenFinset_def`,
  `BaumslagSolitarOne.closure_bs12GenFinset_eq_top`,
  `BaumslagSolitarOne.isElementaryAmenable_two`, `BaumslagSolitarOne.hasFoelnerSets_two`,
  `BaumslagSolitarOne.amenable`, `BaumslagSolitarOne.two_pow_le_wordGrowth_bs12GenFinset_mul`,
  `BaumslagSolitarOne.sqrt_two_le_growthRate_bs12GenFinset`,
  `BaumslagSolitarOne.one_lt_growthRate_bs12GenFinset`,
  `BaumslagSolitarOne.not_hasSubexponentialGrowth_two`,
  `Group.exists_nontrivial_hasSubexponentialGrowth`,
  `Group.exists_fg_solvable_isElementaryAmenable_not_hasSubexponentialGrowth`.
-/

public section

open Filter
open scoped Pointwise symmDiff Topology

namespace Group

/-! ### Symmetrized Unit Generators, Word Balls, and Word-Growth Functions -/

section WordBallAndGrowth

variable {G : Type*} [Group G]

section DecidableWordBall

variable [DecidableEq G]

/-- Unital symmetrization $U_S = \{1\} \cup S \cup S^{-1}$ of a finite subset `S : Finset G`. -/
def symmUnitFinset (S : Finset G) : Finset G :=
  insert 1 (S ∪ S⁻¹)

/-- Definitional unfolding of `Group.symmUnitFinset`. -/
theorem symmUnitFinset_def (S : Finset G) : symmUnitFinset S = insert 1 (S ∪ S⁻¹) := by rfl

/-- The underlying set of `Group.symmUnitFinset S` is `Group.symmUnit (S : Set G)`. -/
@[simp, grind =] theorem coe_symmUnitFinset (S : Finset G) :
    ((symmUnitFinset S : Finset G) : Set G) = symmUnit (S : Set G) := by
  ext g
  simp only [symmUnitFinset_def, Finset.coe_insert, Finset.coe_union, Finset.coe_inv,
    Set.mem_insert_iff, Set.mem_union, Set.mem_inv, Finset.mem_coe, mem_symmUnit_iff]
  tauto

/-- Membership characterization for `Group.symmUnitFinset S`. -/
@[simp, grind =] theorem mem_symmUnitFinset_iff {S : Finset G} {g : G} :
    g ∈ symmUnitFinset S ↔ g ∈ S ∨ g⁻¹ ∈ S ∨ g = 1 := by
  rw [← Finset.mem_coe, coe_symmUnitFinset, mem_symmUnit_iff]
  simp only [Finset.mem_coe]

/-- The identity element `1` belongs to `Group.symmUnitFinset S`. -/
theorem one_mem_symmUnitFinset (S : Finset G) : (1 : G) ∈ symmUnitFinset S :=
  mem_symmUnitFinset_iff.mpr (Or.inr (Or.inr rfl))

/-- Every finite subset `S` is contained in `Group.symmUnitFinset S`. -/
theorem subset_symmUnitFinset (S : Finset G) : S ⊆ symmUnitFinset S := fun _ hg ↦
  mem_symmUnitFinset_iff.mpr (Or.inl hg)

/-- `Group.symmUnitFinset S` is closed under pointwise inversion. -/
@[simp] theorem inv_symmUnitFinset (S : Finset G) :
    (symmUnitFinset S)⁻¹ = symmUnitFinset S := by
  apply Finset.coe_injective
  rw [Finset.coe_inv, coe_symmUnitFinset, inv_symmUnit]

/-- Closed word ball $B_S(n) = U_S^n$ of radius `n : ℕ` over a finite subset `S : Finset G`. -/
def wordBall (S : Finset G) (n : ℕ) : Finset G :=
  symmUnitFinset S ^ n

/-- Definitional unfolding of `Group.wordBall`. -/
theorem wordBall_def (S : Finset G) (n : ℕ) : wordBall S n = symmUnitFinset S ^ n := by rfl

/-- The underlying set of `Group.wordBall S n` is `Group.symmUnit (S : Set G) ^ n`. -/
@[simp, grind =] theorem coe_wordBall (S : Finset G) (n : ℕ) :
    ((wordBall S n : Finset G) : Set G) = symmUnit (S : Set G) ^ n := by
  rw [wordBall_def, Finset.coe_pow, coe_symmUnitFinset]

/-- The radius-`0` word ball `Group.wordBall S 0` is the singleton `{1}`. -/
@[simp, grind =] theorem wordBall_zero (S : Finset G) :
    wordBall S 0 = {1} := by
  ext g
  simp [← Finset.mem_coe, coe_wordBall, pow_zero, Set.mem_one]

/-- The radius-`1` word ball `Group.wordBall S 1` equals `Group.symmUnitFinset S`. -/
@[simp, grind =] theorem wordBall_one (S : Finset G) :
    wordBall S 1 = symmUnitFinset S := by
  rw [wordBall_def, pow_one]

/-- Membership in `Group.wordBall S n` characterizes elements of `Subgroup.closure (S : Set G)` of
group word length at most `n` over `S`. -/
@[simp, grind =] theorem mem_wordBall_iff {S : Finset G} {n : ℕ} {g : G} :
    g ∈ wordBall S n ↔
      g ∈ Subgroup.closure (S : Set G) ∧ wordLength (S : Set G) g ≤ n := by
  rw [← Finset.mem_coe, coe_wordBall]
  exact ⟨fun hg ↦ ⟨mem_closure_iff_exists_mem_symmUnit_pow.mpr ⟨n, hg⟩,
      wordLength_le_of_mem_symmUnit_pow hg⟩,
    fun ⟨hcl, hlen⟩ ↦ mem_symmUnit_pow_of_wordLength_le hcl hlen⟩

/-- The identity element `1` belongs to every word ball `Group.wordBall S n`. -/
theorem one_mem_wordBall (S : Finset G) (n : ℕ) : (1 : G) ∈ wordBall S n :=
  mem_wordBall_iff.mpr ⟨Subgroup.one_mem _, by simp⟩

/-- Every word ball `Group.wordBall S n` is nonempty. -/
theorem wordBall_nonempty (S : Finset G) (n : ℕ) : (wordBall S n).Nonempty :=
  ⟨1, one_mem_wordBall S n⟩

/-- Word balls over `S` form an increasing filtration for `m ≤ n`. -/
theorem wordBall_mono {S : Finset G} {m n : ℕ} (hmn : m ≤ n) :
    wordBall S m ⊆ wordBall S n := by
  rw [← Finset.coe_subset, coe_wordBall, coe_wordBall]
  exact symmUnit_pow_mono hmn

/-- Pointwise multiplication law $B_S(m + n) = B_S(m) \cdot B_S(n)$ for word balls. -/
theorem wordBall_add (S : Finset G) (m n : ℕ) :
    wordBall S (m + n) = wordBall S m * wordBall S n := by
  rw [wordBall_def, wordBall_def, wordBall_def, pow_add]

end DecidableWordBall

/-- The word-growth function $\gamma_S(n) = \lvert B_S(n) \rvert \in \mathbb{N}$ of `G` with respect
to a finite subset `S : Finset G`, defined without `[DecidableEq G]` as
`Nat.card ↥(symmUnit (S : Set G) ^ n)`. -/
noncomputable def wordGrowth (S : Finset G) (n : ℕ) : ℕ :=
  Nat.card ↥(symmUnit (S : Set G) ^ n)

/-- Definitional unfolding of `Group.wordGrowth`. -/
theorem wordGrowth_def (S : Finset G) (n : ℕ) :
    wordGrowth S n = Nat.card ↥(symmUnit (S : Set G) ^ n) := by rfl

/-- The cardinality of `Group.wordBall S n` equals `Group.wordGrowth S n`. -/
@[simp, grind =] theorem card_wordBall [DecidableEq G] (S : Finset G) (n : ℕ) :
    (wordBall S n).card = wordGrowth S n := by
  rw [wordGrowth_def, ← coe_wordBall, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- At radius `0`, $\gamma_S(0) = 1$. -/
@[simp, grind =] theorem wordGrowth_zero (S : Finset G) : wordGrowth S 0 = 1 := by
  classical
  rw [← card_wordBall, wordBall_zero, Finset.card_singleton]

/-- Every word ball contains `1`, so $1 \le \gamma_S(n)$ for all `n : ℕ`. -/
theorem one_le_wordGrowth (S : Finset G) (n : ℕ) : 1 ≤ wordGrowth S n := by
  classical
  rw [← card_wordBall]
  exact Finset.card_pos.mpr (wordBall_nonempty S n)

/-- Strict positivity $0 < \gamma_S(n)$ of the word-growth function for all `n : ℕ`. -/
theorem wordGrowth_pos (S : Finset G) (n : ℕ) : 0 < wordGrowth S n :=
  one_le_wordGrowth S n

/-- Monotonicity of the word-growth function: `m ≤ n → wordGrowth S m ≤ wordGrowth S n`. -/
theorem wordGrowth_mono {S : Finset G} {m n : ℕ} (hmn : m ≤ n) :
    wordGrowth S m ≤ wordGrowth S n := by
  classical
  rw [← card_wordBall, ← card_wordBall]
  exact Finset.card_le_card (wordBall_mono hmn)

/-- Submultiplicativity of the word-growth function:
$\gamma_S(m + n) \le \gamma_S(m)\,\gamma_S(n)$ for all `m, n : ℕ`. -/
theorem wordGrowth_add_le (S : Finset G) (m n : ℕ) :
    wordGrowth S (m + n) ≤ wordGrowth S m * wordGrowth S n := by
  classical
  rw [← card_wordBall, ← card_wordBall, ← card_wordBall, wordBall_add]
  exact Finset.card_mul_le

/-- The real-valued word-growth sequence `n ↦ (wordGrowth S n : ℝ)` is `Submultiplicative`. -/
theorem submultiplicative_wordGrowth (S : Finset G) :
    Submultiplicative (fun n : ℕ ↦ (wordGrowth S n : ℝ)) := by
  intro m n
  dsimp only
  exact_mod_cast wordGrowth_add_le S m n

end WordBallAndGrowth

/-! ### Exponential Growth Rate, Fekete's Limit, and Generator Invariance -/

section GrowthRateAndFekete

variable {G : Type*} [Group G]

/-- The exponential growth rate $\omega(S) = \inf_{n \ge 1} \gamma_S(n)^{1/n} \in \mathbb{R}$ of a
group `G` with respect to a finite subset `S : Finset G`. -/
noncomputable def growthRate (S : Finset G) : ℝ :=
  sInf ((fun n : ℕ ↦ (wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1)

/-- Definitional unfolding of `Group.growthRate`. -/
theorem growthRate_def (S : Finset G) :
    growthRate S =
      sInf ((fun n : ℕ ↦ (wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹) '' Set.Ici 1) := by
  rfl

/-- `Group.growthRate S` coincides with `Submultiplicative.lim` applied to
`Group.submultiplicative_wordGrowth S`. -/
theorem growthRate_eq_submultiplicative_lim (S : Finset G) :
    growthRate S = (submultiplicative_wordGrowth S).lim := by rfl

/-- For every `n ≠ 0`, $\omega(S) \le \gamma_S(n)^{1/n}$. -/
theorem growthRate_le_rpow (S : Finset G) {n : ℕ} (hn : n ≠ 0) :
    growthRate S ≤ (wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹ :=
  (submultiplicative_wordGrowth S).lim_le_rpow (fun _ ↦ Nat.cast_nonneg _) hn

/-- Lower bound $1 \le \omega(S)$ for every finite subset `S : Finset G`. -/
theorem one_le_growthRate (S : Finset G) : 1 ≤ growthRate S := by
  rw [growthRate_def]
  refine le_csInf ⟨(wordGrowth S 1 : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  have hn_pos : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have h1 : (1 : ℝ) ≤ wordGrowth S n := by exact_mod_cast one_le_wordGrowth S n
  exact Real.one_le_rpow h1 hn_pos

/-- Upper bound $\omega(S) \le \gamma_S(1)$ for every finite subset `S : Finset G`. -/
theorem growthRate_le_wordGrowth_one (S : Finset G) :
    growthRate S ≤ wordGrowth S 1 := by
  simpa using growthRate_le_rpow S one_ne_zero

/-- **Fekete's limit for word growth**: $\lim_{n \to \infty} \gamma_S(n)^{1/n} = \omega(S)$. -/
theorem tendsto_wordGrowth_rpow_inv (S : Finset G) :
    Tendsto (fun n : ℕ ↦ (wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (growthRate S)) :=
  (submultiplicative_wordGrowth S).tendsto_lim (fun _ ↦ Nat.cast_nonneg _)

/-- If $S' \subseteq \widetilde{S}^k$, then $\gamma_{S'}(n) \le \gamma_S(k n)$ for all `n : ℕ`. -/
theorem wordGrowth_le_of_subset_symmUnit_pow {S S' : Finset G} {k : ℕ}
    (hsub : (S' : Set G) ⊆ symmUnit (S : Set G) ^ k) (n : ℕ) :
    wordGrowth S' n ≤ wordGrowth S (k * n) := by
  classical
  rw [← card_wordBall, ← card_wordBall]
  refine Finset.card_le_card ?_
  rw [← Finset.coe_subset, coe_wordBall, coe_wordBall, pow_mul]
  refine Set.pow_subset_pow_left fun g hg ↦ ?_
  rcases mem_symmUnit_iff.mp hg with hS' | hinv | rfl
  · exact hsub hS'
  · have hmem : g⁻¹ ∈ symmUnit (S : Set G) ^ k := hsub hinv
    have hcl : g ∈ Subgroup.closure (S : Set G) :=
      inv_mem_iff.mp (mem_closure_iff_exists_mem_symmUnit_pow.mpr ⟨k, hmem⟩)
    exact mem_symmUnit_pow_of_wordLength_le hcl
      ((wordLength_inv (S : Set G) g).symm ▸ wordLength_le_of_mem_symmUnit_pow hmem)
  · exact symmUnit_pow_mono (Nat.zero_le k) (by simp)

/-- Quantitative change-of-generators bound: if $S' \subseteq B_S(k)$ with `1 ≤ k`, then
$\omega(S') \le \omega(S)^k$. -/
theorem growthRate_le_pow_of_subset_symmUnit_pow {S S' : Finset G} {k : ℕ}
    (hk : 1 ≤ k) (hsub : (S' : Set G) ⊆ symmUnit (S : Set G) ^ k) :
    growthRate S' ≤ growthRate S ^ k := by
  have hk_pos : 0 < k := hk
  have hmul_tend : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_left k hab)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hk_pos⟩
  have hsubseq :
      Tendsto (fun n : ℕ ↦ ((wordGrowth S (k * n) : ℝ) ^ ((k * n : ℕ) : ℝ)⁻¹) ^ k)
        atTop (𝓝 (growthRate S ^ k)) :=
    ((tendsto_wordGrowth_rpow_inv S).comp hmul_tend).pow k
  refine le_of_tendsto_of_tendsto (tendsto_wordGrowth_rpow_inv S') hsubseq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hk_real : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hle_growth : (wordGrowth S' n : ℝ) ≤ wordGrowth S (k * n) := by
    exact_mod_cast wordGrowth_le_of_subset_symmUnit_pow hsub n
  calc
    (wordGrowth S' n : ℝ) ^ (n : ℝ)⁻¹ ≤ (wordGrowth S (k * n) : ℝ) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hle_growth (inv_nonneg.mpr hn_pos.le)
    _ = ((wordGrowth S (k * n) : ℝ) ^ ((k * n : ℕ) : ℝ)⁻¹) ^ k := by
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul, mul_inv,
        mul_comm (k : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hk_real.ne', mul_one]

/-- **Generator invariance of subexponential growth**: for any two finite generating subsets
`S, S' : Finset G`, $\omega(S) = 1 \iff \omega(S') = 1$. -/
theorem growthRate_eq_one_iff_of_closure_eq_top {S S' : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hS' : Subgroup.closure (S' : Set G) = ⊤) :
    growthRate S = 1 ↔ growthRate S' = 1 := by
  suffices ∀ {A B : Finset G}, Subgroup.closure (A : Set G) = ⊤ →
      growthRate A = 1 → growthRate B = 1 from ⟨this hS, this hS'⟩
  intro A B hA hrate
  let k : ℕ := max (B.sup (wordLength (A : Set G))) 1
  have hk : 1 ≤ k := le_max_right _ _
  have hsub : (B : Set G) ⊆ symmUnit (A : Set G) ^ k := fun b hb ↦
    mem_symmUnit_pow_of_wordLength_le (hA ▸ Subgroup.mem_top b)
      ((Finset.le_sup (f := wordLength (A : Set G)) (Finset.mem_coe.mp hb)).trans
        (le_max_left _ _))
  have hle := growthRate_le_pow_of_subset_symmUnit_pow hk hsub
  rw [hrate, one_pow] at hle
  exact le_antisymm hle (one_le_growthRate B)

end GrowthRateAndFekete

/-! ### Subexponential Word Growth and Permanence Properties -/

section SubexponentialGrowth

/-- A group `G` has **subexponential word growth** if `G` is finitely generated and every finite
generating set `S : Finset G` has exponential growth rate $\omega(S) = 1$. -/
class HasSubexponentialGrowth (G : Type*) [Group G] : Prop extends Group.FG G where
  /-- Every finite generating set of `G` has exponential growth rate equal to `1`. -/
  growthRate_eq_one : ∀ {S : Finset G}, Subgroup.closure (S : Set G) = ⊤ → growthRate S = 1

/-- A group `G` has subexponential word growth if and only if it is finitely generated and every
finite generating set has exponential growth rate equal to `1`. -/
@[simp, grind =] theorem hasSubexponentialGrowth_iff {G : Type*} [Group G] :
    HasSubexponentialGrowth G ↔
      Group.FG G ∧ ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ → growthRate S = 1 :=
  ⟨fun h ↦ ⟨h.toIsMulFG, fun _ hS ↦ h.growthRate_eq_one hS⟩,
    fun ⟨hFG, h⟩ ↦ @HasSubexponentialGrowth.mk G _ hFG fun {_} hS ↦ h _ hS⟩

/-- By generator invariance, `G` has subexponential word growth if and only if `G` admits at least
one finite generating set `S : Finset G` with $\omega(S) = 1$. -/
theorem hasSubexponentialGrowth_iff_exists {G : Type*} [Group G] :
    HasSubexponentialGrowth G ↔
      ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ growthRate S = 1 := by
  rw [hasSubexponentialGrowth_iff]
  refine ⟨fun ⟨hFG, hall⟩ ↦ ?_, fun ⟨S, hS, hrate⟩ ↦ ?_⟩
  · obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
    exact ⟨S, hS, hall S hS⟩
  · refine ⟨Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩, fun S' hS' ↦ ?_⟩
    exact (growthRate_eq_one_iff_of_closure_eq_top hS hS').mp hrate

private lemma image_symmUnit_pow {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (S : Set G) (n : ℕ) : f '' (symmUnit S ^ n) = symmUnit (f '' S) ^ n := by
  rw [Set.image_pow]
  congr 1
  simp only [symmUnit_def, Set.image_union, Set.image_inv, Set.image_singleton, map_one]

/-- Homomorphisms contract word growth: for `f : G →* Q` and `S : Finset G`,
`wordGrowth (S.image f) n ≤ wordGrowth S n` for all `n : ℕ`. -/
theorem wordGrowth_image_le {G Q : Type*} [Group G] [Group Q] [DecidableEq Q]
    (f : G →* Q) (S : Finset G) (n : ℕ) :
    wordGrowth (S.image f) n ≤ wordGrowth S n := by
  classical
  rw [← card_wordBall, ← card_wordBall]
  have himg : wordBall (S.image f) n = (wordBall S n).image f := by
    apply Finset.coe_injective
    rw [coe_wordBall, Finset.coe_image, Finset.coe_image, coe_wordBall, image_symmUnit_pow]
  rw [himg]
  exact Finset.card_image_le

/-- Homomorphisms contract exponential growth rates: $\omega(f(S)) \le \omega(S)$. -/
theorem growthRate_map_le {G Q : Type*} [Group G] [Group Q] [DecidableEq Q]
    (f : G →* Q) (S : Finset G) :
    growthRate (S.image f) ≤ growthRate S := by
  refine le_of_tendsto_of_tendsto (tendsto_wordGrowth_rpow_inv (S.image f))
    (tendsto_wordGrowth_rpow_inv S) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast wordGrowth_image_le f S n)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Surjective homomorphic images of groups of subexponential word growth have subexponential word
growth. -/
theorem HasSubexponentialGrowth.of_surjective {G Q : Type*} [Group G] [Group Q]
    [HasSubexponentialGrowth G] (f : G →* Q) (hf : Function.Surjective f) :
    HasSubexponentialGrowth Q := by
  classical
  obtain ⟨S, hS, hrate⟩ := hasSubexponentialGrowth_iff_exists.mp ‹HasSubexponentialGrowth G›
  refine hasSubexponentialGrowth_iff_exists.mpr ⟨S.image f, ?_, ?_⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective f hf]
  · refine le_antisymm ?_ (one_le_growthRate _)
    exact (growthRate_map_le f S).trans_eq hrate

/-- Quotients of groups of subexponential word growth by normal subgroups have subexponential word
growth. -/
instance instHasSubexponentialGrowthQuotient {G : Type*} [Group G] [HasSubexponentialGrowth G]
    (N : Subgroup G) [N.Normal] : HasSubexponentialGrowth (G ⧸ N) :=
  HasSubexponentialGrowth.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Subexponential word growth is invariant under multiplicative group isomorphism. -/
theorem hasSubexponentialGrowth_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    HasSubexponentialGrowth G ↔ HasSubexponentialGrowth H :=
  ⟨fun _ ↦ HasSubexponentialGrowth.of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ HasSubexponentialGrowth.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Every finite group has subexponential word growth. -/
instance (priority := 100) instHasSubexponentialGrowthOfFinite {G : Type*} [Group G] [Finite G] :
    HasSubexponentialGrowth G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine hasSubexponentialGrowth_iff_exists.mpr ⟨Finset.univ, by simp, ?_⟩
  refine le_antisymm ?_ (one_le_growthRate _)
  have hcard_pos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have htend_const :
      Tendsto (fun n : ℕ ↦ (Fintype.card G : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuous_const_rpow hcard_pos.ne').continuousAt.tendsto.comp h1
  refine le_of_tendsto_of_tendsto (tendsto_wordGrowth_rpow_inv Finset.univ) htend_const ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hle : wordGrowth (Finset.univ : Finset G) n ≤ Fintype.card G := by
    rw [← card_wordBall]
    exact Finset.card_le_univ _
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

private lemma tendsto_poly_box_rpow_inv (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (((2 * n + 1) ^ d : ℕ) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / ((1 / 3 : ℝ) * x)) atTop (𝓝 0) := by
    simpa only [pow_one, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 / 3) 0 1 (by norm_num)
  have haff : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
  have hlog_nat :
      Tendsto (fun n : ℕ ↦ Real.log (2 * (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (Nat.cast_nonneg n)) ?_
      (hlog.comp haff)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) (by linarith)
  have hexp :
      Tendsto (fun n : ℕ ↦ Real.exp ((d : ℝ) * (Real.log (2 * (n : ℝ) + 1) / (n : ℝ))))
        atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp (hlog_nat.const_mul (d : ℝ))
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  have hpos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Real.rpow_def_of_pos (pow_pos hpos d), Real.log_pow]
  ring_nf

private lemma hasSubexponentialGrowth_fin_multiplicative_int (d : ℕ) :
    HasSubexponentialGrowth (Fin d → Multiplicative ℤ) := by
  classical
  let S : Finset (Fin d → Multiplicative ℤ) :=
    Finset.univ.image (fun i : Fin d ↦ Pi.mulSingle i (Multiplicative.ofAdd 1))
  have hS : Subgroup.closure (S : Set (Fin d → Multiplicative ℤ)) = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ ?_
    have hv : v = ∏ i : Fin d, (Pi.mulSingle i (Multiplicative.ofAdd 1)) ^
        Multiplicative.toAdd (v i) := by
      ext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp [Pi.mulSingle_eq_same, ← ofAdd_zsmul]
      · intro i _ hij
        simp [Pi.mulSingle_eq_of_ne hij.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hv]
    exact Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _
      (Subgroup.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) _
  have hU : symmUnit (S : Set (Fin d → Multiplicative ℤ)) ⊆
      {u | ∀ i, Multiplicative.toAdd (u i) ∈ Set.Icc (-1 : ℤ) 1} := by
    intro u hu i
    rcases mem_symmUnit_iff.mp hu with hmem | hinv | rfl
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.mulSingle_eq_of_ne hij]
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hinv)
      have hu' : u = (Pi.mulSingle j (Multiplicative.ofAdd 1))⁻¹ := inv_eq_iff_eq_inv.mp hj.symm
      subst hu'
      by_cases hij : i = j
      · subst hij; simp
      · simp [Pi.mulSingle_eq_of_ne hij]
    · simp
  have hpow : ∀ n : ℕ, symmUnit (S : Set (Fin d → Multiplicative ℤ)) ^ n ⊆
      {u | ∀ i, Multiplicative.toAdd (u i) ∈ Set.Icc (-(n : ℤ)) (n : ℤ)} := by
    intro n
    induction n with
    | zero =>
      intro u hu i
      rw [pow_zero, Set.mem_one] at hu
      subst hu; simp
    | succ n ih =>
      rw [pow_succ]
      rintro _ ⟨x, hx, y, hy, rfl⟩ i
      obtain ⟨hx1, hx2⟩ := ih hx i
      obtain ⟨hy1, hy2⟩ := hU hy i
      simp only [Pi.mul_apply, toAdd_mul, Set.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
  have hgrowth : ∀ n : ℕ, wordGrowth S n ≤ (2 * n + 1) ^ d := by
    intro n
    let box : Finset (Fin d → Multiplicative ℤ) :=
      Fintype.piFinset (fun _ : Fin d ↦ (Finset.Icc (-(n : ℤ)) (n : ℤ)).map
        Multiplicative.ofAdd.toEmbedding)
    have hsub_box : wordBall S n ⊆ box := by
      intro u hu
      have hub := hpow n (by rwa [← coe_wordBall, Finset.mem_coe])
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_map]
      exact ⟨Multiplicative.toAdd (u i), Finset.mem_Icc.mpr (hub i), ofAdd_toAdd (u i)⟩
    have hbox_card : box.card = (2 * n + 1) ^ d := by
      simp only [box, Fintype.card_piFinset, Finset.card_map, Int.card_Icc, Finset.prod_const,
        Finset.card_fin]
      congr 1
      omega
    rw [← card_wordBall, ← hbox_card]
    exact Finset.card_le_card hsub_box
  refine hasSubexponentialGrowth_iff_exists.mpr ⟨S, hS, le_antisymm ?_ (one_le_growthRate S)⟩
  refine le_of_tendsto_of_tendsto (tendsto_wordGrowth_rpow_inv S) (tendsto_poly_box_rpow_inv d) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgrowth n)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Every finitely generated commutative group has subexponential word growth. -/
instance (priority := 100) instHasSubexponentialGrowthOfIsMulCommutativeOfFG {G : Type*}
    [Group G] [IsMulCommutative G] [hFG : Group.FG G] : HasSubexponentialGrowth G := by
  classical
  obtain ⟨_, S, -, hS⟩ := Group.fg_iff'.mp hFG
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  let e : Fin S.card ≃ S := S.equivFin.symm
  let f : (Fin S.card → Multiplicative ℤ) →* G :=
    { toFun := fun v ↦ ∏ i : Fin S.card, ((e i : G) ^ Multiplicative.toAdd (v i))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp only [Pi.mul_apply, toAdd_mul, zpow_add]
        exact Finset.prod_mul_distrib }
  have hf : Function.Surjective f := fun g ↦ by
    have hmem : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun x _ ↦ ∃ v, f v = x) ?_ ?_ ?_ ?_ hmem
    · intro x hx
      let i : Fin S.card := e.symm ⟨x, hx⟩
      refine ⟨Pi.mulSingle i (Multiplicative.ofAdd 1), ?_⟩
      simp only [f, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Finset.prod_eq_single i]
      · simp [i]
      · intro j _ hji
        simp [Pi.mulSingle_eq_of_ne hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · exact ⟨1, map_one f⟩
    · rintro x y _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, map_mul f u v⟩
    · rintro x _ ⟨u, rfl⟩
      exact ⟨u⁻¹, map_inv f u⟩
  have := hasSubexponentialGrowth_fin_multiplicative_int S.card
  exact HasSubexponentialGrowth.of_surjective f hf

/-- Every finitely generated `CommGroup` has subexponential word growth. -/
theorem HasSubexponentialGrowth.of_commGroup_fg {G : Type*} [CommGroup G] [Group.FG G] :
    HasSubexponentialGrowth G :=
  inferInstance

end SubexponentialGrowth

/-! ### Adel'son-Vel'skii–Shreider Theorem -/

section AdelsonVelskiiShreider

/-- **Adel'son-Vel'skii–Shreider Theorem**: every group of subexponential word growth admits
counting-measure Følner sets (`TauCeti.HasFoelnerSets G`). -/
theorem HasSubexponentialGrowth.hasFoelnerSets {G : Type*} [Group G] [HasSubexponentialGrowth G] :
    TauCeti.HasFoelnerSets G := by
  classical
  obtain ⟨S, hS, hrate⟩ := hasSubexponentialGrowth_iff_exists.mp ‹HasSubexponentialGrowth G›
  have htend : Tendsto (fun n : ℕ ↦ (wordGrowth S n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) :=
    hrate ▸ tendsto_wordGrowth_rpow_inv S
  rw [TauCeti.hasFoelnerSets_iff]
  intro K ε hε
  let r : ℕ := max (K.sup (wordLength (S : Set G))) 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_sub : K ⊆ wordBall S r := fun g hg ↦
    mem_wordBall_iff.mpr ⟨hS ▸ Subgroup.mem_top g,
      (Finset.le_sup (f := wordLength (S : Set G)) hg).trans (le_max_left _ _)⟩
  have hexists_n :
      ∃ n : ℕ, (wordGrowth S (n + r) : ℝ) < (1 + ε / 2) * (wordGrowth S n : ℝ) := by
    by_contra! hge
    have hind : ∀ m : ℕ, (1 + ε / 2) ^ m ≤ (wordGrowth S (m * r) : ℝ) := by
      intro m
      induction m with
      | zero => simp [pow_zero]
      | succ m ih =>
        calc
          (1 + ε / 2) ^ (m + 1) = (1 + ε / 2) * (1 + ε / 2) ^ m := pow_succ' _ _
          _ ≤ (1 + ε / 2) * (wordGrowth S (m * r) : ℝ) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ (wordGrowth S (m * r + r) : ℝ) := hge (m * r)
          _ = (wordGrowth S ((m + 1) * r) : ℝ) := by rw [Nat.succ_mul]
    have hgt1 : 1 < (1 + ε / 2) ^ (r : ℝ)⁻¹ :=
      Real.one_lt_rpow (by linarith) (inv_pos.mpr (by exact_mod_cast hr_pos))
    have hmul_tend : Tendsto (fun m : ℕ ↦ m * r) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.mul_le_mul_right r hab)
        fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hr_pos⟩
    have hsubseq :
        Tendsto (fun m : ℕ ↦ (wordGrowth S (m * r) : ℝ) ^ ((m * r : ℕ) : ℝ)⁻¹)
          atTop (𝓝 1) :=
      htend.comp hmul_tend
    obtain ⟨m, hm1, hlt⟩ := ((eventually_ge_atTop 1).and
      (hsubseq.eventually (gt_mem_nhds hgt1))).exists
    have hm_pos : 0 < m := hm1
    have hmr_pos : (0 : ℝ) < (m * r : ℕ) := by exact_mod_cast Nat.mul_pos hm_pos hr_pos
    have hle_rpow : (1 + ε / 2) ^ (r : ℝ)⁻¹ ≤
        (wordGrowth S (m * r) : ℝ) ^ ((m * r : ℕ) : ℝ)⁻¹ := by
      calc
        (1 + ε / 2) ^ (r : ℝ)⁻¹ = ((1 + ε / 2) ^ m) ^ ((m * r : ℕ) : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Nat.cast_mul, mul_inv,
            ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hm_pos.ne'), one_mul]
        _ ≤ (wordGrowth S (m * r) : ℝ) ^ ((m * r : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) (hind m) (inv_nonneg.mpr hmr_pos.le)
    linarith
  obtain ⟨n, hn⟩ := hexists_n
  let F : Finset G := wordBall S n
  refine ⟨F, wordBall_nonempty S n, fun g hg ↦ ?_⟩
  have hgB : g ∈ wordBall S r := hK_sub hg
  have hF_sub : F ⊆ wordBall S (n + r) := wordBall_mono (Nat.le_add_right n r)
  have hgF_sub : g • F ⊆ wordBall S (n + r) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.mp hy
    rw [smul_eq_mul, add_comm, wordBall_add]
    exact Finset.mul_mem_mul hgB hx
  have hunion_sub : g • F ∪ F ⊆ wordBall S (n + r) := Finset.union_subset hgF_sub hF_sub
  have hcard_sdiff : ((g • F \ F).card : ℝ) + wordGrowth S n ≤ wordGrowth S (n + r) := by
    have hle_nat : (g • F \ F).card + wordGrowth S n ≤ wordGrowth S (n + r) := by
      simpa only [F, card_wordBall] using
        (Finset.card_sdiff_add_card (g • F) F).trans_le (Finset.card_le_card hunion_sub)
    exact_mod_cast hle_nat
  have hsd : (((g • F) ∆ F).card : ℝ) = 2 * (g • F \ F).card := by
    exact_mod_cast Finset.card_smul_finset_symmDiff g F
  have hF_card : (F.card : ℝ) = wordGrowth S n := by exact_mod_cast card_wordBall S n
  rw [hsd, hF_card]
  linarith

/-- **Adel'son-Vel'skii–Shreider Topological Amenability**: every group of subexponential word
growth is amenable (`TauCeti.Amenable G`) under every topological group topology. -/
theorem HasSubexponentialGrowth.amenable {G : Type*} [Group G] [HasSubexponentialGrowth G]
    [TopologicalSpace G] [IsTopologicalGroup G] : TauCeti.Amenable G :=
  TauCeti.Amenable.of_hasFoelnerSets HasSubexponentialGrowth.hasFoelnerSets

/-- For any nontrivial alphabet `α`, the free group `FreeGroup α` does not have subexponential
word growth. -/
theorem not_hasSubexponentialGrowth_freeGroup {α : Type*} [Nontrivial α] :
    ¬ HasSubexponentialGrowth (FreeGroup α) := fun h ↦ by
  let : TopologicalSpace (FreeGroup α) := ⊥
  have : DiscreteTopology (FreeGroup α) := discreteTopology_bot _
  exact TauCeti.not_amenable_freeGroup (@HasSubexponentialGrowth.amenable (FreeGroup α) _ h _ _)

end AdelsonVelskiiShreider

end Group

/-! ### Baumslag–Solitar $\mathrm{BS}(1, 2)$ Exponential-Growth Separation -/

namespace BaumslagSolitarOne

/-- Standard two-element generating finset $\{a, t\}$ (`a = (1, 0)`, `t = b 2 = (0, 1)`) of
`BaumslagSolitarOne 2` ($\mathrm{BS}(1, 2) \cong \mathbb{Z}[1/2] \rtimes_2 \mathbb{Z}$). -/
noncomputable def bs12GenFinset : Finset (BaumslagSolitarOne 2) :=
  (({a 2, b 2} : Set (BaumslagSolitarOne 2)).toFinite).toFinset

/-- Definitional unfolding of `BaumslagSolitarOne.bs12GenFinset` via its underlying set. -/
@[simp, grind =] theorem coe_bs12GenFinset :
    (bs12GenFinset : Set (BaumslagSolitarOne 2)) = {a 2, b 2} := by
  rw [bs12GenFinset, Set.Finite.coe_toFinset]

/-- Explicit characterization of `BaumslagSolitarOne.bs12GenFinset` under `[DecidableEq]`. -/
theorem bs12GenFinset_def [DecidableEq (BaumslagSolitarOne 2)] :
    bs12GenFinset = {a 2, b 2} := by
  apply Finset.coe_injective
  simp

/-- Membership characterization for `BaumslagSolitarOne.bs12GenFinset`. -/
@[simp, grind =] theorem mem_bs12GenFinset_iff {g : BaumslagSolitarOne 2} :
    g ∈ bs12GenFinset ↔ g = a 2 ∨ g = b 2 := by
  rw [← Finset.mem_coe, coe_bs12GenFinset, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The two-element finset `{a 2, b 2}` generates `BaumslagSolitarOne 2`. -/
theorem closure_bs12GenFinset_eq_top :
    Subgroup.closure (bs12GenFinset : Set (BaumslagSolitarOne 2)) = ⊤ := by
  rw [coe_bs12GenFinset, eq_top_iff]
  intro g _
  have ha : a 2 ∈ Subgroup.closure ({a 2, b 2} : Set (BaumslagSolitarOne 2)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : b 2 ∈ Subgroup.closure ({a 2, b 2} : Set (BaumslagSolitarOne 2)) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  refine mul_mem ?_ ?_
  · let u : Localization.Away (2 : ℤ) := Multiplicative.toAdd g.left
    obtain ⟨r, m, hrm⟩ := IsLocalization.Away.surj (2 : ℤ) u
    have hrm' : u * ((scaleUnit 2 ^ (r : ℤ) : (Localization.Away (2 : ℤ))ˣ) :
        Localization.Away (2 : ℤ)) = (m : Localization.Away (2 : ℤ)) := by
      simpa [zpow_natCast] using hrm
    have hu : u = (((scaleUnit 2 ^ (-(r : ℤ)) : (Localization.Away (2 : ℤ))ˣ) :
        Localization.Away (2 : ℤ)) * (m : Localization.Away (2 : ℤ))) := by
      have hunit : ((scaleUnit 2 ^ (r : ℤ) * scaleUnit 2 ^ (-(r : ℤ)) :
          (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ)) = 1 := by
        rw [← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      calc
        u = u * ((scaleUnit 2 ^ (r : ℤ) * scaleUnit 2 ^ (-(r : ℤ)) :
              (Localization.Away (2 : ℤ))ˣ) : Localization.Away (2 : ℤ)) := by
          rw [hunit, mul_one]
        _ = (((scaleUnit 2 ^ (-(r : ℤ)) : (Localization.Away (2 : ℤ))ˣ) :
              Localization.Away (2 : ℤ)) * (m : Localization.Away (2 : ℤ))) := by
          rw [Units.val_mul, ← mul_assoc, hrm', mul_comm]
    have hg : g.left = Multiplicative.ofAdd u := rfl
    rw [hg, hu, ← conj_b_zpow_inl, ← a_zpow]
    exact mul_mem (mul_mem (zpow_mem hb _) (zpow_mem ha m)) (inv_mem (zpow_mem hb _))
  · rw [show SemidirectProduct.inr g.right = (b 2) ^ (Multiplicative.toAdd g.right) by
      rw [b_zpow, ofAdd_toAdd]]
    exact zpow_mem hb _

/-- `BaumslagSolitarOne 2` is metabelian, hence elementary amenable
(`Group.IsElementaryAmenable`). -/
theorem isElementaryAmenable_two : Group.IsElementaryAmenable (BaumslagSolitarOne 2) :=
  Group.IsElementaryAmenable.of_isSolvable

/-- `BaumslagSolitarOne 2` admits counting-measure Følner sets. -/
theorem hasFoelnerSets_two : TauCeti.HasFoelnerSets (BaumslagSolitarOne 2) :=
  isElementaryAmenable_two.hasFoelnerSets

/-- Every `BaumslagSolitarOne k` is amenable under every topological group topology. -/
theorem amenable {k : ℕ} [TopologicalSpace (BaumslagSolitarOne k)]
    [IsTopologicalGroup (BaumslagSolitarOne k)] :
    TauCeti.Amenable (BaumslagSolitarOne k) :=
  (Group.IsElementaryAmenable.of_isSolvable (G := BaumslagSolitarOne k)).amenable

private noncomputable def bs12BinaryWord : ∀ m : ℕ, (Fin m → Bool) → BaumslagSolitarOne 2
  | 0, _ => 1
  | m + 1, ε =>
      bs12BinaryWord m (fun j ↦ ε j.castSucc) * ((a 2) ^ (ε (Fin.last m)).toNat * b 2)

private lemma bs12BinaryWord_eq_mk (m : ℕ) (ε : Fin m → Bool) :
    bs12BinaryWord m ε =
      SemidirectProduct.mk
        (Multiplicative.ofAdd
          ((∑ j : Fin m, (ε j).toNat * 2 ^ (j : ℕ) : ℕ) : Localization.Away (2 : ℤ)))
        (Multiplicative.ofAdd (m : ℤ)) := by
  induction m with
  | zero =>
    simp only [bs12BinaryWord, Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, ofAdd_zero]
    rfl
  | succ m ih =>
    rw [bs12BinaryWord, ih, a_pow, b_def]
    ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one, mul_one,
        scaleAction_apply_ofAdd, zpow_natCast, Units.val_pow_eq_pow_val, val_scaleUnit,
        ← ofAdd_add, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, toAdd_ofAdd]
      push_cast
      ring
    · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
        SemidirectProduct.right_inr, one_mul, ← ofAdd_add, Nat.cast_add, Nat.cast_one]

private lemma bs12BinaryWord_mem_symmUnit_pow (m : ℕ) (ε : Fin m → Bool) :
    bs12BinaryWord m ε ∈
      Group.symmUnit (bs12GenFinset : Set (BaumslagSolitarOne 2)) ^ (2 * m) := by
  rw [coe_bs12GenFinset]
  induction m with
  | zero => simp [bs12BinaryWord]
  | succ m ih =>
    rw [bs12BinaryWord, Nat.mul_succ, pow_add]
    refine Set.mul_mem_mul (ih (fun j ↦ ε j.castSucc)) ?_
    rw [sq]
    refine Set.mul_mem_mul ?_ (Group.subset_symmUnit _ (by simp))
    cases ε (Fin.last m)
    · simp only [Bool.toNat_false, pow_zero, Group.one_mem_symmUnit]
    · simp only [Bool.toNat_true, pow_one]
      exact Group.subset_symmUnit _ (by simp)

private lemma sum_bool_two_pow_lt (m : ℕ) (ε : Fin m → Bool) :
    (∑ j : Fin m, (ε j).toNat * 2 ^ (j : ℕ)) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun j ↦ ε j.castSucc)
    have hb : (ε (Fin.last m)).toNat ≤ 1 := Bool.toNat_le (ε (Fin.last m))
    have hmul : (ε (Fin.last m)).toNat * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ hb
    have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; omega
    omega

private lemma sum_bool_two_pow_injective (m : ℕ) :
    Function.Injective
      (fun ε : Fin m → Bool ↦ ∑ j : Fin m, (ε j).toNat * 2 ^ (j : ℕ)) := by
  induction m with
  | zero =>
    intro ε₁ ε₂ _
    ext j
    exact Fin.elim0 j
  | succ m ih =>
    intro ε₁ ε₂ heq
    dsimp only at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hlt₁ := sum_bool_two_pow_lt m (fun j ↦ ε₁ j.castSucc)
    have hlt₂ := sum_bool_two_pow_lt m (fun j ↦ ε₂ j.castSucc)
    have hlast_eq : ε₁ (Fin.last m) = ε₂ (Fin.last m) := by
      cases h1 : ε₁ (Fin.last m) <;> cases h2 : ε₂ (Fin.last m)
      · rfl
      · simp only [h1, h2, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero] at heq
        omega
      · simp only [h1, h2, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero] at heq
        omega
      · rfl
    have hsum : (∑ j : Fin m, (ε₁ j.castSucc).toNat * 2 ^ (j : ℕ)) =
        (∑ j : Fin m, (ε₂ j.castSucc).toNat * 2 ^ (j : ℕ)) := by
      rw [hlast_eq] at heq
      exact Nat.add_right_cancel heq
    have hinit := ih hsum
    ext j
    exact Fin.lastCases hlast_eq (fun i ↦ congrFun hinit i) j

private lemma natCast_away_two_injective :
    Function.Injective (fun n : ℕ ↦ (n : Localization.Away (2 : ℤ))) := by
  intro x y hxy
  have halg : algebraMap ℤ (Localization.Away (2 : ℤ)) (x : ℤ) =
      algebraMap ℤ (Localization.Away (2 : ℤ)) (y : ℤ) := by
    simpa using hxy
  obtain ⟨r, hr⟩ := IsLocalization.Away.exists_of_eq (2 : ℤ) halg
  have hnat : 2 ^ r * x = 2 ^ r * y := by exact_mod_cast hr
  exact Nat.mul_left_cancel (Nat.pow_pos (by decide)) hnat

private lemma bs12BinaryWord_injective (m : ℕ) :
    Function.Injective (bs12BinaryWord m) := by
  intro ε₁ ε₂ h
  rw [bs12BinaryWord_eq_mk, bs12BinaryWord_eq_mk] at h
  have hleft := congrArg (fun g : BaumslagSolitarOne 2 ↦ Multiplicative.toAdd g.left) h
  simp only [toAdd_ofAdd] at hleft
  exact sum_bool_two_pow_injective m (natCast_away_two_injective hleft)

/-- **Exponential word-growth lower bound on $\mathrm{BS}(1, 2)$**: for every `m : ℕ`,
$\gamma_{\{a, t\}}(2 m) \ge 2^m$. -/
theorem two_pow_le_wordGrowth_bs12GenFinset_mul (m : ℕ) :
    2 ^ m ≤ Group.wordGrowth bs12GenFinset (2 * m) := by
  classical
  rw [← Group.card_wordBall]
  let img : Finset (BaumslagSolitarOne 2) := Finset.univ.image (bs12BinaryWord m)
  have hsub : img ⊆ Group.wordBall bs12GenFinset (2 * m) := by
    intro g hg
    obtain ⟨ε, -, rfl⟩ := Finset.mem_image.mp hg
    rw [← Finset.mem_coe, Group.coe_wordBall]
    exact bs12BinaryWord_mem_symmUnit_pow m ε
  have hcard : img.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ (bs12BinaryWord_injective m), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard]
  exact Finset.card_le_card hsub

/-- The exponential growth rate of `BaumslagSolitarOne 2` with respect to `{a 2, b 2}` satisfies
$\omega(\{a, t\}) \ge \sqrt{2}$. -/
theorem sqrt_two_le_growthRate_bs12GenFinset :
    Real.sqrt 2 ≤ Group.growthRate bs12GenFinset := by
  have hmul_tend : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun x y hxy ↦ Nat.mul_le_mul_left 2 hxy)
      fun b ↦ ⟨b, by omega⟩
  have hsubseq : Tendsto
      (fun m : ℕ ↦ (Group.wordGrowth bs12GenFinset (2 * m) : ℝ) ^ ((2 * m : ℕ) : ℝ)⁻¹)
      atTop (𝓝 (Group.growthRate bs12GenFinset)) :=
    (Group.tendsto_wordGrowth_rpow_inv bs12GenFinset).comp hmul_tend
  refine ge_of_tendsto hsubseq ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : ((2 ^ m : ℕ) : ℝ) ≤ Group.wordGrowth bs12GenFinset (2 * m) := by
    exact_mod_cast two_pow_le_wordGrowth_bs12GenFinset_mul m
  calc
    Real.sqrt 2 = (2 : ℝ) ^ (2 : ℝ)⁻¹ := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    _ = (((2 ^ m : ℕ) : ℝ)) ^ ((2 * m : ℕ) : ℝ)⁻¹ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat, mul_inv,
        mul_comm (2 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
    _ ≤ (Group.wordGrowth bs12GenFinset (2 * m) : ℝ) ^ ((2 * m : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) hle (by positivity)

/-- Strict exponential growth on `BaumslagSolitarOne 2`: $1 < \omega(\{a, t\})$. -/
theorem one_lt_growthRate_bs12GenFinset :
    1 < Group.growthRate bs12GenFinset := by
  have hlt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  exact hlt.trans_le sqrt_two_le_growthRate_bs12GenFinset

/-- The solvable elementary amenable group `BaumslagSolitarOne 2` ($\mathrm{BS}(1, 2)$) does not
have subexponential word growth. -/
theorem not_hasSubexponentialGrowth_two :
    ¬ Group.HasSubexponentialGrowth (BaumslagSolitarOne 2) := fun h ↦
  one_lt_growthRate_bs12GenFinset.ne' (h.growthRate_eq_one closure_bs12GenFinset_eq_top)

end BaumslagSolitarOne

namespace Group

/-- Domain-authentic `[Nontrivial]` positive witness for `Group.HasSubexponentialGrowth`
(`Multiplicative ℤ`). -/
theorem exists_nontrivial_hasSubexponentialGrowth :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G), HasSubexponentialGrowth G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance⟩

/-- **Strict separation of subexponential word growth from solvability, elementary amenability, and
amenability**: there exists a nontrivial, infinite, finitely generated, solvable, elementary
amenable group (`BaumslagSolitarOne 2`) admitting Følner sets and amenable in every group topology
that does not have subexponential word growth. -/
theorem exists_fg_solvable_isElementaryAmenable_not_hasSubexponentialGrowth :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Infinite G) (_ : Group.FG G)
      (_ : Group.IsSolvable G),
      IsElementaryAmenable G ∧ TauCeti.HasFoelnerSets G ∧
        (∀ [TopologicalSpace G] [IsTopologicalGroup G], TauCeti.Amenable G) ∧
        ¬ HasSubexponentialGrowth G :=
  ⟨BaumslagSolitarOne 2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, BaumslagSolitarOne.isElementaryAmenable_two,
    BaumslagSolitarOne.hasFoelnerSets_two, fun {_ _} ↦ BaumslagSolitarOne.amenable,
    BaumslagSolitarOne.not_hasSubexponentialGrowth_two⟩

end Group
