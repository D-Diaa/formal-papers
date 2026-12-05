module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Language Generation in the Limit, Relative Set Densities, and Contamination Regimes

Formal language identification and language generation in the limit (Gold 1967; Angluin 1980;
Kleinberg and Mullainathan 2024; Kleinberg and Wei 2025; Raman, Raman, and Tewari 2025): relative
asymptotic set densities in $\mathbb{N}$ with order bounds and finite-modification invariance;
infinite languages, collection closures, noiseless enumerations, and index-based, element-based,
and set-based generator paradigms; non-repeating element generators, unseen-output set generators,
and paradigm conversions; and generation in the limit under noiseless, noisy, finite-noise, and
arbitrary-omission enumerations, generator densities, approximate breadth, and Boolean membership
decision maps.

## Main declarations

- `PaperLib.LanguageIdentification.canonicalPrefix`,
  `PaperLib.LanguageIdentification.empiricalDensity`,
  `PaperLib.LanguageIdentification.upperDensity`, `PaperLib.LanguageIdentification.lowerDensity`
- `PaperLib.LanguageIdentification.IsLanguage`,
  `PaperLib.LanguageIdentification.collectionClosure`,
  `PaperLib.LanguageIdentification.IsEnumeration`,
  `PaperLib.LanguageIdentification.IndexGenerator`,
  `PaperLib.LanguageIdentification.ElementGenerator`,
  `PaperLib.LanguageIdentification.SetGenerator`,
  `PaperLib.LanguageIdentification.ElementGenerator.IsNonRepeating`,
  `PaperLib.LanguageIdentification.SetGenerator.IsUnseen`
- `PaperLib.LanguageIdentification.GeneratesInLimitIndexUnder`,
  `PaperLib.LanguageIdentification.GeneratesInLimitElementUnder`,
  `PaperLib.LanguageIdentification.GeneratesInLimitSetUnder`,
  `PaperLib.LanguageIdentification.IsNoisyEnumerationOf`,
  `PaperLib.LanguageIdentification.IsFiniteNoiseEnumeration`,
  `PaperLib.LanguageIdentification.IsArbitraryOmissionEnumeration`
- `PaperLib.LanguageIdentification.AchievesElementUpperDensityUnder`,
  `PaperLib.LanguageIdentification.AchievesSetLowerDensityUnder`,
  `PaperLib.LanguageIdentification.AchievesApproximateBreadthUnder`,
  `PaperLib.LanguageIdentification.DecidesMembership`,
  `PaperLib.LanguageIdentification.decideMembership`
-/

public section

namespace PaperLib.LanguageIdentification

section RelativeAsymptoticSetDensity

open Filter Finset

/-- The $n$-th canonical prefix $B_{\le n} = \{b_k \mid k < n\}$ of $B \subseteq \mathbb{N}$. -/
noncomputable def canonicalPrefix (B : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range n).image (Nat.nth (· ∈ B))

/-- Definitional equation for `canonicalPrefix`. -/
lemma canonicalPrefix_def (B : Set ℕ) (n : ℕ) :
    canonicalPrefix B n = (range n).image (Nat.nth (· ∈ B)) := by rfl

/-- The $0$-th canonical prefix of any set $B \subseteq \mathbb{N}$ is empty. -/
@[simp, grind =] lemma canonicalPrefix_zero (B : Set ℕ) : canonicalPrefix B 0 = ∅ := by rfl

/-- Membership in the $n$-th canonical prefix of $B$ holds iff $x = b_k$ for some $k < n$. -/
@[simp, grind =] lemma mem_canonicalPrefix {B : Set ℕ} {n x : ℕ} :
    x ∈ canonicalPrefix B n ↔ ∃ k < n, Nat.nth (· ∈ B) k = x := by simp [canonicalPrefix]

/-- The empirical density $\mu_n(A, B) = |\{k < n \mid b_k \in A\}| / n$ at horizon $n$. -/
noncomputable def empiricalDensity (A B : Set ℕ) (n : ℕ) : ℝ := by
  classical exact (#((range n).filter (fun k ↦ Nat.nth (· ∈ B) k ∈ A)) : ℝ) / (n : ℝ)

/-- Definitional equation for `empiricalDensity` under an explicit decidability instance. -/
lemma empiricalDensity_def (A B : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    empiricalDensity A B n =
      (#((range n).filter (fun k ↦ Nat.nth (· ∈ B) k ∈ A)) : ℝ) / (n : ℝ) := by
  rw [empiricalDensity]; congr 2; congr 1; ext k; simp

/-- At horizon $0$, the empirical density $\mu_0(A, B)$ is $0$. -/
@[simp, grind =] lemma empiricalDensity_zero (A B : Set ℕ) : empiricalDensity A B 0 = 0 := by
  simp [empiricalDensity]

/-- The relative upper density $\mu_{\mathrm{up}}(A, B) = \limsup_{n \to \infty} \mu_n(A, B)$. -/
noncomputable def upperDensity (A B : Set ℕ) : ℝ := limsup (empiricalDensity A B) atTop

/-- Definitional equation for `upperDensity`. -/
lemma upperDensity_def (A B : Set ℕ) : upperDensity A B = limsup (empiricalDensity A B) atTop := by
  rfl

/-- The relative lower density $\mu_{\mathrm{low}}(A, B) = \liminf_{n \to \infty} \mu_n(A, B)$. -/
noncomputable def lowerDensity (A B : Set ℕ) : ℝ := liminf (empiricalDensity A B) atTop

/-- Definitional equation for `lowerDensity`. -/
lemma lowerDensity_def (A B : Set ℕ) : lowerDensity A B = liminf (empiricalDensity A B) atTop := by
  rfl

/-- Canonical prefixes satisfy $B_{\le m} \subseteq B_{\le n}$ whenever $m \le n$. -/
theorem canonicalPrefix_mono (B : Set ℕ) {m n : ℕ} (hmn : m ≤ n) :
    canonicalPrefix B m ⊆ canonicalPrefix B n := image_subset_image (range_mono hmn)

/-- For infinite $B \subseteq \mathbb{N}$, the canonical prefix $B_{\le n}$ has cardinality $n$. -/
@[simp] theorem card_canonicalPrefix_of_infinite {B : Set ℕ} (hB : B.Infinite) (n : ℕ) :
    #(canonicalPrefix B n) = n := by
  rw [canonicalPrefix, card_image_of_injective _ (Nat.nth_injective (p := (· ∈ B)) hB), card_range]

/-- For infinite $B \subseteq \mathbb{N}$, $B_{\le n} = \{x \in B \mid x < b_n\}$. -/
theorem canonicalPrefix_eq_of_infinite {B : Set ℕ} (hB : B.Infinite) (n : ℕ) :
    (canonicalPrefix B n : Set ℕ) = {x : ℕ | x ∈ B ∧ x < Nat.nth (· ∈ B) n} := by
  classical
  ext x; simp only [mem_coe, mem_canonicalPrefix, Set.mem_ofPred_eq]
  exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨hkx ▸ Nat.nth_mem_of_infinite hB k,
    hkx ▸ (Nat.nth_lt_nth hB).mpr hk⟩, fun ⟨hxB, hlt⟩ ↦ ⟨Nat.count (· ∈ B) x,
      (Nat.nth_lt_nth hB).mp ((Nat.nth_count hxB).symm ▸ hlt), Nat.nth_count hxB⟩⟩

/-- For infinite $B \subseteq \mathbb{N}$, $B_{\le n}$ is contained in $B$. -/
theorem canonicalPrefix_subset {B : Set ℕ} (hB : B.Infinite) (n : ℕ) :
    (canonicalPrefix B n : Set ℕ) ⊆ B :=
  fun _ hx ↦ ((canonicalPrefix_eq_of_infinite hB n).subset hx).1

/-- Canonical prefixes of an infinite set $B \subseteq \mathbb{N}$ are downward closed in $B$. -/
theorem mem_canonicalPrefix_of_le {B : Set ℕ} (hB : B.Infinite) {m u w : ℕ}
    (hw : w ∈ B) (hu : u ∈ canonicalPrefix B m) (hwu : w ≤ u) : w ∈ canonicalPrefix B m := by
  classical
  rcases mem_canonicalPrefix.mp hu with ⟨k, hk, rfl⟩
  have hnth := @Nat.nth_count (· ∈ B) _ _ hw
  exact mem_canonicalPrefix.mpr
    ⟨Nat.count (· ∈ B) w, ((Nat.nth_le_nth hB).mp (hnth.symm ▸ hwu)).trans_lt hk, hnth⟩

/-- Pigeonhole selection of $u \in A \cap B_{\le m}$ avoiding lists of lengths $\le n + 1, n$. -/
theorem exists_mem_inter_canonicalPrefix_notMem {A B : Set ℕ} {m n : ℕ}
    (hcard : 2 * (n + 1) ≤ (A ∩ canonicalPrefix B m).ncard) (hist prev : List ℕ)
    (hhist : hist.length ≤ n + 1) (hprev : prev.length ≤ n) :
    ∃ u ∈ A ∩ canonicalPrefix B m, u ∉ hist ∧ u ∉ prev := by
  classical
  have hfin : (A ∩ canonicalPrefix B m).Finite :=
    (canonicalPrefix B m).finite_toSet.subset Set.inter_subset_right
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  rcases Finset.exists_mem_notMem_of_card_lt_card (t := hfin.toFinset)
    ((card_union_le hist.toFinset prev.toFinset).trans_lt ((Nat.add_le_add
      (hist.toFinset_card_le.trans hhist) (prev.toFinset_card_le.trans hprev)).trans_lt
        (by omega))) with ⟨u, hu, huF⟩
  rw [Set.Finite.mem_toFinset] at hu; rw [mem_union, List.mem_toFinset, List.mem_toFinset] at huF
  exact ⟨u, hu, not_or.mp huF⟩

/-- When $B \subseteq \mathbb{N}$ is infinite, $\mu_n(A, B) = |A \cap B_{\le n}| / n$. -/
theorem empiricalDensity_eq_card_canonicalPrefix_div {A B : Set ℕ} [DecidablePred (· ∈ A)]
    (hB : B.Infinite) (n : ℕ) :
    empiricalDensity A B n = (#((canonicalPrefix B n).filter (· ∈ A)) : ℝ) / (n : ℝ) := by
  have hcard : #((canonicalPrefix B n).filter (· ∈ A)) =
      #((range n).filter (fun k ↦ Nat.nth (· ∈ B) k ∈ A)) := by
    rw [canonicalPrefix, filter_image]; exact card_image_of_injective _ (Nat.nth_injective hB)
  rw [empiricalDensity, hcard]; congr 2; congr 1; ext x; simp

/-- Empirical density $\mu_n(A, B)$ is non-negative for all $A, B \subseteq \mathbb{N}$ and $n$. -/
theorem empiricalDensity_nonneg (A B : Set ℕ) (n : ℕ) : 0 ≤ empiricalDensity A B n := by
  rw [empiricalDensity]; positivity

/-- Empirical density $\mu_n(A, B)$ is at most $1$ for all $A, B \subseteq \mathbb{N}$ and $n$. -/
theorem empiricalDensity_le_one (A B : Set ℕ) (n : ℕ) : empiricalDensity A B n ≤ 1 := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  exacts [by simp [empiricalDensity], (div_le_one (by positivity)).mpr
    (by exact_mod_cast (card_filter_le (range n) _).trans_eq (card_range n))]

/-- Empirical density $\mu_n(A, B)$ is bounded above by $1$ along `atTop`. -/
lemma isBoundedUnder_le_empiricalDensity (A B : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (empiricalDensity A B) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall (empiricalDensity_le_one A B))⟩

/-- Empirical density $\mu_n(A, B)$ is bounded below by $0$ along `atTop`. -/
lemma isBoundedUnder_ge_empiricalDensity (A B : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (empiricalDensity A B) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (empiricalDensity_nonneg A B))⟩

/-- Monotonicity of empirical density $\mu_n(A, B)$ in the first argument $A_1 \subseteq A_2$. -/
theorem empiricalDensity_mono {A₁ A₂ : Set ℕ} (h : A₁ ⊆ A₂) (B : Set ℕ) (n : ℕ) :
    empiricalDensity A₁ B n ≤ empiricalDensity A₂ B n := by
  classical
  rw [empiricalDensity, empiricalDensity]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun x hx ↦ by
    simp only [mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)) (Nat.cast_nonneg _)

/-- The empirical density of $\emptyset$ in any $B \subseteq \mathbb{N}$ is $0$. -/
@[simp] theorem empiricalDensity_empty (B : Set ℕ) (n : ℕ) : empiricalDensity ∅ B n = 0 := by
  simp [empiricalDensity]

/-- The relative lower density $\mu_{\mathrm{low}}(A, B)$ is non-negative. -/
theorem lowerDensity_nonneg (A B : Set ℕ) : 0 ≤ lowerDensity A B :=
  le_liminf_of_le (isBoundedUnder_le_empiricalDensity A B).isCobounded_ge
    (Eventually.of_forall (empiricalDensity_nonneg A B))

/-- For all $A, B \subseteq \mathbb{N}$, $\mu_{\mathrm{low}}(A, B) \le \mu_{\mathrm{up}}(A, B)$. -/
theorem lowerDensity_le_upperDensity (A B : Set ℕ) : lowerDensity A B ≤ upperDensity A B :=
  liminf_le_limsup (isBoundedUnder_le_empiricalDensity A B) (isBoundedUnder_ge_empiricalDensity A B)

/-- The relative upper density $\mu_{\mathrm{up}}(A, B)$ is at most $1$. -/
theorem upperDensity_le_one (A B : Set ℕ) : upperDensity A B ≤ 1 :=
  limsup_le_of_le (isBoundedUnder_ge_empiricalDensity A B).isCobounded_le
    (Eventually.of_forall (empiricalDensity_le_one A B))

/-- The relative lower density $\mu_{\mathrm{low}}(A, B)$ is at most $1$. -/
theorem lowerDensity_le_one (A B : Set ℕ) : lowerDensity A B ≤ 1 :=
  (lowerDensity_le_upperDensity A B).trans (upperDensity_le_one A B)

/-- Monotonicity of relative lower density in the first set argument $A_1 \subseteq A_2$. -/
theorem lowerDensity_mono {A₁ A₂ : Set ℕ} (h : A₁ ⊆ A₂) (B : Set ℕ) :
    lowerDensity A₁ B ≤ lowerDensity A₂ B :=
  liminf_le_liminf (Eventually.of_forall (empiricalDensity_mono h B))
    (isBoundedUnder_ge_empiricalDensity _ B) (isBoundedUnder_le_empiricalDensity _ B).isCobounded_ge

/-- Monotonicity of relative upper density in the first set argument $A_1 \subseteq A_2$. -/
theorem upperDensity_mono {A₁ A₂ : Set ℕ} (h : A₁ ⊆ A₂) (B : Set ℕ) :
    upperDensity A₁ B ≤ upperDensity A₂ B :=
  limsup_le_limsup (Eventually.of_forall (empiricalDensity_mono h B))
    (isBoundedUnder_ge_empiricalDensity _ B).isCobounded_le (isBoundedUnder_le_empiricalDensity _ B)

/-- The relative lower density of $\emptyset$ in any $B \subseteq \mathbb{N}$ is $0$. -/
@[simp] theorem lowerDensity_empty (B : Set ℕ) : lowerDensity ∅ B = 0 :=
  (tendsto_const_nhds.congr fun n ↦ (empiricalDensity_empty B n).symm).liminf_eq

/-- The relative upper density of $\emptyset$ in any $B \subseteq \mathbb{N}$ is $0$. -/
@[simp] theorem upperDensity_empty (B : Set ℕ) : upperDensity ∅ B = 0 :=
  (tendsto_const_nhds.congr fun n ↦ (empiricalDensity_empty B n).symm).limsup_eq

/-- For an infinite set $B \subseteq \mathbb{N}$ and $n \ge 1$, $\mu_n(B, B) = 1$. -/
theorem empiricalDensity_self {B : Set ℕ} (hB : B.Infinite) {n : ℕ} (hn : 1 ≤ n) :
    empiricalDensity B B n = 1 := by
  classical
  have _hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  rw [empiricalDensity, filter_eq_self.mpr fun k _ ↦
    Nat.nth_mem_of_infinite (p := (· ∈ B)) hB k, card_range, div_self (by positivity)]

/-- For an infinite subset $B \subseteq \mathbb{N}$, $\mu_{\mathrm{low}}(B, B) = 1$. -/
@[simp] theorem lowerDensity_self {B : Set ℕ} (hB : B.Infinite) : lowerDensity B B = 1 :=
  Tendsto.liminf_eq (tendsto_const_nhds.congr' (eventuallyEq_iff_exists_mem.mpr
    ⟨Set.Ici 1, Ici_mem_atTop 1, fun _ hn ↦ (empiricalDensity_self hB hn).symm⟩))

/-- For an infinite subset $B \subseteq \mathbb{N}$, $\mu_{\mathrm{up}}(B, B) = 1$. -/
@[simp] theorem upperDensity_self {B : Set ℕ} (hB : B.Infinite) : upperDensity B B = 1 :=
  le_antisymm (upperDensity_le_one B B)
    ((lowerDensity_self hB).symm.le.trans (lowerDensity_le_upperDensity B B))

/-- Finite-difference bound $\mu_n(A_1, B) \le \mu_n(A_2, B) + |A_1 \setminus A_2| / n$. -/
theorem empiricalDensity_le_add_card_sdiff_div {A₁ A₂ B : Set ℕ} (hdiff : (A₁ \ A₂).Finite)
    (hB : B.Infinite) (n : ℕ) :
    empiricalDensity A₁ B n ≤ empiricalDensity A₂ B n + (#hdiff.toFinset : ℝ) / (n : ℝ) := by
  classical
  rw [empiricalDensity_eq_card_canonicalPrefix_div hB n,
    empiricalDensity_eq_card_canonicalPrefix_div hB n, ← add_div]
  gcongr; exact_mod_cast (card_le_card fun x hx ↦ by
    simp only [mem_filter, mem_union, Set.Finite.mem_toFinset, Set.mem_sdiff] at hx ⊢
    exact if hx2 : x ∈ A₂ then Or.inl ⟨hx.1, hx2⟩ else Or.inr ⟨hx.2, hx2⟩).trans (card_union_le _ _)

private lemma eventually_const_div_lt (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c / (n : ℝ) < ε :=
  (tendsto_order.mp (by simpa [div_eq_mul_inv] using
    (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_nhds_zero_nat)).2 ε hε

/-- Lower density bound $\mu_{\mathrm{low}}(A_1, B) \le \mu_{\mathrm{low}}(A_2, B)$ for finite
$A_1 \setminus A_2$. -/
theorem lowerDensity_le_of_sdiff_finite {A₁ A₂ B : Set ℕ} (hdiff : (A₁ \ A₂).Finite)
    (hB : B.Infinite) : lowerDensity A₁ B ≤ lowerDensity A₂ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hw := eventually_const_div_lt (#hdiff.toFinset : ℝ) (half_pos hε)
  have hv := frequently_lt_of_liminf_lt (isBoundedUnder_le_empiricalDensity A₂ B).isCobounded_ge
    (by rw [← lowerDensity]; linarith :
      liminf (empiricalDensity A₂ B) atTop < lowerDensity A₂ B + ε / 2)
  exact liminf_le_of_frequently_le ((hv.and_eventually hw).mono fun n ⟨_hvn, _hwn⟩ ↦ by
    linarith [empiricalDensity_le_add_card_sdiff_div hdiff hB n])
    (isBoundedUnder_ge_empiricalDensity A₁ B)

/-- Upper density bound $\mu_{\mathrm{up}}(A_1, B) \le \mu_{\mathrm{up}}(A_2, B)$ for finite
$A_1 \setminus A_2$. -/
theorem upperDensity_le_of_sdiff_finite {A₁ A₂ B : Set ℕ} (hdiff : (A₁ \ A₂).Finite)
    (hB : B.Infinite) : upperDensity A₁ B ≤ upperDensity A₂ B := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hw := eventually_const_div_lt (#hdiff.toFinset : ℝ) (half_pos hε)
  have hv := eventually_lt_of_limsup_lt (by rw [← upperDensity]; linarith :
    limsup (empiricalDensity A₂ B) atTop < upperDensity A₂ B + ε / 2)
    (isBoundedUnder_le_empiricalDensity A₂ B)
  exact limsup_le_of_le (isBoundedUnder_ge_empiricalDensity A₁ B).isCobounded_le
    ((hv.and hw).mono fun n ⟨_hvn, _hwn⟩ ↦ by
      linarith [empiricalDensity_le_add_card_sdiff_div hdiff hB n])

/-- Removing a finite set $S$ from $A$ preserves lower density in an infinite set $B$. -/
@[simp] theorem lowerDensity_sdiff_finite {A S B : Set ℕ} (hS : S.Finite) (hB : B.Infinite) :
    lowerDensity (A \ S) B = lowerDensity A B := le_antisymm
  (lowerDensity_le_of_sdiff_finite (Set.finite_empty.subset fun _ hx ↦ (hx.2 hx.1.1).elim) hB)
  (lowerDensity_le_of_sdiff_finite (hS.subset fun _ hx ↦ by by_contra h; exact hx.2 ⟨hx.1, h⟩) hB)

/-- Removing a finite set $S$ from $A$ preserves upper density in an infinite set $B$. -/
@[simp] theorem upperDensity_sdiff_finite {A S B : Set ℕ} (hS : S.Finite) (hB : B.Infinite) :
    upperDensity (A \ S) B = upperDensity A B := le_antisymm
  (upperDensity_le_of_sdiff_finite (Set.finite_empty.subset fun _ hx ↦ (hx.2 hx.1.1).elim) hB)
  (upperDensity_le_of_sdiff_finite (hS.subset fun _ hx ↦ by by_contra h; exact hx.2 ⟨hx.1, h⟩) hB)

end RelativeAsymptoticSetDensity

section LanguageGenerators

/-- An index-based generator mapping observed finite histories to indices in $\mathbb{N}$. -/
@[ext] structure IndexGenerator (U : Type*) where
  /-- Maps the observed finite history of examples to a hypothesis index in $\mathbb{N}$. -/
  generate : List U → ℕ

/-- An element-based generator mapping observed examples and prior outputs to a next element. -/
@[ext] structure ElementGenerator (U : Type*) where
  /-- Maps the observed history and previously generated outputs to the next element in $U$. -/
  step : List U → List U → U

/-- A set-based generator mapping observed finite histories to candidate subsets of $U$. -/
@[ext] structure SetGenerator (U : Type*) where
  /-- Maps the observed finite history of examples to a subset of $U$. -/
  generate : List U → Set U

variable {U ι : Type*}

/-- Every universe $U$ admits distinct index-based generators. -/
instance IndexGenerator.instNontrivial : Nontrivial (IndexGenerator U) :=
  ⟨⟨fun _ ↦ 0⟩, ⟨fun _ ↦ 1⟩, fun h ↦ absurd (congrFun (IndexGenerator.mk.inj h) []) (by decide)⟩

/-- Any nontrivial universe $U$ admits distinct element-based generators. -/
instance ElementGenerator.instNontrivial [Nontrivial U] : Nontrivial (ElementGenerator U) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne U
  exact ⟨⟨fun _ _ ↦ a⟩, ⟨fun _ _ ↦ b⟩, fun h ↦
    hab (congrFun (congrFun (ElementGenerator.mk.inj h) []) [])⟩

/-- Any nonempty universe $U$ admits distinct set-based generators. -/
instance SetGenerator.instNontrivial [Nonempty U] : Nontrivial (SetGenerator U) :=
  ⟨⟨fun _ ↦ ∅⟩, ⟨fun _ ↦ Set.univ⟩, fun h ↦
    Set.empty_ne_univ (congrFun (SetGenerator.mk.inj h) [])⟩

/-- A language over a universe $U$ is an infinite subset $L \subseteq U$. -/
@[expose] def IsLanguage (L : Set U) : Prop := L.Infinite

/-- Characterization of `IsLanguage L`. -/
@[simp, grind =] lemma isLanguage_iff {L : Set U} : IsLanguage L ↔ L.Infinite := Iff.rfl

/-- The full set $\mathbb{N}$ is an infinite language over $\mathbb{N}$. -/
theorem isLanguage_univ_nat : IsLanguage (Set.univ : Set ℕ) := Set.infinite_univ

variable (U) in
/-- Over any universe $U$, the empty set is not a language. -/
theorem not_isLanguage_empty : ¬ IsLanguage (∅ : Set U) := Set.not_infinite.mpr Set.finite_empty

/-- Removing any finite set $S$ from a language $K$ leaves an infinite set. -/
theorem IsLanguage.infinite_sdiff {K S : Set U} (hK : IsLanguage K) (hS : S.Finite) :
    (K \ S).Infinite := Set.Infinite.sdiff hK hS

/-- Removing any finite set $S$ from a language $K$ leaves a non-empty set. -/
theorem IsLanguage.nonempty_sdiff {K S : Set U} (hK : IsLanguage K) (hS : S.Finite) :
    (K \ S).Nonempty := (hK.infinite_sdiff hS).nonempty

/-- The closure $\mathrm{Cl}(\mathcal{L}) = \bigcap_i \mathcal{L}_i$ of an indexed family. -/
def collectionClosure (ℒ : ι → Set U) : Set U := ⋂ i, ℒ i

/-- Definitional equation for `collectionClosure`. -/
lemma collectionClosure_def (ℒ : ι → Set U) : collectionClosure ℒ = ⋂ i, ℒ i := by rfl

/-- Membership in `collectionClosure ℒ` holds iff the element belongs to every $\mathcal{L}_i$. -/
@[grind =] theorem mem_collectionClosure_iff {ℒ : ι → Set U} {u : U} :
    u ∈ collectionClosure ℒ ↔ ∀ i, u ∈ ℒ i := Set.mem_iInter

/-- The closure `collectionClosure ℒ` is contained in each member $\mathcal{L}_i$. -/
theorem collectionClosure_subset (ℒ : ι → Set U) (i : ι) : collectionClosure ℒ ⊆ ℒ i :=
  Set.iInter_subset ℒ i

/-- The ordered prefix $x_{1:n}$ of length $n$ of a sequence $x : \mathbb{N} \to U$. -/
@[expose] def seqPrefix (x : ℕ → U) (n : ℕ) : List U := (List.range n).map x

/-- Definitional evaluation of `seqPrefix x n`. -/
@[grind =] lemma seqPrefix_apply (x : ℕ → U) (n : ℕ) : seqPrefix x n = (List.range n).map x := by
  rfl

/-- The $0$-th ordered prefix of any stream is empty. -/
@[simp] lemma seqPrefix_zero (x : ℕ → U) : seqPrefix x 0 = [] := by rfl

/-- The $n$-th ordered prefix has length $n$. -/
@[simp] lemma length_seqPrefix (x : ℕ → U) (n : ℕ) : (seqPrefix x n).length = n := by
  simp [seqPrefix]

/-- An element belongs to `seqPrefix x n` iff it equals $x_k$ for some $k < n$. -/
@[simp, grind =] lemma mem_seqPrefix {x : ℕ → U} {n : ℕ} {w : U} :
    w ∈ seqPrefix x n ↔ ∃ k < n, x k = w := by simp [seqPrefix]

/-- Taking the first $m \le n$ entries of `seqPrefix x n` yields `seqPrefix x m`. -/
@[simp] lemma seqPrefix_take (x : ℕ → U) {m n : ℕ} (hmn : m ≤ n) :
    (seqPrefix x n).take m = seqPrefix x m := by
  simp [seqPrefix, ← List.map_take, List.take_range, hmn]

/-- The $n$-th prefix set $S_n = \{x_k \mid k < n\}$ of a stream $x : \mathbb{N} \to U$. -/
def enumPrefixSet (x : ℕ → U) (n : ℕ) : Set U := x '' Set.Iio n

/-- Definitional equation for `enumPrefixSet`. -/
lemma enumPrefixSet_def (x : ℕ → U) (n : ℕ) : enumPrefixSet x n = x '' Set.Iio n := by rfl

/-- The $0$-th prefix set of any stream is empty. -/
@[simp] lemma enumPrefixSet_zero (x : ℕ → U) : enumPrefixSet x 0 = ∅ := by simp [enumPrefixSet]

/-- An element belongs to `enumPrefixSet x n` iff it equals $x_k$ for some $k < n$. -/
@[simp, grind =] lemma mem_enumPrefixSet {x : ℕ → U} {n : ℕ} {w : U} :
    w ∈ enumPrefixSet x n ↔ ∃ k < n, x k = w := by simp [enumPrefixSet]

/-- Membership in `enumPrefixSet x n` coincides with membership in `seqPrefix x n`. -/
lemma mem_enumPrefixSet_iff_mem_seqPrefix {x : ℕ → U} {n : ℕ} {w : U} :
    w ∈ enumPrefixSet x n ↔ w ∈ seqPrefix x n := by simp

/-- Every prefix set $S_n$ of $x : \mathbb{N} \to U$ is finite. -/
theorem finite_enumPrefixSet (x : ℕ → U) (n : ℕ) : (enumPrefixSet x n).Finite :=
  (Set.finite_Iio n).image x

/-- Prefix sets of $x : \mathbb{N} \to U$ satisfy $S_m \subseteq S_n$ whenever $m \le n$. -/
theorem enumPrefixSet_mono (x : ℕ → U) {m n : ℕ} (hmn : m ≤ n) :
    enumPrefixSet x m ⊆ enumPrefixSet x n := Set.image_mono (Set.Iio_subset_Iio hmn)

/-- Every prefix set $S_n$ of $x : \mathbb{N} \to U$ is contained in $\mathrm{range}(x)$. -/
theorem enumPrefixSet_subset_range (x : ℕ → U) (n : ℕ) : enumPrefixSet x n ⊆ Set.range x :=
  Set.image_subset_range x (Set.Iio n)

/-- A stream $x : \mathbb{N} \to U$ enumerates $L$ noiselessly if injective with range $L$. -/
@[expose] def IsEnumeration (L : Set U) (x : ℕ → U) : Prop :=
  Function.Injective x ∧ Set.range x = L

/-- Characterization of `IsEnumeration L x`. -/
@[simp, grind =] lemma isEnumeration_iff {L : Set U} {x : ℕ → U} :
    IsEnumeration L x ↔ Function.Injective x ∧ Set.range x = L := Iff.rfl

/-- The identity stream on $\mathbb{N}$ is a noiseless enumeration of $\mathbb{N}$. -/
theorem isEnumeration_univ_id : IsEnumeration (Set.univ : Set ℕ) id := ⟨fun _ _ h ↦ h, Set.range_id⟩

/-- The identity stream on $\mathbb{N}$ does not noiselessly enumerate $\emptyset$. -/
theorem not_isEnumeration_empty_id : ¬ IsEnumeration (∅ : Set ℕ) id := by simp [IsEnumeration]

/-- Any set admitting a noiseless enumeration is infinite, hence a language. -/
theorem IsEnumeration.isLanguage {L : Set U} {x : ℕ → U} (hx : IsEnumeration L x) : IsLanguage L :=
  hx.2 ▸ Set.infinite_range_of_injective hx.1

/-- Hypothesis index output by an `IndexGenerator` at round $n$ on input stream $x$. -/
def IndexGenerator.outputAt (G : IndexGenerator U) (x : ℕ → U) (n : ℕ) : ℕ :=
  G.generate (seqPrefix x (n + 1))

/-- Evaluation of `IndexGenerator.outputAt` at round $n$ on stream $x$. -/
@[simp, grind =] lemma IndexGenerator.outputAt_apply (G : IndexGenerator U) (x : ℕ → U) (n : ℕ) :
    G.outputAt x n = G.generate (seqPrefix x (n + 1)) := by rfl

/-- Online output history $w_{1:n}$ produced by an `ElementGenerator` up to round $n$. -/
def ElementGenerator.outputHistory (G : ElementGenerator U) (x : ℕ → U) : ℕ → List U
  | 0 => []
  | n + 1 => G.outputHistory x n ++ [G.step (seqPrefix x (n + 1)) (G.outputHistory x n)]

/-- At round $0$, the online output history of an `ElementGenerator` is empty. -/
@[simp, grind =] lemma ElementGenerator.outputHistory_zero (G : ElementGenerator U) (x : ℕ → U) :
    G.outputHistory x 0 = [] := by rfl

/-- Recursive step equation for `ElementGenerator.outputHistory` at round $n + 1$. -/
@[simp, grind =] lemma ElementGenerator.outputHistory_succ (G : ElementGenerator U) (x : ℕ → U)
    (n : ℕ) : G.outputHistory x (n + 1) =
      G.outputHistory x n ++ [G.step (seqPrefix x (n + 1)) (G.outputHistory x n)] := by rfl

/-- The element $w_n$ output by an `ElementGenerator` at round $n$ on input stream $x$. -/
def ElementGenerator.outputAt (G : ElementGenerator U) (x : ℕ → U) (n : ℕ) : U :=
  G.step (seqPrefix x (n + 1)) (G.outputHistory x n)

/-- Evaluation of `ElementGenerator.outputAt` at round $n$ on stream $x$. -/
@[simp, grind =] lemma ElementGenerator.outputAt_apply (G : ElementGenerator U) (x : ℕ → U)
    (n : ℕ) : G.outputAt x n = G.step (seqPrefix x (n + 1)) (G.outputHistory x n) := by rfl

/-- The online output history up to round $n$ has length $n$. -/
@[simp] lemma ElementGenerator.length_outputHistory (G : ElementGenerator U) (x : ℕ → U) (n : ℕ) :
    (G.outputHistory x n).length = n := by
  induction n with | zero => rfl | succ n ih => simp [ElementGenerator.outputHistory, ih]

/-- An element belongs to `G.outputHistory x n` iff it was output at some round $k < n$. -/
@[simp, grind =] lemma ElementGenerator.mem_outputHistory {G : ElementGenerator U} {x : ℕ → U}
    {n : ℕ} {w : U} : w ∈ G.outputHistory x n ↔ ∃ k < n, G.outputAt x k = w := by
  induction n with
  | zero => simp [ElementGenerator.outputHistory]
  | succ n ih =>
    simp only [ElementGenerator.outputHistory, List.mem_append, ih, List.mem_singleton,
      ← ElementGenerator.outputAt_apply]
    exact ⟨fun h ↦ h.elim (fun ⟨k, hk, h⟩ ↦ ⟨k, Nat.lt_succ_of_lt hk, h⟩)
      fun h ↦ ⟨n, Nat.lt_succ_self n, h.symm⟩, fun ⟨k, hk, h⟩ ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hk).imp (⟨k, ·, h⟩) fun (hk' : k = n) ↦ hk' ▸ h.symm⟩

/-- Non-repeating element generator: each $w_n$ avoids $S_{n+1}$ and prior $w_m$ ($m < n$). -/
class ElementGenerator.IsNonRepeating (G : ElementGenerator U) : Prop where
  /-- Each output $w_n$ lies outside the observed prefix set $S_{n+1}$. -/
  outputAt_notMem_enumPrefixSet : ∀ (x : ℕ → U) (n : ℕ), G.outputAt x n ∉ enumPrefixSet x (n + 1)
  /-- Each output $w_n$ is distinct from all previously generated outputs $w_m$ ($m < n$). -/
  outputAt_ne_of_lt : ∀ (x : ℕ → U) {m n : ℕ}, m < n → G.outputAt x n ≠ G.outputAt x m

/-- Characterization of `ElementGenerator.IsNonRepeating`. -/
@[grind =] lemma ElementGenerator.isNonRepeating_iff {G : ElementGenerator U} :
    G.IsNonRepeating ↔ ∀ (x : ℕ → U) (n : ℕ), G.outputAt x n ∉ enumPrefixSet x (n + 1) ∧
      ∀ m < n, G.outputAt x n ≠ G.outputAt x m :=
  ⟨fun h x n ↦ ⟨h.outputAt_notMem_enumPrefixSet x n, fun _ hm ↦ h.outputAt_ne_of_lt x hm⟩,
    fun h ↦ ⟨fun x n ↦ (h x n).1, fun x {_ n} hm ↦ (h x n).2 _ hm⟩⟩

/-- Outputting $0$ regardless of history is not a non-repeating element-based generator. -/
theorem not_isNonRepeating_const_zero : ¬ (⟨fun _ _ ↦ 0⟩ : ElementGenerator ℕ).IsNonRepeating :=
  fun h ↦ h.outputAt_notMem_enumPrefixSet (fun _ ↦ 0) 0
    (mem_enumPrefixSet.mpr ⟨0, Nat.zero_lt_one, rfl⟩)

/-- Every non-repeating element-based generator produces an injective output sequence on any $x$. -/
theorem ElementGenerator.IsNonRepeating.injective_outputAt {G : ElementGenerator U}
    (hG : G.IsNonRepeating) (x : ℕ → U) : Function.Injective (G.outputAt x) := by
  intro m n hmn; rcases lt_trichotomy m n with hlt | rfl | hgt
  exacts [(hG.outputAt_ne_of_lt x hlt hmn.symm).elim, rfl, (hG.outputAt_ne_of_lt x hgt hmn).elim]

/-- The set $W(G, x) = \{w_n \mid n \in \mathbb{N}\}$ of all elements output by $G$ on $x$. -/
def elementOutputSet (G : ElementGenerator U) (x : ℕ → U) : Set U := Set.range (G.outputAt x)

/-- Definitional equation for `elementOutputSet`. -/
lemma elementOutputSet_def (G : ElementGenerator U) (x : ℕ → U) :
    elementOutputSet G x = Set.range (G.outputAt x) := by rfl

/-- Membership in `elementOutputSet G x` holds iff the element is output at some round $n$. -/
@[grind =] lemma mem_elementOutputSet_iff {G : ElementGenerator U} {x : ℕ → U} {w : U} :
    w ∈ elementOutputSet G x ↔ ∃ n : ℕ, G.outputAt x n = w := Iff.rfl

/-- Element generator over $\mathbb{N}$ outputting the least unseen integer. -/
noncomputable def leastUnseenElementGenerator : ElementGenerator ℕ :=
  ⟨fun hist prev ↦ Nat.nth (fun k ↦ k ∉ hist ∧ k ∉ prev) 0⟩

/-- Evaluation of `leastUnseenElementGenerator.step` on `(hist, prev)`. -/
@[simp, grind =] lemma leastUnseenElementGenerator_step (hist prev : List ℕ) :
    leastUnseenElementGenerator.step hist prev = Nat.nth (fun k ↦ k ∉ hist ∧ k ∉ prev) 0 := by rfl

/-- The set of natural numbers avoiding two finite lists `hist` and `prev` is infinite. -/
lemma infinite_not_mem_lists (hist prev : List ℕ) : {k : ℕ | k ∉ hist ∧ k ∉ prev}.Infinite :=
  (Set.Infinite.sdiff Set.infinite_univ (hist ++ prev).toFinset.finite_toSet).mono fun _ hk ↦ by
    simpa only [Set.mem_sdiff, Set.mem_univ, Finset.mem_coe, List.mem_toFinset, List.mem_append,
      Set.mem_ofPred_eq, not_or, true_and] using hk

/-- Over $\mathbb{N}$, `leastUnseenElementGenerator` is non-repeating. -/
instance instIsNonRepeatingLeastUnseen : leastUnseenElementGenerator.IsNonRepeating :=
  ElementGenerator.isNonRepeating_iff.mpr fun x n ↦ by
    have hmem : leastUnseenElementGenerator.outputAt x n ∈ {k | k ∉ seqPrefix x (n + 1) ∧
        k ∉ leastUnseenElementGenerator.outputHistory x n} :=
      Nat.nth_mem_of_infinite (infinite_not_mem_lists (seqPrefix x (n + 1))
        (leastUnseenElementGenerator.outputHistory x n)) 0
    simp only [Set.mem_ofPred_eq, ← mem_enumPrefixSet_iff_mem_seqPrefix,
      ElementGenerator.mem_outputHistory, not_exists, not_and] at hmem
    exact ⟨hmem.1, fun m hm h_eq ↦ hmem.2 m hm h_eq.symm⟩

/-- Candidate set $A_n = G(x_{1:n+1})$ output by a `SetGenerator` at round $n$ on stream $x$. -/
def SetGenerator.outputAt (G : SetGenerator U) (x : ℕ → U) (n : ℕ) : Set U :=
  G.generate (seqPrefix x (n + 1))

/-- Evaluation of `SetGenerator.outputAt` at round $n$ on stream $x$. -/
@[simp, grind =] lemma SetGenerator.outputAt_apply (G : SetGenerator U) (x : ℕ → U) (n : ℕ) :
    G.outputAt x n = G.generate (seqPrefix x (n + 1)) := by rfl

/-- Unseen-output set generator: every candidate set $G(\mathrm{hist})$ avoids $\mathrm{hist}$. -/
class SetGenerator.IsUnseen (G : SetGenerator U) : Prop where
  /-- Every generated element lies outside the observed finite history $\mathrm{hist}$. -/
  notMem_of_mem : ∀ (hist : List U) ⦃w : U⦄, w ∈ G.generate hist → w ∉ hist

/-- Characterization of `SetGenerator.IsUnseen`. -/
@[grind =] lemma SetGenerator.isUnseen_iff {G : SetGenerator U} :
    G.IsUnseen ↔ ∀ (hist : List U) ⦃w : U⦄, w ∈ G.generate hist → w ∉ hist :=
  ⟨fun h ↦ h.notMem_of_mem, fun h ↦ ⟨h⟩⟩

variable (U) in
/-- Set-based generator outputting all elements of $U$ outside the observed history. -/
def unseenSetGenerator : SetGenerator U := ⟨fun hist ↦ {w : U | w ∉ hist}⟩

/-- Evaluation of `(unseenSetGenerator U).generate` on history `hist`. -/
@[simp, grind =] lemma unseenSetGenerator_generate (hist : List U) :
    (unseenSetGenerator U).generate hist = {w : U | w ∉ hist} := by rfl

variable (U) in
/-- Over any universe $U$, `unseenSetGenerator U` is an unseen-output set-based generator. -/
instance instIsUnseenUnseenSetGenerator : (unseenSetGenerator U).IsUnseen := ⟨fun _ _ hw ↦ hw⟩

/-- Outputting $\mathbb{N}$ regardless of history is not an unseen-output set-based generator. -/
theorem not_isUnseen_univ : ¬ (⟨fun _ ↦ Set.univ⟩ : SetGenerator ℕ).IsUnseen :=
  fun h ↦ h.notMem_of_mem [0] (Set.mem_univ 0) (List.mem_singleton.mpr rfl)

/-- Set-based generator induced by an `IndexGenerator` $G$ and family $\mathcal{L}$. -/
def IndexGenerator.toSetGenerator (G : IndexGenerator U) (ℒ : ℕ → Set U) : SetGenerator U :=
  ⟨fun hist ↦ {w : U | w ∈ ℒ (G.generate hist) ∧ w ∉ hist}⟩

/-- Evaluation of `(G.toSetGenerator ℒ).generate` on history `hist`. -/
@[simp, grind =] lemma IndexGenerator.toSetGenerator_generate (G : IndexGenerator U)
    (ℒ : ℕ → Set U) (hist : List U) :
    (G.toSetGenerator ℒ).generate hist = {w : U | w ∈ ℒ (G.generate hist) ∧ w ∉ hist} := by rfl

/-- The set-based generator induced by any `IndexGenerator` is unseen-output. -/
instance IndexGenerator.instIsUnseenToSetGenerator (G : IndexGenerator U) (ℒ : ℕ → Set U) :
    (G.toSetGenerator ℒ).IsUnseen := ⟨fun _ _ hw ↦ hw.2⟩

/-- Prefix-simulated output history of an `ElementGenerator` on a finite observed history. -/
def ElementGenerator.outputHistoryAux (G : ElementGenerator U) (hist : List U) : ℕ → List U
  | 0 => []
  | k + 1 => G.outputHistoryAux hist k ++ [G.step (hist.take (k + 1)) (G.outputHistoryAux hist k)]

/-- At step $0$, `ElementGenerator.outputHistoryAux` returns the empty list. -/
@[simp, grind =] lemma ElementGenerator.outputHistoryAux_zero (G : ElementGenerator U)
    (hist : List U) : G.outputHistoryAux hist 0 = [] := by rfl

/-- Recursive step equation for `ElementGenerator.outputHistoryAux` at step $k + 1$. -/
@[simp, grind =] lemma ElementGenerator.outputHistoryAux_succ (G : ElementGenerator U)
    (hist : List U) (k : ℕ) : G.outputHistoryAux hist (k + 1) =
      G.outputHistoryAux hist k ++ [G.step (hist.take (k + 1)) (G.outputHistoryAux hist k)] := by
        rfl

/-- Prefix-simulated output history on $x_{1:m}$ up to $k \le m$ equals online output history. -/
theorem ElementGenerator.outputHistoryAux_seqPrefix_eq (G : ElementGenerator U) (x : ℕ → U)
    {k m : ℕ} (hkm : k ≤ m) : G.outputHistoryAux (seqPrefix x m) k = G.outputHistory x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ElementGenerator.outputHistoryAux, ElementGenerator.outputHistory,
      ih (Nat.le_of_succ_le hkm), seqPrefix_take x hkm]

/-- Singleton set-based generator induced by an `ElementGenerator` $G$. -/
def ElementGenerator.toSetGenerator (G : ElementGenerator U) : SetGenerator U :=
  ⟨fun hist ↦ {w : U | w = G.step hist (G.outputHistoryAux hist (hist.length - 1)) ∧ w ∉ hist}⟩

/-- Evaluation of `G.toSetGenerator.generate` on history `hist`. -/
@[simp, grind =] lemma ElementGenerator.toSetGenerator_generate (G : ElementGenerator U)
    (hist : List U) : G.toSetGenerator.generate hist =
      {w : U | w = G.step hist (G.outputHistoryAux hist (hist.length - 1)) ∧ w ∉ hist} := by rfl

/-- The set-based generator induced by any `ElementGenerator` is unseen-output. -/
instance ElementGenerator.instIsUnseenToSetGenerator (G : ElementGenerator U) :
    G.toSetGenerator.IsUnseen := ⟨fun _ _ hw ↦ hw.2⟩

/-- For non-repeating $G$, `G.toSetGenerator` outputs $\{w_n\}$ at round $n$ on any stream $x$. -/
theorem ElementGenerator.IsNonRepeating.toSetGenerator_outputAt {G : ElementGenerator U}
    (hG : G.IsNonRepeating) (x : ℕ → U) (n : ℕ) :
    G.toSetGenerator.outputAt x n = {G.outputAt x n} := Set.ext fun w ↦ by
  simp only [SetGenerator.outputAt_apply, ElementGenerator.toSetGenerator_generate,
    length_seqPrefix, Nat.add_sub_cancel, G.outputHistoryAux_seqPrefix_eq x (Nat.le_succ n),
    ← ElementGenerator.outputAt_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  exact fun h ↦ h ▸
    mem_enumPrefixSet_iff_mem_seqPrefix.not.mp (hG.outputAt_notMem_enumPrefixSet x n)

/-- Element-based generator over $\mathbb{N}$ induced by a `SetGenerator` via `sInf` selection. -/
noncomputable def SetGenerator.toElementGenerator (G : SetGenerator ℕ) : ElementGenerator ℕ :=
  ⟨fun hist prev ↦ by classical exact (if ({k : ℕ | k ∈ G.generate hist ∧ k ∉ hist ∧
      k ∉ prev}).Nonempty then sInf {k : ℕ | k ∈ G.generate hist ∧ k ∉ hist ∧ k ∉ prev}
    else sInf {k : ℕ | k ∉ hist ∧ k ∉ prev})⟩

/-- Evaluation of `G.toElementGenerator.step` on `(hist, prev)`. -/
lemma SetGenerator.toElementGenerator_step (G : SetGenerator ℕ) (hist prev : List ℕ)
    [Decidable ({k : ℕ | k ∈ G.generate hist ∧ k ∉ hist ∧ k ∉ prev}.Nonempty)] :
    G.toElementGenerator.step hist prev =
      if ({k : ℕ | k ∈ G.generate hist ∧ k ∉ hist ∧ k ∉ prev}).Nonempty then
        sInf {k : ℕ | k ∈ G.generate hist ∧ k ∉ hist ∧ k ∉ prev}
      else sInf {k : ℕ | k ∉ hist ∧ k ∉ prev} := by dsimp [SetGenerator.toElementGenerator]; congr

/-- On a non-empty unseen candidate set at round $n$, `G.toElementGenerator` selects its minimum. -/
theorem SetGenerator.toElementGenerator_outputAt_eq_sInf (G : SetGenerator ℕ) {x : ℕ → ℕ} {n : ℕ}
    (hne : ({k : ℕ | k ∈ G.generate (seqPrefix x (n + 1)) ∧ k ∉ seqPrefix x (n + 1) ∧
      k ∉ G.toElementGenerator.outputHistory x n}).Nonempty) :
    G.toElementGenerator.outputAt x n = sInf {k : ℕ | k ∈ G.generate (seqPrefix x (n + 1)) ∧
      k ∉ seqPrefix x (n + 1) ∧ k ∉ G.toElementGenerator.outputHistory x n} := by
  rw [ElementGenerator.outputAt_apply]; dsimp only [SetGenerator.toElementGenerator]
  split_ifs with h; exacts [rfl, (h hne).elim]

/-- On an empty unseen candidate set at round $n$, `G.toElementGenerator` selects least fresh. -/
theorem SetGenerator.toElementGenerator_outputAt_eq_sInf_of_not_nonempty (G : SetGenerator ℕ)
    {x : ℕ → ℕ} {n : ℕ} (hemp : ¬ ({k : ℕ | k ∈ G.generate (seqPrefix x (n + 1)) ∧
      k ∉ seqPrefix x (n + 1) ∧ k ∉ G.toElementGenerator.outputHistory x n}).Nonempty) :
    G.toElementGenerator.outputAt x n = sInf {k : ℕ | k ∉ seqPrefix x (n + 1) ∧
      k ∉ G.toElementGenerator.outputHistory x n} := by
  rw [ElementGenerator.outputAt_apply]; dsimp only [SetGenerator.toElementGenerator]
  split_ifs with h; exacts [(hemp h).elim, rfl]

/-- On a non-empty unseen candidate set at round $n$, the output belongs to $G(x_{1:n+1})$. -/
theorem SetGenerator.toElementGenerator_outputAt_mem (G : SetGenerator ℕ) {x : ℕ → ℕ} {n : ℕ}
    (hne : ({k : ℕ | k ∈ G.generate (seqPrefix x (n + 1)) ∧ k ∉ seqPrefix x (n + 1) ∧
      k ∉ G.toElementGenerator.outputHistory x n}).Nonempty) :
    G.toElementGenerator.outputAt x n ∈ G.outputAt x n :=
  G.toElementGenerator_outputAt_eq_sInf hne ▸ (Nat.sInf_mem hne).1

/-- Any infinite candidate set $G(x_{1:n+1})$ has an element outside $x_{1:n+1} \cup w_{1:n}$. -/
theorem SetGenerator.nonempty_unseen_of_infinite {G : SetGenerator ℕ} {x : ℕ → ℕ} {n : ℕ}
    (hinf : (G.outputAt x n).Infinite) : ({k : ℕ | k ∈ G.generate (seqPrefix x (n + 1)) ∧
      k ∉ seqPrefix x (n + 1) ∧ k ∉ G.toElementGenerator.outputHistory x n}).Nonempty := by
  rcases (hinf.sdiff (seqPrefix x (n + 1) ++
    G.toElementGenerator.outputHistory x n).toFinset.finite_toSet).nonempty with ⟨w, hwG, hw_not⟩
  rw [Finset.mem_coe, List.mem_toFinset, List.mem_append, not_or] at hw_not
  exact ⟨w, hwG, hw_not.1, hw_not.2⟩

/-- Over $\mathbb{N}$, `G.toElementGenerator` is unconditionally non-repeating. -/
instance SetGenerator.instIsNonRepeatingToElementGenerator (G : SetGenerator ℕ) :
    G.toElementGenerator.IsNonRepeating :=
  ElementGenerator.isNonRepeating_iff.mpr fun x n ↦ by
    have h12 : G.toElementGenerator.outputAt x n ∉ seqPrefix x (n + 1) ∧
        G.toElementGenerator.outputAt x n ∉ G.toElementGenerator.outputHistory x n := by
      by_cases hne : ({k : ℕ | k ∈ G.generate (seqPrefix x (n + 1)) ∧ k ∉ seqPrefix x (n + 1) ∧
          k ∉ G.toElementGenerator.outputHistory x n}).Nonempty
      · exact G.toElementGenerator_outputAt_eq_sInf hne ▸ (Nat.sInf_mem hne).2
      · exact G.toElementGenerator_outputAt_eq_sInf_of_not_nonempty hne ▸ Nat.sInf_mem
          (infinite_not_mem_lists (seqPrefix x (n + 1))
            (G.toElementGenerator.outputHistory x n)).nonempty
    exact ⟨mem_enumPrefixSet_iff_mem_seqPrefix.not.mpr h12.1,
      fun m hm h_eq ↦ h12.2 (ElementGenerator.mem_outputHistory.mpr ⟨m, hm, h_eq.symm⟩)⟩

end LanguageGenerators

section ContaminationRegimes

open Filter Finset

variable {U ι : Type*}

/-- Index-based generation in the limit from $\mathcal{L}$ under enumeration regime `Regime`. -/
def GeneratesInLimitIndexUnder (Regime : Set U → (ℕ → U) → Prop) (G : IndexGenerator U)
    (ℒ : ℕ → Set U) : Prop := ∀ i_star : ℕ, ∀ x : ℕ → U, Regime (ℒ i_star) x →
  ∃ n_star : ℕ, ∀ n ≥ n_star, ℒ (G.outputAt x n) ⊆ ℒ i_star

/-- Characterization of `GeneratesInLimitIndexUnder`. -/
@[grind =] lemma generatesInLimitIndexUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {G : IndexGenerator U} {ℒ : ℕ → Set U} : GeneratesInLimitIndexUnder Regime G ℒ ↔
      ∀ i_star : ℕ, ∀ x : ℕ → U, Regime (ℒ i_star) x →
        ∃ n_star : ℕ, ∀ n ≥ n_star, ℒ (G.outputAt x n) ⊆ ℒ i_star := Iff.rfl

/-- Testing whether $0$ has appeared generates in the limit on $\{\{k \ge 1\}, \mathbb{N}\}$. -/
theorem generatesInLimitIndexUnder_two_lang : GeneratesInLimitIndexUnder IsEnumeration
    (⟨fun hist ↦ if 0 ∈ hist then 1 else 0⟩ : IndexGenerator ℕ)
    (fun i ↦ if i = 0 then {k : ℕ | 1 ≤ k} else Set.univ) := by
  intro i_star x hx; refine ⟨0, fun n _ ↦ ?_⟩
  by_cases hi : i_star = 0
  · subst hi; simp only [IndexGenerator.outputAt_apply, ↓reduceIte]
    have h0 : 0 ∉ seqPrefix x (n + 1) := fun hmem ↦ by
      rcases mem_seqPrefix.mp hmem with ⟨k, _, hk⟩
      have hr : (0 : ℕ) ∈ Set.range x := ⟨k, hk⟩; rw [hx.2] at hr; simp at hr
    simp [h0]
  · simp [hi]

/-- Outputting index $0$ constantly fails generation on $\{\mathbb{N}, \{k \ge 1\}\}$. -/
theorem not_generatesInLimitIndexUnder_const_zero : ¬ GeneratesInLimitIndexUnder IsEnumeration
    (⟨fun _ ↦ 0⟩ : IndexGenerator ℕ) (fun i ↦ if i = 0 then Set.univ else {k : ℕ | 1 ≤ k}) := by
  intro h
  have hx : IsEnumeration {k : ℕ | 1 ≤ k} (fun n ↦ n + 1) :=
    ⟨fun _ _ hab ↦ by dsimp at hab; omega, Set.ext fun k ↦ by
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hn⟩ ↦ by omega, fun hk ↦ ⟨k - 1, by omega⟩⟩⟩
  rcases h 1 (fun n ↦ n + 1) hx with ⟨n_star, hn_star⟩
  have hsub := hn_star n_star le_rfl; simp only [IndexGenerator.outputAt_apply, ↓reduceIte] at hsub
  have h0 : (0 : ℕ) ∈ {k : ℕ | 1 ≤ k} := hsub (Set.mem_univ 0); simp at h0

/-- Element-based generation in the limit from $\mathcal{L}$ under enumeration regime `Regime`. -/
def GeneratesInLimitElementUnder (Regime : Set U → (ℕ → U) → Prop) (G : ElementGenerator U)
    (ℒ : ι → Set U) : Prop := G.IsNonRepeating ∧ ∀ i_star : ι, ∀ x : ℕ → U,
  Regime (ℒ i_star) x → ∃ n_star : ℕ, ∀ n ≥ n_star, G.outputAt x n ∈ ℒ i_star

/-- Characterization of `GeneratesInLimitElementUnder`. -/
@[grind =] lemma generatesInLimitElementUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {G : ElementGenerator U} {ℒ : ι → Set U} : GeneratesInLimitElementUnder Regime G ℒ ↔
      G.IsNonRepeating ∧ ∀ i_star : ι, ∀ x : ℕ → U, Regime (ℒ i_star) x →
        ∃ n_star : ℕ, ∀ n ≥ n_star, G.outputAt x n ∈ ℒ i_star := Iff.rfl

/-- Over $\mathbb{N}$, `leastUnseenElementGenerator` generates in the limit on $\mathbb{N}$. -/
theorem generatesInLimitElementUnder_leastUnseen_univ : GeneratesInLimitElementUnder IsEnumeration
    leastUnseenElementGenerator (fun _ : ℕ ↦ (Set.univ : Set ℕ)) :=
  ⟨inferInstance, fun _ _ _ ↦ ⟨0, fun _ _ ↦ Set.mem_univ _⟩⟩

/-- The constant-zero element generator does not generate in the limit on $\mathbb{N}$. -/
theorem not_generatesInLimitElementUnder_const_zero : ¬ GeneratesInLimitElementUnder IsEnumeration
    (⟨fun _ _ ↦ 0⟩ : ElementGenerator ℕ) (fun _ : ℕ ↦ (Set.univ : Set ℕ)) :=
  fun h ↦ not_isNonRepeating_const_zero h.1

/-- Set-based generation in the limit from $\mathcal{L}$ under enumeration regime `Regime`. -/
def GeneratesInLimitSetUnder (Regime : Set U → (ℕ → U) → Prop) (G : SetGenerator U)
    (ℒ : ι → Set U) : Prop := G.IsUnseen ∧ ∀ i_star : ι, ∀ x : ℕ → U,
  Regime (ℒ i_star) x → ∃ n_star : ℕ, ∀ n ≥ n_star,
    (G.outputAt x n).Nonempty ∧ G.outputAt x n ⊆ ℒ i_star

/-- Characterization of `GeneratesInLimitSetUnder`. -/
@[grind =] lemma generatesInLimitSetUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {G : SetGenerator U} {ℒ : ι → Set U} : GeneratesInLimitSetUnder Regime G ℒ ↔
      G.IsUnseen ∧ ∀ i_star : ι, ∀ x : ℕ → U, Regime (ℒ i_star) x →
        ∃ n_star : ℕ, ∀ n ≥ n_star, (G.outputAt x n).Nonempty ∧ G.outputAt x n ⊆ ℒ i_star := Iff.rfl

/-- Over $\mathbb{N}$, `unseenSetGenerator ℕ` generates in the limit on $\mathbb{N}$. -/
theorem generatesInLimitSetUnder_unseen_univ :
    GeneratesInLimitSetUnder IsEnumeration (unseenSetGenerator ℕ) (fun _ : ℕ ↦ Set.univ) := by
  refine ⟨inferInstance, fun _ x _ ↦ ⟨0, fun n _ ↦ ⟨?_, Set.subset_univ _⟩⟩⟩
  rcases isLanguage_univ_nat.nonempty_sdiff (finite_enumPrefixSet x (n + 1)) with ⟨w, _, hw⟩
  exact ⟨w, mem_enumPrefixSet_iff_mem_seqPrefix.not.mp hw⟩

/-- The empty-set generator does not generate in the limit on $\mathbb{N}$. -/
theorem not_generatesInLimitSetUnder_empty : ¬ GeneratesInLimitSetUnder IsEnumeration
    (⟨fun _ ↦ ∅⟩ : SetGenerator ℕ) (fun _ : ℕ ↦ Set.univ) :=
  fun h ↦ let ⟨n_star, hn⟩ := h.2 0 id isEnumeration_univ_id
    Set.not_nonempty_empty (hn n_star le_rfl).1

/-- Noiseless index-based generation in the limit. -/
abbrev GeneratesInLimitIndex (G : IndexGenerator U) (ℒ : ℕ → Set U) : Prop :=
  GeneratesInLimitIndexUnder IsEnumeration G ℒ

/-- Noiseless element-based generation in the limit. -/
abbrev GeneratesInLimitElement (G : ElementGenerator U) (ℒ : ι → Set U) : Prop :=
  GeneratesInLimitElementUnder IsEnumeration G ℒ

/-- Noiseless set-based generation in the limit. -/
abbrev GeneratesInLimitSet (G : SetGenerator U) (ℒ : ι → Set U) : Prop :=
  GeneratesInLimitSetUnder IsEnumeration G ℒ

/-- Stream $x$ is a noisy enumeration of $L$ if injective with $L \subseteq \mathrm{range}(x)$. -/
def IsNoisyEnumerationOf (L : Set U) (x : ℕ → U) : Prop := Function.Injective x ∧ L ⊆ Set.range x

/-- Characterization of `IsNoisyEnumerationOf`. -/
@[simp, grind =] lemma isNoisyEnumerationOf_iff {L : Set U} {x : ℕ → U} :
    IsNoisyEnumerationOf L x ↔ Function.Injective x ∧ L ⊆ Set.range x := Iff.rfl

/-- Every noiseless enumeration of $L$ is a noisy enumeration of $L$. -/
theorem IsEnumeration.isNoisyEnumerationOf {L : Set U} {x : ℕ → U} (hx : IsEnumeration L x) :
    IsNoisyEnumerationOf L x := ⟨hx.1, hx.2.symm.subset⟩

/-- The identity stream on $\mathbb{N}$ is a noisy enumeration of every $L \subseteq \mathbb{N}$. -/
theorem isNoisyEnumerationOf_id (L : Set ℕ) : IsNoisyEnumerationOf L id :=
  ⟨Function.injective_id, by simp⟩

/-- The successor stream $n \mapsto n + 1$ is not a noisy enumeration of $\mathbb{N}$. -/
theorem not_isNoisyEnumerationOf_univ_succ :
    ¬ IsNoisyEnumerationOf (Set.univ : Set ℕ) (fun n ↦ n + 1) := by
  rintro ⟨_, hsub⟩; rcases hsub (Set.mem_univ 0) with ⟨n, hn⟩; dsimp at hn; omega

/-- Finite-noise enumeration of $L$: noisy enumeration with finite extra elements. -/
def IsFiniteNoiseEnumeration (L : Set U) (x : ℕ → U) : Prop :=
  IsNoisyEnumerationOf L x ∧ (Set.range x \ L).Finite

/-- Characterization of `IsFiniteNoiseEnumeration`. -/
@[simp, grind =] lemma isFiniteNoiseEnumeration_iff {L : Set U} {x : ℕ → U} :
    IsFiniteNoiseEnumeration L x ↔ IsNoisyEnumerationOf L x ∧ (Set.range x \ L).Finite := Iff.rfl

/-- Every noiseless enumeration of $L$ is a finite-noise enumeration of $L$. -/
theorem IsEnumeration.isFiniteNoiseEnumeration {L : Set U} {x : ℕ → U} (hx : IsEnumeration L x) :
    IsFiniteNoiseEnumeration L x :=
  ⟨hx.isNoisyEnumerationOf, by rw [hx.2, sdiff_self]; exact Set.finite_empty⟩

/-- The identity stream on $\mathbb{N}$ is a finite-noise enumeration of $\{k \mid 1 \le k\}$. -/
theorem isFiniteNoiseEnumeration_ici_one_id : IsFiniteNoiseEnumeration {k : ℕ | 1 ≤ k} id :=
  ⟨isNoisyEnumerationOf_id _, (Set.finite_singleton 0).subset fun k hk ↦ by
    simp only [Set.mem_sdiff, Set.range_id, Set.mem_univ, Set.mem_ofPred_eq, true_and] at hk
    simp only [Set.mem_singleton_iff]; omega⟩

/-- The identity stream on $\mathbb{N}$ is not a finite-noise enumeration of the even integers. -/
theorem not_isFiniteNoiseEnumeration_even_id : ¬ IsFiniteNoiseEnumeration {k : ℕ | Even k} id := by
  rintro ⟨_, hfin⟩; refine (Set.infinite_of_injective_forall_mem (f := fun k ↦ 2 * k + 1)
    (fun a b hab ↦ by dsimp at hab; omega) fun k ↦ ?_) hfin
  simp only [Set.mem_sdiff, Set.range_id, Set.mem_univ, Set.mem_ofPred_eq, even_iff_two_dvd,
    true_and]; omega

/-- Arbitrary-omission enumeration of $L$: noiseless enumeration of an infinite subset of $L$. -/
def IsArbitraryOmissionEnumeration (L : Set U) (x : ℕ → U) : Prop :=
  ∃ L_hat ⊆ L, L_hat.Infinite ∧ IsEnumeration L_hat x

/-- Characterization of `IsArbitraryOmissionEnumeration`. -/
@[grind =] lemma isArbitraryOmissionEnumeration_iff {L : Set U} {x : ℕ → U} :
    IsArbitraryOmissionEnumeration L x ↔ ∃ L_hat ⊆ L, L_hat.Infinite ∧ IsEnumeration L_hat x :=
  Iff.rfl

/-- Arbitrary-omission enumeration of $L$ holds iff $x$ is injective with range in $L$. -/
theorem isArbitraryOmissionEnumeration_iff_injective_range_subset {L : Set U} {x : ℕ → U} :
    IsArbitraryOmissionEnumeration L x ↔ Function.Injective x ∧ Set.range x ⊆ L :=
  ⟨fun ⟨_, hsub, _, hinj, rfl⟩ ↦ ⟨hinj, hsub⟩,
    fun ⟨hinj, hsub⟩ ↦ ⟨Set.range x, hsub, Set.infinite_range_of_injective hinj, hinj, rfl⟩⟩

/-- Every noiseless enumeration of $L \subseteq U$ is an arbitrary-omission enumeration of $L$. -/
theorem IsEnumeration.isArbitraryOmissionEnumeration {L : Set U} {x : ℕ → U}
    (hx : IsEnumeration L x) : IsArbitraryOmissionEnumeration L x :=
  isArbitraryOmissionEnumeration_iff_injective_range_subset.mpr ⟨hx.1, hx.2.le⟩

/-- The stream $n \mapsto 2n$ is an arbitrary-omission enumeration of $\mathbb{N}$. -/
theorem isArbitraryOmissionEnumeration_univ_mul_two :
    IsArbitraryOmissionEnumeration (Set.univ : Set ℕ) (fun n ↦ 2 * n) :=
  isArbitraryOmissionEnumeration_iff_injective_range_subset.mpr
    ⟨fun _ _ h ↦ by dsimp at h; omega, Set.subset_univ _⟩

/-- The identity stream on $\mathbb{N}$ is not an arbitrary-omission enumeration of $\emptyset$. -/
theorem not_isArbitraryOmissionEnumeration_empty_id :
    ¬ IsArbitraryOmissionEnumeration (∅ : Set ℕ) id :=
  fun ⟨_, hsub, hinf, _⟩ ↦ not_isLanguage_empty ℕ (Set.subset_empty_iff.mp hsub ▸ hinf)

/-- Element-based upper density $\mu_{\mathrm{up}}(W(G, x), K)$ of $G$ on $(K, x)$. -/
noncomputable def elementUpperDensity (G : ElementGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) : ℝ :=
  upperDensity (elementOutputSet G x) K

/-- Evaluation of `elementUpperDensity G K x`. -/
@[simp, grind =] lemma elementUpperDensity_apply (G : ElementGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    elementUpperDensity G K x = upperDensity (elementOutputSet G x) K := by rfl

/-- Element-based lower density $\mu_{\mathrm{low}}(W(G, x), K)$ of $G$ on $(K, x)$. -/
noncomputable def elementLowerDensity (G : ElementGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) : ℝ :=
  lowerDensity (elementOutputSet G x) K

/-- Evaluation of `elementLowerDensity G K x`. -/
@[simp, grind =] lemma elementLowerDensity_apply (G : ElementGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    elementLowerDensity G K x = lowerDensity (elementOutputSet G x) K := by rfl

/-- Element-based lower density is non-negative. -/
theorem elementLowerDensity_nonneg (G : ElementGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    0 ≤ elementLowerDensity G K x := lowerDensity_nonneg _ K

/-- Element-based lower density is at most element-based upper density. -/
theorem elementLowerDensity_le_elementUpperDensity (G : ElementGenerator ℕ) (K : Set ℕ)
    (x : ℕ → ℕ) : elementLowerDensity G K x ≤ elementUpperDensity G K x :=
  lowerDensity_le_upperDensity _ K

/-- Element-based upper density is at most $1$. -/
theorem elementUpperDensity_le_one (G : ElementGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    elementUpperDensity G K x ≤ 1 := upperDensity_le_one _ K

/-- Element-based lower density is at most $1$. -/
theorem elementLowerDensity_le_one (G : ElementGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    elementLowerDensity G K x ≤ 1 :=
  (elementLowerDensity_le_elementUpperDensity G K x).trans (elementUpperDensity_le_one G K x)

/-- Achievement of element-based upper density $\rho$ under enumeration regime `Regime`. -/
def AchievesElementUpperDensityUnder (Regime : Set ℕ → (ℕ → ℕ) → Prop) (ρ : ℝ)
    (G : ElementGenerator ℕ) (ℒ : ι → Set ℕ) : Prop := GeneratesInLimitElementUnder Regime G ℒ ∧
  ∀ i_star : ι, ∀ x : ℕ → ℕ, Regime (ℒ i_star) x → ρ ≤ elementUpperDensity G (ℒ i_star) x

/-- Characterization of `AchievesElementUpperDensityUnder`. -/
@[grind =] lemma achievesElementUpperDensityUnder_iff {Regime : Set ℕ → (ℕ → ℕ) → Prop}
    {ρ : ℝ} {G : ElementGenerator ℕ} {ℒ : ι → Set ℕ} :
    AchievesElementUpperDensityUnder Regime ρ G ℒ ↔ GeneratesInLimitElementUnder Regime G ℒ ∧
      ∀ i_star : ι, ∀ x : ℕ → ℕ, Regime (ℒ i_star) x → ρ ≤ elementUpperDensity G (ℒ i_star) x :=
  Iff.rfl

/-- Noiseless element-based upper density achievement. -/
abbrev AchievesElementUpperDensity (ρ : ℝ) (G : ElementGenerator ℕ) (ℒ : ι → Set ℕ) : Prop :=
  AchievesElementUpperDensityUnder IsEnumeration ρ G ℒ

/-- Over $\mathbb{N}$, `leastUnseenElementGenerator` achieves element upper density $1 / 2$. -/
theorem achievesElementUpperDensity_half_leastUnseen_univ :
    AchievesElementUpperDensity (1 / 2) leastUnseenElementGenerator
      (fun _ : ℕ ↦ (Set.univ : Set ℕ)) := by
  classical
  refine ⟨generatesInLimitElementUnder_leastUnseen_univ, fun _ x _ ↦ ?_⟩
  have hfreq : ∃ᶠ n in atTop, 1 / 2 ≤ empiricalDensity
      (elementOutputSet leastUnseenElementGenerator x) Set.univ n := by
    rw [frequently_atTop]; intro m₀; let m := max m₀ 1; have hm : 1 ≤ m := le_max_right m₀ 1
    refine ⟨2 * m, by omega, ?_⟩
    have hmem : ∀ k < m, leastUnseenElementGenerator.outputAt x k ∈
        canonicalPrefix Set.univ (2 * m) := fun k hk ↦ by
      have hcard : 2 * ((m - 1) + 1) ≤
          ((Set.univ : Set ℕ) ∩ canonicalPrefix Set.univ (2 * m)).ncard := by
        rw [Set.univ_inter, Set.ncard_coe_finset,
          card_canonicalPrefix_of_infinite Set.infinite_univ]; omega
      rcases exists_mem_inter_canonicalPrefix_notMem hcard (seqPrefix x (k + 1))
        (leastUnseenElementGenerator.outputHistory x k) (by rw [length_seqPrefix]; omega)
        (by rw [ElementGenerator.length_outputHistory]; omega) with ⟨u, ⟨_, hu_pre⟩, hu1, hu2⟩
      refine mem_canonicalPrefix_of_le Set.infinite_univ (Set.mem_univ _) hu_pre ?_
      rw [ElementGenerator.outputAt_apply, leastUnseenElementGenerator_step, Nat.nth_zero]
      exact csInf_le ⟨0, fun _ _ ↦ Nat.zero_le _⟩ ⟨hu1, hu2⟩
    have hcard_le : m ≤ #((canonicalPrefix Set.univ (2 * m)).filter
        (· ∈ elementOutputSet leastUnseenElementGenerator x)) := by
      refine (card_range m).symm.trans_le ((card_image_of_injective _
        (instIsNonRepeatingLeastUnseen.injective_outputAt x)).symm.trans_le
        (card_le_card fun w hw ↦ ?_))
      rcases mem_image.mp hw with ⟨k, hk, rfl⟩
      exact mem_filter.mpr ⟨hmem k (mem_range.mp hk), mem_elementOutputSet_iff.mpr ⟨k, rfl⟩⟩
    rw [empiricalDensity_eq_card_canonicalPrefix_div Set.infinite_univ]
    have h1 : (1 / 2 : ℝ) = (m : ℝ) / ((2 * m : ℕ) : ℝ) := by push_cast; field_simp
    exact h1.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity))
  exact le_limsup_of_frequently_le hfreq (isBoundedUnder_le_empiricalDensity _ Set.univ)

/-- Over $\mathbb{N}$, `leastUnseenElementGenerator` does not achieve element upper density $2$. -/
theorem not_achievesElementUpperDensity_two_leastUnseen_univ :
    ¬ AchievesElementUpperDensity 2 leastUnseenElementGenerator (fun _ : ℕ ↦ Set.univ) := fun h ↦ by
  linarith [h.2 0 id isEnumeration_univ_id,
    elementUpperDensity_le_one leastUnseenElementGenerator Set.univ id]

/-- Set-based upper density $\limsup_{n \to \infty} \mu_{\mathrm{low}}(A_n, K)$ on $(K, x)$. -/
noncomputable def setUpperDensity (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) : ℝ :=
  limsup (fun n ↦ lowerDensity (G.outputAt x n) K) atTop

/-- Evaluation of `setUpperDensity G K x`. -/
@[simp, grind =] lemma setUpperDensity_apply (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    setUpperDensity G K x = limsup (fun n ↦ lowerDensity (G.outputAt x n) K) atTop := by rfl

/-- Set-based lower density $\liminf_{n \to \infty} \mu_{\mathrm{low}}(A_n, K)$ on $(K, x)$. -/
noncomputable def setLowerDensity (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) : ℝ :=
  liminf (fun n ↦ lowerDensity (G.outputAt x n) K) atTop

/-- Evaluation of `setLowerDensity G K x`. -/
@[simp, grind =] lemma setLowerDensity_apply (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    setLowerDensity G K x = liminf (fun n ↦ lowerDensity (G.outputAt x n) K) atTop := by rfl

/-- Roundwise lower densities $\mu_{\mathrm{low}}(A_n, K)$ are bounded above along `atTop`. -/
theorem isBoundedUnder_le_lowerDensity_outputAt (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ lowerDensity (G.outputAt x n) K) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ lowerDensity_le_one _ K)⟩

/-- Roundwise lower densities $\mu_{\mathrm{low}}(A_n, K)$ are bounded below along `atTop`. -/
theorem isBoundedUnder_ge_lowerDensity_outputAt (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ lowerDensity (G.outputAt x n) K) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ lowerDensity_nonneg _ K)⟩

/-- Set-based lower density is non-negative. -/
theorem setLowerDensity_nonneg (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    0 ≤ setLowerDensity G K x :=
  le_liminf_of_le (isBoundedUnder_le_lowerDensity_outputAt G K x).isCobounded_ge
    (Eventually.of_forall fun _ ↦ lowerDensity_nonneg _ K)

/-- Set-based lower density is at most set-based upper density. -/
theorem setLowerDensity_le_setUpperDensity (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    setLowerDensity G K x ≤ setUpperDensity G K x :=
  liminf_le_limsup (isBoundedUnder_le_lowerDensity_outputAt G K x)
    (isBoundedUnder_ge_lowerDensity_outputAt G K x)

/-- Set-based upper density is at most $1$. -/
theorem setUpperDensity_le_one (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    setUpperDensity G K x ≤ 1 :=
  limsup_le_of_le (isBoundedUnder_ge_lowerDensity_outputAt G K x).isCobounded_le
    (Eventually.of_forall fun _ ↦ lowerDensity_le_one _ K)

/-- Set-based lower density is at most $1$. -/
theorem setLowerDensity_le_one (G : SetGenerator ℕ) (K : Set ℕ) (x : ℕ → ℕ) :
    setLowerDensity G K x ≤ 1 :=
  (setLowerDensity_le_setUpperDensity G K x).trans (setUpperDensity_le_one G K x)

/-- Achievement of set-based lower density $\rho$ under enumeration regime `Regime`. -/
def AchievesSetLowerDensityUnder (Regime : Set ℕ → (ℕ → ℕ) → Prop) (ρ : ℝ) (G : SetGenerator ℕ)
    (ℒ : ι → Set ℕ) : Prop := GeneratesInLimitSetUnder Regime G ℒ ∧
  ∀ i_star : ι, ∀ x : ℕ → ℕ, Regime (ℒ i_star) x → ρ ≤ setLowerDensity G (ℒ i_star) x

/-- Characterization of `AchievesSetLowerDensityUnder`. -/
@[grind =] lemma achievesSetLowerDensityUnder_iff {Regime : Set ℕ → (ℕ → ℕ) → Prop} {ρ : ℝ}
    {G : SetGenerator ℕ} {ℒ : ι → Set ℕ} : AchievesSetLowerDensityUnder Regime ρ G ℒ ↔
      GeneratesInLimitSetUnder Regime G ℒ ∧
        ∀ i_star : ι, ∀ x : ℕ → ℕ, Regime (ℒ i_star) x → ρ ≤ setLowerDensity G (ℒ i_star) x :=
  Iff.rfl

/-- Noiseless set-based lower density achievement. -/
abbrev AchievesSetLowerDensity (ρ : ℝ) (G : SetGenerator ℕ) (ℒ : ι → Set ℕ) : Prop :=
  AchievesSetLowerDensityUnder IsEnumeration ρ G ℒ

/-- The empty-set generator does not achieve set-based lower density $0$ on $\mathbb{N}$. -/
theorem not_achievesSetLowerDensity_empty :
    ¬ AchievesSetLowerDensity 0 (⟨fun _ ↦ ∅⟩ : SetGenerator ℕ) (fun _ : ℕ ↦ Set.univ) :=
  fun h ↦ not_generatesInLimitSetUnder_empty h.1

/-- Achievement of approximate breadth under enumeration regime `Regime`. -/
def AchievesApproximateBreadthUnder (Regime : Set U → (ℕ → U) → Prop) (G : SetGenerator U)
    (ℒ : ι → Set U) : Prop := G.IsUnseen ∧ ∀ i_star : ι, ∀ x : ℕ → U,
  Regime (ℒ i_star) x → ∃ n_star : ℕ, ∀ n ≥ n_star, (G.outputAt x n).Nonempty ∧
    G.outputAt x n ⊆ ℒ i_star ∧ (ℒ i_star \ G.outputAt x n).Finite

/-- Characterization of `AchievesApproximateBreadthUnder`. -/
@[grind =] lemma achievesApproximateBreadthUnder_iff {Regime : Set U → (ℕ → U) → Prop}
    {G : SetGenerator U} {ℒ : ι → Set U} : AchievesApproximateBreadthUnder Regime G ℒ ↔
      G.IsUnseen ∧ ∀ i_star : ι, ∀ x : ℕ → U, Regime (ℒ i_star) x → ∃ n_star : ℕ,
        ∀ n ≥ n_star, (G.outputAt x n).Nonempty ∧ G.outputAt x n ⊆ ℒ i_star ∧
          (ℒ i_star \ G.outputAt x n).Finite := Iff.rfl

/-- Noiseless approximate breadth achievement. -/
abbrev AchievesApproximateBreadth (G : SetGenerator U) (ℒ : ι → Set U) : Prop :=
  AchievesApproximateBreadthUnder IsEnumeration G ℒ

/-- Unseen upper-tail generator achieves approximate breadth on $i \mapsto \{n \mid i \le n\}$. -/
theorem achievesApproximateBreadth_ici : AchievesApproximateBreadth
    (⟨fun hist ↦ {w : ℕ | (∃ u ∈ hist, u ≤ w) ∧ w ∉ hist}⟩ : SetGenerator ℕ)
    (fun i : ℕ ↦ {n : ℕ | i ≤ n}) := by
  refine ⟨⟨fun _ _ hw ↦ hw.2⟩, fun i_star x hx ↦ ?_⟩
  have hrange : Set.range x = {n : ℕ | i_star ≤ n} := hx.2
  have hi_mem : i_star ∈ Set.range x := by rw [hrange]; exact Set.mem_ofPred_eq.mpr le_rfl
  rcases hi_mem with ⟨n_star, hn_star⟩; refine ⟨n_star, fun n hn ↦ ?_⟩
  have hout :
      (⟨fun hist ↦ {w : ℕ | (∃ u ∈ hist, u ≤ w) ∧ w ∉ hist}⟩ : SetGenerator ℕ).outputAt x n =
        {w : ℕ | i_star ≤ w} \ enumPrefixSet x (n + 1) := Set.ext fun w ↦ by
    simp only [SetGenerator.outputAt_apply, Set.mem_ofPred_eq, Set.mem_sdiff,
      mem_enumPrefixSet_iff_mem_seqPrefix]
    refine and_congr_left fun _ ↦ ⟨fun ⟨u, hu, huw⟩ ↦ ?_, fun hiw ↦
      ⟨i_star, mem_seqPrefix.mpr ⟨n_star, by omega, hn_star⟩, hiw⟩⟩
    rcases mem_seqPrefix.mp hu with ⟨k, _, rfl⟩
    have hxk : x k ∈ {m : ℕ | i_star ≤ m} := by rw [← hrange]; exact ⟨k, rfl⟩
    exact le_trans (Set.mem_ofPred_eq.mp hxk) huw
  rw [hout]; exact ⟨(hx.isLanguage.sdiff (finite_enumPrefixSet x (n + 1))).nonempty,
    Set.sdiff_subset, (finite_enumPrefixSet x (n + 1)).subset fun _ h ↦
      by by_contra hnot; exact h.2 ⟨h.1, hnot⟩⟩

/-- The empty-set generator does not achieve approximate breadth on $\mathbb{N}$. -/
theorem not_achievesApproximateBreadth_empty :
    ¬ AchievesApproximateBreadth (⟨fun _ ↦ ∅⟩ : SetGenerator ℕ) (fun _ : ℕ ↦ (Set.univ : Set ℕ)) :=
  fun h ↦ let ⟨n_star, hn⟩ := h.2 0 id isEnumeration_univ_id
    Set.not_nonempty_empty (hn n_star le_rfl).1

/-- Boolean query map deciding membership for $\mathcal{L}$: $O(i, w) \iff w \in \mathcal{L}_i$. -/
class DecidesMembership (O : ι → U → Bool) (ℒ : ι → Set U) : Prop where
  /-- A query returns `true` if and only if the element belongs to the corresponding set. -/
  decide_eq_true_iff : ∀ (i : ι) (w : U), O i w = true ↔ w ∈ ℒ i

/-- Characterization of `DecidesMembership`. -/
@[grind =] lemma decidesMembership_iff {O : ι → U → Bool} {ℒ : ι → Set U} :
    DecidesMembership O ℒ ↔ ∀ (i : ι) (w : U), O i w = true ↔ w ∈ ℒ i :=
  ⟨fun h ↦ h.decide_eq_true_iff, fun h ↦ ⟨h⟩⟩

/-- Classical Boolean membership indicator $(i, w) \mapsto \mathrm{decide}(w \in \mathcal{L}_i)$. -/
noncomputable def decideMembership (ℒ : ι → Set U) (i : ι) (w : U) : Bool := by
  classical exact decide (w ∈ ℒ i)

/-- Evaluation of `decideMembership ℒ i w` under a given decidability instance. -/
@[simp, grind =] lemma decideMembership_apply (ℒ : ι → Set U) (i : ι) (w : U)
    [Decidable (w ∈ ℒ i)] : decideMembership ℒ i w = decide (w ∈ ℒ i) := by
  dsimp [decideMembership]; congr

/-- For any family $\mathcal{L}$, `decideMembership ℒ` decides membership for $\mathcal{L}$. -/
instance instDecidesMembershipDecideMembership (ℒ : ι → Set U) :
    DecidesMembership (decideMembership ℒ) ℒ :=
  ⟨fun _ _ ↦ by classical simp [decideMembership_apply]⟩

/-- Computable Boolean `decide` decides membership when each $\mathcal{L}_i$ is decidable. -/
instance instDecidesMembershipDecide (ℒ : ι → Set U) [∀ i w, Decidable (w ∈ ℒ i)] :
    DecidesMembership (fun i w ↦ decide (w ∈ ℒ i)) ℒ := ⟨fun _ _ ↦ decide_eq_true_iff⟩

/-- The identically-false Boolean query map does not decide membership for $\mathbb{N}$. -/
theorem not_decidesMembership_const_false :
    ¬ DecidesMembership (fun (_ : ℕ) (_ : ℕ) ↦ false) (fun _ ↦ Set.univ) :=
  fun h ↦ Bool.false_ne_true ((h.decide_eq_true_iff 0 0).mpr (Set.mem_univ 0))

/-- Index-based generation in the limit under `Regime` converts to set-based generation. -/
theorem GeneratesInLimitIndexUnder.to_set {Regime : Set U → (ℕ → U) → Prop}
    {G : IndexGenerator U} {ℒ : ℕ → Set U} (hL : ∀ i, IsLanguage (ℒ i))
    (hG : GeneratesInLimitIndexUnder Regime G ℒ) :
    GeneratesInLimitSetUnder Regime (G.toSetGenerator ℒ) ℒ :=
  ⟨inferInstance, fun i_star x hx ↦
    let ⟨n_star, hn_star⟩ := hG i_star x hx; ⟨n_star, fun n hn ↦
      let ⟨w, hwL, hwu⟩ := (hL (G.outputAt x n)).nonempty_sdiff (finite_enumPrefixSet x (n + 1))
      ⟨⟨w, hwL, mem_enumPrefixSet_iff_mem_seqPrefix.not.mp hwu⟩, fun _ hw ↦ hn_star n hn hw.1⟩⟩⟩

/-- Any index-based generator generating in the limit from languages converts to a set generator. -/
theorem GeneratesInLimitIndex.to_set {G : IndexGenerator U} {ℒ : ℕ → Set U}
    (hL : ∀ i, IsLanguage (ℒ i)) (hG : GeneratesInLimitIndex G ℒ) :
    GeneratesInLimitSet (G.toSetGenerator ℒ) ℒ := GeneratesInLimitIndexUnder.to_set hL hG

/-- Element-based generation in the limit under `Regime` converts to singleton set generation. -/
theorem GeneratesInLimitElementUnder.to_set {Regime : Set U → (ℕ → U) → Prop}
    {G : ElementGenerator U} {ℒ : ι → Set U} (hG : GeneratesInLimitElementUnder Regime G ℒ) :
    GeneratesInLimitSetUnder Regime G.toSetGenerator ℒ := by
  refine ⟨inferInstance, fun i_star x hx ↦ ?_⟩
  rcases hG.2 i_star x hx with ⟨n_star, hn_star⟩; refine ⟨n_star, fun n hn ↦ ?_⟩
  rw [hG.1.toSetGenerator_outputAt x n]
  exact ⟨Set.singleton_nonempty _, Set.singleton_subset_iff.mpr (hn_star n hn)⟩

/-- Any element-based generator generating in the limit converts to a singleton set generator. -/
theorem GeneratesInLimitElement.to_set {G : ElementGenerator U} {ℒ : ι → Set U}
    (hG : GeneratesInLimitElement G ℒ) : GeneratesInLimitSet G.toSetGenerator ℒ :=
  GeneratesInLimitElementUnder.to_set hG

/-- Set-based generation with eventually infinite outputs converts to element-based generation. -/
theorem GeneratesInLimitSetUnder.to_element {Regime : Set ℕ → (ℕ → ℕ) → Prop} {G : SetGenerator ℕ}
    {ℒ : ι → Set ℕ} (hG : GeneratesInLimitSetUnder Regime G ℒ) (hinf : ∀ i_star : ι, ∀ x : ℕ → ℕ,
      Regime (ℒ i_star) x → ∃ n₀ : ℕ, ∀ n ≥ n₀, (G.outputAt x n).Infinite) :
    GeneratesInLimitElementUnder Regime G.toElementGenerator ℒ :=
  ⟨inferInstance, fun i_star x hx ↦
    let ⟨n₁, hn₁⟩ := hG.2 i_star x hx; let ⟨n₂, hn₂⟩ := hinf i_star x hx
    ⟨max n₁ n₂, fun n hn ↦ (hn₁ n ((le_max_left n₁ n₂).trans hn)).2
      (G.toElementGenerator_outputAt_mem (SetGenerator.nonempty_unseen_of_infinite
        (hn₂ n ((le_max_right n₁ n₂).trans hn))))⟩⟩

/-- Approximate breadth on infinite languages implies set-based lower density $1$. -/
theorem AchievesApproximateBreadthUnder.achievesSetLowerDensityUnder_one
    {Regime : Set ℕ → (ℕ → ℕ) → Prop} {G : SetGenerator ℕ} {ℒ : ι → Set ℕ}
    (hL : ∀ i, (ℒ i).Infinite) (hG : AchievesApproximateBreadthUnder Regime G ℒ) :
    AchievesSetLowerDensityUnder Regime 1 G ℒ :=
  ⟨⟨hG.1, fun i_star x hx ↦ let ⟨n_star, hn⟩ := hG.2 i_star x hx
    ⟨n_star, fun n h ↦ ⟨(hn n h).1, (hn n h).2.1⟩⟩⟩, fun i_star x hx ↦ by
    rcases hG.2 i_star x hx with ⟨n_star, hn_star⟩
    rw [setLowerDensity, ((tendsto_const_nhds (x := (1 : ℝ))).congr'
      (eventually_atTop.mpr ⟨n_star, fun n hn ↦ by
        rcases hn_star n hn with ⟨_, hsub, hfin⟩; symm
        rw [← sdiff_sdiff_right_self.trans (inf_eq_right.mpr hsub),
          lowerDensity_sdiff_finite hfin (hL i_star), lowerDensity_self (hL i_star)]⟩)).liminf_eq]⟩

/-- Unseen upper-tail generator achieves set lower density $1$ on $i \mapsto \{n \mid i \le n\}$. -/
theorem achievesSetLowerDensity_one_ici : AchievesSetLowerDensity 1
    (⟨fun hist ↦ {w : ℕ | (∃ u ∈ hist, u ≤ w) ∧ w ∉ hist}⟩ : SetGenerator ℕ)
    (fun i : ℕ ↦ {n : ℕ | i ≤ n}) :=
  achievesApproximateBreadth_ici.achievesSetLowerDensityUnder_one fun i ↦
    Set.infinite_of_injective_forall_mem (f := (· + i)) (fun _ _ h ↦ by dsimp at h; omega)
      (fun _ ↦ Set.mem_ofPred_eq.mpr (Nat.le_add_left i _))

end ContaminationRegimes

end PaperLib.LanguageIdentification
