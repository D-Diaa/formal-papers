module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# String Attractors, Minimal Factor Coverages, and Minimal Unique Substrings

This module develops reusable combinatorics on finite words `List α` with `[DecidableEq α]`
for $1$-based occurrence positions, factor coverages, string attractors, inclusion-minimal
coverage certificates, minimal unique substrings (MUSs), and two-sided frequency-critical factors:

1. **Occurrence positions and factor coverages**: `List.occPositions w x` ($\mathrm{Occ}_w(x)
   \subseteq [1, |w| + 1]$) and `List.factorCoverage w x` ($\mathrm{Cov}_w(x) \subseteq [1, |w|]$),
   with append, infix, prefix, singleton-disjointness, and self-concatenation (`x ++ x`) laws.
2. **String attractors and minimal-coverage certificates**: `List.IsStringAttractor w Γ`
   (decidable via `List.nonemptyFactors w`), `List.attractors`, `List.minAttractorSize`,
   `List.smallestAttractors`, `List.coverageFamily`, and `List.minCoverages`, together with
   minimal-coverage reduction, canonical irredundancy, antichain uniqueness, and the
   pairwise-disjointness lower bound.
3. **Minimal unique substrings and two-sided frequency criticality**: `List.IsMUS w M`,
   `List.musFinset w`, and `List.IsTwoSidedCritical w x`, with prefix/suffix multiplicity
   characterization and criticality of minimal-coverage representatives.
4. **Symmetries and witnesses**: invariance under injective letterwise maps (`List.map f`), word
   reversal symmetry (`List.reverse`), and concrete witnesses on `List ℕ` and `List Bool`.

## Main declarations

- `List.occPositions`, `List.factorCoverage`, `List.nonemptyFactors`: $1$-based occurrence start
  positions, factor coverage intervals, and finite set of nonempty factors.
- `List.IsStringAttractor`, `List.attractors`, `List.minAttractorSize`, `List.smallestAttractors`:
  string attractor predicate, decidability, finite attractor set, minimum size, and optimal family.
- `List.coverageFamily`, `List.minCoverages`, `List.isStringAttractor_iff_forall_mem_minCoverages`,
  `List.minCoverages_subset_of_attractor_iff`, `List.exists_mem_minCoverages_subset`,
  `List.minCoverages_antichain`, `List.minCoverages_eq_of_subset_of_antichain`,
  `List.le_minAttractorSize_of_pairwise_disjoint`: coverage family, minimal-coverage antichain,
  reduction, canonical irredundancy, antichain uniqueness, and pairwise-disjointness lower bound.
- `List.IsMUS`, `List.musFinset`, `List.IsTwoSidedCritical`,
  `List.isMUS_iff_card_occPositions_prefix_suffix`, `List.IsMUS.isTwoSidedCritical`,
  `List.isTwoSidedCritical_of_mem_minCoverages`,
  `List.isTwoSidedCritical_of_shortest_mem_minCoverages`: minimal unique substrings and two-sided
  frequency-critical representatives.
- `List.occPositions_map_of_injective`, `List.factorCoverage_map_of_injective`,
  `List.isStringAttractor_map_of_injective`, `List.minAttractorSize_map_of_injective`,
  `List.smallestAttractors_map_of_injective`, `List.coverageFamily_map_of_injective`,
  `List.minCoverages_map_of_injective`, `List.musFinset_map_of_injective`,
  `List.isTwoSidedCritical_map_of_injective`: injective letterwise map invariance.
- `List.occPositions_reverse`, `List.factorCoverage_reverse`,
  `List.isStringAttractor_reverse_iff`, `List.minAttractorSize_reverse`,
  `List.smallestAttractors_reverse`: word-reversal symmetry.
-/

@[expose] public section

namespace List

section OccPositionsAndCoverage

variable {α : Type*} [DecidableEq α]

/-- The finset of $1$-based starting positions $p \in [1, |w| + 1]$ where `x` occurs in `w`. -/
def occPositions (w x : List α) : Finset ℕ :=
  (Finset.Icc 1 (w.length + 1)).filter fun p ↦
    p - 1 + x.length ≤ w.length ∧ (w.drop (p - 1)).take x.length = x

/-- Definitional unfolding of `List.occPositions`. -/
theorem occPositions_def (w x : List α) :
    occPositions w x = (Finset.Icc 1 (w.length + 1)).filter fun p ↦
      p - 1 + x.length ≤ w.length ∧ (w.drop (p - 1)).take x.length = x := rfl

@[simp, grind =] theorem mem_occPositions {w x : List α} {p : ℕ} :
    p ∈ occPositions w x ↔
      1 ≤ p ∧ p - 1 + x.length ≤ w.length ∧ (w.drop (p - 1)).take x.length = x := by
  simp only [occPositions_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨⟨h1, _⟩, h⟩ ↦ ⟨h1, h⟩, fun ⟨h1, hlen, ht⟩ ↦ ⟨⟨h1, by omega⟩, hlen, ht⟩⟩

/-- Append characterization: `p ∈ occPositions w x` iff `s ++ x ++ t = w` with `p = s.length + 1`.
-/
theorem occPositions_iff_exists_append {w x : List α} {p : ℕ} :
    p ∈ occPositions w x ↔ ∃ s t : List α, s ++ x ++ t = w ∧ p = s.length + 1 := by
  rw [mem_occPositions]
  constructor
  · rintro ⟨hp, hlen, htake⟩
    refine ⟨w.take (p - 1), w.drop (p - 1 + x.length), ?_, ?_⟩
    · have hdrop : w.drop (p - 1) = x ++ w.drop (p - 1 + x.length) := by
        conv_lhs => rw [← take_append_drop x.length (w.drop (p - 1))]
        rw [htake, drop_drop, Nat.add_comm]
      rw [append_assoc, ← hdrop, take_append_drop]
    · have htake_len : (w.take (p - 1)).length = p - 1 := length_take_of_le (by omega)
      omega
  · rintro ⟨s, t, rfl, rfl⟩
    refine ⟨by omega, by simp only [length_append]; omega, ?_⟩
    rw [Nat.add_sub_cancel, append_assoc, drop_left, take_left]

/-- Every $1$-based occurrence starting position of `x` in `w` lies in `[1, |w| + 1]`. -/
theorem occPositions_subset_Icc (w x : List α) :
    occPositions w x ⊆ Finset.Icc 1 (w.length + 1) := Finset.filter_subset _ _

/-- Every $1$-based occurrence starting position of a nonempty factor `x` lies in `[1, |w|]`. -/
theorem occPositions_ne_nil_subset_Icc {w x : List α} (hx : x ≠ []) :
    occPositions w x ⊆ Finset.Icc 1 w.length := fun p hp ↦ by
  rw [mem_occPositions] at hp; have := length_pos_of_ne_nil hx
  exact Finset.mem_Icc.mpr ⟨hp.1, by omega⟩

/-- `occPositions w x` is nonempty if and only if `x` is a contiguous infix of `w`. -/
theorem occPositions_nonempty_iff_isInfix (w x : List α) :
    (occPositions w x).Nonempty ↔ x <:+: w := by
  simp only [Finset.Nonempty, occPositions_iff_exists_append, IsInfix]
  exact ⟨fun ⟨_, s, t, hst, _⟩ ↦ ⟨s, t, hst⟩, fun ⟨s, t, hst⟩ ↦ ⟨s.length + 1, s, t, hst, rfl⟩⟩

/-- When `w.length < x.length`, `x` has no occurrences in `w`. -/
theorem occPositions_eq_empty_of_lt {w x : List α} (h : w.length < x.length) :
    occPositions w x = ∅ := by
  ext p; simp only [mem_occPositions, Finset.notMem_empty, iff_false]; intro ⟨_, hlen, _⟩; omega

/-- Every index in `[1, |w| + 1]` is an occurrence position of `[]`. -/
@[simp, grind =] theorem occPositions_nil (w : List α) :
    occPositions w [] = Finset.Icc 1 (w.length + 1) := by
  ext p; simp only [mem_occPositions, length_nil, Nat.add_zero, take_zero, and_true, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩

/-- Any prefix `w₁ <+: w₂` satisfies `occPositions w₁ x ⊆ occPositions w₂ x`. -/
theorem occPositions_subset_of_isPrefix {w₁ w₂ : List α} (hw : w₁ <+: w₂) (x : List α) :
    occPositions w₁ x ⊆ occPositions w₂ x := fun _ hp ↦ by
  rcases occPositions_iff_exists_append.mp hp with ⟨s, t, hst, rfl⟩
  rcases hw with ⟨r, rfl⟩
  exact occPositions_iff_exists_append.mpr
    ⟨s, t ++ r, by simpa only [append_assoc] using congrArg (· ++ r) hst, rfl⟩

/-- If `w₁ <+: w₂` and `p ∈ occPositions w₂ x` satisfies `p - 1 + x.length ≤ w₁.length`, then
`p ∈ occPositions w₁ x`. -/
theorem occPositions_of_isPrefix_of_le {w₁ w₂ x : List α} {p : ℕ}
    (hw : w₁ <+: w₂) (hp : p ∈ occPositions w₂ x) (hle : p - 1 + x.length ≤ w₁.length) :
    p ∈ occPositions w₁ x := by
  rw [mem_occPositions] at hp ⊢; rcases hw with ⟨r, rfl⟩
  refine ⟨hp.1, hle, ?_⟩
  have hdrop : ((w₁ ++ r).drop (p - 1)).take x.length = (w₁.drop (p - 1)).take x.length := by
    rw [drop_append_of_le_length (by omega), take_append_of_le_length]; rw [length_drop]; omega
  exact hdrop ▸ hp.2.2

/-- If `u <+: x`, every occurrence position of `x` in `w` is an occurrence position of `u` in `w`.
-/
theorem occPositions_subset_of_factor_isPrefix {w u x : List α} (h : u <+: x) :
    occPositions w x ⊆ occPositions w u := fun _ hp ↦ by
  rcases occPositions_iff_exists_append.mp hp with ⟨s, t, hst, rfl⟩
  rcases h with ⟨r, rfl⟩
  exact occPositions_iff_exists_append.mpr ⟨s, r ++ t, by simpa [append_assoc] using hst, rfl⟩

/-- If `u <:+: v`, then `v` has at most as many occurrences in `w` as `u`. -/
theorem card_occPositions_le_of_isInfix {w u v : List α} (h : u <:+: v) :
    (occPositions w v).card ≤ (occPositions w u).card := by
  rcases h with ⟨s, t, rfl⟩
  refine Finset.card_le_card_of_injOn (· + s.length) ?_ (fun _ _ _ _ hpq ↦ Nat.add_right_cancel hpq)
  intro p hp
  rcases occPositions_iff_exists_append.mp hp with ⟨a, b, hab, rfl⟩
  exact occPositions_iff_exists_append.mpr
    ⟨a ++ s, t ++ b, by simpa [append_assoc] using hab, by simp only [length_append]; omega⟩

/-- The $1$-based coverage $\mathrm{Cov}_w(x) \subseteq [1, |w|]$ of a factor `x` in `w`. -/
def factorCoverage (w x : List α) : Finset ℕ :=
  (occPositions w x).biUnion fun p ↦ Finset.Ico p (p + x.length)

/-- Definitional unfolding of `List.factorCoverage`. -/
theorem factorCoverage_def (w x : List α) :
    factorCoverage w x = (occPositions w x).biUnion fun p ↦ Finset.Ico p (p + x.length) := rfl

@[simp, grind =] theorem mem_factorCoverage {w x : List α} {i : ℕ} :
    i ∈ factorCoverage w x ↔ ∃ p ∈ occPositions w x, p ≤ i ∧ i < p + x.length := by
  simp only [factorCoverage_def, Finset.mem_biUnion, Finset.mem_Ico]

/-- The coverage of `[]` in any word `w` is empty. -/
@[simp, grind =] theorem factorCoverage_nil (w : List α) : factorCoverage w [] = ∅ := by
  ext i; simp only [mem_factorCoverage, length_nil, Nat.add_zero, Finset.notMem_empty, iff_false]
  rintro ⟨p, _, hp1, hp2⟩; omega

/-- Every factor coverage lies in `[1, |w|]`. -/
theorem factorCoverage_subset_Icc (w x : List α) :
    factorCoverage w x ⊆ Finset.Icc 1 w.length := fun _ hi ↦ by
  rcases mem_factorCoverage.mp hi with ⟨p, hp, hpi, hip⟩
  have := mem_occPositions.mp hp; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- For a nonempty factor `x`, every occurrence starting position lies in `factorCoverage w x`. -/
theorem occPositions_subset_factorCoverage {w x : List α} (hx : x ≠ []) :
    occPositions w x ⊆ factorCoverage w x := fun p hp ↦
  mem_factorCoverage.mpr ⟨p, hp, le_rfl, by have := length_pos_of_ne_nil hx; omega⟩

/-- `factorCoverage w x` is nonempty if and only if `x ≠ []` and `x <:+: w`. -/
theorem factorCoverage_nonempty_iff (w x : List α) :
    (factorCoverage w x).Nonempty ↔ x ≠ [] ∧ x <:+: w := by
  constructor
  · rintro ⟨i, hi⟩; rcases mem_factorCoverage.mp hi with ⟨p, hp, hpi, hip⟩
    exact ⟨ne_nil_of_length_pos (by omega), (occPositions_nonempty_iff_isInfix w x).mp ⟨p, hp⟩⟩
  · rintro ⟨hx, hinf⟩
    obtain ⟨p, hp⟩ := (occPositions_nonempty_iff_isInfix w x).mpr hinf
    exact ⟨p, occPositions_subset_factorCoverage hx hp⟩

/-- The coverage of `x ++ x` is contained in the coverage of `x`. -/
theorem factorCoverage_append_self_subset (w x : List α) :
    factorCoverage w (x ++ x) ⊆ factorCoverage w x := fun i hi ↦ by
  rw [mem_factorCoverage] at hi ⊢
  rcases hi with ⟨p, hp, hpi, hip⟩; rw [length_append] at hip
  rcases occPositions_iff_exists_append.mp hp with ⟨s, t, hst, rfl⟩
  by_cases hleft : i < s.length + 1 + x.length
  · exact ⟨s.length + 1, occPositions_iff_exists_append.mpr
      ⟨s, x ++ t, by simpa [append_assoc] using hst, rfl⟩, hpi, hleft⟩
  · exact ⟨(s ++ x).length + 1, occPositions_iff_exists_append.mpr
      ⟨s ++ x, t, by simpa [append_assoc] using hst, rfl⟩,
      by simp only [length_append]; omega, by simp only [length_append]; omega⟩

/-- For `[a]`, `factorCoverage w [a]` coincides with `occPositions w [a]`. -/
@[simp, grind =] theorem factorCoverage_singleton (w : List α) (a : α) :
    factorCoverage w [a] = occPositions w [a] := by
  ext i; simp only [mem_factorCoverage, length_singleton]
  exact ⟨fun ⟨p, hp, hpi, hip⟩ ↦ (show i = p by omega) ▸ hp, fun hi ↦ ⟨i, hi, le_rfl, by omega⟩⟩

/-- Distinct letters have disjoint singleton factor coverages in `w`. -/
theorem factorCoverage_singleton_disjoint_of_ne (w : List α) {a b : α} (hab : a ≠ b) :
    _root_.Disjoint (factorCoverage w [a]) (factorCoverage w [b]) := by
  rw [Finset.disjoint_left]; intro p ha hb
  rw [factorCoverage_singleton, mem_occPositions] at ha hb
  exact hab (head_eq_of_cons_eq (ha.2.2.symm.trans hb.2.2))

end OccPositionsAndCoverage

section StringAttractorsAndCoverages

variable {α : Type*} [DecidableEq α]

/-- The finite set of all nonempty contiguous factors of `w : List α`. -/
def nonemptyFactors (w : List α) : Finset (List α) :=
  (Finset.range w.length).biUnion fun i ↦
    (Finset.Icc 1 (w.length - i)).image fun len ↦ (w.drop i).take len

/-- Definitional unfolding of `List.nonemptyFactors`. -/
theorem nonemptyFactors_def (w : List α) :
    nonemptyFactors w = (Finset.range w.length).biUnion fun i ↦
      (Finset.Icc 1 (w.length - i)).image fun len ↦ (w.drop i).take len := rfl

@[simp, grind =] theorem mem_nonemptyFactors {w x : List α} :
    x ∈ nonemptyFactors w ↔ x ≠ [] ∧ x <:+: w := by
  simp only [nonemptyFactors_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, len, ⟨h1, hlen⟩, rfl⟩
    exact ⟨ne_nil_of_length_pos (by rw [length_take, length_drop]; omega),
      (take_prefix len (w.drop i)).isInfix.trans (drop_suffix i w).isInfix⟩
  · rintro ⟨hx, s, t, hst⟩
    have hlen_w : s.length + x.length + t.length = w.length := by
      simpa only [length_append] using congrArg length hst
    refine ⟨s.length, by have := length_pos_of_ne_nil hx; omega,
      x.length, ⟨length_pos_of_ne_nil hx, by omega⟩, ?_⟩
    rw [← hst, append_assoc, drop_left, take_left]

@[simp, grind =] theorem nonemptyFactors_nil : nonemptyFactors ([] : List α) = ∅ := by ext; simp

/-- `Γ : Finset ℕ` is a string attractor of `w` if `Γ ⊆ [1, |w|]` and `Γ` intersects
`factorCoverage w x` for every nonempty factor `x` of `w`. -/
def IsStringAttractor (w : List α) (Γ : Finset ℕ) : Prop :=
  Γ ⊆ Finset.Icc 1 w.length ∧ ∀ x : List α, x ≠ [] → x <:+: w → (Γ ∩ factorCoverage w x).Nonempty

/-- Definitional unfolding of `List.IsStringAttractor`. -/
theorem isStringAttractor_def (w : List α) (Γ : Finset ℕ) :
    IsStringAttractor w Γ = (Γ ⊆ Finset.Icc 1 w.length ∧
      ∀ x : List α, x ≠ [] → x <:+: w → (Γ ∩ factorCoverage w x).Nonempty) := rfl

/-- Logical characterization of `List.IsStringAttractor`. -/
theorem isStringAttractor_iff {w : List α} {Γ : Finset ℕ} :
    IsStringAttractor w Γ ↔ Γ ⊆ Finset.Icc 1 w.length ∧
      ∀ x : List α, x ≠ [] → x <:+: w → (Γ ∩ factorCoverage w x).Nonempty := Iff.rfl

/-- Finite characterization of `List.IsStringAttractor` over `List.nonemptyFactors w`. -/
theorem isStringAttractor_iff_mem_nonemptyFactors (w : List α) (Γ : Finset ℕ) :
    IsStringAttractor w Γ ↔
      Γ ⊆ Finset.Icc 1 w.length ∧ ∀ x ∈ nonemptyFactors w, (Γ ∩ factorCoverage w x).Nonempty := by
  simp only [isStringAttractor_iff, mem_nonemptyFactors, and_imp]

/-- Decidability of `List.IsStringAttractor w Γ`. -/
instance instDecidablePredIsStringAttractor (w : List α) :
    DecidablePred (IsStringAttractor w) := fun Γ ↦
  decidable_of_iff _ (isStringAttractor_iff_mem_nonemptyFactors w Γ).symm

/-- Every position in a string attractor of `w` lies in `[1, |w|]`. -/
theorem IsStringAttractor.subset_Icc {w : List α} {Γ : Finset ℕ} (hΓ : IsStringAttractor w Γ) :
    Γ ⊆ Finset.Icc 1 w.length := hΓ.1

/-- The full interval `Finset.Icc 1 w.length` is always a string attractor of `w`. -/
theorem isStringAttractor_Icc (w : List α) : IsStringAttractor w (Finset.Icc 1 w.length) := by
  refine ⟨Finset.Subset.rfl, fun x hx hinf ↦ ?_⟩
  obtain ⟨i, hi⟩ := (factorCoverage_nonempty_iff w x).mpr ⟨hx, hinf⟩
  exact ⟨i, Finset.mem_inter.mpr ⟨factorCoverage_subset_Icc w x hi, hi⟩⟩

/-- The finite set of all string attractors of `w : List α`. -/
def attractors (w : List α) : Finset (Finset ℕ) :=
  (Finset.Icc 1 w.length).powerset.filter (IsStringAttractor w)

/-- Definitional unfolding of `List.attractors`. -/
theorem attractors_def (w : List α) :
    attractors w = (Finset.Icc 1 w.length).powerset.filter (IsStringAttractor w) := rfl

@[simp, grind =] theorem mem_attractors {w : List α} {Γ : Finset ℕ} :
    Γ ∈ attractors w ↔ IsStringAttractor w Γ := by
  simp only [attractors_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩

/-- Every word admits at least one string attractor. -/
theorem attractors_nonempty (w : List α) : (attractors w).Nonempty :=
  ⟨Finset.Icc 1 w.length, mem_attractors.mpr (isStringAttractor_Icc w)⟩

/-- The minimum cardinality $\gamma(w)$ of a string attractor of `w : List α`. -/
def minAttractorSize (w : List α) : ℕ :=
  ((attractors w).image Finset.card).min' (Finset.image_nonempty.mpr (attractors_nonempty w))

/-- Definitional unfolding of `List.minAttractorSize`. -/
theorem minAttractorSize_def (w : List α) : minAttractorSize w =
    ((attractors w).image Finset.card).min' (Finset.image_nonempty.mpr (attractors_nonempty w)) :=
  rfl

/-- Every string attractor of `w` has cardinality at least `minAttractorSize w`. -/
theorem minAttractorSize_le {w : List α} {Γ : Finset ℕ} (hΓ : IsStringAttractor w Γ) :
    minAttractorSize w ≤ Γ.card :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨Γ, mem_attractors.mpr hΓ, rfl⟩)

/-- Every word `w` admits a string attractor of cardinality `minAttractorSize w`. -/
theorem exists_isStringAttractor_card_eq_minAttractorSize (w : List α) :
    ∃ Γ : Finset ℕ, IsStringAttractor w Γ ∧ Γ.card = minAttractorSize w := by
  have hmem := Finset.min'_mem ((attractors w).image Finset.card)
    (Finset.image_nonempty.mpr (attractors_nonempty w))
  rcases Finset.mem_image.mp hmem with ⟨Γ, hΓ, hcard⟩
  exact ⟨Γ, mem_attractors.mp hΓ, hcard⟩

/-- The minimum attractor size of `w` is at most `w.length`. -/
theorem minAttractorSize_le_length (w : List α) : minAttractorSize w ≤ w.length := by
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using minAttractorSize_le (isStringAttractor_Icc w)

/-- Every nonempty word has strictly positive minimum attractor size. -/
theorem minAttractorSize_pos {w : List α} (hw : w ≠ []) : 0 < minAttractorSize w := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize w
  rw [← hcard, Finset.card_pos]
  rcases exists_cons_of_ne_nil hw with ⟨a, rest, rfl⟩
  obtain ⟨p, hp⟩ := hΓ.2 [a] (cons_ne_nil a []) ⟨[], rest, rfl⟩
  exact ⟨p, (Finset.mem_inter.mp hp).1⟩

/-- The finite set $\mathcal{A}(w)$ of all smallest string attractors of `w : List α`. -/
def smallestAttractors (w : List α) : Finset (Finset ℕ) :=
  (attractors w).filter fun Γ ↦ Γ.card = minAttractorSize w

/-- Definitional unfolding of `List.smallestAttractors`. -/
theorem smallestAttractors_def (w : List α) :
    smallestAttractors w = (attractors w).filter fun Γ ↦ Γ.card = minAttractorSize w := rfl

@[simp, grind =] theorem mem_smallestAttractors {w : List α} {Γ : Finset ℕ} :
    Γ ∈ smallestAttractors w ↔ IsStringAttractor w Γ ∧ Γ.card = minAttractorSize w := by
  simp only [smallestAttractors_def, Finset.mem_filter, mem_attractors]

/-- Every word has at least one smallest string attractor. -/
theorem smallestAttractors_nonempty (w : List α) : (smallestAttractors w).Nonempty := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize w
  exact ⟨Γ, mem_smallestAttractors.mpr ⟨hΓ, hcard⟩⟩

/-- The family $\mathcal{H}(w)$ of all coverages of nonempty factors of `w : List α`. -/
def coverageFamily (w : List α) : Finset (Finset ℕ) :=
  (nonemptyFactors w).image (factorCoverage w)

/-- Definitional unfolding of `List.coverageFamily`. -/
theorem coverageFamily_def (w : List α) :
    coverageFamily w = (nonemptyFactors w).image (factorCoverage w) := rfl

@[simp, grind =] theorem mem_coverageFamily {w : List α} {C : Finset ℕ} :
    C ∈ coverageFamily w ↔ ∃ x : List α, x ≠ [] ∧ x <:+: w ∧ factorCoverage w x = C := by
  simp only [coverageFamily_def, Finset.mem_image, mem_nonemptyFactors]
  exact ⟨fun ⟨x, ⟨hx, hinf⟩, hC⟩ ↦ ⟨x, hx, hinf, hC⟩,
    fun ⟨x, hx, hinf, hC⟩ ↦ ⟨x, ⟨hx, hinf⟩, hC⟩⟩

/-- Every member of `List.coverageFamily w` is nonempty. -/
theorem nonempty_of_mem_coverageFamily {w : List α} {C : Finset ℕ} (hC : C ∈ coverageFamily w) :
    C.Nonempty := by
  rcases mem_coverageFamily.mp hC with ⟨x, hx, hinf, rfl⟩
  exact (factorCoverage_nonempty_iff w x).mpr ⟨hx, hinf⟩

/-- Every member of `List.coverageFamily w` is a subset of `[1, |w|]`. -/
theorem subset_Icc_of_mem_coverageFamily {w : List α} {C : Finset ℕ} (hC : C ∈ coverageFamily w) :
    C ⊆ Finset.Icc 1 w.length := by
  rcases mem_coverageFamily.mp hC with ⟨x, _, _, rfl⟩
  exact factorCoverage_subset_Icc w x

/-- The subfamily $\mathcal{H}_{\min}(w)$ of inclusion-minimal members of `List.coverageFamily w`.
-/
def minCoverages (w : List α) : Finset (Finset ℕ) :=
  (coverageFamily w).filter fun C ↦ ∀ D ∈ coverageFamily w, D ⊆ C → D = C

/-- Definitional unfolding of `List.minCoverages`. -/
theorem minCoverages_def (w : List α) : minCoverages w =
    (coverageFamily w).filter fun C ↦ ∀ D ∈ coverageFamily w, D ⊆ C → D = C := rfl

@[simp, grind =] theorem mem_minCoverages {w : List α} {C : Finset ℕ} :
    C ∈ minCoverages w ↔ C ∈ coverageFamily w ∧ ∀ D ∈ coverageFamily w, D ⊆ C → D = C := by
  simp only [minCoverages_def, Finset.mem_filter]

/-- Every minimal coverage belongs to `List.coverageFamily w`. -/
theorem minCoverages_subset_coverageFamily (w : List α) :
    minCoverages w ⊆ coverageFamily w := Finset.filter_subset _ _

/-- Every member of `List.coverageFamily w` contains a member of `List.minCoverages w`. -/
theorem exists_mem_minCoverages_subset {w : List α} {C : Finset ℕ} (hC : C ∈ coverageFamily w) :
    ∃ D ∈ minCoverages w, D ⊆ C := by
  let sub := (coverageFamily w).filter fun D ↦ D ⊆ C
  have hsub_ne : sub.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨hC, Finset.Subset.rfl⟩⟩
  let k := (sub.image Finset.card).min' (Finset.image_nonempty.mpr hsub_ne)
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.mem_image.mp
    (Finset.min'_mem (sub.image Finset.card) (Finset.image_nonempty.mpr hsub_ne))
  rw [Finset.mem_filter] at hD_sub
  refine ⟨D, mem_minCoverages.mpr ⟨hD_sub.1, fun E hE hED ↦ ?_⟩, hD_sub.2⟩
  have hEC : E ⊆ C := fun x hx ↦ hD_sub.2 (hED hx)
  have hE_sub : E ∈ sub := Finset.mem_filter.mpr ⟨hE, hEC⟩
  have hk_le : k ≤ E.card :=
    Finset.min'_le (sub.image Finset.card) E.card (Finset.mem_image.mpr ⟨E, hE_sub, rfl⟩)
  exact Finset.eq_of_subset_of_card_le hED (by omega)

/-- Minimal-coverage reduction: `Γ` is a string attractor of `w` if and only if
`Γ ⊆ Finset.Icc 1 w.length` and `Γ` intersects every `C ∈ minCoverages w`. -/
theorem isStringAttractor_iff_forall_mem_minCoverages (w : List α) (Γ : Finset ℕ) :
    IsStringAttractor w Γ ↔
      Γ ⊆ Finset.Icc 1 w.length ∧ ∀ C ∈ minCoverages w, (Γ ∩ C).Nonempty := by
  constructor
  · intro hΓ; refine ⟨hΓ.1, fun C hC ↦ ?_⟩
    rcases mem_coverageFamily.mp (minCoverages_subset_coverageFamily w hC) with ⟨x, hx, hinf, rfl⟩
    exact hΓ.2 x hx hinf
  · rintro ⟨hsub, hhit⟩; refine ⟨hsub, fun x hx hinf ↦ ?_⟩
    obtain ⟨D, hD, hDsub⟩ :=
      exists_mem_minCoverages_subset (mem_coverageFamily.mpr ⟨x, hx, hinf, rfl⟩)
    obtain ⟨p, hp⟩ := hhit D hD
    exact ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1, hDsub (Finset.mem_inter.mp hp).2⟩⟩

/-- Canonical irredundancy: every subfamily `F ⊆ coverageFamily w` characterizing string attractors
of `w` (on subsets of `[1, |w|]`) must contain `minCoverages w`. -/
theorem minCoverages_subset_of_attractor_iff {w : List α} {F : Finset (Finset ℕ)}
    (hF : F ⊆ coverageFamily w)
    (hiff : ∀ Γ : Finset ℕ, Γ ⊆ Finset.Icc 1 w.length →
      (IsStringAttractor w Γ ↔ ∀ C ∈ F, (Γ ∩ C).Nonempty)) :
    minCoverages w ⊆ F := by
  intro C hC; by_contra hnot
  have hdiff_ne : ∀ D ∈ F, (D \ C).Nonempty := fun D hD ↦ Finset.sdiff_nonempty.mpr fun hDC ↦
    hnot ((mem_minCoverages.mp hC).2 D (hF hD) hDC ▸ hD)
  let pick : {D : Finset ℕ // D ∈ F} → ℕ := fun D ↦ (D.1 \ C).min' (hdiff_ne D.1 D.2)
  let Γ : Finset ℕ := F.attach.image pick
  have hΓ_sub : Γ ⊆ Finset.Icc 1 w.length := fun p hp ↦ by
    rcases Finset.mem_image.mp hp with ⟨D, _, rfl⟩
    exact subset_Icc_of_mem_coverageFamily (hF D.2)
      (Finset.mem_sdiff.mp (Finset.min'_mem _ (hdiff_ne D.1 D.2))).1
  have hΓ_hit : ∀ D ∈ F, (Γ ∩ D).Nonempty := fun D hD ↦ ⟨pick ⟨D, hD⟩, Finset.mem_inter.mpr
    ⟨Finset.mem_image.mpr ⟨⟨D, hD⟩, Finset.mem_attach F ⟨D, hD⟩, rfl⟩,
      (Finset.mem_sdiff.mp (Finset.min'_mem _ (hdiff_ne D hD))).1⟩⟩
  obtain ⟨p, hp⟩ := ((isStringAttractor_iff_forall_mem_minCoverages w Γ).mp
    ((hiff Γ hΓ_sub).mpr hΓ_hit)).2 C hC
  rcases Finset.mem_image.mp (Finset.mem_inter.mp hp).1 with ⟨D, _, rfl⟩
  exact (Finset.mem_sdiff.mp (Finset.min'_mem _ (hdiff_ne D.1 D.2))).2
    (Finset.mem_inter.mp hp).2

/-- The minimal coverages `List.minCoverages w` form an inclusion antichain. -/
theorem minCoverages_antichain (w : List α) :
    IsAntichain (· ⊆ ·) (minCoverages w : Set (Finset ℕ)) := fun C hC _ hD hne hCD ↦
  hne ((mem_minCoverages.mp hD).2 C (minCoverages_subset_coverageFamily w hC) hCD)

/-- Any antichain `D ⊆ coverageFamily w` containing `minCoverages w` equals `minCoverages w`. -/
theorem minCoverages_eq_of_subset_of_antichain {w : List α} {D : Finset (Finset ℕ)}
    (hD : D ⊆ coverageFamily w) (hmin : minCoverages w ⊆ D)
    (hanti : IsAntichain (· ⊆ ·) (D : Set (Finset ℕ))) : minCoverages w = D := by
  refine Finset.Subset.antisymm hmin fun E hE ↦ ?_
  obtain ⟨C, hC, hCE⟩ := exists_mem_minCoverages_subset (hD hE)
  exact hanti.eq (hmin hC) hE hCE ▸ hC

/-- Pairwise disjointness lower bound: if `F ⊆ coverageFamily w` is pairwise disjoint, then
`F.card ≤ minAttractorSize w`. -/
theorem le_minAttractorSize_of_pairwise_disjoint {w : List α} {F : Finset (Finset ℕ)}
    (hF : F ⊆ coverageFamily w) (hdisj : (F : Set (Finset ℕ)).PairwiseDisjoint id) :
    F.card ≤ minAttractorSize w := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize w
  rw [← hcard, ← F.card_attach]
  have hhit : ∀ C ∈ F, (Γ ∩ C).Nonempty := fun C hC ↦ by
    rcases mem_coverageFamily.mp (hF hC) with ⟨x, hx, hinf, rfl⟩; exact hΓ.2 x hx hinf
  refine Finset.card_le_card_of_injOn
    (fun C : {C : Finset ℕ // C ∈ F} ↦ (Γ ∩ C.1).min' (hhit C.1 C.2))
    (fun C _ ↦ (Finset.mem_inter.mp (Finset.min'_mem _ (hhit C.1 C.2))).1) ?_
  intro C₁ _ C₂ _ heq
  have h1 := (Finset.mem_inter.mp (Finset.min'_mem _ (hhit C₁.1 C₁.2))).2
  have h2 := (Finset.mem_inter.mp (Finset.min'_mem _ (hhit C₂.1 C₂.2))).2
  dsimp only at heq; rw [heq] at h1; by_contra hne
  exact Finset.disjoint_left.mp (hdisj C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h))) h1 h2

end StringAttractorsAndCoverages

section MUSAndTwoSidedCritical

private theorem isInfix_dropLast_or_drop_one {α : Type*} {u M : List α}
    (hinf : u <:+: M) (hne : u ≠ M) : u <:+: M.dropLast ∨ u <:+: M.drop 1 := by
  rcases hinf with ⟨s, t, hst⟩
  by_cases ht : t = []
  · subst ht; rw [append_nil] at hst
    have hs : s ≠ [] := fun h ↦ hne (by simpa [h] using hst)
    rcases exists_cons_of_ne_nil hs with ⟨a, s', rfl⟩
    rw [← hst, cons_append, drop_succ_cons, drop_zero]; exact Or.inr ⟨s', [], by simp⟩
  · rw [← hst, dropLast_append_of_ne_nil ht]; exact Or.inl ⟨s, t.dropLast, rfl⟩

variable {α : Type*} [DecidableEq α]

private theorem occPositions_dropLast_eq_of_card_le {w x : List α}
    (hle : (occPositions w x.dropLast).card ≤ (occPositions w x).card) :
    occPositions w x.dropLast = occPositions w x :=
  (Finset.eq_of_subset_of_card_le
    (occPositions_subset_of_factor_isPrefix (dropLast_prefix x)) hle).symm

private theorem occPositions_drop_one_eq_image_of_card_le {w x : List α}
    (hx : 2 ≤ x.length) (hle : (occPositions w (x.drop 1)).card ≤ (occPositions w x).card) :
    occPositions w (x.drop 1) = (occPositions w x).image (· + 1) := by
  have hsub : (occPositions w x).image (· + 1) ⊆ occPositions w (x.drop 1) := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases occPositions_iff_exists_append.mp hp with ⟨s, t, hst, rfl⟩
    rcases exists_cons_of_ne_nil (ne_nil_of_length_pos (by omega : 0 < x.length)) with
      ⟨a, u, hxa⟩
    rw [show x.drop 1 = u from by rw [hxa]; rfl]
    exact occPositions_iff_exists_append.mpr
      ⟨s ++ [a], t, by simpa [hxa, append_assoc] using hst,
        by simp only [length_append, length_singleton]⟩
  have hcard : (occPositions w (x.drop 1)).card ≤ ((occPositions w x).image (· + 1)).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)]; exact hle
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private theorem factorCoverage_dropLast_subset_of_occ_eq {w x : List α}
    (hocc : occPositions w x.dropLast = occPositions w x) :
    factorCoverage w x.dropLast ⊆ factorCoverage w x := fun _ hi ↦ by
  rcases mem_factorCoverage.mp hi with ⟨p, hp, hpi, hip⟩
  rw [hocc] at hp; rw [length_dropLast] at hip
  exact mem_factorCoverage.mpr ⟨p, hp, hpi, by omega⟩

private theorem factorCoverage_drop_one_subset_of_occ_eq {w x : List α}
    (hocc : occPositions w (x.drop 1) = (occPositions w x).image (· + 1)) :
    factorCoverage w (x.drop 1) ⊆ factorCoverage w x := fun _ hi ↦ by
  rcases mem_factorCoverage.mp hi with ⟨q, hq, hqi, hiq⟩
  rw [hocc, Finset.mem_image] at hq; rcases hq with ⟨p, hp, rfl⟩; rw [length_drop] at hiq
  exact mem_factorCoverage.mpr ⟨p, hp, by omega, by omega⟩

/-- A factor `M` of `w` is a minimal unique substring (`IsMUS w M`) if `M ≠ []`, `M` occurs
exactly once in `w`, and every nonempty proper factor of `M` occurs at least twice in `w`. -/
def IsMUS (w M : List α) : Prop :=
  M ≠ [] ∧ M <:+: w ∧ (occPositions w M).card = 1 ∧
    ∀ u : List α, u ≠ [] → u <:+: M → u ≠ M → 2 ≤ (occPositions w u).card

/-- Definitional unfolding of `List.IsMUS`. -/
theorem isMUS_def (w M : List α) :
    IsMUS w M = (M ≠ [] ∧ M <:+: w ∧ (occPositions w M).card = 1 ∧
      ∀ u : List α, u ≠ [] → u <:+: M → u ≠ M → 2 ≤ (occPositions w u).card) := rfl

/-- Logical characterization of `List.IsMUS`. -/
theorem isMUS_iff {w M : List α} :
    IsMUS w M ↔ M ≠ [] ∧ M <:+: w ∧ (occPositions w M).card = 1 ∧
      ∀ u : List α, u ≠ [] → u <:+: M → u ≠ M → 2 ≤ (occPositions w u).card := Iff.rfl

/-- Finite characterization of `List.IsMUS` over `List.nonemptyFactors M`. -/
theorem isMUS_iff_mem_nonemptyFactors (w M : List α) :
    IsMUS w M ↔ M ≠ [] ∧ M <:+: w ∧ (occPositions w M).card = 1 ∧
      ∀ u ∈ nonemptyFactors M, u ≠ M → 2 ≤ (occPositions w u).card := by
  simp only [isMUS_iff, mem_nonemptyFactors, and_imp]

/-- Decidability of `List.IsMUS w M`. -/
instance instDecidablePredIsMUS (w : List α) : DecidablePred (IsMUS w) := fun M ↦
  decidable_of_iff _ (isMUS_iff_mem_nonemptyFactors w M).symm

/-- The finite set of all minimal unique substrings of `w : List α`. -/
def musFinset (w : List α) : Finset (List α) := (nonemptyFactors w).filter (IsMUS w)

/-- Definitional unfolding of `List.musFinset`. -/
theorem musFinset_def (w : List α) : musFinset w = (nonemptyFactors w).filter (IsMUS w) := rfl

@[simp, grind =] theorem mem_musFinset {w M : List α} : M ∈ musFinset w ↔ IsMUS w M := by
  simp only [musFinset_def, Finset.mem_filter, mem_nonemptyFactors]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- Prefix/suffix multiplicity characterization of `List.IsMUS`. -/
theorem isMUS_iff_card_occPositions_prefix_suffix (w M : List α) :
    IsMUS w M ↔
      M ≠ [] ∧ M <:+: w ∧ (occPositions w M).card = 1 ∧
        2 ≤ (occPositions w M.dropLast).card ∧ 2 ≤ (occPositions w (M.drop 1)).card := by
  constructor
  · rintro ⟨hM_ne, hM_inf, hM_card, hprop⟩
    have hw_pos : 1 ≤ w.length := by
      have := hM_inf.length_le; have := length_pos_of_ne_nil hM_ne; omega
    refine ⟨hM_ne, hM_inf, hM_card, ?_, ?_⟩
    · by_cases hlen : M.length ≤ 1
      · rw [show M.dropLast = [] from length_eq_zero_iff.mp (by rw [length_dropLast]; omega),
          occPositions_nil, Nat.card_Icc]
        omega
      · exact hprop M.dropLast (ne_nil_of_length_pos (by rw [length_dropLast]; omega))
          (dropLast_prefix M).isInfix fun h ↦ by
            have := congrArg length h; rw [length_dropLast] at this; omega
    · by_cases hlen : M.length ≤ 1
      · rw [drop_eq_nil_of_le hlen, occPositions_nil, Nat.card_Icc]; omega
      · exact hprop (M.drop 1) (ne_nil_of_length_pos (by rw [length_drop]; omega))
          (drop_suffix 1 M).isInfix fun h ↦ by
            have := congrArg length h; rw [length_drop] at this; omega
  · rintro ⟨hM_ne, hM_inf, hM_card, hdl, hd1⟩
    refine ⟨hM_ne, hM_inf, hM_card, fun u _ hu_inf hu_ne_M ↦ ?_⟩
    rcases isInfix_dropLast_or_drop_one hu_inf hu_ne_M with h_dl | h_d1
    · exact hdl.trans (card_occPositions_le_of_isInfix h_dl)
    · exact hd1.trans (card_occPositions_le_of_isInfix h_d1)

/-- `x` is two-sided frequency-critical (`IsTwoSidedCritical w x`) if `2 ≤ x.length`, `x <:+: w`,
and deleting either `x`'s last symbol or first symbol strictly increases occurrence multiplicity. -/
def IsTwoSidedCritical (w x : List α) : Prop :=
  2 ≤ x.length ∧ x <:+: w ∧
    (occPositions w x).card < (occPositions w x.dropLast).card ∧
    (occPositions w x).card < (occPositions w (x.drop 1)).card

/-- Definitional unfolding of `List.IsTwoSidedCritical`. -/
theorem isTwoSidedCritical_def (w x : List α) :
    IsTwoSidedCritical w x = (2 ≤ x.length ∧ x <:+: w ∧
      (occPositions w x).card < (occPositions w x.dropLast).card ∧
      (occPositions w x).card < (occPositions w (x.drop 1)).card) := rfl

/-- Logical characterization of `List.IsTwoSidedCritical`. -/
theorem isTwoSidedCritical_iff {w x : List α} :
    IsTwoSidedCritical w x ↔ 2 ≤ x.length ∧ x <:+: w ∧
      (occPositions w x).card < (occPositions w x.dropLast).card ∧
      (occPositions w x).card < (occPositions w (x.drop 1)).card := Iff.rfl

/-- Every minimal unique substring of length at least `2` is two-sided frequency-critical. -/
theorem IsMUS.isTwoSidedCritical {w M : List α} (hM : IsMUS w M) (hlen : 2 ≤ M.length) :
    IsTwoSidedCritical w M := by
  rcases (isMUS_iff_card_occPositions_prefix_suffix w M).mp hM with ⟨_, hinf, hcard, hdl, hd1⟩
  exact ⟨hlen, hinf, by omega, by omega⟩

/-- Every factor `x` of length at least `2` whose coverage is in `List.minCoverages w` is
two-sided frequency-critical. -/
theorem isTwoSidedCritical_of_mem_minCoverages {w x : List α}
    (hx : 2 ≤ x.length) (hmin : factorCoverage w x ∈ minCoverages w) :
    IsTwoSidedCritical w x := by
  have hinf : x <:+: w := ((factorCoverage_nonempty_iff w x).mp
    (nonempty_of_mem_coverageFamily (minCoverages_subset_coverageFamily w hmin))).2
  have hne : (occPositions w x).Nonempty := (occPositions_nonempty_iff_isInfix w x).mpr hinf
  refine ⟨hx, hinf, ?_, ?_⟩
  · by_contra hnot
    have hocc := occPositions_dropLast_eq_of_card_le (Nat.le_of_not_lt hnot)
    have heq := (mem_minCoverages.mp hmin).2 _ (mem_coverageFamily.mpr ⟨x.dropLast,
      ne_nil_of_length_pos (by rw [length_dropLast]; omega),
      (dropLast_prefix x).isInfix.trans hinf, rfl⟩) (factorCoverage_dropLast_subset_of_occ_eq hocc)
    have hcov : (occPositions w x).max' hne + x.length - 1 ∈ factorCoverage w x :=
      mem_factorCoverage.mpr ⟨_, Finset.max'_mem _ hne, by omega, by omega⟩
    rw [← heq, mem_factorCoverage] at hcov
    rcases hcov with ⟨q, hq, _, hqi⟩; rw [hocc] at hq
    have := Finset.le_max' _ q hq; rw [length_dropLast] at hqi; omega
  · by_contra hnot
    have hocc := occPositions_drop_one_eq_image_of_card_le hx (Nat.le_of_not_lt hnot)
    have heq := (mem_minCoverages.mp hmin).2 _ (mem_coverageFamily.mpr ⟨x.drop 1,
      ne_nil_of_length_pos (by rw [length_drop]; omega),
      (drop_suffix 1 x).isInfix.trans hinf, rfl⟩) (factorCoverage_drop_one_subset_of_occ_eq hocc)
    have hcov : (occPositions w x).min' hne ∈ factorCoverage w x :=
      mem_factorCoverage.mpr ⟨_, Finset.min'_mem _ hne, le_rfl, by omega⟩
    rw [← heq, mem_factorCoverage] at hcov
    rcases hcov with ⟨q, hq, hqi, _⟩; rw [hocc, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩; have := Finset.min'_le _ p hp; omega

/-- Shortest-representative critical lemma: if `x` has length at least `2`, represents a minimal
coverage in `List.minCoverages w`, and has minimum length among all nonempty representatives of
`factorCoverage w x`, then `x` is two-sided frequency-critical. -/
theorem isTwoSidedCritical_of_shortest_mem_minCoverages {w x : List α}
    (hx : 2 ≤ x.length) (hmin : factorCoverage w x ∈ minCoverages w)
    (hshort : ∀ y : List α, y ≠ [] → y <:+: w →
      factorCoverage w y = factorCoverage w x → x.length ≤ y.length) :
    IsTwoSidedCritical w x := by
  have hinf : x <:+: w := ((factorCoverage_nonempty_iff w x).mp
    (nonempty_of_mem_coverageFamily (minCoverages_subset_coverageFamily w hmin))).2
  refine ⟨hx, hinf, ?_, ?_⟩
  · by_contra hnot
    have hdl_ne : x.dropLast ≠ [] := ne_nil_of_length_pos (by rw [length_dropLast]; omega)
    have hdl_inf : x.dropLast <:+: w := (dropLast_prefix x).isInfix.trans hinf
    have heq := (mem_minCoverages.mp hmin).2 _ (mem_coverageFamily.mpr
      ⟨x.dropLast, hdl_ne, hdl_inf, rfl⟩) (factorCoverage_dropLast_subset_of_occ_eq
        (occPositions_dropLast_eq_of_card_le (Nat.le_of_not_lt hnot)))
    have hlen := hshort x.dropLast hdl_ne hdl_inf heq; rw [length_dropLast] at hlen; omega
  · by_contra hnot
    have hd1_ne : x.drop 1 ≠ [] := ne_nil_of_length_pos (by rw [length_drop]; omega)
    have hd1_inf : x.drop 1 <:+: w := (drop_suffix 1 x).isInfix.trans hinf
    have heq := (mem_minCoverages.mp hmin).2 _ (mem_coverageFamily.mpr
      ⟨x.drop 1, hd1_ne, hd1_inf, rfl⟩) (factorCoverage_drop_one_subset_of_occ_eq
        (occPositions_drop_one_eq_image_of_card_le hx (Nat.le_of_not_lt hnot)))
    have hlen := hshort (x.drop 1) hd1_ne hd1_inf heq; rw [length_drop] at hlen; omega

end MUSAndTwoSidedCritical

section InjectiveMapInvariance

private theorem isInfix_map_iff {α β : Type*} {f : α → β} {w : List α} {y : List β} :
    y <:+: w.map f ↔ ∃ x : List α, x <:+: w ∧ x.map f = y := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hlen : s.length + y.length + t.length = w.length := by
      simpa only [length_append, length_map] using congrArg length hst
    refine ⟨(w.drop s.length).take y.length,
      (take_prefix _ _).isInfix.trans (drop_suffix _ _).isInfix, ?_⟩
    rw [map_take, map_drop, ← hst, append_assoc, drop_left, take_left]
  · rintro ⟨x, hinf, rfl⟩; exact hinf.map f

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Injective letterwise maps preserve `List.occPositions`. -/
theorem occPositions_map_of_injective {f : α → β} (hf : Function.Injective f) (w x : List α) :
    occPositions (w.map f) (x.map f) = occPositions w x := by
  ext p
  simp only [mem_occPositions, length_map, ← map_drop, ← map_take,
    (List.map_injective_iff.mpr hf).eq_iff]

/-- Injective letterwise maps preserve `List.factorCoverage`. -/
theorem factorCoverage_map_of_injective {f : α → β} (hf : Function.Injective f) (w x : List α) :
    factorCoverage (w.map f) (x.map f) = factorCoverage w x := by
  simp only [factorCoverage_def, occPositions_map_of_injective hf, length_map]

/-- Letterwise maps commute with `List.nonemptyFactors`. -/
theorem nonemptyFactors_map (f : α → β) (w : List α) :
    nonemptyFactors (w.map f) = (nonemptyFactors w).image (List.map f) := by
  ext y; simp only [mem_nonemptyFactors, Finset.mem_image, isInfix_map_iff]
  exact ⟨fun ⟨hy, x, hinf, hx⟩ ↦ ⟨x, ⟨fun h ↦ hy (by subst hx; simp [h]), hinf⟩, hx⟩,
    fun ⟨x, ⟨hx, hinf⟩, hx'⟩ ↦ ⟨by subst hx'; simpa using hx, x, hinf, hx'⟩⟩

/-- Injective letterwise maps preserve `List.IsStringAttractor`. -/
theorem isStringAttractor_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) (Γ : Finset ℕ) :
    IsStringAttractor (w.map f) Γ ↔ IsStringAttractor w Γ := by
  simp only [isStringAttractor_iff, length_map]
  constructor
  · rintro ⟨hsub, hcov⟩; refine ⟨hsub, fun x hx hinf ↦ ?_⟩
    rw [← factorCoverage_map_of_injective hf]
    exact hcov (x.map f) (by simpa using hx) (hinf.map f)
  · rintro ⟨hsub, hcov⟩; refine ⟨hsub, fun y hy hinf ↦ ?_⟩
    rcases isInfix_map_iff.mp hinf with ⟨x, hx_inf, rfl⟩
    rw [factorCoverage_map_of_injective hf]
    exact hcov x (fun hx ↦ hy (by subst hx; rfl)) hx_inf

/-- Injective letterwise maps preserve `List.attractors`. -/
theorem attractors_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    attractors (w.map f) = attractors w := by
  ext Γ; simp only [mem_attractors, isStringAttractor_map_of_injective hf]

/-- Injective letterwise maps preserve `List.minAttractorSize`. -/
theorem minAttractorSize_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    minAttractorSize (w.map f) = minAttractorSize w := by
  simp only [minAttractorSize_def, attractors_map_of_injective hf]

/-- Injective letterwise maps preserve `List.smallestAttractors`. -/
theorem smallestAttractors_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    smallestAttractors (w.map f) = smallestAttractors w := by
  ext Γ; simp only [mem_smallestAttractors, isStringAttractor_map_of_injective hf,
    minAttractorSize_map_of_injective hf]

/-- Injective letterwise maps preserve `List.coverageFamily`. -/
theorem coverageFamily_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    coverageFamily (w.map f) = coverageFamily w := by
  ext C; simp only [coverageFamily_def, nonemptyFactors_map, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hC⟩ ↦
      ⟨x, hx, (factorCoverage_map_of_injective hf w x).symm.trans hC⟩,
    fun ⟨x, hx, hC⟩ ↦ ⟨x.map f, ⟨x, hx, rfl⟩, (factorCoverage_map_of_injective hf w x).trans hC⟩⟩

/-- Injective letterwise maps preserve `List.minCoverages`. -/
theorem minCoverages_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    minCoverages (w.map f) = minCoverages w := by
  ext C; simp only [mem_minCoverages, coverageFamily_map_of_injective hf]

/-- Injective letterwise maps preserve `List.IsMUS`. -/
theorem isMUS_map_iff_of_injective {f : α → β} (hf : Function.Injective f) (w M : List α) :
    IsMUS (w.map f) (M.map f) ↔ IsMUS w M := by
  simp only [isMUS_iff, ne_eq, map_eq_nil_iff, isInfix_map_iff, occPositions_map_of_injective hf]
  constructor
  · rintro ⟨hM_ne, ⟨M', hinf, hM'⟩, hcard, hprop⟩
    obtain rfl : M' = M := (List.map_injective_iff.mpr hf) hM'
    refine ⟨hM_ne, hinf, hcard, fun u hu_ne hu_inf hu_M ↦ ?_⟩
    rw [← occPositions_map_of_injective hf]
    exact hprop (u.map f) (by simpa using hu_ne) ⟨u, hu_inf, rfl⟩
      (fun h ↦ hu_M ((List.map_injective_iff.mpr hf) h))
  · rintro ⟨hM_ne, hM_inf, hcard, hprop⟩
    refine ⟨hM_ne, ⟨M, hM_inf, rfl⟩, hcard, fun v hv_ne ⟨u, hu_inf, huf⟩ hv_M ↦ ?_⟩
    subst huf; rw [occPositions_map_of_injective hf]
    exact hprop u (by simpa using hv_ne) hu_inf (fun h ↦ hv_M (congrArg (List.map f) h))

/-- Injective letterwise maps commute with `List.musFinset`. -/
theorem musFinset_map_of_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    musFinset (w.map f) = (musFinset w).image (List.map f) := by
  ext M'; simp only [mem_musFinset, Finset.mem_image]
  constructor
  · intro hM'; rcases isInfix_map_iff.mp hM'.2.1 with ⟨M, _, rfl⟩
    exact ⟨M, (isMUS_map_iff_of_injective hf w M).mp hM', rfl⟩
  · rintro ⟨M, hM, rfl⟩; exact (isMUS_map_iff_of_injective hf w M).mpr hM

/-- Injective letterwise maps preserve `List.IsTwoSidedCritical`. -/
theorem isTwoSidedCritical_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w x : List α) :
    IsTwoSidedCritical (w.map f) (x.map f) ↔ IsTwoSidedCritical w x := by
  simp only [isTwoSidedCritical_iff, length_map, isInfix_map_iff,
    ← map_dropLast, ← map_drop, occPositions_map_of_injective hf]
  exact ⟨fun ⟨hx, ⟨x', hinf, hx'⟩, hdl, hd1⟩ ↦
      ⟨hx, (List.map_injective_iff.mpr hf) hx' ▸ hinf, hdl, hd1⟩,
    fun ⟨hx, hinf, hdl, hd1⟩ ↦ ⟨hx, ⟨x, hinf, rfl⟩, hdl, hd1⟩⟩

end InjectiveMapInvariance

section ReversalSymmetry

variable {α : Type*} [DecidableEq α]

/-- Word-reversal symmetry of `List.occPositions`: occurrences of `x.reverse` in `w.reverse`
reflect `p ∈ occPositions w x` via `p ↦ w.length + 2 - (p + x.length)`. -/
theorem occPositions_reverse (w x : List α) :
    occPositions w.reverse x.reverse =
      (occPositions w x).image fun p ↦ w.length + 2 - (p + x.length) := by
  ext q; simp only [Finset.mem_image, occPositions_iff_exists_append]
  constructor
  · rintro ⟨s', t', hst', rfl⟩
    have hrev : t'.reverse ++ x ++ s'.reverse = w := by
      simpa only [reverse_append, reverse_reverse, append_assoc] using congrArg reverse hst'
    have := congrArg length hrev; simp only [length_append, length_reverse] at this
    exact ⟨t'.reverse.length + 1, ⟨t'.reverse, s'.reverse, hrev, rfl⟩,
      by rw [length_reverse]; omega⟩
  · rintro ⟨p, ⟨s, t, hst, rfl⟩, rfl⟩
    have hrev : t.reverse ++ x.reverse ++ s.reverse = w.reverse := by
      simpa only [reverse_append, append_assoc] using congrArg reverse hst
    have := congrArg length hst; simp only [length_append] at this
    exact ⟨t.reverse, s.reverse, hrev, by rw [length_reverse]; omega⟩

/-- Word-reversal symmetry of `List.factorCoverage`: reversing both `w` and `x` reflects
`factorCoverage w x` via `i ↦ w.length + 1 - i`. -/
theorem factorCoverage_reverse (w x : List α) :
    factorCoverage w.reverse x.reverse =
      (factorCoverage w x).image fun i ↦ w.length + 1 - i := by
  ext j; simp only [mem_factorCoverage, occPositions_reverse, Finset.mem_image, length_reverse]
  constructor
  · rintro ⟨q, ⟨p, hp, rfl⟩, hqj, hjq⟩; have hp_b := mem_occPositions.mp hp
    exact ⟨w.length + 1 - j, ⟨p, hp, by omega, by omega⟩, by omega⟩
  · rintro ⟨i, ⟨p, hp, hpi, hip⟩, rfl⟩; have hp_b := mem_occPositions.mp hp
    exact ⟨w.length + 2 - (p + x.length), ⟨p, hp, rfl⟩, by omega, by omega⟩

private theorem nonempty_inter_image_sub_iff {N : ℕ} {Γ C : Finset ℕ}
    (hC : C ⊆ Finset.Icc 1 N) :
    ((Γ.image fun p ↦ N + 1 - p) ∩ (C.image fun i ↦ N + 1 - i)).Nonempty ↔
      (Γ ∩ C).Nonempty := by
  constructor
  · rintro ⟨j, hj⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hj).1 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hj).2 with ⟨i, hi, hij⟩
    have := Finset.mem_Icc.mp (hC hi)
    exact ⟨i, Finset.mem_inter.mpr ⟨(show p = i by omega) ▸ hp, hi⟩⟩
  · rintro ⟨p, hp⟩
    exact ⟨N + 1 - p, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).1,
      rfl⟩, Finset.mem_image.mpr ⟨p, (Finset.mem_inter.mp hp).2, rfl⟩⟩⟩

private theorem image_sub_subset_Icc_iff {N : ℕ} {Γ : Finset ℕ} :
    (Γ.image fun p ↦ N + 1 - p) ⊆ Finset.Icc 1 N ↔ Γ ⊆ Finset.Icc 1 N := by
  simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun h p hp ↦ by have := h ⟨p, hp, rfl⟩; omega,
    fun h q ⟨p, hp, hq⟩ ↦ by have := h hp; omega⟩

/-- Reversing `w` preserves string attractors under position reflection `p ↦ w.length + 1 - p`. -/
theorem isStringAttractor_reverse_iff (w : List α) (Γ : Finset ℕ) :
    IsStringAttractor w.reverse (Γ.image fun p ↦ w.length + 1 - p) ↔ IsStringAttractor w Γ := by
  simp only [isStringAttractor_iff, length_reverse, image_sub_subset_Icc_iff]
  constructor
  · rintro ⟨hsub, hcov⟩; refine ⟨hsub, fun x hx hinf ↦ ?_⟩
    have hhit :=
      hcov x.reverse (by simpa only [ne_eq, reverse_eq_nil_iff] using hx) hinf.reverse
    rwa [factorCoverage_reverse, nonempty_inter_image_sub_iff (factorCoverage_subset_Icc w x)]
      at hhit
  · rintro ⟨hsub, hcov⟩; refine ⟨hsub, fun y hy hinf ↦ ?_⟩
    have hhit := hcov y.reverse (by simpa only [ne_eq, reverse_eq_nil_iff] using hy)
      (by simpa only [reverse_reverse] using hinf.reverse)
    have hcov_y : factorCoverage w.reverse y =
        (factorCoverage w y.reverse).image fun i ↦ w.length + 1 - i := by
      simpa only [reverse_reverse] using factorCoverage_reverse w y.reverse
    rwa [hcov_y, nonempty_inter_image_sub_iff (factorCoverage_subset_Icc w y.reverse)]

private theorem image_sub_involutive_of_subset_Icc {N : ℕ} {Γ : Finset ℕ}
    (hΓ : Γ ⊆ Finset.Icc 1 N) : (Γ.image fun p ↦ N + 1 - p).image (fun p ↦ N + 1 - p) = Γ := by
  ext p; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hqp⟩ ↦ by
      have := Finset.mem_Icc.mp (hΓ hq); rwa [show q = p by omega] at hq,
    fun hp ↦ by have := Finset.mem_Icc.mp (hΓ hp); exact ⟨N + 1 - p, ⟨p, hp, rfl⟩, by omega⟩⟩

private theorem card_image_sub_of_subset_Icc {N : ℕ} {Γ : Finset ℕ} (hΓ : Γ ⊆ Finset.Icc 1 N) :
    (Γ.image fun p ↦ N + 1 - p).card = Γ.card :=
  Finset.card_image_of_injOn fun p hp q hq _ ↦ by
    have := Finset.mem_Icc.mp (hΓ hp); have := Finset.mem_Icc.mp (hΓ hq); omega

/-- Word reversal reflects the set of all string attractors via `Γ ↦ Γ.image (w.length + 1 - ·)`.
-/
theorem attractors_reverse (w : List α) :
    attractors w.reverse = (attractors w).image (Finset.image fun p ↦ w.length + 1 - p) := by
  ext Γ'; simp only [mem_attractors, Finset.mem_image]
  constructor
  · intro hΓ'
    have hΓ'_sub : Γ' ⊆ Finset.Icc 1 w.length := by simpa [length_reverse] using hΓ'.1
    refine ⟨Γ'.image fun p ↦ w.length + 1 - p, ?_, image_sub_involutive_of_subset_Icc hΓ'_sub⟩
    rw [← isStringAttractor_reverse_iff, image_sub_involutive_of_subset_Icc hΓ'_sub]; exact hΓ'
  · rintro ⟨Γ, hΓ, rfl⟩; exact (isStringAttractor_reverse_iff w Γ).mpr hΓ

/-- Reversing `w` preserves the minimum string attractor size `List.minAttractorSize`. -/
theorem minAttractorSize_reverse (w : List α) :
    minAttractorSize w.reverse = minAttractorSize w := by
  have himg : (attractors w.reverse).image Finset.card = (attractors w).image Finset.card := by
    ext k; simp only [attractors_reverse, Finset.mem_image, mem_attractors]
    exact ⟨fun ⟨_, ⟨Γ, hΓ, rfl⟩, h⟩ ↦ ⟨Γ, hΓ, (card_image_sub_of_subset_Icc hΓ.1).symm.trans h⟩,
      fun ⟨Γ, hΓ, h⟩ ↦ ⟨_, ⟨Γ, hΓ, rfl⟩, (card_image_sub_of_subset_Icc hΓ.1).trans h⟩⟩
  simp only [minAttractorSize_def, himg]

/-- Word reversal reflects the family of smallest string attractors. -/
theorem smallestAttractors_reverse (w : List α) : smallestAttractors w.reverse =
    (smallestAttractors w).image (Finset.image fun p ↦ w.length + 1 - p) := by
  ext Γ'; simp only [mem_smallestAttractors, Finset.mem_image, minAttractorSize_reverse]
  constructor
  · rintro ⟨hΓ', hcard⟩
    have hΓ'_sub : Γ' ⊆ Finset.Icc 1 w.length := by simpa [length_reverse] using hΓ'.1
    have hinv := image_sub_involutive_of_subset_Icc hΓ'_sub
    exact ⟨Γ'.image fun p ↦ w.length + 1 - p,
      ⟨(isStringAttractor_reverse_iff w (Γ'.image fun p ↦ w.length + 1 - p)).mp (hinv.symm ▸ hΓ'),
        (card_image_sub_of_subset_Icc hΓ'_sub).trans hcard⟩, hinv⟩
  · rintro ⟨Γ, ⟨hΓ, hcard⟩, rfl⟩
    exact ⟨(isStringAttractor_reverse_iff w Γ).mpr hΓ,
      (card_image_sub_of_subset_Icc hΓ.1).trans hcard⟩

end ReversalSymmetry

section Witnesses

/-- Concrete coverage witness: in `w = [0, 1, 0, 1, 0] : List ℕ`, `[0, 1, 0]` occurs at `1` and
`3`, covering `Finset.Icc 1 5`. -/
theorem factorCoverage_zero_one_zero_one_zero :
    factorCoverage ([0, 1, 0, 1, 0] : List ℕ) [0, 1, 0] = Finset.Icc 1 5 := by decide

/-- Concrete minimum attractor size witness: `[false, true, true, false]` has `minAttractorSize =
2`. -/
theorem minAttractorSize_false_true_true_false :
    minAttractorSize [false, true, true, false] = 2 := by decide

/-- Concrete smallest-attractor witness: the smallest string attractors of
`[false, true, true, false]` are `{1, 3}` and `{2, 4}`. -/
theorem smallestAttractors_false_true_true_false :
    smallestAttractors [false, true, true, false] = {{1, 3}, {2, 4}} := by decide

/-- Concrete two-sided frequency-critical witness: `[false, false]` is two-sided
frequency-critical inside `[false, true, true, false, true, false, false, true]`. -/
theorem isTwoSidedCritical_false_false_witness :
    IsTwoSidedCritical [false, true, true, false, true, false, false, true] [false, false] := by
  refine ⟨by decide, ⟨[false, true, true, false, true], [true], rfl⟩, ?_, ?_⟩ <;> decide

end Witnesses

end List
