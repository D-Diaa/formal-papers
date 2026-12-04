module

public import PaperLib.Combinatorics.Words.StringAttractor
public import PaperLib.Combinatorics.Words.Primitivity
public import PaperLib.Combinatorics.Words.SubwordComplexity

/-!
# Circular String Attractors, Circular Subword Complexity, and Factor Coverages

This module develops circular word combinatorics on finite words `w : List α` over an alphabet
with `[DecidableEq α]`, extending linear string attractors (`List.IsStringAttractor`), linear
subword complexity (`List.subwordComplexity`), and word conjugacy (`List.IsRotated`, `~r`):

1. **Circular subword sets and circular complexity**: `List.circularSubwordSet k u` and
   `List.circularComplexity k u`, characterizing distinct length-`k` factors across all cyclic
   rotations `u.rotate r`, proving monotonicity over `List.subwordSet` / `List.subwordComplexity`,
   cyclic conjugacy invariance, reversal symmetry, and injective letterwise map invariance.
2. **Circular factors and circular occurrence positions**: `List.circularFactors w`,
   `List.nonemptyCircularFactors w`, and $1$-based circular occurrence starting positions
   `List.circularOccPositions w x` ($\mathrm{Occ}^{\circ}_w(x) \subseteq [1, |w|]$).
3. **Circular factor coverages**: `List.circularFactorCoverage w x` ($\mathrm{Cov}^{\circ}_w(x)
   \subseteq [1, |w|]$) wrapping intervals modulo $|w|$, with containment of linear coverages,
   self-concatenation monotonicity (`x ++ x`), and singleton disjointness.
4. **Circular string attractors**: `List.IsCircularAttractor w Γ`, decidability over
   `List.nonemptyCircularFactors w`, `List.circularAttractors w`, `List.minCircularAttractorSize w`
   ($\gamma_{\circ}(w)$), and `List.smallestCircularAttractors w` ($\mathcal{A}_{\circ}(w)$).
5. **Comparison with linear string attractors**: the two-sided doubled-word bounds
   $\gamma_{\circ}(w) \le \gamma(ww) \le 2\gamma_{\circ}(w)$, together with concrete witnesses
   showing that circular and linear string attractors—as well as $\gamma_{\circ}(w)$ and
   $\gamma(w)$—are incomparable on `w` itself.
6. **Symmetries and finite witnesses**: injective map invariance, word-reversal reflection, cyclic
   rotation invariance of $\gamma_{\circ}(w)$, and concrete `List ℕ` witnesses.

## Main declarations

- `List.circularSubwordSet`, `List.circularComplexity`: distinct length-`k` circular factors and
  their cardinality.
- `List.circularFactors`, `List.nonemptyCircularFactors`, `List.circularOccPositions`,
  `List.circularFactorCoverage`: circular factor finsets, $1$-based cyclic starting positions, and
  modulo-$|w|$ factor coverage intervals.
- `List.IsCircularAttractor`, `List.circularAttractors`, `List.minCircularAttractorSize`,
  `List.smallestCircularAttractors`: circular string attractor predicate, decidability, minimum
  circular attractor size, and optimal family.
- `List.minCircularAttractorSize_le_minAttractorSize_append_self`,
  `List.minAttractorSize_append_self_le_two_mul_minCircularAttractorSize`: two-sided comparison
  with linear string attractors of `w ++ w`.
- `List.isCircularAttractor_map_of_injective`, `List.isCircularAttractor_reverse_iff`,
  `List.IsRotated.minCircularAttractorSize_eq`: letterwise map, reversal, and rotation symmetries.
-/

@[expose] public section

namespace List

section CircularSubwordsAndComplexity

variable {α : Type*}

private lemma exists_lt_rotate_eq_of_isRotated {u v : List α} (hu : u ≠ []) (h : u ~r v) :
    ∃ r < u.length, u.rotate r = v := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n % u.length, Nat.mod_lt n (length_pos_of_ne_nil hu), rotate_mod u n⟩

private lemma rotate_reverse_of_lt {u : List α} {r : ℕ} (hr : r < u.length) :
    (u.rotate r).reverse = u.reverse.rotate (u.length - r) := by
  have htake : (u.take r).length = r := length_take_of_le hr.le
  have hdrop : (u.drop r).reverse.length = u.length - r := by rw [length_reverse, length_drop]
  calc (u.rotate r).reverse
      = (u.drop r ++ u.take r).reverse := by rw [rotate_eq_drop_append_take hr.le]
    _ = (u.take r).reverse ++ (u.drop r).reverse := reverse_append
    _ = ((u.drop r).reverse ++ (u.take r).reverse).rotate (u.length - r) := by
        rw [← hdrop, rotate_append_length_eq]
    _ = u.reverse.rotate (u.length - r) := by rw [← reverse_append, take_append_drop]

private lemma take_append_self_eq_take_rotate {w : List α} {k m : ℕ}
    (hk : k < w.length) (hm : m ≤ w.length) :
    ((w ++ w).drop k).take m = (w.rotate k).take m := by
  rw [drop_append_of_le_length hk.le, rotate_eq_drop_append_take hk.le,
    take_append, take_append, take_take, Nat.min_eq_left (by rw [length_drop]; omega)]

private lemma drop_take_append_self_of_le {w : List α} {k m : ℕ}
    (hnk : w.length ≤ k) (hkm : k + m ≤ 2 * w.length) (_hm : m ≤ w.length) :
    ((w ++ w).drop k).take m = (w.rotate (k - w.length)).take m := by
  have hsub : k - w.length ≤ w.length := by omega
  rw [drop_append, drop_eq_nil_of_le hnk, nil_append, rotate_eq_drop_append_take hsub,
    take_append_of_le_length (by rw [length_drop]; omega)]

variable [DecidableEq α]

/-- The finset of distinct circular factors of length `k` occurring in `u : List α`. -/
def circularSubwordSet (k : ℕ) (u : List α) : Finset (List α) :=
  (Finset.range u.length).image fun r ↦ (u.rotate r).take k

/-- Definitional unfolding of `List.circularSubwordSet`. -/
theorem circularSubwordSet_def (k : ℕ) (u : List α) :
    u.circularSubwordSet k = (Finset.range u.length).image fun r ↦ (u.rotate r).take k := rfl

@[simp, grind =]
theorem mem_circularSubwordSet {k : ℕ} {u f : List α} :
    f ∈ u.circularSubwordSet k ↔ ∃ r < u.length, (u.rotate r).take k = f := by
  simp only [circularSubwordSet_def, Finset.mem_image, Finset.mem_range]

@[simp, grind =]
theorem circularSubwordSet_nil (k : ℕ) : ([] : List α).circularSubwordSet k = ∅ := by
  simp [circularSubwordSet_def]

/-- Characterization of `List.circularSubwordSet k u` via cyclic conjugates `u ~r v` and infixes
when `u ≠ []` and `k ≤ u.length`. -/
theorem mem_circularSubwordSet_iff_exists_isRotated {k : ℕ} {u f : List α}
    (hu : u ≠ []) (hk : k ≤ u.length) :
    f ∈ u.circularSubwordSet k ↔ f.length = k ∧ ∃ v : List α, u ~r v ∧ f <:+: v := by
  rw [mem_circularSubwordSet]
  constructor
  · rintro ⟨r, _, rfl⟩
    refine ⟨?_, u.rotate r, ⟨r, rfl⟩, (take_prefix k (u.rotate r)).isInfix⟩
    rw [length_take, length_rotate, Nat.min_eq_left hk]
  · rintro ⟨rfl, v, ⟨n, rfl⟩, s, t, hst⟩
    have hu_pos : 0 < u.length := length_pos_of_ne_nil hu
    rw [← rotate_mod u n] at hst
    refine ⟨(n % u.length + s.length) % u.length, Nat.mod_lt _ hu_pos, ?_⟩
    rw [rotate_mod, ← rotate_rotate, ← hst, append_assoc, rotate_append_length_eq,
      append_assoc, take_left]

/-- Every linear length-`k` subword of a nonempty word `u` is a circular length-`k` subword. -/
theorem subwordSet_subset_circularSubwordSet (k : ℕ) {u : List α} (hu : u ≠ []) :
    u.subwordSet k ⊆ u.circularSubwordSet k := fun f hf ↦ by
  rcases (mem_subwordSet k u f).mp hf with ⟨hinf, rfl⟩
  exact (mem_circularSubwordSet_iff_exists_isRotated hu hinf.length_le).mpr
    ⟨rfl, u, IsRotated.refl u, hinf⟩

/-- For positive `k`, `u.subwordSet k ⊆ u.circularSubwordSet k` holds for every word `u`. -/
theorem subwordSet_subset_circularSubwordSet_of_pos {k : ℕ} (hk : 0 < k) (u : List α) :
    u.subwordSet k ⊆ u.circularSubwordSet k := by
  rcases eq_or_ne u [] with rfl | hu
  · intro f hf
    rcases (mem_subwordSet k [] f).mp hf with ⟨hinf, rfl⟩
    have := hinf.length_le
    simp only [length_nil] at this
    omega
  · exact subwordSet_subset_circularSubwordSet k hu

private lemma image_reverse_circularSubwordSet_subset (k : ℕ) (u : List α) :
    (u.circularSubwordSet k).image List.reverse ⊆ u.reverse.circularSubwordSet k := by
  intro g hg
  rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
  rcases mem_circularSubwordSet.mp hf with ⟨r, hr, rfl⟩
  have hu_pos : 0 < u.length := by omega
  have hrev := rotate_reverse_of_lt hr
  by_cases hk : u.length ≤ k
  · refine mem_circularSubwordSet.mpr ⟨(u.length - r) % u.length,
      by rw [length_reverse]; exact Nat.mod_lt _ hu_pos, ?_⟩
    rw [← length_reverse (as := u), rotate_mod, length_reverse (as := u), ← hrev,
      take_of_length_le (by rw [length_reverse, length_rotate]; exact hk),
      take_of_length_le (by rw [length_rotate]; exact hk)]
  · have hk_lt : k < u.length := Nat.lt_of_not_ge hk
    set v := u.rotate r
    have hv_len : v.length = u.length := length_rotate u r
    have htake_len : (v.take k).length = k := length_take_of_le (by rw [hv_len]; exact hk_lt.le)
    have hdrop_len : (v.drop k).reverse.length = u.length - k := by
      rw [length_reverse, length_drop, hv_len]
    refine mem_circularSubwordSet.mpr ⟨((u.length - r) + (u.length - k)) % u.length,
      by rw [length_reverse]; exact Nat.mod_lt _ hu_pos, ?_⟩
    rw [← length_reverse (as := u), rotate_mod, length_reverse (as := u), ← rotate_rotate, ← hrev]
    conv_lhs => rw [← take_append_drop k v]
    rw [reverse_append, ← hdrop_len, rotate_append_length_eq,
      take_left' (by rw [length_reverse]; exact htake_len)]

/-- Reversing `u` reflects `List.circularSubwordSet k u` via `List.reverse`. -/
theorem circularSubwordSet_reverse (k : ℕ) (u : List α) :
    u.reverse.circularSubwordSet k = (u.circularSubwordSet k).image List.reverse := by
  refine Finset.Subset.antisymm (fun g hg ↦ ?_) (image_reverse_circularSubwordSet_subset k u)
  have hmem : g.reverse ∈ u.reverse.reverse.circularSubwordSet k :=
    image_reverse_circularSubwordSet_subset k u.reverse (Finset.mem_image.mpr ⟨g, hg, rfl⟩)
  rw [reverse_reverse] at hmem
  exact Finset.mem_image.mpr ⟨g.reverse, hmem, reverse_reverse g⟩

/-- Letterwise maps commute with `List.circularSubwordSet`. -/
theorem circularSubwordSet_map {β : Type*} [DecidableEq β] (f : α → β) (k : ℕ) (u : List α) :
    (u.map f).circularSubwordSet k = (u.circularSubwordSet k).image (List.map f) := by
  ext y
  simp only [mem_circularSubwordSet, Finset.mem_image, length_map]
  exact ⟨fun ⟨r, hr, h⟩ ↦ ⟨(u.rotate r).take k, ⟨r, hr, rfl⟩, by rw [← h, map_take, map_rotate]⟩,
    fun ⟨x, ⟨r, hr, hx⟩, hy⟩ ↦ ⟨r, hr, by rw [← hy, ← hx, map_take, map_rotate]⟩⟩

/-- Cyclic conjugates have identical circular subword sets. -/
theorem IsRotated.circularSubwordSet_eq {u v : List α} (h : u ~r v) (k : ℕ) :
    u.circularSubwordSet k = v.circularSubwordSet k := by
  rcases eq_or_ne u [] with rfl | hu
  · obtain ⟨n, rfl⟩ := h
    simp
  · have hv : v ≠ [] := fun h0 ↦ hu (by
      obtain ⟨n, hn⟩ := h
      rw [h0, rotate_eq_nil_iff] at hn
      exact hn)
    have hsub : ∀ a b : List α, a ≠ [] → a ~r b →
        a.circularSubwordSet k ⊆ b.circularSubwordSet k := fun a b _ hab f hf ↦ by
      rcases mem_circularSubwordSet.mp hf with ⟨r, _, rfl⟩
      obtain ⟨r', hr', hrot⟩ := exists_lt_rotate_eq_of_isRotated
        (fun h0 ↦ by obtain ⟨n, hn⟩ := hab; rw [h0, rotate_eq_nil_iff] at hn; exact absurd hn ‹_›)
        (hab.symm.trans ⟨r, rfl⟩)
      exact mem_circularSubwordSet.mpr ⟨r', hr', hrot ▸ rfl⟩
    exact Finset.Subset.antisymm (hsub u v hu h) (hsub v u hv h.symm)

/-- The circular subword complexity of `u : List α` at length `k`. -/
def circularComplexity (k : ℕ) (u : List α) : ℕ :=
  (u.circularSubwordSet k).card

/-- Definitional unfolding of `List.circularComplexity`. -/
theorem circularComplexity_def (k : ℕ) (u : List α) :
    u.circularComplexity k = (u.circularSubwordSet k).card := rfl

@[simp, grind =]
theorem circularComplexity_nil (k : ℕ) : ([] : List α).circularComplexity k = 0 := by
  simp [circularComplexity_def]

/-- Circular subword complexity of `u` at length `k` is at most `u.length`. -/
theorem circularComplexity_le_length (k : ℕ) (u : List α) :
    u.circularComplexity k ≤ u.length := by
  rw [circularComplexity_def, circularSubwordSet_def]
  simpa only [Finset.card_range] using
    Finset.card_image_le (s := Finset.range u.length) (f := fun r ↦ (u.rotate r).take k)

/-- Linear subword complexity is bounded above by circular subword complexity for `u ≠ []`. -/
theorem subwordComplexity_le_circularComplexity (k : ℕ) {u : List α} (hu : u ≠ []) :
    u.subwordComplexity k ≤ u.circularComplexity k :=
  Finset.card_le_card (subwordSet_subset_circularSubwordSet k hu)

/-- For positive `k`, linear subword complexity is bounded above by circular subword complexity. -/
theorem subwordComplexity_le_circularComplexity_of_pos {k : ℕ} (hk : 0 < k) (u : List α) :
    u.subwordComplexity k ≤ u.circularComplexity k :=
  Finset.card_le_card (subwordSet_subset_circularSubwordSet_of_pos hk u)

/-- Cyclic conjugates have equal circular subword complexity at every length `k`. -/
theorem IsRotated.circularComplexity_eq {u v : List α} (h : u ~r v) (k : ℕ) :
    u.circularComplexity k = v.circularComplexity k := by
  simp only [circularComplexity_def, h.circularSubwordSet_eq k]

/-- Word reversal preserves circular subword complexity. -/
theorem circularComplexity_reverse (k : ℕ) (u : List α) :
    u.reverse.circularComplexity k = u.circularComplexity k := by
  rw [circularComplexity_def, circularSubwordSet_reverse,
    Finset.card_image_of_injective _ reverse_injective, circularComplexity_def]

/-- Injective letterwise maps preserve circular subword complexity. -/
theorem circularComplexity_map_of_injective {β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (k : ℕ) (u : List α) :
    (u.map f).circularComplexity k = u.circularComplexity k := by
  rw [circularComplexity_def, circularSubwordSet_map,
    Finset.card_image_of_injective _ (List.map_injective_iff.mpr hf), circularComplexity_def]

end CircularSubwordsAndComplexity

section CircularFactorsAndOccPositions

variable {α : Type*} [DecidableEq α]

/-- The finite set of all circular factors (of length at most `w.length`) of `w : List α`. -/
def circularFactors (w : List α) : Finset (List α) :=
  (Finset.range (w.length + 1)).biUnion fun k ↦ w.circularSubwordSet k

/-- Definitional unfolding of `List.circularFactors`. -/
theorem circularFactors_def (w : List α) :
    w.circularFactors = (Finset.range (w.length + 1)).biUnion fun k ↦ w.circularSubwordSet k :=
  rfl

@[simp, grind =]
theorem circularFactors_nil : ([] : List α).circularFactors = ∅ := by
  simp [circularFactors_def]

/-- For a nonempty word `w`, `x ∈ w.circularFactors` iff `x` is a contiguous factor of some
cyclic conjugate `v` of `w`. -/
@[simp, grind =]
theorem mem_circularFactors {w x : List α} (hw : w ≠ []) :
    x ∈ w.circularFactors ↔ ∃ v : List α, w ~r v ∧ x <:+: v := by
  simp only [circularFactors_def, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ((mem_circularSubwordSet_iff_exists_isRotated hw (by omega)).mp hx).2
  · rintro ⟨v, hv, hinf⟩
    have hlen : x.length ≤ w.length := hv.perm.length_eq ▸ hinf.length_le
    exact ⟨x.length, by omega,
      (mem_circularSubwordSet_iff_exists_isRotated hw hlen).mpr ⟨rfl, v, hv, hinf⟩⟩

/-- For any nonempty `x`, `x ∈ w.circularFactors` iff `x` is a factor of some cyclic conjugate
`v` of `w`. -/
theorem mem_circularFactors_of_ne_nil {w x : List α} (hx : x ≠ []) :
    x ∈ w.circularFactors ↔ ∃ v : List α, w ~r v ∧ x <:+: v := by
  rcases eq_or_ne w [] with rfl | hw
  · simp only [circularFactors_nil, Finset.notMem_empty, false_iff]
    rintro ⟨v, ⟨n, rfl⟩, hinf⟩
    simp only [rotate_nil, infix_nil] at hinf
    exact hx hinf
  · exact mem_circularFactors hw

/-- The finite set of all nonempty circular factors of `w : List α`. -/
def nonemptyCircularFactors (w : List α) : Finset (List α) :=
  (Finset.Icc 1 w.length).biUnion fun k ↦ w.circularSubwordSet k

/-- Definitional unfolding of `List.nonemptyCircularFactors`. -/
theorem nonemptyCircularFactors_def (w : List α) :
    w.nonemptyCircularFactors = (Finset.Icc 1 w.length).biUnion fun k ↦ w.circularSubwordSet k :=
  rfl

@[simp, grind =]
theorem nonemptyCircularFactors_nil : ([] : List α).nonemptyCircularFactors = ∅ := by
  simp [nonemptyCircularFactors_def]

/-- Characterization of `List.nonemptyCircularFactors w`: `x` is nonempty and occurs as a
contiguous infix of some cyclic conjugate `v` of `w`. -/
@[simp, grind =]
theorem mem_nonemptyCircularFactors {w x : List α} :
    x ∈ w.nonemptyCircularFactors ↔ x ≠ [] ∧ ∃ v : List α, w ~r v ∧ x <:+: v := by
  simp only [nonemptyCircularFactors_def, Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk1, hkw⟩, hx⟩
    have hw : w ≠ [] := ne_nil_of_length_pos (by omega)
    rcases (mem_circularSubwordSet_iff_exists_isRotated hw hkw).mp hx with ⟨rfl, v, hv, hinf⟩
    exact ⟨ne_nil_of_length_pos (by omega), v, hv, hinf⟩
  · rintro ⟨hx, v, hv, hinf⟩
    have hlen : x.length ≤ w.length := hv.perm.length_eq ▸ hinf.length_le
    have hw : w ≠ [] := ne_nil_of_length_pos (by have := length_pos_of_ne_nil hx; omega)
    exact ⟨x.length, ⟨length_pos_of_ne_nil hx, hlen⟩,
      (mem_circularSubwordSet_iff_exists_isRotated hw hlen).mpr ⟨rfl, v, hv, hinf⟩⟩

/-- Every nonempty circular factor belongs to `List.circularFactors w`. -/
theorem nonemptyCircularFactors_subset_circularFactors (w : List α) :
    w.nonemptyCircularFactors ⊆ w.circularFactors := by
  intro x hx
  rcases mem_nonemptyCircularFactors.mp hx with ⟨hx_ne, h⟩
  exact (mem_circularFactors_of_ne_nil hx_ne).mpr h

/-- Every nonempty linear factor of `w` belongs to `List.nonemptyCircularFactors w`. -/
theorem nonemptyFactors_subset_nonemptyCircularFactors (w : List α) :
    w.nonemptyFactors ⊆ w.nonemptyCircularFactors := fun x hx ↦ by
  rcases mem_nonemptyFactors.mp hx with ⟨hx_ne, hinf⟩
  exact mem_nonemptyCircularFactors.mpr ⟨hx_ne, w, IsRotated.refl w, hinf⟩

/-- The finset of $1$-based circular occurrence starting positions $p \in [1, |w|]$ where `x`
occurs cyclically in `w` (with `|x| ≤ |w|`). -/
def circularOccPositions (w x : List α) : Finset ℕ :=
  (Finset.Icc 1 w.length).filter fun p ↦
    x.length ≤ w.length ∧ (w.rotate (p - 1)).take x.length = x

/-- Definitional unfolding of `List.circularOccPositions`. -/
theorem circularOccPositions_def (w x : List α) :
    w.circularOccPositions x = (Finset.Icc 1 w.length).filter fun p ↦
      x.length ≤ w.length ∧ (w.rotate (p - 1)).take x.length = x := rfl

@[simp, grind =]
theorem mem_circularOccPositions {w x : List α} {p : ℕ} :
    p ∈ w.circularOccPositions x ↔
      1 ≤ p ∧ p ≤ w.length ∧ x.length ≤ w.length ∧ (w.rotate (p - 1)).take x.length = x := by
  simp only [circularOccPositions_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Every $1$-based circular occurrence starting position lies in `[1, |w|]`. -/
theorem circularOccPositions_subset_Icc (w x : List α) :
    w.circularOccPositions x ⊆ Finset.Icc 1 w.length := Finset.filter_subset _ _

@[simp, grind =]
theorem circularOccPositions_nil_left (x : List α) :
    ([] : List α).circularOccPositions x = ∅ := by
  simp [circularOccPositions_def]

/-- Every linear occurrence starting position of a nonempty word `x` is a circular occurrence
starting position. -/
theorem occPositions_ne_nil_subset_circularOccPositions {w x : List α} (hx : x ≠ []) :
    w.occPositions x ⊆ w.circularOccPositions x := fun p hp ↦ by
  rcases mem_occPositions.mp hp with ⟨hp1, hlen, htake⟩
  have hx_pos : 0 < x.length := length_pos_of_ne_nil hx
  refine mem_circularOccPositions.mpr ⟨hp1, by omega, by omega, ?_⟩
  rw [rotate_eq_drop_append_take (by omega),
    take_append_of_le_length (by rw [length_drop]; omega), htake]

/-- For `x ≠ []`, `w.circularOccPositions x` is nonempty iff `x` is a contiguous infix of some
cyclic conjugate `v` of `w`. -/
theorem circularOccPositions_nonempty_iff {w x : List α} (hx : x ≠ []) :
    (w.circularOccPositions x).Nonempty ↔ ∃ v : List α, w ~r v ∧ x <:+: v := by
  constructor
  · rintro ⟨p, hp⟩
    rcases mem_circularOccPositions.mp hp with ⟨_, _, _, htake⟩
    exact ⟨w.rotate (p - 1), ⟨p - 1, rfl⟩, htake ▸ (take_prefix x.length _).isInfix⟩
  · rintro ⟨v, hv, hinf⟩
    have hlen : x.length ≤ w.length := hv.perm.length_eq ▸ hinf.length_le
    have hw : w ≠ [] := ne_nil_of_length_pos (by have := length_pos_of_ne_nil hx; omega)
    obtain ⟨r, hr, htake⟩ := mem_circularSubwordSet.mp
      ((mem_circularSubwordSet_iff_exists_isRotated hw hlen).mpr ⟨rfl, v, hv, hinf⟩)
    exact ⟨r + 1, mem_circularOccPositions.mpr
      ⟨by omega, hr, hlen, by simpa only [Nat.add_sub_cancel] using htake⟩⟩

end CircularFactorsAndOccPositions

section CircularFactorCoverage

variable {α : Type*} [DecidableEq α]

/-- The $1$-based circular factor coverage $\mathrm{Cov}^{\circ}_w(x) \subseteq [1, |w|]$ of a
word `x` in `w`, wrapping each occurrence interval `[p, p + |x|)` modulo `|w|`. -/
def circularFactorCoverage (w x : List α) : Finset ℕ :=
  (w.circularOccPositions x).biUnion fun p ↦
    (Finset.Ico p (p + x.length)).image fun q ↦ (q - 1) % w.length + 1

/-- Definitional unfolding of `List.circularFactorCoverage`. -/
theorem circularFactorCoverage_def (w x : List α) :
    w.circularFactorCoverage x = (w.circularOccPositions x).biUnion fun p ↦
      (Finset.Ico p (p + x.length)).image fun q ↦ (q - 1) % w.length + 1 := rfl

/-- Membership characterization of `List.circularFactorCoverage w x`. -/
@[simp, grind =]
theorem mem_circularFactorCoverage {w x : List α} {i : ℕ} :
    i ∈ w.circularFactorCoverage x ↔
      1 ≤ i ∧ i ≤ w.length ∧
        ∃ p ∈ w.circularOccPositions x,
          (p ≤ i ∧ i < p + x.length) ∨
            (p ≤ i + w.length ∧ i + w.length < p + x.length) := by
  simp only [circularFactorCoverage_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨p, hp, q, ⟨hpq, hqp⟩, rfl⟩
    rcases mem_circularOccPositions.mp hp with ⟨hp1, hpw, hxw, _⟩
    have hw_pos : 0 < w.length := by omega
    refine ⟨by omega, Nat.mod_lt _ hw_pos, p, hp, ?_⟩
    by_cases hqw : q ≤ w.length
    · rw [Nat.mod_eq_of_lt (by omega), show q - 1 + 1 = q by omega]
      exact Or.inl ⟨hpq, hqp⟩
    · have hgt : w.length < q := Nat.lt_of_not_ge hqw
      have hmod : (q - 1) % w.length = q - 1 - w.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      exact Or.inr ⟨by omega, by omega⟩
  · rintro ⟨hi1, hiw, p, hp, h1 | h2⟩
    · refine ⟨p, hp, i, h1, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · refine ⟨p, hp, i + w.length, h2, ?_⟩
      have hlt : i - 1 < w.length := by omega
      have hsub : i + w.length - 1 = (i - 1) + w.length := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      omega

/-- The circular coverage of `[]` in any word `w` is empty. -/
@[simp, grind =]
theorem circularFactorCoverage_nil (w : List α) : w.circularFactorCoverage [] = ∅ := by
  ext i
  simp only [mem_circularFactorCoverage, length_nil, Nat.add_zero, Finset.notMem_empty, iff_false]
  rintro ⟨_, _, p, _, h1 | h2⟩ <;> omega

/-- Every circular factor coverage lies in `[1, |w|]`. -/
theorem circularFactorCoverage_subset_Icc (w x : List α) :
    w.circularFactorCoverage x ⊆ Finset.Icc 1 w.length := fun _ hi ↦ by
  rcases mem_circularFactorCoverage.mp hi with ⟨hi1, hiw, _⟩
  exact Finset.mem_Icc.mpr ⟨hi1, hiw⟩

/-- For a nonempty word `x`, every circular occurrence starting position lies in
`w.circularFactorCoverage x`. -/
theorem circularOccPositions_subset_circularFactorCoverage {w x : List α} (hx : x ≠ []) :
    w.circularOccPositions x ⊆ w.circularFactorCoverage x := fun p hp ↦ by
  rcases mem_circularOccPositions.mp hp with ⟨hp1, hpw, _⟩
  have hx_pos : 0 < x.length := length_pos_of_ne_nil hx
  exact mem_circularFactorCoverage.mpr ⟨hp1, hpw, p, hp, Or.inl ⟨le_rfl, by omega⟩⟩

/-- `w.circularFactorCoverage x` is nonempty iff `x ≠ []` and `x` is a factor of some cyclic
conjugate of `w`. -/
theorem circularFactorCoverage_nonempty_iff (w x : List α) :
    (w.circularFactorCoverage x).Nonempty ↔ x ≠ [] ∧ ∃ v : List α, w ~r v ∧ x <:+: v := by
  constructor
  · rintro ⟨i, hi⟩
    rcases mem_circularFactorCoverage.mp hi with ⟨_, _, p, hp, h1 | h2⟩
    · have hx : x ≠ [] := ne_nil_of_length_pos (by omega)
      exact ⟨hx, (circularOccPositions_nonempty_iff hx).mp ⟨p, hp⟩⟩
    · have hx : x ≠ [] := ne_nil_of_length_pos (by omega)
      exact ⟨hx, (circularOccPositions_nonempty_iff hx).mp ⟨p, hp⟩⟩
  · rintro ⟨hx, h⟩
    obtain ⟨p, hp⟩ := (circularOccPositions_nonempty_iff hx).mpr h
    exact ⟨p, circularOccPositions_subset_circularFactorCoverage hx hp⟩

/-- Every linear factor coverage `w.factorCoverage x` is contained in
`w.circularFactorCoverage x`. -/
theorem factorCoverage_subset_circularFactorCoverage (w x : List α) :
    w.factorCoverage x ⊆ w.circularFactorCoverage x := by
  rcases eq_or_ne x [] with rfl | hx
  · simp
  · intro i hi
    have hi_icc := Finset.mem_Icc.mp (factorCoverage_subset_Icc w x hi)
    rcases mem_factorCoverage.mp hi with ⟨p, hp, hpi, hip⟩
    exact mem_circularFactorCoverage.mpr
      ⟨hi_icc.1, hi_icc.2, p, occPositions_ne_nil_subset_circularOccPositions hx hp,
        Or.inl ⟨hpi, hip⟩⟩

/-- The circular coverage of `x ++ x` is contained in the circular coverage of `x`. -/
theorem circularFactorCoverage_append_self_subset (w x : List α) :
    w.circularFactorCoverage (x ++ x) ⊆ w.circularFactorCoverage x := by
  intro i hi
  rcases mem_circularFactorCoverage.mp hi with ⟨hi1, hiw, p, hp, h1 | h2⟩ <;>
    rcases mem_circularOccPositions.mp hp with ⟨hp1, hpw, hxxw, htake⟩ <;>
    rw [length_append] at hxxw htake
  · have hp_x : p ∈ w.circularOccPositions x := by
      refine mem_circularOccPositions.mpr ⟨hp1, hpw, by omega, ?_⟩
      have hpref : x <+: (w.rotate (p - 1)).take (x.length + x.length) := by
        rw [htake]
        exact prefix_append x x
      have h1' := prefix_iff_eq_take.mp hpref
      rw [take_take, Nat.min_eq_left (by omega)] at h1'
      exact h1'.symm
    have hp'_x : (p - 1 + x.length) % w.length + 1 ∈ w.circularOccPositions x := by
      have hw_pos : 0 < w.length := by omega
      refine mem_circularOccPositions.mpr
        ⟨by omega, Nat.mod_lt _ hw_pos, by omega, ?_⟩
      rw [Nat.add_sub_cancel, rotate_mod, ← rotate_rotate]
      set v := w.rotate (p - 1)
      have hv_len : v.length = w.length := length_rotate w (p - 1)
      have hdrop_len : x.length ≤ (v.drop x.length).length := by rw [length_drop, hv_len]; omega
      calc (v.rotate x.length).take x.length
          = (v.drop x.length ++ v.take x.length).take x.length := by
              rw [rotate_eq_drop_append_take (by omega)]
        _ = (v.drop x.length).take x.length := take_append_of_le_length hdrop_len
        _ = (v.take (x.length + x.length)).drop x.length := by
              rw [drop_take, Nat.add_sub_cancel_left]
        _ = (x ++ x).drop x.length := by rw [htake]
        _ = x := drop_left
    rw [length_append] at h1
    by_cases hleft : i < p + x.length
    · exact mem_circularFactorCoverage.mpr ⟨hi1, hiw, p, hp_x, Or.inl ⟨h1.1, hleft⟩⟩
    · set p' := (p - 1 + x.length) % w.length + 1
      have hp'w : p' ≤ w.length := Nat.mod_lt _ (by omega)
      by_cases hwrap : p - 1 + x.length < w.length
      · have hp'_eq : p' = p + x.length := by
          simp only [p', Nat.mod_eq_of_lt hwrap]
          omega
        exact mem_circularFactorCoverage.mpr
          ⟨hi1, hiw, p', hp'_x, Or.inl ⟨by omega, by omega⟩⟩
      · have hp'_eq : p' + w.length = p + x.length := by
          have hmod : (p - 1 + x.length) % w.length = p - 1 + x.length - w.length := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          simp only [p', hmod]
          omega
        exact mem_circularFactorCoverage.mpr
          ⟨hi1, hiw, p', hp'_x, Or.inr ⟨by omega, by omega⟩⟩
  · have hp_x : p ∈ w.circularOccPositions x := by
      refine mem_circularOccPositions.mpr ⟨hp1, hpw, by omega, ?_⟩
      have hpref : x <+: (w.rotate (p - 1)).take (x.length + x.length) := by
        rw [htake]
        exact prefix_append x x
      have h1' := prefix_iff_eq_take.mp hpref
      rw [take_take, Nat.min_eq_left (by omega)] at h1'
      exact h1'.symm
    have hp'_x : (p - 1 + x.length) % w.length + 1 ∈ w.circularOccPositions x := by
      have hw_pos : 0 < w.length := by omega
      refine mem_circularOccPositions.mpr
        ⟨by omega, Nat.mod_lt _ hw_pos, by omega, ?_⟩
      rw [Nat.add_sub_cancel, rotate_mod, ← rotate_rotate]
      set v := w.rotate (p - 1)
      have hv_len : v.length = w.length := length_rotate w (p - 1)
      have hdrop_len : x.length ≤ (v.drop x.length).length := by rw [length_drop, hv_len]; omega
      calc (v.rotate x.length).take x.length
          = (v.drop x.length ++ v.take x.length).take x.length := by
              rw [rotate_eq_drop_append_take (by omega)]
        _ = (v.drop x.length).take x.length := take_append_of_le_length hdrop_len
        _ = (v.take (x.length + x.length)).drop x.length := by
              rw [drop_take, Nat.add_sub_cancel_left]
        _ = (x ++ x).drop x.length := by rw [htake]
        _ = x := drop_left
    rw [length_append] at h2
    set p' := (p - 1 + x.length) % w.length + 1
    by_cases hwrap : p - 1 + x.length < w.length
    · have hp'_eq : p' = p + x.length := by
        simp only [p', Nat.mod_eq_of_lt hwrap]
        omega
      exact mem_circularFactorCoverage.mpr
        ⟨hi1, hiw, p', hp'_x, Or.inr ⟨by omega, by omega⟩⟩
    · have hp'_eq : p' + w.length = p + x.length := by
        have hmod : (p - 1 + x.length) % w.length = p - 1 + x.length - w.length := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        simp only [p', hmod]
        omega
      by_cases hleft2 : i + w.length < p + x.length
      · exact mem_circularFactorCoverage.mpr ⟨hi1, hiw, p, hp_x, Or.inr ⟨h2.1, hleft2⟩⟩
      · exact mem_circularFactorCoverage.mpr
          ⟨hi1, hiw, p', hp'_x, Or.inl ⟨by omega, by omega⟩⟩

/-- For a singleton `[a]`, `w.circularFactorCoverage [a]` equals `w.circularOccPositions [a]`. -/
@[simp, grind =]
theorem circularFactorCoverage_singleton (w : List α) (a : α) :
    w.circularFactorCoverage [a] = w.circularOccPositions [a] := by
  ext i
  simp only [mem_circularFactorCoverage, length_singleton]
  constructor
  · rintro ⟨hi1, hiw, p, hp, h1 | h2⟩
    · exact (show i = p by omega) ▸ hp
    · have := (mem_circularOccPositions.mp hp).2.1
      omega
  · intro hi
    have h := mem_circularOccPositions.mp hi
    exact ⟨h.1, h.2.1, i, hi, Or.inl ⟨le_rfl, by omega⟩⟩

/-- Distinct letters have disjoint singleton circular factor coverages in `w`. -/
theorem circularFactorCoverage_singleton_disjoint_of_ne (w : List α) {a b : α} (hab : a ≠ b) :
    _root_.Disjoint (w.circularFactorCoverage [a]) (w.circularFactorCoverage [b]) := by
  rw [Finset.disjoint_left]
  intro p ha hb
  rw [circularFactorCoverage_singleton, mem_circularOccPositions] at ha hb
  exact hab (head_eq_of_cons_eq (ha.2.2.2.symm.trans hb.2.2.2))

end CircularFactorCoverage

section CircularAttractors

variable {α : Type*} [DecidableEq α]

/-- `Γ : Finset ℕ` is a circular string attractor of `w` if `Γ ⊆ [1, |w|]` and `Γ` intersects
`w.circularFactorCoverage x` for every nonempty circular factor `x` of `w`. -/
def IsCircularAttractor (w : List α) (Γ : Finset ℕ) : Prop :=
  Γ ⊆ Finset.Icc 1 w.length ∧
    ∀ x : List α, x ≠ [] → (∃ v : List α, w ~r v ∧ x <:+: v) →
      (Γ ∩ w.circularFactorCoverage x).Nonempty

/-- Definitional unfolding of `List.IsCircularAttractor`. -/
theorem isCircularAttractor_def (w : List α) (Γ : Finset ℕ) :
    IsCircularAttractor w Γ = (Γ ⊆ Finset.Icc 1 w.length ∧
      ∀ x : List α, x ≠ [] → (∃ v : List α, w ~r v ∧ x <:+: v) →
        (Γ ∩ w.circularFactorCoverage x).Nonempty) := rfl

/-- Logical characterization of `List.IsCircularAttractor`. -/
theorem isCircularAttractor_iff {w : List α} {Γ : Finset ℕ} :
    IsCircularAttractor w Γ ↔ Γ ⊆ Finset.Icc 1 w.length ∧
      ∀ x : List α, x ≠ [] → (∃ v : List α, w ~r v ∧ x <:+: v) →
        (Γ ∩ w.circularFactorCoverage x).Nonempty := Iff.rfl

/-- Finite characterization of `List.IsCircularAttractor` over `List.nonemptyCircularFactors w`. -/
theorem isCircularAttractor_iff_mem_nonemptyCircularFactors (w : List α) (Γ : Finset ℕ) :
    IsCircularAttractor w Γ ↔
      Γ ⊆ Finset.Icc 1 w.length ∧
        ∀ x ∈ w.nonemptyCircularFactors, (Γ ∩ w.circularFactorCoverage x).Nonempty := by
  simp only [isCircularAttractor_iff, mem_nonemptyCircularFactors, and_imp]

/-- Decidability of `List.IsCircularAttractor w Γ`. -/
instance instDecidablePredIsCircularAttractor (w : List α) :
    DecidablePred (IsCircularAttractor w) := fun Γ ↦
  decidable_of_iff _ (isCircularAttractor_iff_mem_nonemptyCircularFactors w Γ).symm

/-- Every position in a circular string attractor of `w` lies in `[1, |w|]`. -/
theorem IsCircularAttractor.subset_Icc {w : List α} {Γ : Finset ℕ}
    (hΓ : IsCircularAttractor w Γ) : Γ ⊆ Finset.Icc 1 w.length := hΓ.1

/-- Any superset `Δ ⊆ Finset.Icc 1 w.length` of a circular attractor `Γ` is a circular attractor. -/
theorem IsCircularAttractor.mono {w : List α} {Γ Δ : Finset ℕ}
    (hΓ : IsCircularAttractor w Γ) (hsub : Γ ⊆ Δ) (hΔ : Δ ⊆ Finset.Icc 1 w.length) :
    IsCircularAttractor w Δ := by
  refine ⟨hΔ, fun x hx hcirc ↦ ?_⟩
  obtain ⟨p, hp⟩ := hΓ.2 x hx hcirc
  exact ⟨p, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hp).1, (Finset.mem_inter.mp hp).2⟩⟩

/-- The full interval `Finset.Icc 1 w.length` is always a circular string attractor of `w`. -/
theorem isCircularAttractor_Icc (w : List α) :
    IsCircularAttractor w (Finset.Icc 1 w.length) := by
  refine ⟨Finset.Subset.rfl, fun x hx hcirc ↦ ?_⟩
  obtain ⟨i, hi⟩ := (circularFactorCoverage_nonempty_iff w x).mpr ⟨hx, hcirc⟩
  exact ⟨i, Finset.mem_inter.mpr ⟨circularFactorCoverage_subset_Icc w x hi, hi⟩⟩

/-- The finite set of all circular string attractors of `w : List α`. -/
def circularAttractors (w : List α) : Finset (Finset ℕ) :=
  (Finset.Icc 1 w.length).powerset.filter (IsCircularAttractor w)

/-- Definitional unfolding of `List.circularAttractors`. -/
theorem circularAttractors_def (w : List α) :
    w.circularAttractors = (Finset.Icc 1 w.length).powerset.filter (IsCircularAttractor w) := rfl

@[simp, grind =]
theorem mem_circularAttractors {w : List α} {Γ : Finset ℕ} :
    Γ ∈ w.circularAttractors ↔ IsCircularAttractor w Γ := by
  simp only [circularAttractors_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩

/-- Every word admits at least one circular string attractor. -/
theorem circularAttractors_nonempty (w : List α) : (w.circularAttractors).Nonempty :=
  ⟨Finset.Icc 1 w.length, mem_circularAttractors.mpr (isCircularAttractor_Icc w)⟩

/-- The minimum cardinality $\gamma_{\circ}(w)$ of a circular string attractor of `w : List α`. -/
def minCircularAttractorSize (w : List α) : ℕ :=
  ((w.circularAttractors).image Finset.card).min'
    (Finset.image_nonempty.mpr (circularAttractors_nonempty w))

/-- Definitional unfolding of `List.minCircularAttractorSize`. -/
theorem minCircularAttractorSize_def (w : List α) :
    w.minCircularAttractorSize =
      ((w.circularAttractors).image Finset.card).min'
        (Finset.image_nonempty.mpr (circularAttractors_nonempty w)) := rfl

/-- Every circular string attractor of `w` has cardinality at least `w.minCircularAttractorSize`. -/
theorem minCircularAttractorSize_le {w : List α} {Γ : Finset ℕ}
    (hΓ : IsCircularAttractor w Γ) : w.minCircularAttractorSize ≤ Γ.card :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨Γ, mem_circularAttractors.mpr hΓ, rfl⟩)

/-- Every word `w` admits a circular string attractor of cardinality
`w.minCircularAttractorSize`. -/
theorem exists_isCircularAttractor_card_eq_minCircularAttractorSize (w : List α) :
    ∃ Γ : Finset ℕ, IsCircularAttractor w Γ ∧ Γ.card = w.minCircularAttractorSize := by
  have hmem := Finset.min'_mem ((w.circularAttractors).image Finset.card)
    (Finset.image_nonempty.mpr (circularAttractors_nonempty w))
  rcases Finset.mem_image.mp hmem with ⟨Γ, hΓ, hcard⟩
  exact ⟨Γ, mem_circularAttractors.mp hΓ, hcard⟩

/-- The minimum circular attractor size of `w` is at most `w.length`. -/
theorem minCircularAttractorSize_le_length (w : List α) :
    w.minCircularAttractorSize ≤ w.length := by
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
    minCircularAttractorSize_le (isCircularAttractor_Icc w)

/-- Every nonempty word has strictly positive minimum circular attractor size. -/
theorem minCircularAttractorSize_pos {w : List α} (hw : w ≠ []) :
    0 < w.minCircularAttractorSize := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isCircularAttractor_card_eq_minCircularAttractorSize w
  rw [← hcard, Finset.card_pos]
  rcases exists_cons_of_ne_nil hw with ⟨a, rest, rfl⟩
  obtain ⟨p, hp⟩ := hΓ.2 [a] (cons_ne_nil a []) ⟨a :: rest, IsRotated.refl _, [], rest, rfl⟩
  exact ⟨p, (Finset.mem_inter.mp hp).1⟩

/-- The finite set $\mathcal{A}_{\circ}(w)$ of all smallest circular string attractors of
`w : List α`. -/
def smallestCircularAttractors (w : List α) : Finset (Finset ℕ) :=
  (w.circularAttractors).filter fun Γ ↦ Γ.card = w.minCircularAttractorSize

/-- Definitional unfolding of `List.smallestCircularAttractors`. -/
theorem smallestCircularAttractors_def (w : List α) :
    w.smallestCircularAttractors =
      (w.circularAttractors).filter fun Γ ↦ Γ.card = w.minCircularAttractorSize := rfl

@[simp, grind =]
theorem mem_smallestCircularAttractors {w : List α} {Γ : Finset ℕ} :
    Γ ∈ w.smallestCircularAttractors ↔
      IsCircularAttractor w Γ ∧ Γ.card = w.minCircularAttractorSize := by
  simp only [smallestCircularAttractors_def, Finset.mem_filter, mem_circularAttractors]

/-- Every word has at least one smallest circular string attractor. -/
theorem smallestCircularAttractors_nonempty (w : List α) :
    (w.smallestCircularAttractors).Nonempty := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isCircularAttractor_card_eq_minCircularAttractorSize w
  exact ⟨Γ, mem_smallestCircularAttractors.mpr ⟨hΓ, hcard⟩⟩

end CircularAttractors

section LinearComparison

variable {α : Type*} [DecidableEq α]

/-- Any circular attractor `Γ` of `w` induces a linear string attractor
`Γ ∪ Γ.image (· + w.length)` of the doubled word `w ++ w`. -/
theorem IsCircularAttractor.isStringAttractor_append_self {w : List α} {Γ : Finset ℕ}
    (hΓ : IsCircularAttractor w Γ) :
    IsStringAttractor (w ++ w) (Γ ∪ Γ.image (· + w.length)) := by
  set n := w.length
  set Γ' := Γ ∪ Γ.image (· + n)
  refine ⟨fun q hq ↦ ?_, fun x hx hinf ↦ ?_⟩
  · rcases Finset.mem_union.mp hq with hq | hq
    · have := Finset.mem_Icc.mp (hΓ.1 hq)
      exact Finset.mem_Icc.mpr ⟨this.1, by simp only [length_append]; omega⟩
    · rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have := Finset.mem_Icc.mp (hΓ.1 hp)
      exact Finset.mem_Icc.mpr ⟨by omega, by simp only [length_append]; omega⟩
  · obtain ⟨p₀, hp₀⟩ := (occPositions_nonempty_iff_isInfix (w ++ w) x).mpr hinf
    rcases mem_occPositions.mp hp₀ with ⟨hp₀_1, hp₀_len, hp₀_take⟩
    simp only [length_append] at hp₀_len
    have hx_pos : 0 < x.length := length_pos_of_ne_nil hx
    have hw : w ≠ [] := ne_nil_of_length_pos (by omega)
    by_cases hxn : x.length ≤ n
    · have hp₁ : (p₀ - 1) % n + 1 ∈ w.circularOccPositions x := by
        refine mem_circularOccPositions.mpr ⟨by omega, Nat.mod_lt _ (by omega), hxn, ?_⟩
        rw [Nat.add_sub_cancel]
        by_cases hlt : p₀ - 1 < n
        · rw [Nat.mod_eq_of_lt hlt, ← take_append_self_eq_take_rotate hlt hxn, hp₀_take]
        · have hge : n ≤ p₀ - 1 := Nat.le_of_not_lt hlt
          have hmod : (p₀ - 1) % n = p₀ - 1 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, ← drop_take_append_self_of_le hge (by omega) hxn, hp₀_take]
      obtain ⟨g, hg⟩ := hΓ.2 x hx ((circularOccPositions_nonempty_iff hx).mp ⟨_, hp₁⟩)
      rcases Finset.mem_inter.mp hg with ⟨hg_Γ, hg_cov⟩
      rcases mem_circularFactorCoverage.mp hg_cov with ⟨hg1, hgn, p₂, hp₂, h1 | h2⟩
      · rcases mem_circularOccPositions.mp hp₂ with ⟨hp₂_1, hp₂_n, _, hp₂_take⟩
        have hp₂_occ : p₂ ∈ (w ++ w).occPositions x := by
          refine mem_occPositions.mpr ⟨hp₂_1, by simp only [length_append]; omega, ?_⟩
          rw [take_append_self_eq_take_rotate (by omega) hxn, hp₂_take]
        exact ⟨g, Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ hg_Γ, mem_factorCoverage.mpr ⟨p₂, hp₂_occ, h1.1, h1.2⟩⟩⟩
      · rcases mem_circularOccPositions.mp hp₂ with ⟨hp₂_1, hp₂_n, _, hp₂_take⟩
        have hp₂_occ : p₂ ∈ (w ++ w).occPositions x := by
          refine mem_occPositions.mpr ⟨hp₂_1, by simp only [length_append]; omega, ?_⟩
          rw [take_append_self_eq_take_rotate (by omega) hxn, hp₂_take]
        exact ⟨g + n, Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg_Γ, rfl⟩),
            mem_factorCoverage.mpr ⟨p₂, hp₂_occ, h2.1, h2.2⟩⟩⟩
    · have hnx : n + 1 ≤ x.length := by omega
      rcases exists_cons_of_ne_nil hw with ⟨a, rest, rfl⟩
      obtain ⟨g, hg⟩ := hΓ.2 [a] (cons_ne_nil a []) ⟨a :: rest, IsRotated.refl _, [], rest, rfl⟩
      have hg_Γ : g ∈ Γ := (Finset.mem_inter.mp hg).1
      have hg_icc := Finset.mem_Icc.mp (hΓ.1 hg_Γ)
      by_cases hpg : p₀ ≤ g
      · exact ⟨g, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hg_Γ,
          mem_factorCoverage.mpr ⟨p₀, hp₀, hpg, by omega⟩⟩⟩
      · exact ⟨g + n, Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hg_Γ, rfl⟩),
            mem_factorCoverage.mpr ⟨p₀, hp₀, by omega, by omega⟩⟩⟩

/-- Any linear string attractor `Δ` of `w ++ w` projects modulo `w.length` to a circular string
attractor of `w`. -/
theorem isCircularAttractor_of_isStringAttractor_append_self {w : List α} {Δ : Finset ℕ}
    (hΔ : IsStringAttractor (w ++ w) Δ) :
    IsCircularAttractor w (Δ.image fun p ↦ (p - 1) % w.length + 1) := by
  set n := w.length
  set Γ := Δ.image fun p ↦ (p - 1) % n + 1
  rcases eq_or_ne w [] with rfl | hw
  · have hΔ0 : Δ = ∅ := Finset.subset_empty.mp (by simpa using hΔ.1)
    subst hΔ0
    refine ⟨Finset.empty_subset _, fun x hx ⟨v, hv, hinf⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hv
    simp only [rotate_nil, infix_nil] at hinf
    exact absurd hinf hx
  · have hn_pos : 0 < n := length_pos_of_ne_nil hw
    refine ⟨fun g hg ↦ ?_, fun x hx hcirc ↦ ?_⟩
    · rcases Finset.mem_image.mp hg with ⟨p, _, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt _ hn_pos⟩
    · obtain ⟨p₀, hp₀⟩ := (circularOccPositions_nonempty_iff hx).mpr hcirc
      rcases mem_circularOccPositions.mp hp₀ with ⟨hp₀_1, hp₀_n, hxn, hp₀_take⟩
      have hx_inf : x <:+: w ++ w := by
        refine (occPositions_nonempty_iff_isInfix (w ++ w) x).mp ⟨p₀, mem_occPositions.mpr
          ⟨hp₀_1, by simp only [length_append]; omega, ?_⟩⟩
        rw [take_append_self_eq_take_rotate (by omega) hxn, hp₀_take]
      obtain ⟨q, hq⟩ := hΔ.2 x hx hx_inf
      rcases Finset.mem_inter.mp hq with ⟨hq_Δ, hq_cov⟩
      rcases mem_factorCoverage.mp hq_cov with ⟨p', hp', hp'q, hqp'⟩
      rcases mem_occPositions.mp hp' with ⟨hp'1, hp'len, hp'take⟩
      simp only [length_append] at hp'len
      have hp₁ : (p' - 1) % n + 1 ∈ w.circularOccPositions x := by
        refine mem_circularOccPositions.mpr ⟨by omega, Nat.mod_lt _ hn_pos, hxn, ?_⟩
        rw [Nat.add_sub_cancel]
        by_cases hlt : p' - 1 < n
        · rw [Nat.mod_eq_of_lt hlt, ← take_append_self_eq_take_rotate hlt hxn, hp'take]
        · have hge : n ≤ p' - 1 := Nat.le_of_not_lt hlt
          have hmod : (p' - 1) % n = p' - 1 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod, ← drop_take_append_self_of_le hge (by omega) hxn, hp'take]
      set g := (q - 1) % n + 1
      set p₁ := (p' - 1) % n + 1
      have hg_mem : g ∈ Γ := Finset.mem_image.mpr ⟨q, hq_Δ, rfl⟩
      have hg_cov : g ∈ w.circularFactorCoverage x := by
        refine mem_circularFactorCoverage.mpr ⟨by omega, Nat.mod_lt _ hn_pos, p₁, hp₁, ?_⟩
        set t := q - p'
        have hq_eq : q - 1 = (p' - 1) + t := by omega
        have hmod_q : (q - 1) % n = ((p' - 1) % n + t) % n := by
          rw [hq_eq, Nat.mod_add_mod]
        by_cases hwrap : (p' - 1) % n + t < n
        · have hg_eq : g = p₁ + t := by
            simp only [g, p₁, hmod_q, Nat.mod_eq_of_lt hwrap]
            omega
          exact Or.inl ⟨by omega, by omega⟩
        · have hge : n ≤ (p' - 1) % n + t := Nat.le_of_not_lt hwrap
          have hlt2 : (p' - 1) % n + t - n < n := by
            have := Nat.mod_lt (p' - 1) hn_pos
            omega
          have hg_eq : g + n = p₁ + t := by
            have hmod2 : ((p' - 1) % n + t) % n = (p' - 1) % n + t - n := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
            simp only [g, p₁, hmod_q, hmod2]
            omega
          exact Or.inr ⟨by omega, by omega⟩
      exact ⟨g, Finset.mem_inter.mpr ⟨hg_mem, hg_cov⟩⟩

/-- Lower bound $\gamma_{\circ}(w) \le \gamma(ww)$: the minimum circular attractor size of `w` is at
most the minimum linear attractor size of `w ++ w`. -/
theorem minCircularAttractorSize_le_minAttractorSize_append_self (w : List α) :
    w.minCircularAttractorSize ≤ (w ++ w).minAttractorSize := by
  obtain ⟨Δ, hΔ, hcard⟩ := exists_isStringAttractor_card_eq_minAttractorSize (w ++ w)
  have hΓ := isCircularAttractor_of_isStringAttractor_append_self hΔ
  exact (minCircularAttractorSize_le hΓ).trans (Finset.card_image_le.trans hcard.le)

/-- Upper bound $\gamma(ww) \le 2\gamma_{\circ}(w)$: the minimum linear attractor size of `w ++ w`
is at most twice the minimum circular attractor size of `w`. -/
theorem minAttractorSize_append_self_le_two_mul_minCircularAttractorSize (w : List α) :
    (w ++ w).minAttractorSize ≤ 2 * w.minCircularAttractorSize := by
  obtain ⟨Γ, hΓ, hcard⟩ := exists_isCircularAttractor_card_eq_minCircularAttractorSize w
  have hΔ := hΓ.isStringAttractor_append_self
  have hle : (Γ ∪ Γ.image (· + w.length)).card ≤ 2 * Γ.card := by
    calc (Γ ∪ Γ.image (· + w.length)).card
        ≤ Γ.card + (Γ.image (· + w.length)).card := Finset.card_union_le _ _
      _ ≤ Γ.card + Γ.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * Γ.card := (Nat.two_mul Γ.card).symm
  exact (minAttractorSize_le hΔ).trans (hle.trans (by omega))

end LinearComparison

section SymmetriesAndWitnesses

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Injective letterwise maps preserve `List.circularOccPositions`. -/
theorem circularOccPositions_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w x : List α) :
    (w.map f).circularOccPositions (x.map f) = w.circularOccPositions x := by
  ext p
  simp only [mem_circularOccPositions, length_map]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← List.map_rotate, ← List.map_take, (List.map_injective_iff.mpr hf).eq_iff]

/-- Injective letterwise maps preserve `List.circularFactorCoverage`. -/
theorem circularFactorCoverage_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w x : List α) :
    (w.map f).circularFactorCoverage (x.map f) = w.circularFactorCoverage x := by
  simp only [circularFactorCoverage_def, circularOccPositions_map_of_injective hf, length_map]

/-- Letterwise maps commute with `List.nonemptyCircularFactors`. -/
theorem nonemptyCircularFactors_map (f : α → β) (w : List α) :
    (w.map f).nonemptyCircularFactors = w.nonemptyCircularFactors.image (List.map f) := by
  unfold nonemptyCircularFactors
  rw [length_map]
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image, circularSubwordSet_map]
  exact ⟨fun ⟨k, hk, x, hx, hxy⟩ ↦ ⟨x, ⟨k, hk, hx⟩, hxy⟩,
    fun ⟨x, ⟨k, hk, hx⟩, hxy⟩ ↦ ⟨k, hk, x, hx, hxy⟩⟩

/-- Injective letterwise maps preserve `List.IsCircularAttractor`. -/
theorem isCircularAttractor_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) (Γ : Finset ℕ) :
    IsCircularAttractor (w.map f) Γ ↔ IsCircularAttractor w Γ := by
  simp only [isCircularAttractor_iff_mem_nonemptyCircularFactors, length_map,
    nonemptyCircularFactors_map, Finset.mem_image]
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun x hx ↦ ?_⟩
    rw [← circularFactorCoverage_map_of_injective hf]
    exact hcov (x.map f) ⟨x, hx, rfl⟩
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun y ⟨x, hx, hy⟩ ↦ ?_⟩
    subst hy
    rw [circularFactorCoverage_map_of_injective hf]
    exact hcov x hx

/-- Injective letterwise maps preserve `List.circularAttractors`. -/
theorem circularAttractors_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) :
    (w.map f).circularAttractors = w.circularAttractors := by
  ext Γ
  simp only [mem_circularAttractors, isCircularAttractor_map_of_injective hf]

/-- Injective letterwise maps preserve `List.minCircularAttractorSize`. -/
theorem minCircularAttractorSize_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) :
    (w.map f).minCircularAttractorSize = w.minCircularAttractorSize := by
  simp only [minCircularAttractorSize_def, circularAttractors_map_of_injective hf]

/-- Injective letterwise maps preserve `List.smallestCircularAttractors`. -/
theorem smallestCircularAttractors_map_of_injective {f : α → β} (hf : Function.Injective f)
    (w : List α) :
    (w.map f).smallestCircularAttractors = w.smallestCircularAttractors := by
  ext Γ
  simp only [mem_smallestCircularAttractors, isCircularAttractor_map_of_injective hf,
    minCircularAttractorSize_map_of_injective hf]

private lemma circularOccPositions_reverse_subset (w x : List α) :
    (w.circularOccPositions x).image
        (fun p ↦ (2 * w.length + 1 - (p + x.length)) % w.length + 1) ⊆
      w.reverse.circularOccPositions x.reverse := by
  intro q hq
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  rcases mem_circularOccPositions.mp hp with ⟨hp1, hpw, hxw, htake⟩
  have hw_pos : 0 < w.length := by omega
  refine mem_circularOccPositions.mpr
    ⟨by omega, by rw [length_reverse]; exact Nat.mod_lt _ hw_pos,
      by rw [length_reverse, length_reverse]; exact hxw, ?_⟩
  rw [Nat.add_sub_cancel, length_reverse (as := x), ← length_reverse (as := w), rotate_mod,
    length_reverse (as := w)]
  set v := w.rotate (p - 1)
  have hv_len : v.length = w.length := length_rotate w (p - 1)
  have hrev_v : v.reverse = w.reverse.rotate (w.length - (p - 1)) :=
    rotate_reverse_of_lt (by omega)
  have hdrop_len : (v.drop x.length).reverse.length = w.length - x.length := by
    rw [length_reverse, length_drop, hv_len]
  have hsum : 2 * w.length + 1 - (p + x.length) =
      (w.length - (p - 1)) + (w.length - x.length) := by omega
  rw [hsum, ← rotate_rotate, ← hrev_v]
  conv_lhs => rw [← take_append_drop x.length v]
  rw [reverse_append, htake, ← hdrop_len, rotate_append_length_eq,
    take_left' (by rw [length_reverse])]

/-- Word-reversal symmetry of `List.circularOccPositions`. -/
theorem circularOccPositions_reverse (w x : List α) :
    w.reverse.circularOccPositions x.reverse =
      (w.circularOccPositions x).image fun p ↦
        (2 * w.length + 1 - (p + x.length)) % w.length + 1 := by
  refine Finset.Subset.antisymm (fun q hq ↦ ?_) (circularOccPositions_reverse_subset w x)
  have hmem : (2 * w.length + 1 - (q + x.length)) % w.length + 1 ∈
      w.circularOccPositions x := by
    have h := circularOccPositions_reverse_subset w.reverse x.reverse
      (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
    simpa only [reverse_reverse, length_reverse] using h
  refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
  rcases mem_circularOccPositions.mp hq with ⟨hq1, hqw, hxw, _⟩
  simp only [length_reverse] at hqw hxw
  have hw_pos : 0 < w.length := by omega
  have ha_lt : (2 * w.length + 1 - (q + x.length)) % w.length < w.length := Nat.mod_lt _ hw_pos
  have ha_mod : (2 * w.length + 1 - (q + x.length)) % w.length ≡
      2 * w.length + 1 - (q + x.length) [MOD w.length] := Nat.mod_modEq _ w.length
  generalize (2 * w.length + 1 - (q + x.length)) % w.length = a at ha_lt ha_mod ⊢
  have hmod_eq : (2 * w.length + 1 - (a + 1 + x.length)) % w.length = (q - 1) % w.length := by
    have h1 : 2 * w.length + 1 - (a + 1 + x.length) + (a + x.length) = 2 * w.length := by omega
    have h2 : (q - 1) + (2 * w.length + 1 - (q + x.length) + x.length) = 2 * w.length := by omega
    have hsum1 : 2 * w.length + 1 - (a + 1 + x.length) + (a + x.length) ≡
        (q - 1) + (2 * w.length + 1 - (q + x.length) + x.length) [MOD w.length] := by
      rw [h1, h2]
    have hsum2 : (q - 1) + (2 * w.length + 1 - (q + x.length) + x.length) ≡
        (q - 1) + (a + x.length) [MOD w.length] :=
      Nat.ModEq.add_left _ (Nat.ModEq.add_right _ ha_mod.symm)
    exact Nat.ModEq.add_right_cancel' _ (hsum1.trans hsum2)
  rw [hmod_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma circularFactorCoverage_reverse_subset (w x : List α) :
    (w.circularFactorCoverage x).image (fun i ↦ w.length + 1 - i) ⊆
      w.reverse.circularFactorCoverage x.reverse := by
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
  rcases mem_circularFactorCoverage.mp hi with ⟨hi1, hiw, p, hp, h1 | h2⟩
  · rcases mem_circularOccPositions.mp hp with ⟨hp1, hpw, hxw, _⟩
    have hw_pos : 0 < w.length := by omega
    set q := (2 * w.length + 1 - (p + x.length)) % w.length + 1
    have hq_occ : q ∈ w.reverse.circularOccPositions x.reverse :=
      circularOccPositions_reverse_subset w x (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    refine mem_circularFactorCoverage.mpr
      ⟨by omega, by rw [length_reverse]; omega, q, hq_occ, ?_⟩
    rw [length_reverse, length_reverse]
    set k := p + x.length - 1 - i
    have hk_lt : k < x.length := by omega
    have hmod_k : (2 * w.length + 1 - (p + x.length) + k) % w.length = w.length - i := by
      have h1' : 2 * w.length + 1 - (p + x.length) + k = (w.length - i) + w.length := by omega
      rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    set r' := (2 * w.length + 1 - (p + x.length)) % w.length
    by_cases hwrap : r' + k < w.length
    · have hr'k : r' + k = w.length - i := by
        rw [← hmod_k, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hwrap]
      exact Or.inl ⟨by omega, by omega⟩
    · have hge : w.length ≤ r' + k := Nat.le_of_not_lt hwrap
      have hlt2 : r' + k - w.length < w.length := by
        have := Nat.mod_lt (2 * w.length + 1 - (p + x.length)) hw_pos
        omega
      have hr'k : r' + k - w.length = w.length - i := by
        rw [← hmod_k, ← Nat.mod_add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      exact Or.inr ⟨by omega, by omega⟩
  · rcases mem_circularOccPositions.mp hp with ⟨hp1, hpw, hxw, _⟩
    have hw_pos : 0 < w.length := by omega
    set q := (2 * w.length + 1 - (p + x.length)) % w.length + 1
    have hq_occ : q ∈ w.reverse.circularOccPositions x.reverse :=
      circularOccPositions_reverse_subset w x (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    refine mem_circularFactorCoverage.mpr
      ⟨by omega, by rw [length_reverse]; omega, q, hq_occ, ?_⟩
    rw [length_reverse, length_reverse]
    set k := p + x.length - 1 - (i + w.length)
    have hk_lt : k < x.length := by omega
    have hmod_k : (2 * w.length + 1 - (p + x.length) + k) % w.length = w.length - i := by
      have h1' : 2 * w.length + 1 - (p + x.length) + k = w.length - i := by omega
      rw [h1', Nat.mod_eq_of_lt (by omega)]
    set r' := (2 * w.length + 1 - (p + x.length)) % w.length
    by_cases hwrap : r' + k < w.length
    · have hr'k : r' + k = w.length - i := by
        rw [← hmod_k, ← Nat.mod_add_mod, Nat.mod_eq_of_lt hwrap]
      exact Or.inl ⟨by omega, by omega⟩
    · have hge : w.length ≤ r' + k := Nat.le_of_not_lt hwrap
      have hlt2 : r' + k - w.length < w.length := by
        have := Nat.mod_lt (2 * w.length + 1 - (p + x.length)) hw_pos
        omega
      have hr'k : r' + k - w.length = w.length - i := by
        rw [← hmod_k, ← Nat.mod_add_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      exact Or.inr ⟨by omega, by omega⟩

/-- Word-reversal symmetry of `List.circularFactorCoverage`: reversing both `w` and `x` reflects
`w.circularFactorCoverage x` via `i ↦ w.length + 1 - i`. -/
theorem circularFactorCoverage_reverse (w x : List α) :
    w.reverse.circularFactorCoverage x.reverse =
      (w.circularFactorCoverage x).image fun i ↦ w.length + 1 - i := by
  refine Finset.Subset.antisymm (fun j hj ↦ ?_) (circularFactorCoverage_reverse_subset w x)
  have hj_icc := Finset.mem_Icc.mp (circularFactorCoverage_subset_Icc w.reverse x.reverse hj)
  rw [length_reverse] at hj_icc
  have hmem := circularFactorCoverage_reverse_subset w.reverse x.reverse
    (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
  rw [reverse_reverse, reverse_reverse, length_reverse] at hmem
  exact Finset.mem_image.mpr ⟨w.length + 1 - j, hmem, by omega⟩

private lemma nonempty_inter_image_sub_iff {N : ℕ} {Γ C : Finset ℕ}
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

private lemma image_sub_subset_Icc_iff {N : ℕ} {Γ : Finset ℕ} :
    (Γ.image fun p ↦ N + 1 - p) ⊆ Finset.Icc 1 N ↔ Γ ⊆ Finset.Icc 1 N := by
  simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_Icc]
  exact ⟨fun h p hp ↦ by have := h ⟨p, hp, rfl⟩; omega,
    fun h q ⟨p, hp, hq⟩ ↦ by have := h hp; omega⟩

/-- Reversing `w` preserves circular string attractors under `p ↦ w.length + 1 - p`. -/
theorem isCircularAttractor_reverse_iff (w : List α) (Γ : Finset ℕ) :
    IsCircularAttractor w.reverse (Γ.image fun p ↦ w.length + 1 - p) ↔
      IsCircularAttractor w Γ := by
  simp only [isCircularAttractor_iff, length_reverse, image_sub_subset_Icc_iff]
  constructor
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun x hx ⟨v, hv, hinf⟩ ↦ ?_⟩
    have hhit := hcov x.reverse (by simpa only [ne_eq, reverse_eq_nil_iff] using hx)
      ⟨v.reverse, hv.reverse, hinf.reverse⟩
    rwa [circularFactorCoverage_reverse,
      nonempty_inter_image_sub_iff (circularFactorCoverage_subset_Icc w x)] at hhit
  · rintro ⟨hsub, hcov⟩
    refine ⟨hsub, fun y hy ⟨v, hv, hinf⟩ ↦ ?_⟩
    have hhit := hcov y.reverse (by simpa only [ne_eq, reverse_eq_nil_iff] using hy)
      ⟨v.reverse, by simpa only [reverse_reverse] using hv.reverse, hinf.reverse⟩
    have hcov_y : w.reverse.circularFactorCoverage y =
        (w.circularFactorCoverage y.reverse).image fun i ↦ w.length + 1 - i := by
      simpa only [reverse_reverse] using circularFactorCoverage_reverse w y.reverse
    rwa [hcov_y, nonempty_inter_image_sub_iff (circularFactorCoverage_subset_Icc w y.reverse)]

/-- Reversing `w` preserves `List.minCircularAttractorSize`. -/
theorem minCircularAttractorSize_reverse (w : List α) :
    w.reverse.minCircularAttractorSize = w.minCircularAttractorSize := by
  have hcard_eq : ∀ Γ : Finset ℕ, Γ ⊆ Finset.Icc 1 w.length →
      (Γ.image fun p ↦ w.length + 1 - p).card = Γ.card := fun Γ hΓ ↦
    Finset.card_image_of_injOn fun p hp q hq _ ↦ by
      have := Finset.mem_Icc.mp (hΓ hp); have := Finset.mem_Icc.mp (hΓ hq); omega
  have hinv : ∀ Γ' : Finset ℕ, Γ' ⊆ Finset.Icc 1 w.length →
      (Γ'.image fun p ↦ w.length + 1 - p).image (fun p ↦ w.length + 1 - p) = Γ' :=
    fun Γ' hΓ' ↦ by
      ext p; simp only [Finset.mem_image]
      exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hqp⟩ ↦ by
          have := Finset.mem_Icc.mp (hΓ' hq); rwa [show q = p by omega] at hq,
        fun hp ↦ by have :=
          Finset.mem_Icc.mp (hΓ' hp); exact ⟨w.length + 1 - p, ⟨p, hp, rfl⟩, by omega⟩⟩
  have himg : (w.reverse.circularAttractors).image Finset.card =
      (w.circularAttractors).image Finset.card := by
    ext k
    simp only [Finset.mem_image, mem_circularAttractors]
    constructor
    · rintro ⟨Γ', hΓ', rfl⟩
      have hΓ'_sub : Γ' ⊆ Finset.Icc 1 w.length := by simpa [length_reverse] using hΓ'.1
      refine ⟨Γ'.image fun p ↦ w.length + 1 - p, ?_, hcard_eq Γ' hΓ'_sub⟩
      rw [← isCircularAttractor_reverse_iff, hinv Γ' hΓ'_sub]
      exact hΓ'
    · rintro ⟨Γ, hΓ, rfl⟩
      exact ⟨Γ.image fun p ↦ w.length + 1 - p,
        (isCircularAttractor_reverse_iff w Γ).mpr hΓ, hcard_eq Γ hΓ.1⟩
  simp only [minCircularAttractorSize_def, himg]

/-- Concrete witness: `{1, 3}` is a circular string attractor of `[0, 0, 1] : List ℕ`. -/
theorem isCircularAttractor_witness_aab :
    IsCircularAttractor ([0, 0, 1] : List ℕ) {1, 3} := by decide

/-- Concrete negative witness: `{1, 2}` is not a circular string attractor of `[0, 0, 1]`. -/
theorem not_isCircularAttractor_witness_aab :
    ¬ IsCircularAttractor ([0, 0, 1] : List ℕ) {1, 2} := by decide

/-- Concrete minimum circular attractor size witness: `minCircularAttractorSize [0, 0, 1] = 2`. -/
theorem minCircularAttractorSize_witness_aab :
    ([0, 0, 1] : List ℕ).minCircularAttractorSize = 2 := by decide

/-- Concrete smallest circular attractors witness for `[0, 0, 1]`. -/
theorem smallestCircularAttractors_witness_aab :
    ([0, 0, 1] : List ℕ).smallestCircularAttractors = {{1, 3}, {2, 3}} := by decide

/-- Concrete separation witness: `{3, 4}` is a circular string attractor of `[0, 0, 1, 0]`
that is not a linear string attractor of `[0, 0, 1, 0]`. -/
theorem exists_isCircularAttractor_not_isStringAttractor :
    IsCircularAttractor ([0, 0, 1, 0] : List ℕ) {3, 4} ∧
      ¬ IsStringAttractor ([0, 0, 1, 0] : List ℕ) {3, 4} := by decide

/-- Concrete separation witness: `{2, 3}` is a linear string attractor of `[0, 0, 1, 1]`
that is not a circular string attractor of `[0, 0, 1, 1]`. -/
theorem exists_isStringAttractor_not_isCircularAttractor :
    IsStringAttractor ([0, 0, 1, 1] : List ℕ) {2, 3} ∧
      ¬ IsCircularAttractor ([0, 0, 1, 1] : List ℕ) {2, 3} := by decide

end SymmetriesAndWitnesses

end List
