module

public import PaperLib.NumberTheory.Additive.GeneralizedNumericalSemigroup.Basic
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.LinearAlgebra.Finsupp.Defs

import Mathlib.Order.WellQuasiOrder

/-!
# Generalized Numerical Semigroups: Pseudo-Frobenius Sets, Extensions, and Monomial Orders

This module develops the extension, minimal-generator, and monomial-order theory of generalized
numerical semigroups in `ι → ℕ`, building on `Additive.GeneralizedNumericalSemigroup.Basic` and
`Mathlib.Data.Finsupp.MonomialOrder`:
- pseudo-Frobenius sets `gnsPseudoFrobenius` (`PF(S)`), semigroup type `gnsType` (`t(S)`), the
  maximal-gap characterization `PF(S) = Maximals_{≤_S}(H(S))`, existence of `GnsLE`-dominating
  pseudo-Frobenius elements above every gap, and
  `gnsLub (gnsPseudoFrobenius S) = gnsLub (gnsGaps S)`;
- special gaps `gnsSpecialGaps` (`SG(S)`) and unitary extensions `gnsInsertSpecialGap` (`S ∪ {x}`),
  characterizing single-gap extensions of generalized numerical semigroups;
- minimal generating sets `gnsMinimalGenerators` (`A(T) = T* \ (T* + T*)`), generation and
  finiteness over `[Finite ι]`, unitary removals `gnsEraseMinimalGen` (`T \ {x}`), and mutual
  inverse identities with `gnsInsertSpecialGap`;
- concrete two-dimensional witnesses in `Fin 2 → ℕ` separating `gnsSpecialGaps`,
  `gnsPseudoFrobenius`, and `gnsGaps`;
- monomial orders on `ι → ℕ` via `PaperLib.MonomialOrder.toVecSyn`, `vecLt`, and `vecLe`,
  compatibility with `≤`, well-foundedness, unique minima, evaluation of `MonomialOrder.lex` as
  `Pi.Lex`, Dickson's lemma on `ι → ℕ`, and the Dickson characterization of monomial-order
  relations.

## Main declarations

- `PaperLib.AddSubmonoid.gnsPseudoFrobenius`, `PaperLib.AddSubmonoid.gnsType`,
  `PaperLib.AddSubmonoid.mem_gnsPseudoFrobenius_iff_maximal_gnsLE`,
  `PaperLib.AddSubmonoid.IsGeneralizedNumerical.exists_mem_gnsPseudoFrobenius_gnsLE`,
  `PaperLib.AddSubmonoid.IsGeneralizedNumerical.gnsLub_gnsPseudoFrobenius_eq_gnsLub_gnsGaps`:
  pseudo-Frobenius elements, type, `GnsLE`-maximality, and `gnsLub` invariance.
- `PaperLib.AddSubmonoid.gnsSpecialGaps`, `PaperLib.AddSubmonoid.gnsInsertSpecialGap`,
  `PaperLib.AddSubmonoid.IsGeneralizedNumerical.gnsInsertSpecialGap`,
  `PaperLib.AddSubmonoid.gnsGenus_gnsInsertSpecialGap`,
  `PaperLib.AddSubmonoid.isGeneralizedNumerical_insert_iff`:
  special gaps and unitary extensions `S ∪ {x}`.
- `PaperLib.AddSubmonoid.gnsMinimalGenerators`,
  `PaperLib.AddSubmonoid.closure_gnsMinimalGenerators`,
  `PaperLib.AddSubmonoid.IsGeneralizedNumerical.finite_gnsMinimalGenerators`,
  `PaperLib.AddSubmonoid.gnsEraseMinimalGen`,
  `PaperLib.AddSubmonoid.gnsGenus_gnsEraseMinimalGen`,
  `PaperLib.AddSubmonoid.isGeneralizedNumerical_diff_singleton_iff`,
  `PaperLib.AddSubmonoid.gnsEraseMinimalGen_gnsInsertSpecialGap`,
  `PaperLib.AddSubmonoid.gnsInsertSpecialGap_gnsEraseMinimalGen`:
  minimal generators, unitary removals `T \ {x}`, and mutual inverse identities.
- `PaperLib.MonomialOrder.toVecSyn`, `PaperLib.MonomialOrder.vecLt`,
  `PaperLib.MonomialOrder.vecLe`, `PaperLib.MonomialOrder.wellFounded_vecLt`,
  `PaperLib.MonomialOrder.existsUnique_vecMin`, `PaperLib.MonomialOrder.lex_vecLt_iff`,
  `PaperLib.MonomialOrder.exists_strictMono_monotone_subseq`,
  `PaperLib.MonomialOrder.ofVecAddEquiv`, `PaperLib.MonomialOrder.exists_vecLt_eq_iff`:
  monomial orders on `ι → ℕ`, lexicographic evaluation, and Dickson characterization.
-/

public section

open AddSubmonoid

namespace PaperLib.AddSubmonoid

section PseudoFrobenius

variable {ι : Type*}

/-- The *pseudo-Frobenius set* `PF(S)` of an additive submonoid `S` of `ι → ℕ`, consisting of all
gaps `x ∈ gnsGaps S` such that `x + s ∈ S` for every nonzero `s ∈ S`. -/
@[expose] def gnsPseudoFrobenius (S : AddSubmonoid (ι → ℕ)) : Set (ι → ℕ) :=
  {x ∈ gnsGaps S | ∀ s ∈ S, s ≠ 0 → x + s ∈ S}

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsPseudoFrobenius`. -/
theorem gnsPseudoFrobenius_def (S : AddSubmonoid (ι → ℕ)) :
    gnsPseudoFrobenius S = {x ∈ gnsGaps S | ∀ s ∈ S, s ≠ 0 → x + s ∈ S} := rfl

/-- Membership in `gnsPseudoFrobenius S` holds iff `x ∈ gnsGaps S` and `x + s ∈ S` for every
nonzero `s ∈ S`. -/
@[simp, grind =]
theorem mem_gnsPseudoFrobenius {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ} :
    x ∈ gnsPseudoFrobenius S ↔ x ∈ gnsGaps S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S := Iff.rfl

/-- Every pseudo-Frobenius element of `S` is a gap of `S`. -/
theorem gnsPseudoFrobenius_subset_gnsGaps (S : AddSubmonoid (ι → ℕ)) :
    gnsPseudoFrobenius S ⊆ gnsGaps S := fun _ hx ↦ hx.1

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` has empty pseudo-Frobenius set. -/
@[simp]
theorem gnsPseudoFrobenius_top :
    gnsPseudoFrobenius (⊤ : AddSubmonoid (ι → ℕ)) = ∅ := by
  ext x
  simp

/-- A generalized numerical semigroup has finitely many pseudo-Frobenius elements. -/
theorem IsGeneralizedNumerical.finite_gnsPseudoFrobenius {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) : (gnsPseudoFrobenius S).Finite :=
  hS.finite_gnsGaps.subset (gnsPseudoFrobenius_subset_gnsGaps S)

/-- The *type* `t(S)` of an additive submonoid `S` of `ι → ℕ`, defined as the cardinality of
`gnsPseudoFrobenius S` via `Set.ncard`. -/
@[expose] noncomputable def gnsType (S : AddSubmonoid (ι → ℕ)) : ℕ :=
  (gnsPseudoFrobenius S).ncard

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsType`. -/
theorem gnsType_def (S : AddSubmonoid (ι → ℕ)) :
    gnsType S = (gnsPseudoFrobenius S).ncard := rfl

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` has type `0`. -/
@[simp]
theorem gnsType_top : gnsType (⊤ : AddSubmonoid (ι → ℕ)) = 0 := by
  simp [gnsType_def]

/-- Order-theoretic characterization `PF(S) = Maximals_{≤_S}(H(S))`: a vector `x` belongs to
`gnsPseudoFrobenius S` if and only if `x` is a `GnsLE`-maximal element of `gnsGaps S`. -/
theorem mem_gnsPseudoFrobenius_iff_maximal_gnsLE {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ} :
    x ∈ gnsPseudoFrobenius S ↔ x ∈ gnsGaps S ∧ ∀ y ∈ gnsGaps S, GnsLE S x y → y = x := by
  rw [mem_gnsPseudoFrobenius]
  refine and_congr_right fun _ ↦ ⟨fun hpf y hy hxy ↦ ?_, fun hmax s hs hs0 ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := gnsLE_iff.mp hxy
    by_cases hs0 : s = 0
    · simp [hs0]
    · exact (mem_gnsGaps.mp hy (hpf s hs hs0)).elim
  · by_contra hnot
    have hgap : x + s ∈ gnsGaps S := mem_gnsGaps.mpr hnot
    have heq : x + s = x := hmax (x + s) hgap (gnsLE_iff.mpr ⟨s, hs, rfl⟩)
    exact hs0 (add_left_cancel (heq.trans (add_zero x).symm))

/-- Every gap `h ∈ gnsGaps S` of a generalized numerical semigroup `S` is `GnsLE`-dominated by
some pseudo-Frobenius element `h' ∈ gnsPseudoFrobenius S`. -/
theorem IsGeneralizedNumerical.exists_mem_gnsPseudoFrobenius_gnsLE {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) {h : ι → ℕ} (hh : h ∈ gnsGaps S) :
    ∃ h' ∈ gnsPseudoFrobenius S, GnsLE S h h' := by
  let U : Set (ι → ℕ) := {y ∈ gnsGaps S | GnsLE S h y}
  have hU_fin : U.Finite := hS.finite_gnsGaps.subset fun _ hy ↦ hy.1
  obtain ⟨h', -, hm⟩ := hU_fin.exists_le_maximal (a := h) ⟨hh, GnsLE.refl S h⟩
  refine ⟨h', mem_gnsPseudoFrobenius_iff_maximal_gnsLE.mpr ⟨hm.prop.1, fun y hy hle ↦ ?_⟩,
    hm.prop.2⟩
  exact (hm.eq_of_le ⟨hy, hm.prop.2.trans hle⟩ hle.le).symm

/-- For a generalized numerical semigroup `S`, `gnsPseudoFrobenius S` is nonempty if and only if
`S ≠ ⊤`. -/
theorem IsGeneralizedNumerical.gnsPseudoFrobenius_nonempty_iff_ne_top {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) : (gnsPseudoFrobenius S).Nonempty ↔ S ≠ ⊤ := by
  rw [← gnsGaps_nonempty_iff_ne_top]
  refine ⟨fun hne ↦ hne.mono (gnsPseudoFrobenius_subset_gnsGaps S), fun ⟨h, hh⟩ ↦ ?_⟩
  obtain ⟨h', hh', -⟩ := hS.exists_mem_gnsPseudoFrobenius_gnsLE hh
  exact ⟨h', hh'⟩

/-- For every generalized numerical semigroup `S`, the componentwise least upper bound of
`gnsPseudoFrobenius S` coincides with that of `gnsGaps S`. -/
theorem IsGeneralizedNumerical.gnsLub_gnsPseudoFrobenius_eq_gnsLub_gnsGaps
    {S : AddSubmonoid (ι → ℕ)} (hS : IsGeneralizedNumerical S) :
    gnsLub (gnsPseudoFrobenius S) = gnsLub (gnsGaps S) := by
  by_cases htop : S = ⊤
  · subst htop
    rw [gnsPseudoFrobenius_top, gnsGaps_top]
  · have hpf_ne : (gnsPseudoFrobenius S).Nonempty :=
      hS.gnsPseudoFrobenius_nonempty_iff_ne_top.mpr htop
    have hgap_ne : (gnsGaps S).Nonempty := gnsGaps_nonempty_iff_ne_top.mpr htop
    apply le_antisymm
    · exact gnsLub_mono hpf_ne hS.finite_gnsGaps (gnsPseudoFrobenius_subset_gnsGaps S)
    · refine gnsLub_le hgap_ne fun h hh ↦ ?_
      obtain ⟨h', hh', hle⟩ := hS.exists_mem_gnsPseudoFrobenius_gnsLE hh
      exact hle.le.trans (le_gnsLub hS.finite_gnsPseudoFrobenius hh')

/-- A generalized numerical semigroup `S` is Frobenius if and only if
`gnsLub (gnsPseudoFrobenius S)` belongs to `gnsGaps S`. -/
theorem isFrobeniusGNS_iff_gnsLub_gnsPseudoFrobenius_mem_gnsGaps {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) :
    IsFrobeniusGNS S ↔ gnsLub (gnsPseudoFrobenius S) ∈ gnsGaps S := by
  rw [hS.gnsLub_gnsPseudoFrobenius_eq_gnsLub_gnsGaps, isFrobeniusGNS_iff_gnsLub_mem_gnsGaps hS]

end PseudoFrobenius

section SpecialGapsAndExtensions

variable {ι : Type*}

/-- The set of *special gaps* `SG(S)` of an additive submonoid `S` of `ι → ℕ`, consisting of
pseudo-Frobenius elements `x ∈ gnsPseudoFrobenius S` satisfying `x + x ∈ S`. -/
@[expose] def gnsSpecialGaps (S : AddSubmonoid (ι → ℕ)) : Set (ι → ℕ) :=
  {x ∈ gnsPseudoFrobenius S | x + x ∈ S}

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsSpecialGaps`. -/
theorem gnsSpecialGaps_def (S : AddSubmonoid (ι → ℕ)) :
    gnsSpecialGaps S = {x ∈ gnsPseudoFrobenius S | x + x ∈ S} := rfl

/-- Membership in `gnsSpecialGaps S` holds iff `x ∈ gnsPseudoFrobenius S` and `x + x ∈ S`. -/
@[simp, grind =]
theorem mem_gnsSpecialGaps {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ} :
    x ∈ gnsSpecialGaps S ↔ x ∈ gnsPseudoFrobenius S ∧ x + x ∈ S := Iff.rfl

/-- Scalar-multiple characterization of membership in `gnsSpecialGaps S` via `2 • x ∈ S`. -/
theorem mem_gnsSpecialGaps_iff_two_nsmul {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ} :
    x ∈ gnsSpecialGaps S ↔ x ∈ gnsPseudoFrobenius S ∧ 2 • x ∈ S := by
  rw [mem_gnsSpecialGaps, two_nsmul]

/-- Every special gap of `S` is a pseudo-Frobenius element of `S`. -/
theorem gnsSpecialGaps_subset_gnsPseudoFrobenius (S : AddSubmonoid (ι → ℕ)) :
    gnsSpecialGaps S ⊆ gnsPseudoFrobenius S := fun _ hx ↦ hx.1

/-- Every special gap of `S` is a gap of `S`. -/
theorem gnsSpecialGaps_subset_gnsGaps (S : AddSubmonoid (ι → ℕ)) :
    gnsSpecialGaps S ⊆ gnsGaps S :=
  (gnsSpecialGaps_subset_gnsPseudoFrobenius S).trans (gnsPseudoFrobenius_subset_gnsGaps S)

/-- The full submonoid `⊤ : AddSubmonoid (ι → ℕ)` has empty special-gap set. -/
@[simp]
theorem gnsSpecialGaps_top : gnsSpecialGaps (⊤ : AddSubmonoid (ι → ℕ)) = ∅ := by
  ext x
  simp

/-- A generalized numerical semigroup has finitely many special gaps. -/
theorem IsGeneralizedNumerical.finite_gnsSpecialGaps {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) : (gnsSpecialGaps S).Finite :=
  hS.finite_gnsGaps.subset (gnsSpecialGaps_subset_gnsGaps S)

/-- Unitary extension `S ∪ {x}` obtained by adjoining a special gap `x ∈ gnsSpecialGaps S` to an
additive submonoid `S` of `ι → ℕ`. -/
@[expose] def gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsSpecialGaps S) : AddSubmonoid (ι → ℕ) where
  carrier := insert x (S : Set (ι → ℕ))
  zero_mem' := Set.mem_insert_of_mem x S.zero_mem
  add_mem' {a b} ha hb := by
    rcases Set.mem_insert_iff.mp ha with hax | haS <;>
      rcases Set.mem_insert_iff.mp hb with hbx | hbS
    · rw [hax, hbx]
      exact Set.mem_insert_of_mem x hx.2
    · rw [hax]
      by_cases hb0 : b = 0
      · simp [hb0]
      · exact Set.mem_insert_of_mem x (hx.1.2 b hbS hb0)
    · rw [hbx]
      by_cases ha0 : a = 0
      · simp [ha0]
      · rw [add_comm]
        exact Set.mem_insert_of_mem x (hx.1.2 a haS ha0)
    · exact Set.mem_insert_of_mem x (S.add_mem haS hbS)

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsInsertSpecialGap` on its carrier. -/
theorem gnsInsertSpecialGap_def {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsSpecialGaps S) :
    (gnsInsertSpecialGap hx).carrier = insert x (S : Set (ι → ℕ)) := rfl

/-- Set coercion of `gnsInsertSpecialGap hx`. -/
@[simp]
theorem coe_gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsSpecialGaps S) :
    (gnsInsertSpecialGap hx : Set (ι → ℕ)) = insert x (S : Set (ι → ℕ)) := rfl

/-- Membership in `gnsInsertSpecialGap hx` holds iff `y = x` or `y ∈ S`. -/
@[simp, grind =]
theorem mem_gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)} {x y : ι → ℕ}
    (hx : x ∈ gnsSpecialGaps S) :
    y ∈ gnsInsertSpecialGap hx ↔ y = x ∨ y ∈ S := Iff.rfl

/-- Adjoining a special gap `x` removes `x` from the gap set:
`gnsGaps (gnsInsertSpecialGap hx) = gnsGaps S \ {x}`. -/
theorem gnsGaps_gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsSpecialGaps S) :
    gnsGaps (gnsInsertSpecialGap hx) = gnsGaps S \ {x} := by
  ext y
  simp [and_comm]

/-- Adjoining a special gap to a generalized numerical semigroup yields a generalized numerical
semigroup. -/
theorem IsGeneralizedNumerical.gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) {x : ι → ℕ} (hx : x ∈ gnsSpecialGaps S) :
    IsGeneralizedNumerical (gnsInsertSpecialGap hx) := by
  rw [isGeneralizedNumerical_def, ← gnsGaps_def, gnsGaps_gnsInsertSpecialGap hx]
  exact hS.finite_gnsGaps.sdiff

/-- Adjoining a special gap `x ∈ gnsSpecialGaps S` to a generalized numerical semigroup `S`
decreases the genus by `1`. -/
theorem gnsGenus_gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) {x : ι → ℕ} (hx : x ∈ gnsSpecialGaps S) :
    gnsGenus (gnsInsertSpecialGap hx) + 1 = gnsGenus S := by
  rw [gnsGenus_def, gnsGenus_def, gnsGaps_gnsInsertSpecialGap hx]
  exact Set.ncard_sdiff_singleton_add_one (gnsSpecialGaps_subset_gnsGaps S hx) hS.finite_gnsGaps

/-- For a generalized numerical semigroup `S` and `x ∉ S`, `insert x (S : Set (ι → ℕ))` is the
carrier of a generalized numerical semigroup if and only if `x ∈ gnsSpecialGaps S`. -/
theorem isGeneralizedNumerical_insert_iff {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) {x : ι → ℕ} (hx : x ∉ S) :
    (∃ T : AddSubmonoid (ι → ℕ),
      IsGeneralizedNumerical T ∧ (T : Set (ι → ℕ)) = insert x (S : Set (ι → ℕ))) ↔
      x ∈ gnsSpecialGaps S := by
  constructor
  · rintro ⟨T, -, hT⟩
    have hxT : x ∈ T := by rw [← SetLike.mem_coe, hT]; exact Set.mem_insert x _
    have hST : ∀ s ∈ S, s ∈ T := fun s hs ↦ by
      rw [← SetLike.mem_coe, hT]; exact Set.mem_insert_of_mem x hs
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ S.zero_mem)
    refine ⟨⟨mem_gnsGaps.mpr hx, fun s hs hs0 ↦ ?_⟩, ?_⟩
    · have hsum : x + s ∈ insert x (S : Set (ι → ℕ)) := hT ▸ T.add_mem hxT (hST s hs)
      exact (Set.mem_insert_iff.mp hsum).resolve_left fun heq ↦
        hs0 (add_left_cancel (heq.trans (add_zero x).symm))
    · have htwo : x + x ∈ insert x (S : Set (ι → ℕ)) := hT ▸ T.add_mem hxT hxT
      exact (Set.mem_insert_iff.mp htwo).resolve_left fun heq ↦
        hx0 (add_left_cancel (heq.trans (add_zero x).symm))
  · exact fun hx_sg ↦
      ⟨gnsInsertSpecialGap hx_sg, hS.gnsInsertSpecialGap hx_sg, coe_gnsInsertSpecialGap hx_sg⟩

end SpecialGapsAndExtensions

section MinimalGeneratorsAndRemovals

variable {ι : Type*}

/-- The *minimal generating set* (or set of *atoms*) `A(T) = T* \ (T* + T*)` of an additive
submonoid `T` of `ι → ℕ`, consisting of nonzero elements of `T` that cannot be decomposed as a
sum of two nonzero elements of `T`. -/
@[expose] def gnsMinimalGenerators (T : AddSubmonoid (ι → ℕ)) : Set (ι → ℕ) :=
  {x ∈ T | x ≠ 0 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ 0 → b ≠ 0 → a + b ≠ x}

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsMinimalGenerators`. -/
theorem gnsMinimalGenerators_def (T : AddSubmonoid (ι → ℕ)) :
    gnsMinimalGenerators T =
      {x ∈ T | x ≠ 0 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ 0 → b ≠ 0 → a + b ≠ x} := rfl

/-- Membership in `gnsMinimalGenerators T` holds iff `x ∈ T`, `x ≠ 0`, and `a + b ≠ x` for all
nonzero `a, b ∈ T`. -/
@[simp, grind =]
theorem mem_gnsMinimalGenerators {T : AddSubmonoid (ι → ℕ)} {x : ι → ℕ} :
    x ∈ gnsMinimalGenerators T ↔
      x ∈ T ∧ x ≠ 0 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ 0 → b ≠ 0 → a + b ≠ x := Iff.rfl

/-- Zero never belongs to `gnsMinimalGenerators T`. -/
theorem zero_notMem_gnsMinimalGenerators (T : AddSubmonoid (ι → ℕ)) :
    (0 : ι → ℕ) ∉ gnsMinimalGenerators T := fun h ↦ h.2.1 rfl

/-- Every minimal generator of `T` belongs to `T`. -/
theorem gnsMinimalGenerators_subset (T : AddSubmonoid (ι → ℕ)) :
    gnsMinimalGenerators T ⊆ (T : Set (ι → ℕ)) := fun _ hx ↦ hx.1

/-- Every generating set `G` of an additive submonoid `S` of `ι → ℕ` contains
`gnsMinimalGenerators S`. -/
theorem gnsMinimalGenerators_subset_of_closure_eq {S : AddSubmonoid (ι → ℕ)} {G : Set (ι → ℕ)}
    (hS : closure G = S) : gnsMinimalGenerators S ⊆ G := by
  intro x hx
  have hx_cl : x ∈ closure G := hS.symm ▸ hx.1
  have hdecomp :
      x = 0 ∨ x ∈ G ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ 0 ∧ b ≠ 0 ∧ a + b = x := by
    refine closure_induction (fun g hg ↦ Or.inr (Or.inl hg))
      (Or.inl (rfl : (0 : ι → ℕ) = 0)) ?_ hx_cl
    intro u v hu hv ihu ihv
    by_cases hu0 : u = 0
    · simpa [hu0] using ihv
    · by_cases hv0 : v = 0
      · simpa [hv0] using ihu
      · exact Or.inr (Or.inr ⟨u, hS ▸ hu, v, hS ▸ hv, hu0, hv0, rfl⟩)
  rcases hdecomp with rfl | hxG | ⟨a, ha, b, hb, ha0, hb0, hab⟩
  · exact (hx.2.1 rfl).elim
  · exact hxG
  · exact (hx.2.2 a ha b hb ha0 hb0 hab).elim

/-- Over `[Finite ι]`, every additive submonoid `S` of `ι → ℕ` is generated by
`gnsMinimalGenerators S`. -/
theorem closure_gnsMinimalGenerators [Finite ι] (S : AddSubmonoid (ι → ℕ)) :
    closure (gnsMinimalGenerators S) = S := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm (closure_le.mpr (gnsMinimalGenerators_subset S)) fun x hx ↦ ?_
  have hmain :
      ∀ n : ℕ, ∀ y : ι → ℕ, ∑ i, y i = n → y ∈ S → y ∈ closure (gnsMinimalGenerators S) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y hsum hy
      by_cases hy0 : y = 0
      · exact hy0 ▸ (closure (gnsMinimalGenerators S)).zero_mem
      · by_cases hmin : y ∈ gnsMinimalGenerators S
        · exact subset_closure hmin
        · rw [mem_gnsMinimalGenerators] at hmin
          push Not at hmin
          obtain ⟨a, ha, b, hb, ha0, hb0, rfl⟩ := hmin hy hy0
          have hpos : ∀ {z : ι → ℕ}, z ≠ 0 → 0 < ∑ i, z i := fun {z} hz0 ↦ by
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0
            exact (Nat.pos_of_ne_zero hi).trans_le
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
          have ha_pos := hpos ha0
          have hb_pos := hpos hb0
          have hsum_add : (∑ i, a i) + (∑ i, b i) = n := by
            simpa [Pi.add_apply, Finset.sum_add_distrib] using hsum
          exact (closure (gnsMinimalGenerators S)).add_mem
            (ih (∑ i, a i) (by omega) a rfl ha) (ih (∑ i, b i) (by omega) b rfl hb)
  exact hmain (∑ i, x i) x rfl hx

/-- Over `[Finite ι]`, every generalized numerical semigroup `S` in `ι → ℕ` has finitely many
minimal generators. -/
theorem IsGeneralizedNumerical.finite_gnsMinimalGenerators [Finite ι] {S : AddSubmonoid (ι → ℕ)}
    (hS : IsGeneralizedNumerical S) : (gnsMinimalGenerators S).Finite := by
  classical
  have hm_mem : ∀ {y : ι → ℕ} {i : ι}, gnsLub (gnsGaps S) i + 1 ≤ y i → y ∈ S ∧ y ≠ 0 := by
    intro y i hmi
    refine ⟨?_, fun hy0 ↦ by simp [hy0] at hmi⟩
    by_contra hy_not
    have hy_le : y i ≤ gnsLub (gnsGaps S) i :=
      le_gnsLub hS.finite_gnsGaps (mem_gnsGaps.mpr hy_not) i
    omega
  have hsub :
      gnsMinimalGenerators S ⊆
        gnsLowerBox (fun i ↦ ((2 * (gnsLub (gnsGaps S) i + 1) : ℕ) : ℤ)) := by
    intro a ha
    rw [gnsLowerBox_natCast, Set.mem_Iic]
    intro i
    by_contra! hgt
    dsimp only at hgt
    let u : ι → ℕ := Pi.single i (gnsLub (gnsGaps S) i + 1)
    let v : ι → ℕ := Function.update a i (a i - (gnsLub (gnsGaps S) i + 1))
    have hu : u ∈ S ∧ u ≠ 0 := hm_mem (i := i) (by simp [u])
    have hv : v ∈ S ∧ v ≠ 0 := hm_mem (i := i) (by simp only [v, Function.update_self]; omega)
    have huv : u + v = a := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [u, v, Pi.add_apply, Pi.single_eq_same, Function.update_self]
        omega
      · simp [u, v, hj]
    exact ha.2.2 u hu.1 v hv.1 hu.2 hv.2 huv
  exact (finite_gnsLowerBox _).subset hsub

/-- Unitary removal `T \ {x}` obtained by deleting a minimal generator `x ∈ gnsMinimalGenerators T`
from an additive submonoid `T` of `ι → ℕ`. -/
@[expose] def gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsMinimalGenerators T) : AddSubmonoid (ι → ℕ) where
  carrier := (T : Set (ι → ℕ)) \ {x}
  zero_mem' := ⟨T.zero_mem, fun h0 ↦ hx.2.1 (Set.mem_singleton_iff.mp h0).symm⟩
  add_mem' {a b} ha hb := by
    refine ⟨T.add_mem ha.1 hb.1, fun hab_mem ↦ ?_⟩
    have hab : a + b = x := Set.mem_singleton_iff.mp hab_mem
    by_cases ha0 : a = 0
    · exact hb.2 (Set.mem_singleton_iff.mpr (by simpa [ha0] using hab))
    · by_cases hb0 : b = 0
      · exact ha.2 (Set.mem_singleton_iff.mpr (by simpa [hb0] using hab))
      · exact hx.2.2 a ha.1 b hb.1 ha0 hb0 hab

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsEraseMinimalGen` on its carrier. -/
theorem gnsEraseMinimalGen_def {T : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsMinimalGenerators T) :
    (gnsEraseMinimalGen hx).carrier = (T : Set (ι → ℕ)) \ {x} := rfl

/-- Set coercion of `gnsEraseMinimalGen hx`. -/
@[simp]
theorem coe_gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsMinimalGenerators T) :
    (gnsEraseMinimalGen hx : Set (ι → ℕ)) = (T : Set (ι → ℕ)) \ {x} := rfl

/-- Membership in `gnsEraseMinimalGen hx` holds iff `y ∈ T` and `y ≠ x`. -/
@[simp, grind =]
theorem mem_gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)} {x y : ι → ℕ}
    (hx : x ∈ gnsMinimalGenerators T) :
    y ∈ gnsEraseMinimalGen hx ↔ y ∈ T ∧ y ≠ x := by
  change y ∈ (T : Set (ι → ℕ)) \ {x} ↔ _
  simp

/-- Deleting a minimal generator `x` adjoins `x` to the gap set:
`gnsGaps (gnsEraseMinimalGen hx) = insert x (gnsGaps T)`. -/
theorem gnsGaps_gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsMinimalGenerators T) :
    gnsGaps (gnsEraseMinimalGen hx) = insert x (gnsGaps T) := by
  ext y
  simp only [mem_gnsGaps, mem_gnsEraseMinimalGen hx, Set.mem_insert_iff]
  tauto

/-- Deleting a minimal generator from a generalized numerical semigroup yields a generalized
numerical semigroup. -/
theorem IsGeneralizedNumerical.gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)}
    (hT : IsGeneralizedNumerical T) {x : ι → ℕ} (hx : x ∈ gnsMinimalGenerators T) :
    IsGeneralizedNumerical (gnsEraseMinimalGen hx) := by
  rw [isGeneralizedNumerical_def, ← gnsGaps_def, gnsGaps_gnsEraseMinimalGen hx]
  exact hT.finite_gnsGaps.insert x

/-- Deleting a minimal generator `x ∈ gnsMinimalGenerators T` from a generalized numerical
semigroup `T` increases the genus by `1`. -/
theorem gnsGenus_gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)}
    (hT : IsGeneralizedNumerical T) {x : ι → ℕ} (hx : x ∈ gnsMinimalGenerators T) :
    gnsGenus (gnsEraseMinimalGen hx) = gnsGenus T + 1 := by
  rw [gnsGenus_def, gnsGenus_def, gnsGaps_gnsEraseMinimalGen hx]
  exact Set.ncard_insert_of_notMem (by simp [hx.1]) hT.finite_gnsGaps

/-- For a generalized numerical semigroup `T` and `x ∈ T`, `(T : Set (ι → ℕ)) \ {x}` is the
carrier of a generalized numerical semigroup if and only if `x ∈ gnsMinimalGenerators T`. -/
theorem isGeneralizedNumerical_diff_singleton_iff {T : AddSubmonoid (ι → ℕ)}
    (hT : IsGeneralizedNumerical T) {x : ι → ℕ} (hx : x ∈ T) :
    (∃ S : AddSubmonoid (ι → ℕ),
      IsGeneralizedNumerical S ∧ (S : Set (ι → ℕ)) = (T : Set (ι → ℕ)) \ {x}) ↔
      x ∈ gnsMinimalGenerators T := by
  constructor
  · rintro ⟨S, -, hS⟩
    have hx_notS : x ∉ S := by rw [← SetLike.mem_coe, hS]; simp
    refine ⟨hx, fun h0 ↦ hx_notS (h0 ▸ S.zero_mem), fun a ha b hb ha0 hb0 hab ↦ ?_⟩
    have haS : a ∈ S := by
      rw [← SetLike.mem_coe, hS, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨ha, fun hax ↦ hb0 ?_⟩
      subst hax
      exact add_left_cancel (hab.trans (add_zero a).symm)
    have hbS : b ∈ S := by
      rw [← SetLike.mem_coe, hS, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨hb, fun hbx ↦ ha0 ?_⟩
      subst hbx
      exact add_right_cancel (hab.trans (zero_add b).symm)
    exact hx_notS (hab ▸ S.add_mem haS hbS)
  · exact fun hx_min ↦
      ⟨gnsEraseMinimalGen hx_min, hT.gnsEraseMinimalGen hx_min, coe_gnsEraseMinimalGen hx_min⟩

/-- Every adjoined special gap `x ∈ gnsSpecialGaps S` becomes a minimal generator of
`gnsInsertSpecialGap hx`. -/
theorem mem_gnsMinimalGenerators_gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsSpecialGaps S) :
    x ∈ gnsMinimalGenerators (gnsInsertSpecialGap hx) := by
  have hx_notS : x ∉ S := mem_gnsGaps.mp hx.1.1
  refine ⟨by simp, fun h0 ↦ hx_notS (h0 ▸ S.zero_mem), fun a ha b hb ha0 hb0 hab ↦ ?_⟩
  rcases (mem_gnsInsertSpecialGap hx).mp ha with rfl | haS
  · exact hb0 (add_left_cancel (hab.trans (add_zero a).symm))
  · rcases (mem_gnsInsertSpecialGap hx).mp hb with rfl | hbS
    · exact ha0 (add_right_cancel (hab.trans (zero_add b).symm))
    · exact hx_notS (hab ▸ S.add_mem haS hbS)

/-- Deleting `x` from `gnsInsertSpecialGap hx` recovers `S`. -/
@[simp]
theorem gnsEraseMinimalGen_gnsInsertSpecialGap {S : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsSpecialGaps S) :
    gnsEraseMinimalGen (mem_gnsMinimalGenerators_gnsInsertSpecialGap hx) = S := by
  ext y
  have hx_notS : x ∉ S := mem_gnsGaps.mp hx.1.1
  simp only [mem_gnsEraseMinimalGen, mem_gnsInsertSpecialGap hx]
  exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hy ↦ ⟨Or.inr hy, fun heq ↦ hx_notS (heq ▸ hy)⟩⟩

/-- Every deleted minimal generator `x ∈ gnsMinimalGenerators T` becomes a special gap of
`gnsEraseMinimalGen hx`. -/
theorem mem_gnsSpecialGaps_gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsMinimalGenerators T) :
    x ∈ gnsSpecialGaps (gnsEraseMinimalGen hx) := by
  refine ⟨⟨by simp, fun s hs hs0 ↦ ?_⟩, ?_⟩
  · rw [mem_gnsEraseMinimalGen hx] at hs ⊢
    exact ⟨T.add_mem hx.1 hs.1, fun heq ↦ hs0 (add_left_cancel (heq.trans (add_zero x).symm))⟩
  · rw [mem_gnsEraseMinimalGen hx]
    exact ⟨T.add_mem hx.1 hx.1, fun heq ↦ hx.2.1 (add_left_cancel (heq.trans (add_zero x).symm))⟩

/-- Adjoining `x` back to `gnsEraseMinimalGen hx` recovers `T`. -/
@[simp]
theorem gnsInsertSpecialGap_gnsEraseMinimalGen {T : AddSubmonoid (ι → ℕ)} {x : ι → ℕ}
    (hx : x ∈ gnsMinimalGenerators T) :
    gnsInsertSpecialGap (mem_gnsSpecialGaps_gnsEraseMinimalGen hx) = T := by
  ext y
  simp only [mem_gnsInsertSpecialGap, mem_gnsEraseMinimalGen hx]
  refine ⟨fun h ↦ h.elim (fun hy ↦ hy ▸ hx.1) And.left, fun hy ↦ ?_⟩
  by_cases hyx : y = x
  · exact Or.inl hyx
  · exact Or.inr ⟨hy, hyx⟩

end MinimalGeneratorsAndRemovals

section ExtensionWitnesses

private lemma ext_fin_two {x y : Fin 2 → ℕ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext j
  fin_cases j <;> assumption

private lemma eq_zero_fin_two_iff {x : Fin 2 → ℕ} : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 :=
  ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩, fun ⟨h0, h1⟩ ↦ ext_fin_two h0 h1⟩

/-- The minimal generating set of `⊤ : AddSubmonoid (Fin 2 → ℕ)` is `{![1, 0], ![0, 1]}`. -/
theorem gnsMinimalGenerators_top_fin_two :
    gnsMinimalGenerators (⊤ : AddSubmonoid (Fin 2 → ℕ)) = {![1, 0], ![0, 1]} := by
  ext x
  simp only [mem_gnsMinimalGenerators, mem_top, true_and, forall_const, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx0, hindecomp⟩
    have hpos : 0 < x 0 + x 1 := by
      by_contra hle
      exact hx0 (eq_zero_fin_two_iff.mpr ⟨by omega, by omega⟩)
    by_cases h1 : x 0 + x 1 = 1
    · rcases (by omega : (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = 1)) with ⟨h00, h01⟩ | ⟨h00, h01⟩
      · exact Or.inl (ext_fin_two h00 h01)
      · exact Or.inr (ext_fin_two h00 h01)
    · exfalso
      by_cases hx0_pos : 1 ≤ x 0
      · exact hindecomp ![1, 0] ![x 0 - 1, x 1] (by decide)
          (fun h ↦ by rw [eq_zero_fin_two_iff] at h; simp only [Matrix.cons_val_zero,
            Matrix.cons_val_one] at h; omega)
          (ext_fin_two (by simp; omega) (by simp))
      · exact hindecomp ![0, 1] ![x 0, x 1 - 1] (by decide)
          (fun h ↦ by rw [eq_zero_fin_two_iff] at h; simp only [Matrix.cons_val_zero,
            Matrix.cons_val_one] at h; omega)
          (ext_fin_two (by simp) (by simp; omega))
  · rintro (rfl | rfl) <;> refine ⟨by decide, fun a b ha0 hb0 hab ↦ ?_⟩
    · have h0 : a 0 + b 0 = 1 := congr_fun hab 0
      have h1 : a 1 + b 1 = 0 := congr_fun hab 1
      rcases (by omega : a 0 = 0 ∨ b 0 = 0) with hz | hz
      · exact ha0 (eq_zero_fin_two_iff.mpr ⟨hz, by omega⟩)
      · exact hb0 (eq_zero_fin_two_iff.mpr ⟨hz, by omega⟩)
    · have h0 : a 0 + b 0 = 0 := congr_fun hab 0
      have h1 : a 1 + b 1 = 1 := congr_fun hab 1
      rcases (by omega : a 1 = 0 ∨ b 1 = 0) with hz | hz
      · exact ha0 (eq_zero_fin_two_iff.mpr ⟨by omega, hz⟩)
      · exact hb0 (eq_zero_fin_two_iff.mpr ⟨by omega, hz⟩)

/-- For `gnsUnitAxesCompl` (`ℕ² \ {(1, 0), (0, 1)}`), every gap is pseudo-Frobenius:
`gnsPseudoFrobenius gnsUnitAxesCompl = {![1, 0], ![0, 1]}`. -/
theorem gnsPseudoFrobenius_gnsUnitAxesCompl :
    gnsPseudoFrobenius gnsUnitAxesCompl = {![1, 0], ![0, 1]} := by
  ext x
  simp only [mem_gnsPseudoFrobenius, gnsGaps_gnsUnitAxesCompl, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro (rfl | rfl)
  · refine ⟨Or.inl rfl, fun s _ hs0 ↦ mem_gnsUnitAxesCompl.mpr ⟨?_, ?_⟩⟩
    · exact fun h ↦ hs0 (add_left_cancel (h.trans (add_zero _).symm))
    · intro h; have h0 := congr_fun h 0; simp at h0
  · refine ⟨Or.inr rfl, fun s _ hs0 ↦ mem_gnsUnitAxesCompl.mpr ⟨?_, ?_⟩⟩
    · intro h; have h1 := congr_fun h 1; simp at h1
    · exact fun h ↦ hs0 (add_left_cancel (h.trans (add_zero _).symm))

/-- For `gnsUnitAxesCompl` (`ℕ² \ {(1, 0), (0, 1)}`), every gap is a special gap:
`gnsSpecialGaps gnsUnitAxesCompl = {![1, 0], ![0, 1]}`. -/
theorem gnsSpecialGaps_gnsUnitAxesCompl :
    gnsSpecialGaps gnsUnitAxesCompl = {![1, 0], ![0, 1]} := by
  ext x
  rw [mem_gnsSpecialGaps, Set.ext_iff.mp gnsPseudoFrobenius_gnsUnitAxesCompl x]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro (rfl | rfl) <;> exact ⟨by simp, by rw [mem_gnsUnitAxesCompl]; decide⟩

/-- For `ordinaryGNSOfBound ![2, 0]` (`O(2, 0) = ℕ² \ {(1, 0), (2, 0)}`), the pseudo-Frobenius set
is `{![1, 0], ![2, 0]}`. -/
theorem gnsPseudoFrobenius_ordinaryGNSOfBound_two_zero :
    gnsPseudoFrobenius (ordinaryGNSOfBound (![2, 0] : Fin 2 → ℕ)) = {![1, 0], ![2, 0]} := by
  ext x
  rw [mem_gnsPseudoFrobenius, gnsGaps_ordinaryGNSOfBound]
  simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨⟨hx_le, hx0⟩, -⟩
    have h0 : x 0 ≤ 2 := by simpa using hx_le 0
    have h1 : x 1 ≤ 0 := by simpa using hx_le 1
    rcases (by omega : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2) with hx00 | hx01 | hx02
    · exact (hx0 (ext_fin_two (by simpa using hx00) (by simp; omega))).elim
    · exact Or.inl (ext_fin_two (by simpa using hx01) (by simp; omega))
    · exact Or.inr (ext_fin_two (by simpa using hx02) (by simp; omega))
  · rintro (rfl | rfl)
    · refine ⟨⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, fun s hs hs0 ↦ ?_⟩
      rw [mem_ordinaryGNSOfBound] at hs ⊢
      rcases hs with rfl | hnotle
      · exact (hs0 rfl).elim
      · refine Or.inr fun hle ↦ hnotle fun i ↦ ?_
        have hi0 : 1 + s 0 ≤ 2 := by simpa using hle 0
        have hi1 : s 1 ≤ 0 := by simpa using hle 1
        fin_cases i
        · exfalso
          exact hnotle fun k ↦ by
            fin_cases k
            · simp only [Fin.zero_eta, Matrix.cons_val_zero]; omega
            · simp only [Fin.mk_one, Matrix.cons_val_one]; omega
        · simpa using hi1
    · refine ⟨⟨fun i ↦ by fin_cases i <;> decide, by decide⟩, fun s _ hs0 ↦ ?_⟩
      rw [mem_ordinaryGNSOfBound]
      refine Or.inr fun hle ↦ hs0 ?_
      have hi0 : 2 + s 0 ≤ 2 := hle 0
      have hi1 : 0 + s 1 ≤ 0 := hle 1
      exact eq_zero_fin_two_iff.mpr ⟨by omega, by omega⟩

/-- For `ordinaryGNSOfBound ![2, 0]`, the special-gap set is `{![2, 0]}`, strictly smaller than
`gnsPseudoFrobenius = {![1, 0], ![2, 0]}` since `![1, 0] + ![1, 0] = ![2, 0]` is a gap. -/
theorem gnsSpecialGaps_ordinaryGNSOfBound_two_zero :
    gnsSpecialGaps (ordinaryGNSOfBound (![2, 0] : Fin 2 → ℕ)) = {![2, 0]} := by
  ext x
  rw [mem_gnsSpecialGaps, Set.ext_iff.mp gnsPseudoFrobenius_ordinaryGNSOfBound_two_zero x]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, htwo⟩
    · rw [mem_ordinaryGNSOfBound] at htwo
      rcases htwo with h0 | hnotle
      · exfalso; have hc := congr_fun h0 0; simp at hc
      · exfalso; exact hnotle fun i ↦ by fin_cases i <;> decide
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, mem_ordinaryGNSOfBound.mpr (Or.inr fun hle ↦ ?_)⟩
    have h0 := hle 0
    simp at h0

/-- Two-dimensional additive submonoid `ℕ² \ {(1, 0), (3, 0)}` separating `gnsPseudoFrobenius`
from `gnsGaps` even when `2 • ![1, 0] = ![2, 0]` lies in the semigroup. -/
def gnsGapOneThreeCompl : AddSubmonoid (Fin 2 → ℕ) where
  carrier := ({![1, 0], ![3, 0]} : Set (Fin 2 → ℕ))ᶜ
  zero_mem' := by decide
  add_mem' {a b} ha hb := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb ⊢
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · have h0 : a 0 + b 0 = 1 := congr_fun hab 0
      have h1 : a 1 + b 1 = 0 := congr_fun hab 1
      rcases (by omega : a 0 = 1 ∨ b 0 = 1) with hz | hz
      · exact ha.1 (ext_fin_two (by simpa using hz) (by simp; omega))
      · exact hb.1 (ext_fin_two (by simpa using hz) (by simp; omega))
    · have h0 : a 0 + b 0 = 3 := congr_fun hab 0
      have h1 : a 1 + b 1 = 0 := congr_fun hab 1
      rcases (by omega : a 0 = 3 ∨ b 0 = 3 ∨ a 0 = 1 ∨ b 0 = 1) with hz | hz | hz | hz
      · exact ha.2 (ext_fin_two (by simpa using hz) (by simp; omega))
      · exact hb.2 (ext_fin_two (by simpa using hz) (by simp; omega))
      · exact ha.1 (ext_fin_two (by simpa using hz) (by simp; omega))
      · exact hb.1 (ext_fin_two (by simpa using hz) (by simp; omega))

/-- Definitional unfolding of `PaperLib.AddSubmonoid.gnsGapOneThreeCompl` on its carrier. -/
theorem gnsGapOneThreeCompl_def :
    gnsGapOneThreeCompl.carrier = ({![1, 0], ![3, 0]} : Set (Fin 2 → ℕ))ᶜ := by rfl

/-- Set coercion of `PaperLib.AddSubmonoid.gnsGapOneThreeCompl`. -/
@[simp]
theorem coe_gnsGapOneThreeCompl :
    (gnsGapOneThreeCompl : Set (Fin 2 → ℕ)) = ({![1, 0], ![3, 0]} : Set (Fin 2 → ℕ))ᶜ := by rfl

/-- Membership in `gnsGapOneThreeCompl` holds iff `x ≠ ![1, 0]` and `x ≠ ![3, 0]`. -/
@[simp, grind =]
theorem mem_gnsGapOneThreeCompl {x : Fin 2 → ℕ} :
    x ∈ gnsGapOneThreeCompl ↔ x ≠ ![1, 0] ∧ x ≠ ![3, 0] := by
  change x ∈ ({![1, 0], ![3, 0]} : Set (Fin 2 → ℕ))ᶜ ↔ _
  simp [not_or]

/-- The gap set of `gnsGapOneThreeCompl` is `{![1, 0], ![3, 0]}`. -/
@[simp]
theorem gnsGaps_gnsGapOneThreeCompl :
    gnsGaps gnsGapOneThreeCompl = {![1, 0], ![3, 0]} := by
  rw [gnsGaps_def, coe_gnsGapOneThreeCompl, compl_compl]

/-- `gnsGapOneThreeCompl` is a generalized numerical semigroup in `Fin 2 → ℕ`. -/
theorem isGeneralizedNumerical_gnsGapOneThreeCompl :
    IsGeneralizedNumerical gnsGapOneThreeCompl := by
  rw [isGeneralizedNumerical_def, ← gnsGaps_def, gnsGaps_gnsGapOneThreeCompl]
  exact (Set.finite_singleton _).insert _

/-- For `gnsGapOneThreeCompl`, `gnsPseudoFrobenius = {![3, 0]}`, strictly smaller than
`gnsGaps = {![1, 0], ![3, 0]}` since `![1, 0] + ![2, 0] = ![3, 0]` is a gap. -/
theorem gnsPseudoFrobenius_gnsGapOneThreeCompl :
    gnsPseudoFrobenius gnsGapOneThreeCompl = {![3, 0]} := by
  ext x
  simp only [mem_gnsPseudoFrobenius, gnsGaps_gnsGapOneThreeCompl, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl, hpf⟩
    · exfalso
      have hsum := hpf ![2, 0] (by rw [mem_gnsGapOneThreeCompl]; decide) (by decide)
      exact (mem_gnsGapOneThreeCompl.mp hsum).2 (ext_fin_two rfl rfl)
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun s _ hs0 ↦ mem_gnsGapOneThreeCompl.mpr ⟨fun h ↦ ?_, ?_⟩⟩
    · have h0 : 3 + s 0 = 1 := congr_fun h 0
      omega
    · exact fun h ↦ hs0 (add_left_cancel (h.trans (add_zero _).symm))

/-- For `gnsGapOneThreeCompl`, `gnsSpecialGaps = {![3, 0]}`. -/
theorem gnsSpecialGaps_gnsGapOneThreeCompl :
    gnsSpecialGaps gnsGapOneThreeCompl = {![3, 0]} := by
  ext x
  rw [mem_gnsSpecialGaps, Set.ext_iff.mp gnsPseudoFrobenius_gnsGapOneThreeCompl x,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.1, ?_⟩
  rintro rfl
  exact ⟨rfl, by rw [mem_gnsGapOneThreeCompl]; decide⟩

end ExtensionWitnesses

end PaperLib.AddSubmonoid

namespace PaperLib.MonomialOrder

section VecOrder

variable {ι : Type*} [Finite ι] (m : _root_.MonomialOrder ι)

/-- For `[Finite ι]`, the additive equivalence `(ι → ℕ) ≃+ m.syn` induced by `m : MonomialOrder ι`
via `Finsupp.linearEquivFunOnFinite`. -/
@[expose] noncomputable def toVecSyn : (ι → ℕ) ≃+ m.syn :=
  (Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm.toAddEquiv.trans m.toSyn

/-- Definitional unfolding of `PaperLib.MonomialOrder.toVecSyn`. -/
theorem toVecSyn_def :
    toVecSyn m = (Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm.toAddEquiv.trans m.toSyn := rfl

/-- `PaperLib.MonomialOrder.toVecSyn` maps `0` to `0`. -/
@[simp]
theorem toVecSyn_zero : toVecSyn m 0 = 0 := map_zero (toVecSyn m)

/-- `PaperLib.MonomialOrder.toVecSyn` preserves addition. -/
@[simp]
theorem toVecSyn_add (x y : ι → ℕ) :
    toVecSyn m (x + y) = toVecSyn m x + toVecSyn m y := map_add (toVecSyn m) x y

/-- `PaperLib.MonomialOrder.toVecSyn` is monotone with respect to the coordinatewise order `≤` on
`ι → ℕ`. -/
theorem toVecSyn_monotone : Monotone (toVecSyn m) := fun _ _ hxy ↦
  m.toSyn_monotone fun i ↦ hxy i

/-- `PaperLib.MonomialOrder.toVecSyn` is strictly monotone with respect to the coordinatewise order
`<` on `ι → ℕ`. -/
theorem toVecSyn_strictMono : StrictMono (toVecSyn m) :=
  (toVecSyn_monotone m).strictMono_of_injective (toVecSyn m).injective

/-- Strict monomial-order relation on `ι → ℕ` induced by `m : MonomialOrder ι`. -/
@[expose] def vecLt (x y : ι → ℕ) : Prop := toVecSyn m x < toVecSyn m y

/-- Reflexive monomial-order relation on `ι → ℕ` induced by `m : MonomialOrder ι`. -/
@[expose] def vecLe (x y : ι → ℕ) : Prop := toVecSyn m x ≤ toVecSyn m y

/-- Definitional unfolding of `PaperLib.MonomialOrder.vecLt`. -/
theorem vecLt_def (x y : ι → ℕ) : vecLt m x y ↔ toVecSyn m x < toVecSyn m y := Iff.rfl

/-- Definitional unfolding of `PaperLib.MonomialOrder.vecLe`. -/
theorem vecLe_def (x y : ι → ℕ) : vecLe m x y ↔ toVecSyn m x ≤ toVecSyn m y := Iff.rfl

/-- `vecLe m x y` holds if and only if `vecLt m x y` or `x = y`. -/
theorem vecLe_iff_vecLt_or_eq {x y : ι → ℕ} :
    vecLe m x y ↔ vecLt m x y ∨ x = y := by
  rw [vecLe_def, vecLt_def, le_iff_lt_or_eq, (toVecSyn m).injective.eq_iff]

/-- `vecLt m` is a strict total order on `ι → ℕ`. -/
instance instIsStrictTotalOrderVecLt : IsStrictTotalOrder (ι → ℕ) (vecLt m) :=
  InvImage.isStrictTotalOrder (toVecSyn m).injective

/-- Right translation invariance of `vecLt m`. -/
theorem vecLt_add_right {x y : ι → ℕ} (z : ι → ℕ) (h : vecLt m x y) :
    vecLt m (x + z) (y + z) := by
  rw [vecLt_def, map_add, map_add]
  exact add_lt_add_left h (toVecSyn m z)

/-- Left translation invariance of `vecLt m`. -/
theorem vecLt_add_left {x y : ι → ℕ} (z : ι → ℕ) (h : vecLt m x y) :
    vecLt m (z + x) (z + y) := by
  rw [vecLt_def, map_add, map_add]
  exact add_lt_add_right h (toVecSyn m z)

/-- Every nonzero vector in `ι → ℕ` is strictly above `0` under `vecLt m`. -/
theorem zero_vecLt {x : ι → ℕ} (hx : x ≠ 0) : vecLt m 0 x := by
  rw [vecLt_def, map_zero, m.toSyn_lt_iff_ne_zero, Ne, AddEquiv.map_eq_zero_iff]
  exact hx

/-- Zero is the `vecLe m`-minimum of `ι → ℕ`. -/
@[simp]
theorem zero_vecLe (x : ι → ℕ) : vecLe m 0 x := by
  rw [vecLe_def, map_zero]
  exact m.zero_le (toVecSyn m x)

/-- `vecLe m x 0` holds if and only if `x = 0`. -/
@[simp]
theorem vecLe_zero_iff {x : ι → ℕ} : vecLe m x 0 ↔ x = 0 := by
  rw [vecLe_def, map_zero, ← m.eq_zero_iff, AddEquiv.map_eq_zero_iff]

/-- Every monomial order on `ι → ℕ` extends the strict coordinatewise order `<`. -/
theorem vecLt_of_lt {x y : ι → ℕ} (h : x < y) : vecLt m x y :=
  toVecSyn_strictMono m h

/-- Every monomial order on `ι → ℕ` extends the coordinatewise partial order `≤`. -/
theorem vecLe_of_le {x y : ι → ℕ} (h : x ≤ y) : vecLe m x y :=
  toVecSyn_monotone m h

/-- Every monomial order `vecLt m` on `ι → ℕ` (for `[Finite ι]`) is well-founded. -/
theorem wellFounded_vecLt : WellFounded (vecLt m) :=
  InvImage.wf (toVecSyn m) wellFounded_lt

/-- Every nonempty subset `A : Set (ι → ℕ)` possesses a unique `vecLt m`-minimum element. -/
theorem existsUnique_vecMin_of_nonempty {A : Set (ι → ℕ)} (hne : A.Nonempty) :
    ∃! x, x ∈ A ∧ ∀ y ∈ A, x ≠ y → vecLt m x y := by
  obtain ⟨x, hxA, hxmin⟩ := (wellFounded_vecLt m).has_min A hne
  refine ⟨x, ⟨hxA, fun y hyA hne_xy ↦ ?_⟩, fun z ⟨hzA, hzmin⟩ ↦ ?_⟩
  · rcases trichotomous_of (vecLt m) x y with hlt | rfl | hgt
    · exact hlt
    · exact (hne_xy rfl).elim
    · exact (hxmin y hyA hgt).elim
  · by_contra hzx
    exact irrefl_of (vecLt m) z (trans_of (vecLt m) (hzmin x hxA hzx) (by
      rcases trichotomous_of (vecLt m) x z with hlt | rfl | hgt
      · exact hlt
      · exact (hzx rfl).elim
      · exact (hxmin z hzA hgt).elim))

/-- Every finite nonempty subset `A : Set (ι → ℕ)` possesses a unique `vecLt m`-minimum element. -/
theorem existsUnique_vecMin {A : Set (ι → ℕ)} (hfin : A.Finite) (hne : A.Nonempty) :
    ∃! x, x ∈ A ∧ ∀ y ∈ A, x ≠ y → vecLt m x y := by
  let s : Finset m.syn := (hfin.image (toVecSyn m)).toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    exact ⟨toVecSyn m a, (hfin.image (toVecSyn m)).mem_toFinset.mpr ⟨a, ha, rfl⟩⟩
  let y₀ : m.syn := s.min' hs_ne
  have hy₀_mem : y₀ ∈ toVecSyn m '' A :=
    (hfin.image (toVecSyn m)).mem_toFinset.mp (Finset.min'_mem s hs_ne)
  refine ⟨(toVecSyn m).symm y₀, ⟨?_, fun y hy hne_xy ↦ ?_⟩, fun z ⟨hzA, hzmin⟩ ↦ ?_⟩
  · obtain ⟨a, haA, ha_eq⟩ := hy₀_mem
    simpa [← ha_eq] using haA
  · have hy_le : y₀ ≤ toVecSyn m y :=
      Finset.min'_le s (toVecSyn m y) ((hfin.image (toVecSyn m)).mem_toFinset.mpr ⟨y, hy, rfl⟩)
    rw [vecLt_def, (toVecSyn m).apply_symm_apply]
    exact lt_of_le_of_ne hy_le fun heq ↦ hne_xy ((toVecSyn m).symm_apply_eq.mpr heq)
  · by_contra hne_zx
    obtain ⟨a, haA, ha_eq⟩ := hy₀_mem
    have ha_symm : (toVecSyn m).symm y₀ = a := by simp [← ha_eq]
    have hlt_za : vecLt m z ((toVecSyn m).symm y₀) := hzmin _ (ha_symm ▸ haA) hne_zx
    rw [vecLt_def, (toVecSyn m).apply_symm_apply] at hlt_za
    have hz_le : y₀ ≤ toVecSyn m z :=
      Finset.min'_le s (toVecSyn m z) ((hfin.image (toVecSyn m)).mem_toFinset.mpr ⟨z, hzA, rfl⟩)
    exact not_lt_of_ge hz_le hlt_za

end VecOrder

section Lex

/-- On `ι → ℕ` with `[Finite ι] [LinearOrder ι] [WellFoundedGT ι]`, the strict monomial order
`PaperLib.MonomialOrder.vecLt (MonomialOrder.lex (σ := ι))` coincides with
`Pi.Lex (· < ·) (· < ·)`. -/
theorem lex_vecLt_iff {ι : Type*} [Finite ι] [LinearOrder ι] [WellFoundedGT ι] {x y : ι → ℕ} :
    vecLt (_root_.MonomialOrder.lex (σ := ι)) x y ↔ Pi.Lex (· < ·) (· < ·) x y := by
  simp [vecLt_def, toVecSyn_def, _root_.MonomialOrder.lex, Finsupp.Lex.lt_iff, Pi.Lex]

/-- On `ι → ℕ` with `[Finite ι] [LinearOrder ι] [WellFoundedGT ι]`, the reflexive monomial order
`PaperLib.MonomialOrder.vecLe (MonomialOrder.lex (σ := ι))` holds iff
`Pi.Lex (· < ·) (· < ·) x y` or `x = y`. -/
theorem lex_vecLe_iff {ι : Type*} [Finite ι] [LinearOrder ι] [WellFoundedGT ι] {x y : ι → ℕ} :
    vecLe (_root_.MonomialOrder.lex (σ := ι)) x y ↔ Pi.Lex (· < ·) (· < ·) x y ∨ x = y := by
  rw [vecLe_iff_vecLt_or_eq, lex_vecLt_iff]

/-- Concrete 2D lexicographic comparison `![0, 2] ≺_lex ![1, 0]` in `Fin 2 → ℕ`. -/
theorem lex_vecLt_zero_two_one_zero :
    vecLt (_root_.MonomialOrder.lex (σ := Fin 2)) ![0, 2] ![1, 0] := by
  rw [lex_vecLt_iff]
  exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, by decide⟩

/-- Concrete 2D lexicographic comparison `![1, 1] ≺_lex ![2, 0]` in `Fin 2 → ℕ`. -/
theorem lex_vecLt_one_one_two_zero :
    vecLt (_root_.MonomialOrder.lex (σ := Fin 2)) ![1, 1] ![2, 0] := by
  rw [lex_vecLt_iff]
  exact ⟨0, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, by decide⟩

end Lex

section Dickson

/-- **Dickson's lemma** on `ι → ℕ`: over `[Finite ι]`, every infinite sequence `a : ℕ → ι → ℕ`
admits a strictly increasing index map `φ : ℕ → ℕ` such that `a ∘ φ` is coordinatewise monotone. -/
theorem exists_strictMono_monotone_subseq {ι : Type*} [Finite ι] (a : ℕ → ι → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Monotone (a ∘ φ) := by
  obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := ι → ℕ)).exists_monotone_subseq a
  exact ⟨g, g.strictMono, fun m n hmn ↦ hg m n hmn⟩

/-- Construct a `MonomialOrder ι` over `[Finite ι]` from a monotone additive equivalence
`φ : (ι → ℕ) ≃+ M` onto a well-ordered ordered additive commutative monoid `M`. -/
@[expose] noncomputable def ofVecAddEquiv {ι M : Type*} [Finite ι] [AddCommMonoid M]
    [LinearOrder M] [IsOrderedAddMonoid M] [WellFoundedLT M] (φ : (ι → ℕ) ≃+ M)
    (hφ : Monotone φ) : _root_.MonomialOrder ι where
  syn := M
  toSyn := (Finsupp.linearEquivFunOnFinite ℕ ℕ ι).toAddEquiv.trans φ
  toSyn_monotone _ _ hab := hφ hab

/-- The induced vector equivalence `toVecSyn (ofVecAddEquiv φ hφ)` recovers `φ`. -/
@[simp]
theorem toVecSyn_ofVecAddEquiv {ι M : Type*} [Finite ι] [AddCommMonoid M] [LinearOrder M]
    [IsOrderedAddMonoid M] [WellFoundedLT M] (φ : (ι → ℕ) ≃+ M) (hφ : Monotone φ) :
    toVecSyn (ofVecAddEquiv φ hφ) = φ := by
  ext x
  exact congrArg φ ((Finsupp.linearEquivFunOnFinite ℕ ℕ ι).apply_symm_apply x)

/-- Pulling `<` back via `ofVecAddEquiv φ hφ` evaluates `vecLt` as `φ x < φ y`. -/
@[simp]
theorem vecLt_ofVecAddEquiv_iff {ι M : Type*} [Finite ι] [AddCommMonoid M] [LinearOrder M]
    [IsOrderedAddMonoid M] [WellFoundedLT M] (φ : (ι → ℕ) ≃+ M) (hφ : Monotone φ)
    {x y : ι → ℕ} :
    vecLt (ofVecAddEquiv φ hφ) x y ↔ φ x < φ y := by
  rw [vecLt_def, toVecSyn_ofVecAddEquiv]
  exact Iff.rfl

private lemma rel_of_lt {ι : Type*} {r : (ι → ℕ) → (ι → ℕ) → Prop}
    (hadd : ∀ α β γ, r α β → r (α + γ) (β + γ)) (hzero : ∀ α, α ≠ 0 → r 0 α)
    {α β : ι → ℕ} (hlt : α < β) : r α β := by
  let γ : ι → ℕ := fun i ↦ β i - α i
  have hsum : γ + α = β := by ext i; exact Nat.sub_add_cancel (hlt.le i)
  have hγ0 : γ ≠ 0 := fun h0 ↦ hlt.ne (by rw [← hsum, h0, zero_add])
  have h0γ : r (0 + α) (γ + α) := hadd 0 γ α (hzero γ hγ0)
  rwa [zero_add, hsum] at h0γ

private lemma wellFounded_of_monomialRel {ι : Type*} [Finite ι] {r : (ι → ℕ) → (ι → ℕ) → Prop}
    [IsStrictTotalOrder (ι → ℕ) r]
    (hadd : ∀ α β γ, r α β → r (α + γ) (β + γ)) (hzero : ∀ α, α ≠ 0 → r 0 α) :
    WellFounded r := by
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨a, b, hab, hle⟩ := wellQuasiOrdered_le (α := ι → ℕ) f
  have hba : r (f b) (f a) := f.map_rel_iff.mpr hab
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact irrefl_of r (f a) (heq ▸ hba)
  · exact irrefl_of r (f b) (trans_of r hba (rel_of_lt hadd hzero hlt))

private structure VecSynCarrier.{v} (n : ℕ) : Type v where
  val : ULift.{v} (Fin n → ℕ)

private instance {n : ℕ} : Zero (VecSynCarrier n) := ⟨⟨⟨0⟩⟩⟩

private instance {n : ℕ} : Add (VecSynCarrier n) :=
  ⟨fun a b ↦ ⟨⟨a.val.down + b.val.down⟩⟩⟩

private instance {n : ℕ} : SMul ℕ (VecSynCarrier n) :=
  ⟨fun k a ↦ ⟨⟨k • a.val.down⟩⟩⟩

private instance {n : ℕ} : AddCommMonoid (VecSynCarrier n) :=
  Function.Injective.addCommMonoid (fun s : VecSynCarrier n ↦ s.val.down)
    (fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ h ↦ by congr) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- **Dickson characterization of monomial orders**: over `[Finite ι]`, a binary relation
`r : (ι → ℕ) → (ι → ℕ) → Prop` is induced as `PaperLib.MonomialOrder.vecLt m` by some
`m : MonomialOrder ι` if and only if `r` is a strict total order on `ι → ℕ` that is
translation-invariant and places `0` strictly below every nonzero vector. -/
theorem exists_vecLt_eq_iff.{u, v} {ι : Type u} [Finite ι] {r : (ι → ℕ) → (ι → ℕ) → Prop} :
    (∃ m : _root_.MonomialOrder.{u, v} ι, vecLt m = r) ↔
      IsStrictTotalOrder (ι → ℕ) r ∧
        (∀ α β γ, r α β → r (α + γ) (β + γ)) ∧
        (∀ α, α ≠ 0 → r 0 α) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨inferInstance, fun α β γ h ↦ vecLt_add_right m γ h, fun α hα ↦ zero_vecLt m hα⟩
  · rintro ⟨hsto, hadd, hzero⟩
    classical
    let _ : IsStrictTotalOrder (ι → ℕ) r := hsto
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    let bij : VecSynCarrier.{v} n ≃ (ι → ℕ) :=
      { toFun := fun s i ↦ s.val.down (e i)
        invFun := fun x ↦ ⟨ULift.up fun k ↦ x (e.symm k)⟩
        left_inv := fun ⟨⟨_⟩⟩ ↦ by simp
        right_inv := fun x ↦ by ext i; simp }
    let rSyn : VecSynCarrier.{v} n → VecSynCarrier.{v} n → Prop := InvImage r bij
    have hstoSyn : IsStrictTotalOrder (VecSynCarrier.{v} n) rSyn :=
      InvImage.isStrictTotalOrder bij.injective
    let lo : LinearOrder (VecSynCarrier.{v} n) :=
      @linearOrderOfSTO (VecSynCarrier.{v} n) rSyn hstoSyn (Classical.decRel rSyn)
    have hioam :
        @IsOrderedAddMonoid (VecSynCarrier.{v} n) inferInstance lo.toPartialOrder.toPreorder :=
      { add_le_add_left := fun a b hab c ↦ by
          let _ : LinearOrder (VecSynCarrier.{v} n) := lo
          rw [le_iff_lt_or_eq] at hab ⊢
          rcases hab with hlt | rfl
          · exact Or.inl (hadd (bij a) (bij b) (bij c) hlt)
          · exact Or.inr rfl }
    have hwf : @WellFoundedLT (VecSynCarrier.{v} n) lo.toLT :=
      InvImage.wf bij (wellFounded_of_monomialRel hadd hzero)
    let φ : (ι → ℕ) ≃+ VecSynCarrier.{v} n := { toEquiv := bij.symm, map_add' := fun _ _ ↦ rfl }
    let m : _root_.MonomialOrder.{u, v} ι :=
      { syn := VecSynCarrier.{v} n
        addCommMonoidSyn := inferInstance
        linearOrderSyn := lo
        isOrderedAddMonoid_syn := hioam
        toSyn := (Finsupp.linearEquivFunOnFinite ℕ ℕ ι).toAddEquiv.trans φ
        toSyn_monotone := fun c d hcd ↦ by
          let _ : LinearOrder (VecSynCarrier.{v} n) := lo
          rw [le_iff_lt_or_eq]
          rcases eq_or_lt_of_le (show (c : ι → ℕ) ≤ d from hcd) with heq | hlt
          · exact Or.inr (by simp [DFunLike.ext'_iff.mpr heq])
          · left
            change r (bij (φ c)) (bij (φ d))
            simpa [φ] using rel_of_lt hadd hzero hlt
        wellFoundedLT_syn := hwf }
    refine ⟨m, ?_⟩
    ext x y
    change r (bij (φ ((Finsupp.linearEquivFunOnFinite ℕ ℕ ι)
      ((Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm x))))
      (bij (φ ((Finsupp.linearEquivFunOnFinite ℕ ℕ ι)
        ((Finsupp.linearEquivFunOnFinite ℕ ℕ ι).symm y)))) ↔ r x y
    simp [φ]

end Dickson

end PaperLib.MonomialOrder
