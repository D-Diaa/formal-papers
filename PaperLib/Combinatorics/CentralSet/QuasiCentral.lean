module

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Topology.Algebra.UltrafilterAction

/-!
# Quasi-Central Sets in Discrete Semigroups

This module builds on `PaperLib.Combinatorics.CentralSet.Basic` and
`PaperLib.Topology.Algebra.UltrafilterAction` to bridge central sets to
`Semigroup.smallestIdeal (Ultrafilter S)` and develop quasi-central sets in both multiplicative
and additive semigroups:

1. **Central--smallest-ideal bridge**: `Set.isCentralSet_iff_exists_mem_smallestIdeal_idempotent`
   and the implication `Set.IsCentralSet.isQuasiCentralSet` (and additive counterpart).
2. **Quasi-central sets (`Semigroup.IsQuasiCentralSet` and `AddSemigroup.IsQuasiCentralSet`)**:
   sets belonging to an idempotent $p \in \overline{K(\beta S)}$, nonemptiness, exclusion of `∅`,
   `Set.univ`, upward closure, binary/finite/`Finset` partition regularity, and containment of
   `Hindman.FP` and `Hindman.FS` configurations.
3. **`[Nontrivial]` separation witnesses**: in `(ℕ, *)`, `smallestIdeal (Ultrafilter ℕ) = {pure 0}`,
   `{0}` is central, and `{1}` is neither quasi-central nor central; in `(ℕ, +)`,
   `{ n : ℕ | Even n }` is additively central, whereas `{ n : ℕ | Odd n }` and `{0}` are not
   additively quasi-central.

## Main declarations

- `Set.isCentralSet_iff_exists_mem_smallestIdeal_idempotent`,
  `Set.IsCentralSet.isQuasiCentralSet`, `Set.IsAddCentralSet.isQuasiCentralSet`:
  central--quasi-central bridges.
- `Semigroup.IsQuasiCentralSet`, `Semigroup.isQuasiCentralSet_def`,
  `Semigroup.isQuasiCentralSet_iff`, `Semigroup.IsQuasiCentralSet.nonempty`,
  `Semigroup.not_isQuasiCentralSet_empty`, `Semigroup.IsQuasiCentralSet.mono`,
  `Semigroup.IsQuasiCentralSet.union`, `Semigroup.IsQuasiCentralSet.sUnion_finite`,
  `Semigroup.IsQuasiCentralSet.biUnion_finset`,
  `Semigroup.IsQuasiCentralSet.exists_isQuasiCentralSet_inter_of_finite_partition`,
  `Semigroup.IsQuasiCentralSet.exists_FP`, `Semigroup.isQuasiCentralSet_univ`: multiplicative
  quasi-central sets.
- `AddSemigroup.IsQuasiCentralSet`, `AddSemigroup.isQuasiCentralSet_def`,
  `AddSemigroup.isQuasiCentralSet_iff_multiplicative`, `AddSemigroup.isQuasiCentralSet_iff`,
  `AddSemigroup.IsQuasiCentralSet.nonempty`, `AddSemigroup.not_isQuasiCentralSet_empty`,
  `AddSemigroup.IsQuasiCentralSet.mono`, `AddSemigroup.IsQuasiCentralSet.union`,
  `AddSemigroup.IsQuasiCentralSet.sUnion_finite`, `AddSemigroup.IsQuasiCentralSet.biUnion_finset`,
  `AddSemigroup.IsQuasiCentralSet.exists_isQuasiCentralSet_inter_of_finite_partition`,
  `AddSemigroup.IsQuasiCentralSet.exists_isIdempotent_add`,
  `AddSemigroup.IsQuasiCentralSet.exists_FS`, `AddSemigroup.isQuasiCentralSet_univ`: additive
  quasi-central sets.
- `Semigroup.smallestIdeal_ultrafilter_nat`, `Semigroup.isCentralSet_singleton_zero_nat`,
  `Semigroup.not_isQuasiCentralSet_singleton_one_nat`,
  `Semigroup.not_isCentralSet_singleton_one_nat`,
  `AddSemigroup.even_mem_of_isIdempotentElem_add`, `AddSemigroup.isCentralSet_even_nat`,
  `AddSemigroup.not_isQuasiCentralSet_odd_nat`,
  `AddSemigroup.not_isQuasiCentralSet_singleton_zero_nat`: `[Nontrivial]` witnesses.
-/

public section

open Filter Set Topology

section CentralAndQuasiCentral

open scoped PaperLib.UltrafilterSemigroup

namespace Set

/-- Characterization of `PaperLib.Set.IsCentralSet` via
`Semigroup.smallestIdeal (Ultrafilter S)`. -/
theorem isCentralSet_iff_exists_mem_smallestIdeal_idempotent {S : Type*} [Semigroup S]
    {A : Set S} :
    PaperLib.Set.IsCentralSet A ↔
      ∃ p ∈ Semigroup.smallestIdeal (Ultrafilter S), IsIdempotentElem p ∧ A ∈ p := by
  rw [PaperLib.Set.isCentralSet_iff_exists_mem_minimalIdeal_idempotent]
  constructor
  · rintro ⟨p, hpK, hp_idem, hAp⟩
    have _ : Nonempty S := ⟨(p.nonempty_of_mem Filter.univ_mem).some⟩
    exact ⟨p, (Semigroup.smallestIdeal_eq_minimalIdeal (S := Ultrafilter S)).symm ▸ hpK,
      isIdempotentElem_iff.mpr hp_idem, hAp⟩
  · rintro ⟨p, hpK, hp_idem, hAp⟩
    have _ : Nonempty S := ⟨(p.nonempty_of_mem Filter.univ_mem).some⟩
    exact ⟨p, Semigroup.smallestIdeal_eq_minimalIdeal (S := Ultrafilter S) ▸ hpK,
      isIdempotentElem_iff.mp hp_idem, hAp⟩

end Set

namespace Semigroup

variable {S : Type*} [Semigroup S]

/-- A subset $A \subseteq S$ is *quasi-central* if $A \in p$ for some idempotent
$p \in \overline{K(\beta S)}$. -/
def IsQuasiCentralSet (A : Set S) : Prop :=
  ∃ p ∈ closure (smallestIdeal (Ultrafilter S)), IsIdempotentElem p ∧ A ∈ p

/-- Definitional unfolding of `Semigroup.IsQuasiCentralSet`. -/
theorem isQuasiCentralSet_def (A : Set S) :
    IsQuasiCentralSet A =
      (∃ p ∈ closure (smallestIdeal (Ultrafilter S)), IsIdempotentElem p ∧ A ∈ p) := by rfl

@[simp, grind =]
theorem isQuasiCentralSet_iff {A : Set S} :
    IsQuasiCentralSet A ↔
      ∃ p ∈ closure (smallestIdeal (Ultrafilter S)), IsIdempotentElem p ∧ A ∈ p := by rfl

/-- Every quasi-central set is nonempty. -/
theorem IsQuasiCentralSet.nonempty {A : Set S} (hA : IsQuasiCentralSet A) : A.Nonempty :=
  let ⟨p, _, _, hAp⟩ := hA; p.nonempty_of_mem hAp

/-- The empty set is never quasi-central. -/
theorem not_isQuasiCentralSet_empty : ¬ IsQuasiCentralSet (∅ : Set S) :=
  fun h ↦ let ⟨_, hmem⟩ := h.nonempty; hmem

/-- Upward closure of quasi-central sets. -/
theorem IsQuasiCentralSet.mono {A B : Set S} (hA : IsQuasiCentralSet A) (hAB : A ⊆ B) :
    IsQuasiCentralSet B :=
  let ⟨p, hpK, hp_idem, hAp⟩ := hA; ⟨p, hpK, hp_idem, Filter.mem_of_superset hAp hAB⟩

/-- Binary partition regularity of quasi-central sets. -/
theorem IsQuasiCentralSet.union {A B : Set S} (hAB : IsQuasiCentralSet (A ∪ B)) :
    IsQuasiCentralSet A ∨ IsQuasiCentralSet B := by
  obtain ⟨p, hpK, hp_idem, hmem⟩ := hAB
  exact (Ultrafilter.union_mem_iff.mp hmem).elim (fun hA ↦ Or.inl ⟨p, hpK, hp_idem, hA⟩)
    (fun hB ↦ Or.inr ⟨p, hpK, hp_idem, hB⟩)

/-- Finite-union partition regularity of quasi-central sets. -/
theorem IsQuasiCentralSet.sUnion_finite {𝒜 : Set (Set S)} (h𝒜 : 𝒜.Finite)
    (hU : IsQuasiCentralSet (⋃₀ 𝒜)) : ∃ A ∈ 𝒜, IsQuasiCentralSet A := by
  obtain ⟨p, hpK, hp_idem, hmem⟩ := hU
  obtain ⟨A, hA𝒜, hAp⟩ := (Ultrafilter.finite_sUnion_mem_iff h𝒜).mp hmem
  exact ⟨A, hA𝒜, p, hpK, hp_idem, hAp⟩

/-- `Finset`-indexed partition regularity of quasi-central sets. -/
theorem IsQuasiCentralSet.biUnion_finset {ι : Type*} (s : Finset ι) (A : ι → Set S)
    (hU : IsQuasiCentralSet (⋃ i ∈ s, A i)) : ∃ i ∈ s, IsQuasiCentralSet (A i) := by
  obtain ⟨p, hpK, hp_idem, hmem⟩ := hU
  obtain ⟨i, his, hip⟩ := (Ultrafilter.finite_biUnion_mem_iff s.finite_toSet).mp hmem
  exact ⟨i, his, p, hpK, hp_idem, hip⟩

/-- Partition regularity of quasi-central sets under finite colorings. -/
theorem IsQuasiCentralSet.exists_isQuasiCentralSet_inter_of_finite_partition {A : Set S}
    (hA : IsQuasiCentralSet A) {ι : Type*} [Finite ι] (f : S → ι) :
    ∃ i : ι, IsQuasiCentralSet (A ∩ { x : S | f x = i }) := by
  have hcov : A ⊆ ⋃₀ Set.range fun i : ι ↦ A ∩ { x : S | f x = i } :=
    fun x hx ↦ ⟨A ∩ { y : S | f y = f x }, ⟨f x, rfl⟩, hx, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := IsQuasiCentralSet.sUnion_finite (Set.finite_range _) (hA.mono hcov)
  exact ⟨i, hi⟩

/-- Every quasi-central set in `S` contains an FP-set (`Hindman.FP`). -/
theorem IsQuasiCentralSet.exists_FP {A : Set S} (hA : IsQuasiCentralSet A) :
    ∃ a : Stream' S, ∀ m, Hindman.FP a m → m ∈ A :=
  let ⟨p, _, hp_idem, hAp⟩ := hA; Hindman.exists_FP_of_large p hp_idem.eq A hAp

end Semigroup

/-- Every central set (`PaperLib.Set.IsCentralSet`) is quasi-central. -/
theorem Set.IsCentralSet.isQuasiCentralSet {S : Type*} [Semigroup S] {A : Set S}
    (hA : PaperLib.Set.IsCentralSet A) : Semigroup.IsQuasiCentralSet A :=
  let ⟨p, hpK, hp_idem, hAp⟩ :=
    Set.isCentralSet_iff_exists_mem_smallestIdeal_idempotent.mp hA
  ⟨p, subset_closure hpK, hp_idem, hAp⟩

/-- In any nonempty semigroup $S$, `Set.univ` is quasi-central. -/
theorem Semigroup.isQuasiCentralSet_univ {S : Type*} [Semigroup S] [Nonempty S] :
    Semigroup.IsQuasiCentralSet (Set.univ : Set S) :=
  Set.IsCentralSet.isQuasiCentralSet PaperLib.Set.isCentralSet_univ

namespace AddSemigroup

variable {S : Type*} [AddSemigroup S]

/-- A subset $A \subseteq S$ of an additive semigroup $S$ is *quasi-central* if
`Multiplicative.toAdd ⁻¹' A` is quasi-central in `Multiplicative S`. -/
def IsQuasiCentralSet (A : Set S) : Prop :=
  Semigroup.IsQuasiCentralSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S))

/-- Definitional unfolding of `AddSemigroup.IsQuasiCentralSet`. -/
theorem isQuasiCentralSet_def (A : Set S) :
    IsQuasiCentralSet A =
      Semigroup.IsQuasiCentralSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) := by
  rfl

/-- Characterization of `AddSemigroup.IsQuasiCentralSet` via `Semigroup.IsQuasiCentralSet`. -/
theorem isQuasiCentralSet_iff_multiplicative {A : Set S} :
    IsQuasiCentralSet A ↔
      Semigroup.IsQuasiCentralSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) := by
  rfl

@[simp, grind =]
theorem isQuasiCentralSet_iff {A : Set S} :
    IsQuasiCentralSet A ↔
      ∃ p ∈ closure (Semigroup.smallestIdeal (Ultrafilter (Multiplicative S))),
        IsIdempotentElem p ∧ Multiplicative.toAdd ⁻¹' A ∈ p := by rfl

/-- Every additively quasi-central set is nonempty. -/
theorem IsQuasiCentralSet.nonempty {A : Set S} (hA : IsQuasiCentralSet A) : A.Nonempty :=
  let ⟨x, hx⟩ := Semigroup.IsQuasiCentralSet.nonempty hA; ⟨x.toAdd, hx⟩

/-- The empty set is never additively quasi-central. -/
theorem not_isQuasiCentralSet_empty : ¬ IsQuasiCentralSet (∅ : Set S) :=
  Semigroup.not_isQuasiCentralSet_empty

/-- Upward closure of additively quasi-central sets. -/
theorem IsQuasiCentralSet.mono {A B : Set S} (hA : IsQuasiCentralSet A) (hAB : A ⊆ B) :
    IsQuasiCentralSet B := Semigroup.IsQuasiCentralSet.mono hA (Set.preimage_mono hAB)

/-- Binary partition regularity of additively quasi-central sets. -/
theorem IsQuasiCentralSet.union {A B : Set S} (hAB : IsQuasiCentralSet (A ∪ B)) :
    IsQuasiCentralSet A ∨ IsQuasiCentralSet B := Semigroup.IsQuasiCentralSet.union hAB

/-- Finite-union partition regularity of additively quasi-central sets. -/
theorem IsQuasiCentralSet.sUnion_finite {𝒜 : Set (Set S)} (h𝒜 : 𝒜.Finite)
    (hU : IsQuasiCentralSet (⋃₀ 𝒜)) : ∃ A ∈ 𝒜, IsQuasiCentralSet A := by
  have hpre : Multiplicative.toAdd ⁻¹' ⋃₀ 𝒜 = ⋃₀ ((Set.preimage Multiplicative.toAdd) '' 𝒜) := by
    ext x; simp
  obtain ⟨_, ⟨A, hA𝒜, rfl⟩, hA⟩ :=
    Semigroup.IsQuasiCentralSet.sUnion_finite (h𝒜.image _) (by
      rw [isQuasiCentralSet_iff_multiplicative] at hU
      rwa [hpre] at hU)
  exact ⟨A, hA𝒜, hA⟩

/-- `Finset`-indexed partition regularity of additively quasi-central sets. -/
theorem IsQuasiCentralSet.biUnion_finset {ι : Type*} (s : Finset ι) (A : ι → Set S)
    (hU : IsQuasiCentralSet (⋃ i ∈ s, A i)) : ∃ i ∈ s, IsQuasiCentralSet (A i) := by
  have hpre : Multiplicative.toAdd ⁻¹' (⋃ i ∈ s, A i) =
      ⋃ i ∈ s, (Multiplicative.toAdd ⁻¹' A i) := by ext x; simp
  refine Semigroup.IsQuasiCentralSet.biUnion_finset s (fun i ↦ Multiplicative.toAdd ⁻¹' A i) ?_
  rw [isQuasiCentralSet_iff_multiplicative] at hU
  rwa [hpre] at hU

/-- Partition regularity of additively quasi-central sets under finite colorings. -/
theorem IsQuasiCentralSet.exists_isQuasiCentralSet_inter_of_finite_partition {A : Set S}
    (hA : IsQuasiCentralSet A) {ι : Type*} [Finite ι] (f : S → ι) :
    ∃ i : ι, IsQuasiCentralSet (A ∩ { x : S | f x = i }) :=
  Semigroup.IsQuasiCentralSet.exists_isQuasiCentralSet_inter_of_finite_partition hA
    (f ∘ Multiplicative.toAdd)

/-- Every additively quasi-central set yields an additively idempotent ultrafilter containing
it. -/
theorem IsQuasiCentralSet.exists_isIdempotent_add {A : Set S} (hA : IsQuasiCentralSet A) :
    ∃ p : Ultrafilter S, p + p = p ∧ A ∈ p :=
  let ⟨q, _, hq_idem, hAq⟩ := hA
  ⟨(Ultrafilter.multiplicativeHomeomorph S).symm q, by
    rw [← Ultrafilter.multiplicativeHomeomorph_symm_mul, hq_idem.eq], hAq⟩

/-- Every additively quasi-central set in `S` contains an FS-set (`Hindman.FS`). -/
theorem IsQuasiCentralSet.exists_FS {A : Set S} (hA : IsQuasiCentralSet A) :
    ∃ a : Stream' S, ∀ m, Hindman.FS a m → m ∈ A :=
  let ⟨p, hp_idem, hAp⟩ := hA.exists_isIdempotent_add; Hindman.exists_FS_of_large p hp_idem A hAp

end AddSemigroup

/-- Every additively central set (`PaperLib.Set.IsAddCentralSet`) is additively quasi-central. -/
theorem Set.IsAddCentralSet.isQuasiCentralSet {S : Type*} [AddSemigroup S] {A : Set S}
    (hA : PaperLib.Set.IsAddCentralSet A) : AddSemigroup.IsQuasiCentralSet A :=
  Set.IsCentralSet.isQuasiCentralSet (PaperLib.Set.isAddCentralSet_multiplicative_iff.mpr hA)

/-- In any nonempty additive semigroup $S$, `Set.univ` is additively quasi-central. -/
theorem AddSemigroup.isQuasiCentralSet_univ {S : Type*} [AddSemigroup S] [Nonempty S] :
    AddSemigroup.IsQuasiCentralSet (Set.univ : Set S) :=
  Set.IsAddCentralSet.isQuasiCentralSet PaperLib.Set.isAddCentralSet_univ

end CentralAndQuasiCentral

/-! ### Concrete `[Nontrivial]` Witnesses -/

section Witnesses

open scoped PaperLib.UltrafilterSemigroup

namespace Semigroup

/-- In `(βℕ, *)`, `Semigroup.smallestIdeal (Ultrafilter ℕ) = {pure 0}`. -/
theorem smallestIdeal_ultrafilter_nat :
    smallestIdeal (Ultrafilter ℕ) = {(pure 0 : Ultrafilter ℕ)} := by
  have hI : IsNonemptyIdeal (Ultrafilter ℕ) {(pure 0 : Ultrafilter ℕ)} := by
    refine isNonemptyIdeal_iff.mpr ⟨Set.singleton_nonempty _, fun s _ hx ↦ ?_, fun _ s hx ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp hx, Ultrafilter.mul_pure_zero]; exact Set.mem_singleton _
    · rw [Set.mem_singleton_iff.mp hx, Ultrafilter.pure_zero_mul]; exact Set.mem_singleton _
  refine smallestIdeal_eq_of_isNonemptyIdeal_of_forall_subset hI fun J hJ ↦ ?_
  obtain ⟨q, hqJ⟩ := hJ.nonempty
  exact Set.singleton_subset_iff.mpr (Ultrafilter.pure_zero_mul q ▸ hJ.mul_left (pure 0) hqJ)

/-- Positive `[Nontrivial]` witness: `{0}` is a proper central set in `(ℕ, *)`. -/
theorem isCentralSet_singleton_zero_nat : PaperLib.Set.IsCentralSet ({0} : Set ℕ) :=
  Set.isCentralSet_iff_exists_mem_smallestIdeal_idempotent.mpr
    ⟨pure 0, by rw [smallestIdeal_ultrafilter_nat]; exact Set.mem_singleton _,
      Ultrafilter.pure_zero_mul (pure 0), Ultrafilter.mem_pure.mpr (Set.mem_singleton 0)⟩

/-- Negative `[Nontrivial]` witness: `{1}` is not quasi-central in `(ℕ, *)`. -/
theorem not_isQuasiCentralSet_singleton_one_nat : ¬ IsQuasiCentralSet ({1} : Set ℕ) := by
  rintro ⟨p, hpcl, _, h1p⟩
  have hcl : closure (smallestIdeal (Ultrafilter ℕ)) = {(pure 0 : Ultrafilter ℕ)} := by
    rw [smallestIdeal_ultrafilter_nat, isClosed_singleton.closure_eq]
  rw [hcl, Set.mem_singleton_iff] at hpcl
  subst hpcl
  exact Nat.zero_ne_one (Set.mem_singleton_iff.mp (Ultrafilter.mem_pure.mp h1p))

/-- Negative `[Nontrivial]` witness: `{1}` is not central in `(ℕ, *)`. -/
theorem not_isCentralSet_singleton_one_nat : ¬ PaperLib.Set.IsCentralSet ({1} : Set ℕ) :=
  fun h ↦ not_isQuasiCentralSet_singleton_one_nat (Set.IsCentralSet.isQuasiCentralSet h)

end Semigroup

namespace AddSemigroup

/-- Every additively idempotent ultrafilter `p : Ultrafilter ℕ` contains `{ n : ℕ | Even n }`. -/
theorem even_mem_of_isIdempotentElem_add {p : Ultrafilter ℕ} (hp : p + p = p) :
    { n : ℕ | Even n } ∈ p := by
  by_contra hnot
  have hodd : { n : ℕ | Odd n } ∈ p := by
    have hc : ({ n : ℕ | Even n } : Set ℕ)ᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    simpa only [Set.compl_ofPred, Nat.not_even_iff_odd] using hc
  have heven_add : { n : ℕ | Even n } ∈ p + p := by
    rw [Ultrafilter.mem_add_iff_preimage]
    exact Filter.mem_of_superset hodd fun _ hx ↦
      Filter.mem_of_superset hodd fun _ hy ↦ hx.add_odd hy
  rw [hp] at heven_add
  exact hnot heven_add

/-- Positive `[Nontrivial]` witness: `{ n : ℕ | Even n }` is additively central in `(ℕ, +)`. -/
theorem isCentralSet_even_nat : PaperLib.Set.IsAddCentralSet { n : ℕ | Even n } := by
  obtain ⟨q, hqK, hq_idem⟩ :=
    Semigroup.exists_isIdempotentElem_mem_smallestIdeal (S := Ultrafilter (Multiplicative ℕ))
  let p : Ultrafilter ℕ := (Ultrafilter.multiplicativeHomeomorph ℕ).symm q
  have hp_idem : p + p = p := by
    rw [← Ultrafilter.multiplicativeHomeomorph_symm_mul, hq_idem.eq]
  have hp_min : p ∈ AddSemigroup.minimalIdeal (Ultrafilter ℕ) := by
    rw [Ultrafilter.mem_minimalIdeal_multiplicativeHomeomorph_iff, Homeomorph.apply_symm_apply]
    exact (Semigroup.smallestIdeal_eq_minimalIdeal (S := Ultrafilter (Multiplicative ℕ))) ▸ hqK
  exact PaperLib.Set.isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mpr
    ⟨p, hp_min, hp_idem, even_mem_of_isIdempotentElem_add hp_idem⟩

/-- Negative `[Nontrivial]` witness: `{ n : ℕ | Odd n }` is not additively quasi-central. -/
theorem not_isQuasiCentralSet_odd_nat : ¬ IsQuasiCentralSet { n : ℕ | Odd n } := by
  intro h
  obtain ⟨p, hp_idem, hodd⟩ := h.exists_isIdempotent_add
  obtain ⟨n, hn_even, hn_odd⟩ :=
    p.nonempty_of_mem (Filter.inter_mem (even_mem_of_isIdempotentElem_add hp_idem) hodd)
  exact (Nat.not_odd_iff_even.mpr hn_even) hn_odd

/-- Negative `[Nontrivial]` witness: `{0}` is not additively quasi-central in `(ℕ, +)`. -/
theorem not_isQuasiCentralSet_singleton_zero_nat : ¬ IsQuasiCentralSet ({0} : Set ℕ) := by
  rintro ⟨p, hpcl, _, h0p⟩
  let C : Set (Ultrafilter (Multiplicative ℕ)) :=
    (Ultrafilter.multiplicativeHomeomorph ℕ).symm ⁻¹' Ultrafilter.filterClosed Filter.cofinite
  have hC_closed : IsClosed C :=
    (Ultrafilter.isClosed_filterClosed _).preimage
      (Ultrafilter.multiplicativeHomeomorph ℕ).symm.continuous
  have hC_ideal : Semigroup.IsNonemptyIdeal (Ultrafilter (Multiplicative ℕ)) C := by
    refine Semigroup.isNonemptyIdeal_iff.mpr
      ⟨⟨Ultrafilter.multiplicativeHomeomorph ℕ (Filter.hyperfilter ℕ), ?_⟩,
        fun s _ hx ↦ ?_, fun _ s hx ↦ ?_⟩
    · change (Ultrafilter.multiplicativeHomeomorph ℕ).symm
          (Ultrafilter.multiplicativeHomeomorph ℕ (Filter.hyperfilter ℕ)) ∈
        Ultrafilter.filterClosed Filter.cofinite
      rw [Homeomorph.symm_apply_apply]
      exact Ultrafilter.hyperfilter_mem_filterClosed_cofinite
    · rw [Set.mem_preimage, Ultrafilter.mem_filterClosed_iff] at hx ⊢
      intro A hAcof
      change A ∈ (Ultrafilter.multiplicativeHomeomorph ℕ).symm (s * _)
      rw [Ultrafilter.multiplicativeHomeomorph_symm_mul, Ultrafilter.mem_add_iff_preimage]
      exact Filter.univ_mem' fun a ↦ hx (Filter.mem_cofinite.mpr
        ((Filter.mem_cofinite.mp hAcof).preimage (add_right_injective a).injOn))
    · rw [Set.mem_preimage, Ultrafilter.mem_filterClosed_iff] at hx ⊢
      intro A hAcof
      change A ∈ (Ultrafilter.multiplicativeHomeomorph ℕ).symm (_ * s)
      have hfin : (Aᶜ : Set ℕ).Finite := Filter.mem_cofinite.mp hAcof
      by_cases hne : (Aᶜ : Set ℕ).Nonempty
      · rw [Ultrafilter.multiplicativeHomeomorph_symm_mul, Ultrafilter.mem_add_iff_preimage]
        let B : Set ℕ := { a : ℕ | ∀ b ∈ Aᶜ, b < a }
        have hB_cof : B ∈ (Filter.cofinite : Filter ℕ) := by
          rw [Filter.mem_cofinite]
          refine (Set.finite_Iic (hfin.toFinset.max' (hfin.toFinset_nonempty.mpr hne))).subset
            fun a ha ↦ ?_
          simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at ha
          rcases ha with ⟨b, hb, hba⟩
          exact hba.trans (Finset.le_max' _ b (hfin.mem_toFinset.mpr hb))
        refine Filter.mem_of_superset (hx hB_cof) fun a ha ↦ ?_
        have huniv : (a + ·) ⁻¹' A = Set.univ := by
          ext y; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          by_contra hy; exact absurd (ha (a + y) hy) (by omega)
        change (a + ·) ⁻¹' A ∈ (Ultrafilter.multiplicativeHomeomorph ℕ).symm s
        rw [huniv]
        exact Filter.univ_mem
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
        rw [hne]; exact Filter.univ_mem
  have hpC : p ∈ C :=
    closure_minimal (Semigroup.smallestIdeal_subset_of_isNonemptyIdeal hC_ideal) hC_closed hpcl
  have hpeq : p = pure (Multiplicative.ofAdd 0) := by
    ext A; refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
    · by_contra h0
      have hdisj : ({Multiplicative.ofAdd 0} ∩ A : Set (Multiplicative ℕ)) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]; rintro rfl; exact h0
      exact p.empty_notMem (hdisj ▸ Filter.inter_mem h0p hA)
    · exact Filter.mem_of_superset h0p (Set.singleton_subset_iff.mpr hA)
  rw [hpeq] at hpC
  exact Ultrafilter.pure_zero_notMem_filterClosed_cofinite (by simpa [C] using hpC)

end AddSemigroup

end Witnesses

end
