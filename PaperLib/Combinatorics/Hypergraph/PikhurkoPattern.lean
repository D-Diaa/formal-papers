module

public import PaperLib.Combinatorics.Hypergraph.PatternLagrangian

import PaperLib.Combinatorics.Hypergraph.PatternRigidity
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Hypergraph Turán Density Spectra and Pikhurko's Minimal Pattern Theorem

This module develops the finite-family and arbitrary-family uniform hypergraph Turán density
spectra `finTuranDensities` (`Π_fin^(r)`) and `infTuranDensities` (`Π_∞^(r)`), proves base cases
and hypothesis-sharpness counterexamples for pattern Turán realization, proves Pikhurko's minimal
pattern theorem (2014) from standard Lean axioms, and derives its explicit `Finset` and
Turán-spectrum corollaries:

1. **Uniform hypergraph Turán density spectra (`def:hg-turan-density-spectra`,
   `prop:hg-turan-density-spectra-basic`)**:
   - `finTuranDensities` and `infTuranDensities`, with definitional unfoldings, `@[simp, grind =]`
     membership characterizations, `Finset` equivalence `mem_finTuranDensities_iff_finset`,
     single-hypergraph membership `singleTuranDensity_mem_finTuranDensities`, inclusions
     `finTuranDensities_subset_infTuranDensities` and `infTuranDensities_subset_Icc`, empty-family
     evaluations `turanNumber_empty` and `turanDensity_empty`, and boundary realizations
     `zero_mem_finTuranDensities` and `one_mem_finTuranDensities`.
2. **Base cases and hypothesis-sharpness counterexamples
   (`prop:hg-pikhurko-pattern-base-and-sharpness`)**:
   - Exact realization transfers `turanNumber_eq_maxEdges_of_isFree_blowup` and
     `turanDensity_eq_lagrangian_of_isFree_blowup`.
   - Single-part minimal patterns (`pikhurko_minimal_pattern_base_one`) and impossibility of single
     forbidden hypergraphs (`not_isEventuallyTuranPair_of_one_part_isMinimal`).
   - Complete `2`-uniform simple patterns (`lagrangian_completePattern_two`,
     `isMinimal_completePattern_two`, and `pikhurko_minimal_pattern_base_complete_two` via Turán's
     theorem).
   - Sharpness of `0 < m` in `IsMinimal` (`nonempty_edges_of_isFree_blowup` and
     `not_pikhurko_zero_parts_of_empty_isFree`) and sharpness of unbounded forbidden-family vertex
     order (`not_exists_bounded_order_family_completePattern_two`).
3. **Pikhurko's minimal pattern theorem and Turán-spectrum corollaries
   (`thm:hg-pikhurko-minimal-pattern`, `cor:hg-pikhurko-minimal-pattern-corollaries`)**:
   - `pikhurko_minimal_pattern_turan` (Pikhurko 2014).
   - `IsMinimal.exists_finset_turanDensity_eq_lagrangian`,
     `IsMinimal.exists_finset_turanNumber_eq_maxEdges`, and
     `IsMinimal.lagrangian_mem_finTuranDensities`.

## Main declarations

- `TauCeti.UniformHypergraph.finTuranDensities`, `finTuranDensities_def`,
  `mem_finTuranDensities_iff`, `mem_finTuranDensities_iff_finset`,
  `singleTuranDensity_mem_finTuranDensities`, `infTuranDensities`, `infTuranDensities_def`,
  `mem_infTuranDensities_iff`, `finTuranDensities_subset_infTuranDensities`,
  `infTuranDensities_subset_Icc`, `turanNumber_empty`, `turanDensity_empty`,
  `zero_mem_finTuranDensities`, `one_mem_finTuranDensities`.
- `TauCeti.UniformPattern.turanNumber_eq_maxEdges_of_isFree_blowup`,
  `turanDensity_eq_lagrangian_of_isFree_blowup`, `pikhurko_minimal_pattern_base_one`,
  `not_isEventuallyTuranPair_of_one_part_isMinimal`, `lagrangian_completePattern_two`,
  `isMinimal_completePattern_two`, `pikhurko_minimal_pattern_base_complete_two`,
  `nonempty_edges_of_isFree_blowup`, `not_pikhurko_zero_parts_of_empty_isFree`,
  `not_exists_bounded_order_family_completePattern_two`.
- `TauCeti.UniformPattern.pikhurko_minimal_pattern_turan`.
- `TauCeti.UniformPattern.IsMinimal.exists_finset_turanDensity_eq_lagrangian`,
  `TauCeti.UniformPattern.IsMinimal.exists_finset_turanNumber_eq_maxEdges`,
  `TauCeti.UniformPattern.IsMinimal.lagrangian_mem_finTuranDensities`.
-/

public section

open Finset Filter
open scoped symmDiff

/-! ### 1. Uniform Hypergraph Turán Density Spectra -/

namespace TauCeti.UniformHypergraph

section TuranDensitySpectra

/-- The **finite-family `r`-uniform Turán density spectrum** `Π_fin^(r)`: the set of real numbers
realized as `turanDensity r ℱ` for some finite forbidden family `ℱ` of finite `r`-uniform
hypergraphs on standard ground sets `Fin m`. -/
def finTuranDensities (r : ℕ) : Set ℝ :=
  {π : ℝ | ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)), ℱ.Finite ∧ turanDensity r ℱ = π}

/-- Definitional unfolding of `TauCeti.UniformHypergraph.finTuranDensities`. -/
lemma finTuranDensities_def (r : ℕ) :
    finTuranDensities r =
      {π : ℝ | ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)),
        ℱ.Finite ∧ turanDensity r ℱ = π} := by rfl

/-- Membership characterization for `finTuranDensities r`. -/
@[simp, grind =] lemma mem_finTuranDensities_iff {r : ℕ} {π : ℝ} :
    π ∈ finTuranDensities r ↔
      ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)), ℱ.Finite ∧ turanDensity r ℱ = π := by rfl

/-- Characterization of `finTuranDensities r` via explicitly enumerated `Finset` families. -/
theorem mem_finTuranDensities_iff_finset {r : ℕ} {π : ℝ} :
    π ∈ finTuranDensities r ↔
      ∃ ℱ : Finset (Σ m : ℕ, UniformHypergraph r (Fin m)),
        turanDensity r (ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))) = π := by
  rw [mem_finTuranDensities_iff]
  refine ⟨?_, fun ⟨ℱ, hEq⟩ ↦ ⟨(ℱ : Set _), ℱ.finite_toSet, hEq⟩⟩
  rintro ⟨ℱ, hfin, rfl⟩; exact ⟨hfin.toFinset, by simp⟩

/-- Every single-hypergraph Turán density `singleTuranDensity F` belongs to
`finTuranDensities r`. -/
theorem singleTuranDensity_mem_finTuranDensities {r : ℕ} {V : Type*} [Fintype V]
    (F : UniformHypergraph r V) : singleTuranDensity F ∈ finTuranDensities r := by
  classical
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let F₀ : UniformHypergraph r (Fin (Fintype.card V)) := F.mapEquiv φ
  let ℱ₀ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)) := {⟨Fintype.card V, F₀⟩}
  have hemb_iff : ∀ {n : ℕ} (H : UniformHypergraph r (Fin n)),
      F.Embeds H ↔ F₀.Embeds H := fun H ↦ by
    refine ⟨fun hemb ↦ ?_, fun hemb ↦ ?_⟩
    · rcases embeds_iff.mp hemb with ⟨f, hf⟩
      exact (hf.comp (F.isoMapEquiv φ).symm.isInducedEmbed.isEmbed).embeds
    · rcases embeds_iff.mp hemb with ⟨g, hg⟩
      exact (hg.comp (F.isoMapEquiv φ).isInducedEmbed.isEmbed).embeds
  have hfree_eq : ∀ n : ℕ, freeHypergraphs r (singletonFamily F) n = freeHypergraphs r ℱ₀ n :=
    fun n ↦ by
      ext H
      rw [mem_freeHypergraphs_iff, mem_freeHypergraphs_iff, isFree_singletonFamily_iff, isFree_iff]
      simp only [ℱ₀, Set.mem_singleton_iff, forall_eq, hemb_iff]
  have hturan_eq : ∀ n : ℕ, turanNumber r (singletonFamily F) n = turanNumber r ℱ₀ n :=
    fun n ↦ by rw [turanNumber_def, turanNumber_def, hfree_eq n]
  have hdens_eq : turanDensity r ℱ₀ = singleTuranDensity F := by
    rw [singleTuranDensity_def, turanDensity_def, turanDensity_def]; simp_rw [hturan_eq]
  exact ⟨ℱ₀, Set.finite_singleton _, hdens_eq⟩

/-- The **arbitrary-family `r`-uniform Turán density spectrum** `Π_∞^(r)`: the set of real numbers
realized as `turanDensity r ℱ` for some (possibly infinite) forbidden family `ℱ` of finite
`r`-uniform hypergraphs. -/
noncomputable def infTuranDensities (r : ℕ) : Set ℝ := Set.range (turanDensity r)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.infTuranDensities`. -/
lemma infTuranDensities_def (r : ℕ) : infTuranDensities r = Set.range (turanDensity r) := by rfl

/-- Membership characterization for `infTuranDensities r`. -/
@[simp, grind =] lemma mem_infTuranDensities_iff {r : ℕ} {π : ℝ} :
    π ∈ infTuranDensities r ↔
      ∃ ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)), turanDensity r ℱ = π := by
  rw [infTuranDensities_def, Set.mem_range]

/-- Every finite-family Turán density is an arbitrary-family Turán density:
`finTuranDensities r ⊆ infTuranDensities r`. -/
theorem finTuranDensities_subset_infTuranDensities (r : ℕ) :
    finTuranDensities r ⊆ infTuranDensities r := by
  rintro _ ⟨ℱ, _, rfl⟩
  exact mem_infTuranDensities_iff.mpr ⟨ℱ, rfl⟩

/-- Every `r`-uniform Turán density lies in the unit interval `[0, 1]`. -/
theorem infTuranDensities_subset_Icc (r : ℕ) :
    infTuranDensities r ⊆ Set.Icc 0 1 := by
  rintro _ ⟨ℱ, rfl⟩
  exact ⟨turanDensity_nonneg r ℱ, turanDensity_le_one r ℱ⟩

/-- Forbidding the empty family allows every `r`-uniform hypergraph on `Fin n`, giving
`turanNumber r ∅ n = n.choose r`. -/
@[simp] theorem turanNumber_empty (r n : ℕ) : turanNumber r ∅ n = n.choose r := by
  refine le_antisymm (turanNumber_le_choose r ∅ n) ?_
  have hfree : (complete r (Fin n)).IsFree ∅ := isFree_iff.mpr fun _ hF ↦ False.elim hF
  have hcard : #(complete r (Fin n)).edges = n.choose r := by
    rw [card_edges_complete, Fintype.card_fin]
  exact hcard ▸ card_edges_le_turanNumber hfree

/-- The Turán density of the empty forbidden family is `1` for every uniformity `r : ℕ`. -/
@[simp] theorem turanDensity_empty (r : ℕ) : turanDensity r ∅ = 1 := by
  have hlim : Tendsto (fun n : ℕ ↦ (turanNumber r ∅ n : ℝ) / (n.choose r : ℝ))
      atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop r] with n hn
    have hc0 : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    rw [turanNumber_empty, div_self hc0]
  exact tendsto_nhds_unique (tendsto_turanNumber_div_choose_turanDensity r ∅) hlim

/-- For every `r ≥ 1`, `0` belongs to `finTuranDensities r` (witnessed by forbidding the
single-edge complete hypergraph `complete r (Fin r)`). -/
theorem zero_mem_finTuranDensities {r : ℕ} (hr : 1 ≤ r) : (0 : ℝ) ∈ finTuranDensities r := by
  let ℱ₀ : Set (Σ m : ℕ, UniformHypergraph r (Fin m)) := {⟨r, complete r (Fin r)⟩}
  have hturan : ∀ n : ℕ, turanNumber r ℱ₀ n = 0 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine Nat.eq_zero_of_le_zero ((turanNumber_le_choose r ℱ₀ 0).trans ?_)
      rw [Nat.choose_eq_zero_of_lt (lt_of_lt_of_le Nat.zero_lt_one hr)]
    · rw [turanNumber_def]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun H hH ↦ ?_)
      have hHfree : ¬ (complete r (Fin r)).Embeds H := by
        simpa [ℱ₀] using mem_freeHypergraphs_iff.mp hH
      suffices hzero : H.edges = ∅ by simp [hzero]
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨e, he⟩
      let eFin : Fin r ≃ ↥e := (e.equivFinOfCardEq (H.edge_card e he)).symm
      let f : Fin r → Fin n := fun i ↦ (eFin i).1
      refine hHfree (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨Subtype.val_injective.comp eFin.injective,
        isHom_iff.mpr fun a ha ↦ ?_⟩⟩)
      have himg : a.image f = e := by
        rw [Finset.eq_univ_of_card a (by simpa using mem_edges_complete.mp ha)]
        ext x
        simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eFin i).2, fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, by simp [f]⟩⟩
      rwa [himg]
  have hdens : turanDensity r ℱ₀ = 0 := by
    have hlim : Tendsto (fun n : ℕ ↦ (turanNumber r ℱ₀ n : ℝ) / (n.choose r : ℝ))
        atTop (nhds 0) := by simp [hturan]
    exact tendsto_nhds_unique (tendsto_turanNumber_div_choose_turanDensity r ℱ₀) hlim
  exact ⟨ℱ₀, Set.finite_singleton _, hdens⟩

/-- For every uniformity `r : ℕ`, `1` belongs to `finTuranDensities r` (witnessed by forbidding
the empty family `∅`). -/
theorem one_mem_finTuranDensities (r : ℕ) : (1 : ℝ) ∈ finTuranDensities r :=
  ⟨∅, Set.finite_empty, turanDensity_empty r⟩

end TuranDensitySpectra

end TauCeti.UniformHypergraph

/-! ### 2. Unconditional Base Cases and Sharpness Counterexamples (Standard Axioms) -/

namespace TauCeti.UniformPattern

section BaseCasesAndSharpness

/-- **Exact Turán-number identification from blowup realization**: if `0 < m`, every `P`-blowup on
`Fin n` is `ℱ`-free, and every maximum `ℱ`-free `r`-uniform hypergraph on `Fin n` is a
`P`-construction, then `turanNumber r ℱ n = P.maxEdges n` for every `n : ℕ`. -/
theorem turanNumber_eq_maxEdges_of_isFree_blowup {r m : ℕ} (hm : 0 < m)
    {P : UniformPattern r m} {ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))}
    (hfree : ∀ (n : ℕ) (c : Fin n → Fin m), (P.blowup c).IsFree ℱ)
    (hextr : ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber r ℱ n → P.IsConstruction H)
    (n : ℕ) : UniformHypergraph.turanNumber r ℱ n = P.maxEdges n := by
  refine le_antisymm ?_ ?_
  · have hempty : (UniformHypergraph.empty r (Fin n)).IsFree ℱ :=
      (hfree n (fun _ ↦ ⟨0, hm⟩)).mono_edges (by simp)
    obtain ⟨H, hHfree, hHcard⟩ :=
      UniformHypergraph.exists_isFree_card_edges_eq_turanNumber hempty
    obtain ⟨c, rfl⟩ := isConstruction_iff.mp (hextr n H hHfree hHcard)
    rw [← hHcard]
    exact P.card_edges_blowup_le_maxEdges c
  · obtain ⟨c, hc⟩ := P.exists_card_edges_blowup_eq_maxEdges hm n
    rw [← hc]
    exact UniformHypergraph.card_edges_le_turanNumber (hfree n c)

/-- **Turán-density identification from blowup realization**: if `0 < m`, every `P`-blowup on
`Fin n` is `ℱ`-free, and every maximum `ℱ`-free `r`-uniform hypergraph on `Fin n` is a
`P`-construction, then `turanDensity r ℱ = P.lagrangian`. -/
theorem turanDensity_eq_lagrangian_of_isFree_blowup {r m : ℕ} (hm : 0 < m)
    {P : UniformPattern r m} {ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))}
    (hfree : ∀ (n : ℕ) (c : Fin n → Fin m), (P.blowup c).IsFree ℱ)
    (hextr : ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber r ℱ n → P.IsConstruction H) :
    UniformHypergraph.turanDensity r ℱ = P.lagrangian := by
  have hseq : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ) / (n.choose r : ℝ)) =
      fun n : ℕ ↦ (P.maxEdges n : ℝ) / (n.choose r : ℝ) := by
    ext n
    rw [turanNumber_eq_maxEdges_of_isFree_blowup hm hfree hextr n]
  have hlim := UniformHypergraph.tendsto_turanNumber_div_choose_turanDensity r ℱ
  rw [hseq] at hlim
  exact tendsto_nhds_unique hlim P.tendsto_maxEdges_div_choose

private lemma replicate_zero_mem_edges_of_one_part_isMinimal {r : ℕ} (hr : 1 ≤ r)
    {P : UniformPattern r 1} (hP : P.IsMinimal) :
    Multiset.replicate r (0 : Fin 1) ∈ P.edges := by
  obtain ⟨x, hx, hmax⟩ := P.exists_lagrangianPoly_eq_lagrangian (by omega)
  have hpd := P.partialDeriv_eq_lagrangian_of_isMinimal hr hP hx hmax 0
  have hpos : 0 < P.partialDeriv 0 x := by
    have hlt := (isMinimal_iff.mp hP).2 0
    have hnn := (P.deletePart 0).lagrangian_nonneg
    linarith
  have hne : (P.edges.filter ((0 : Fin 1) ∈ ·)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [partialDeriv_def, hemp, sum_empty, mul_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨Y, hY⟩ := hne
  have hYP : Y ∈ P.edges := (mem_filter.mp hY).1
  have hrep : Y = Multiset.replicate r (0 : Fin 1) :=
    Multiset.eq_replicate.mpr ⟨P.edge_card Y hYP, fun a _ ↦ Subsingleton.elim a 0⟩
  rwa [← hrep]

private lemma blowup_eq_complete_of_one_part_isMinimal {r : ℕ} (hr : 1 ≤ r)
    {P : UniformPattern r 1} (hP : P.IsMinimal) {V : Type*} [Fintype V] (c : V → Fin 1) :
    P.blowup c = UniformHypergraph.complete r V := by
  have hrep := replicate_zero_mem_edges_of_one_part_isMinimal hr hP
  ext e
  rw [mem_edges_blowup_iff, UniformHypergraph.mem_edges_complete]
  refine ⟨fun h ↦ ?_, fun hcard ↦ ?_⟩
  · rw [← card_profile c e]
    exact P.edge_card _ h
  · have hprof : profile c e = Multiset.replicate r (0 : Fin 1) :=
      Multiset.eq_replicate.mpr ⟨by rw [card_profile, hcard], fun a _ ↦ Subsingleton.elim a 0⟩
    rwa [hprof]

/-- **Base case `m = 1` (standard axioms)**: for `2 ≤ r`, every minimal `r`-uniform pattern `P` on
`1` part is realized unconditionally by the finite forbidden family `ℱ = ∅`, with every `P`-blowup
equal to `complete r (Fin n)`, `turanDensity r ∅ = P.lagrangian = 1`, and every maximum `∅`-free
`r`-uniform hypergraph on `Fin n` being a `P`-construction. -/
theorem pikhurko_minimal_pattern_base_one {r : ℕ} (hr : 2 ≤ r)
    (P : UniformPattern r 1) (hP : P.IsMinimal) :
    ∃ ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s)),
      ℱ.Finite ∧
      (∀ (n : ℕ) (c : Fin n → Fin 1), (P.blowup c).IsFree ℱ) ∧
      UniformHypergraph.turanDensity r ℱ = P.lagrangian ∧
      ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
        H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber r ℱ n → P.IsConstruction H := by
  have hr1 : 1 ≤ r := Nat.one_le_of_lt hr
  have hfree : ∀ (n : ℕ) (c : Fin n → Fin 1), (P.blowup c).IsFree ∅ :=
    fun _ _ ↦ UniformHypergraph.isFree_iff.mpr fun _ hF ↦ False.elim hF
  have hextr : ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      H.IsFree ∅ → #H.edges = UniformHypergraph.turanNumber r ∅ n → P.IsConstruction H := by
    intro n H _ hcard
    rw [UniformHypergraph.turanNumber_empty] at hcard
    have hH_eq : H = UniformHypergraph.complete r (Fin n) := by
      ext e
      have hsub : H.edges ⊆ (UniformHypergraph.complete r (Fin n)).edges :=
        fun f hf ↦ UniformHypergraph.mem_edges_complete.mpr (H.edge_card f hf)
      have hcomp_card : #(UniformHypergraph.complete r (Fin n)).edges = n.choose r := by
        rw [UniformHypergraph.card_edges_complete, Fintype.card_fin]
      have hedges := Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [hedges]
    refine isConstruction_iff.mpr ⟨fun _ ↦ 0, ?_⟩
    rw [hH_eq, blowup_eq_complete_of_one_part_isMinimal hr1 hP]
  exact ⟨∅, Set.finite_empty, hfree,
    turanDensity_eq_lagrangian_of_isFree_blowup (by omega) hfree hextr, hextr⟩

/-- **Single-hypergraph sharpness at `m = 1` (standard axioms)**: for `2 ≤ r` and any minimal
`r`-uniform pattern `P` on `1` part, no single `r`-uniform hypergraph `F` on any finite vertex type
`W` forms an eventually Turán pair `(F, P)` (showing that Pikhurko's theorem requires finite
families including `∅`, rather than single forbidden hypergraphs). -/
theorem not_isEventuallyTuranPair_of_one_part_isMinimal {r : ℕ} (hr : 2 ≤ r)
    {P : UniformPattern r 1} (hP : P.IsMinimal) {W : Type*} [Fintype W]
    (F : UniformHypergraph r W) : ¬ F.IsEventuallyTuranPair P := by
  intro hpair
  have hr1 : 1 ≤ r := Nat.one_le_of_lt hr
  let φ : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  have hemb : F.Embeds (P.blowup (fun _ : Fin (Fintype.card W) ↦ (0 : Fin 1))) := by
    rw [blowup_eq_complete_of_one_part_isMinimal hr1 hP]
    refine UniformHypergraph.embeds_iff.mpr ⟨φ, UniformHypergraph.isEmbed_iff.mpr
      ⟨φ.injective, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [UniformHypergraph.mem_edges_complete, card_image_of_injective e φ.injective]
    exact F.edge_card e he
  exact (UniformHypergraph.isEventuallyTuranPair_iff.mp hpair).1 (Fintype.card W) (fun _ ↦ 0) hemb

private lemma lagrangianPoly_completePattern_two_eq (k : ℕ) (x : Fin k → ℝ) :
    (completePattern 2 k).lagrangianPoly x =
      (∑ i : Fin k, x i) ^ 2 - ∑ i : Fin k, (x i) ^ 2 := by
  let T : Finset (Fin k × Fin k) := (univ ×ˢ univ).filter fun p ↦ p.1 < p.2
  have hbij : ∑ Y ∈ (completePattern 2 k).edges,
        ∏ i : Fin k, (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) =
      ∑ p ∈ T, x p.1 * x p.2 := by
    refine (sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin k)).val) ?_ ?_ ?_ ?_).symm
    · intro p hp
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      rw [mem_edges_completePattern_iff]
      exact ⟨Finset.card_pair hlt.ne, ({p.1, p.2} : Finset (Fin k)).nodup⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hlt₁ : p₁.1 < p₁.2 := (mem_filter.mp hp₁).2
      have hlt₂ : p₂.1 < p₂.2 := (mem_filter.mp hp₂).2
      have hset : ({p₁.1, p₁.2} : Finset (Fin k)) = {p₂.1, p₂.2} := Finset.val_injective hEq
      have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) := hset ▸ mem_insert_self _ _
      have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin k)) :=
        hset ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [mem_insert, mem_singleton] at h1mem h2mem
      rcases h1mem with h11 | h12 <;> rcases h2mem with h21 | h22
      · exact absurd (h11.trans h21.symm) hlt₁.ne
      · exact Prod.ext h11 h22
      · exact absurd (lt_trans (h21 ▸ hlt₂) (h12 ▸ hlt₁)) (lt_irrefl _)
      · exact absurd (h12.trans h22.symm) hlt₁.ne
    · intro Y hY
      obtain ⟨hcard, hnd⟩ := mem_edges_completePattern_iff.mp hY
      let e : Finset (Fin k) := ⟨Y, hnd⟩
      obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp (show #e = 2 from hcard)
      have hYab : ({a, b} : Finset (Fin k)).val = Y := congrArg Finset.val heab.symm
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ a, mem_univ b⟩, hlt⟩, hYab⟩
      · refine ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ b, mem_univ a⟩, hgt⟩, ?_⟩
        rw [Finset.pair_comm]
        exact hYab
    · intro p hp
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      have hne : p.1 ≠ p.2 := hlt.ne
      let Y : Multiset (Fin k) := ({p.1, p.2} : Finset (Fin k)).val
      have hYval : Y = p.1 ::ₘ {p.2} := by
        dsimp only [Y]
        rw [insert_val_of_notMem (by simp [hne]), singleton_val]
      have hc1 : Y.count p.1 = 1 := by simp [hYval, hne]
      have hc2 : Y.count p.2 = 1 := by simp [hYval, hne.symm]
      have hb_mem : p.2 ∈ univ.erase p.1 := mem_erase.mpr ⟨hne.symm, mem_univ p.2⟩
      rw [← mul_prod_erase univ _ (mem_univ p.1), ← mul_prod_erase (univ.erase p.1) _ hb_mem]
      have hrest : ∏ i ∈ (univ.erase p.1).erase p.2,
          (x i) ^ (Y.count i) / ((Y.count i).factorial : ℝ) = 1 :=
        prod_eq_one fun i hi ↦ by
          have hi2 : i ≠ p.2 := (mem_erase.mp hi).1
          have hi1 : i ≠ p.1 := (mem_erase.mp (mem_erase.mp hi).2).1
          have hnot : i ∉ Y := by simp [Y, hi1, hi2]
          rw [Multiset.count_eq_zero_of_notMem hnot]
          simp
      change x p.1 * x p.2 = _
      rw [hc1, hc2, hrest]; norm_num
  let T' : Finset (Fin k × Fin k) := (univ ×ˢ univ).filter fun p ↦ p.2 < p.1
  let D : Finset (Fin k × Fin k) := (univ ×ˢ univ).filter fun p ↦ p.1 = p.2
  have hswap : ∑ p ∈ T', x p.1 * x p.2 = ∑ p ∈ T, x p.1 * x p.2 :=
    sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq ↦ ⟨(q.2, q.1),
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, (mem_filter.mp hq).2⟩, rfl⟩)
      (fun p _ ↦ mul_comm (x p.1) (x p.2))
  have hdiag : ∑ p ∈ D, x p.1 * x p.2 = ∑ i : Fin k, (x i) ^ 2 :=
    (sum_bij (fun i _ ↦ (i, i))
      (fun i _ ↦ mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ i, mem_univ i⟩, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun p hp ↦ ⟨p.1, mem_univ _, Prod.ext rfl (mem_filter.mp hp).2⟩)
      (fun i _ ↦ sq (x i))).symm
  have hdisj1 : Disjoint T T' :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hdisj2 : Disjoint (T ∪ T') D := by
    rw [Finset.disjoint_left]
    intro p hp hD
    have hEq : p.1 = p.2 := (mem_filter.mp hD).2
    rcases mem_union.mp hp with h1 | h2
    · exact (mem_filter.mp h1).2.ne hEq
    · exact (mem_filter.mp h2).2.ne hEq.symm
  have hunion : (T ∪ T') ∪ D = univ ×ˢ univ := by
    ext p
    simp only [T, T', D, mem_union, mem_filter, mem_product, mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with hlt | hEq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr hEq
    · exact Or.inl (Or.inr hgt)
  have hsq : (∑ i : Fin k, x i) ^ 2 = ∑ p ∈ univ ×ˢ univ, x p.1 * x p.2 := by
    rw [sq, sum_mul_sum, ← sum_product']
  rw [lagrangianPoly_def, hbij, hsq, ← hunion, sum_union hdisj2, sum_union hdisj1, hswap, hdiag]
  norm_num [Nat.factorial]
  ring

private lemma sum_sq_ge_sq_sum_div_card {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hS : 0 < #S) :
    (∑ i ∈ S, f i) ^ 2 / (#S : ℝ) ≤ ∑ i ∈ S, (f i) ^ 2 := by
  have hc0 : (#S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  let μ : ℝ := (∑ i ∈ S, f i) / (#S : ℝ)
  have hnn : 0 ≤ ∑ i ∈ S, (f i - μ) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ S, (f i - μ) ^ 2 =
      (∑ i ∈ S, (f i) ^ 2) - (∑ i ∈ S, f i) ^ 2 / (#S : ℝ) := by
    have hterm : ∀ i ∈ S, (f i - μ) ^ 2 = (f i) ^ 2 - 2 * μ * f i + μ ^ 2 :=
      fun _ _ ↦ by ring
    rw [sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul]
    dsimp only [μ]
    field_simp [hc0]
    ring
  linarith

/-- For every `k ≥ 1`, the complete `2`-uniform simple pattern on `k` parts has Lagrangian
`1 - 1 / k`. -/
theorem lagrangian_completePattern_two {k : ℕ} (hk : 1 ≤ k) :
    (completePattern 2 k).lagrangian = 1 - 1 / (k : ℝ) := by
  have hk_pos : 0 < k := hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hmax⟩ := (completePattern 2 k).exists_lagrangianPoly_eq_lagrangian hk_pos
    obtain ⟨_, hx_sum⟩ := mem_stdSimplexSet_iff.mp hx
    rw [← hmax, lagrangianPoly_completePattern_two_eq, hx_sum, one_pow]
    have hcs := sum_sq_ge_sq_sum_div_card (univ : Finset (Fin k)) x
      (by simpa using hk_pos)
    rw [card_univ, Fintype.card_fin, hx_sum, one_pow] at hcs
    linarith
  · let u : Fin k → ℝ := fun _ ↦ 1 / (k : ℝ)
    have hu_sum : ∑ _i : Fin k, 1 / (k : ℝ) = 1 := by simp [hk0]
    have hu : u ∈ stdSimplexSet k :=
      mem_stdSimplexSet_iff.mpr ⟨fun _ ↦ by positivity, hu_sum⟩
    have hle := (completePattern 2 k).lagrangianPoly_le_lagrangian hu
    rw [lagrangianPoly_completePattern_two_eq, hu_sum, one_pow] at hle
    have husq : ∑ i : Fin k, (u i) ^ 2 = 1 / (k : ℝ) := by
      dsimp only [u]; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hk0]
    rwa [husq] at hle

/-- For every `k ≥ 2`, the complete `2`-uniform simple pattern `completePattern 2 k` is minimal. -/
theorem isMinimal_completePattern_two {k : ℕ} (hk : 2 ≤ k) :
    (completePattern 2 k).IsMinimal := by
  refine isMinimal_iff.mpr ⟨by omega, fun i₀ ↦ ?_⟩
  obtain ⟨x, hx, hmax⟩ :=
    ((completePattern 2 k).deletePart i₀).exists_lagrangianPoly_eq_lagrangian (by omega)
  obtain ⟨hx_nn, hx_sum⟩ := mem_stdSimplexSet_iff.mp hx
  let x' : Fin k → ℝ := fun j ↦ if j = i₀ then 0 else x j
  have hpoly_eq : ((completePattern 2 k).deletePart i₀).lagrangianPoly x =
      (completePattern 2 k).lagrangianPoly x' := by
    have hzero : x' i₀ = 0 := by simp [x']
    rw [← (completePattern 2 k).lagrangianPoly_deletePart_of_eq_zero hzero,
      lagrangianPoly_def, lagrangianPoly_def]
    congr 1
    refine sum_congr rfl fun Y hY ↦ prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      have hnot : j ∉ Y := (mem_edges_deletePart_iff.mp hY).2
      rw [Multiset.count_eq_zero_of_notMem hnot]
      simp
    · simp [x', hj]
  let S : Finset (Fin k) := univ.erase i₀
  have hScard : #S = k - 1 := by
    rw [card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin]
  have hSpos : 0 < #S := by omega
  let s : ℝ := ∑ j ∈ S, x j
  have hs_nonneg : 0 ≤ s := sum_nonneg fun j _ ↦ hx_nn j
  have hs_le_one : s ≤ 1 := by
    have hsplit := add_sum_erase univ x (mem_univ i₀)
    linarith [hx_nn i₀, hx_sum]
  have hsum_x' : ∑ j : Fin k, x' j = s := by
    rw [← add_sum_erase univ x' (mem_univ i₀), show x' i₀ = 0 by simp [x'], zero_add]
    exact sum_congr rfl fun j hj ↦ by simp [x', (mem_erase.mp hj).1]
  have hsq_x' : ∑ j : Fin k, (x' j) ^ 2 = ∑ j ∈ S, (x j) ^ 2 := by
    rw [← add_sum_erase univ (fun j ↦ (x' j) ^ 2) (mem_univ i₀),
      show (x' i₀) ^ 2 = 0 by simp [x'], zero_add]
    exact sum_congr rfl fun j hj ↦ by simp [x', (mem_erase.mp hj).1]
  have hcs := sum_sq_ge_sq_sum_div_card S x hSpos
  rw [hScard] at hcs
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs2_le : s ^ 2 ≤ 1 := by nlinarith
  have hdel_le : ((completePattern 2 k).deletePart i₀).lagrangian ≤
      1 - 1 / ((k - 1 : ℕ) : ℝ) := by
    rw [← hmax, hpoly_eq, lagrangianPoly_completePattern_two_eq, hsum_x', hsq_x']
    have h1 : s ^ 2 - ∑ j ∈ S, (x j) ^ 2 ≤ s ^ 2 * (1 - 1 / ((k - 1 : ℕ) : ℝ)) := by
      have : s ^ 2 * (1 - 1 / ((k - 1 : ℕ) : ℝ)) = s ^ 2 - s ^ 2 / ((k - 1 : ℕ) : ℝ) := by ring
      linarith
    have hcoeff_nn : 0 ≤ 1 - 1 / ((k - 1 : ℕ) : ℝ) := by
      have h1le : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
      have hinv : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 := by simpa using inv_le_one_of_one_le₀ h1le
      linarith
    have h2 : s ^ 2 * (1 - 1 / ((k - 1 : ℕ) : ℝ)) ≤ 1 * (1 - 1 / ((k - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hs2_le hcoeff_nn
    linarith
  have hstrict : 1 - 1 / ((k - 1 : ℕ) : ℝ) < 1 - 1 / (k : ℝ) := by
    have hlt_cast : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 1 < k by omega)
    have hdiv_lt : 1 / (k : ℝ) < 1 / ((k - 1 : ℕ) : ℝ) :=
      one_div_lt_one_div_of_lt hkm1_pos hlt_cast
    linarith
  rw [lagrangian_completePattern_two (by omega)]
  exact hdel_le.trans_lt hstrict

private def toSimpleGraphTwo {n : ℕ} (H : UniformHypergraph 2 (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := ({u, v} : Finset (Fin n)) ∈ H.edges
  symm := ⟨fun _ _ h ↦ by rwa [Finset.pair_comm]⟩
  loopless := ⟨fun u h ↦ by
    have hc := H.edge_card {u} (by simpa using h)
    simp at hc⟩

private instance instDecidableRelToSimpleGraphTwo {n : ℕ} (H : UniformHypergraph 2 (Fin n)) :
    DecidableRel (toSimpleGraphTwo H).Adj :=
  inferInstanceAs (DecidableRel fun u v : Fin n ↦ ({u, v} : Finset (Fin n)) ∈ H.edges)

private def ofSimpleGraphTwo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    UniformHypergraph 2 (Fin n) where
  edges := G.edgeFinset.image Sym2.toFinset
  edge_card _ he := by
    rcases mem_image.mp he with ⟨s, hs, rfl⟩
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hs
      simpa [Sym2.toFinset_mk_eq] using Finset.card_pair (G.ne_of_adj hadj)

private lemma toSimpleGraphTwo_ofSimpleGraphTwo {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : toSimpleGraphTwo (ofSimpleGraphTwo G) = G := by
  ext u v
  change ({u, v} : Finset (Fin n)) ∈ G.edgeFinset.image Sym2.toFinset ↔ G.Adj u v
  rw [mem_image]
  refine ⟨?_, fun hadj ↦ ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, Sym2.toFinset_mk_eq⟩⟩
  rintro ⟨s, hs, hEq⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hs
    rw [Sym2.toFinset_mk_eq] at hEq
    have hu : u ∈ ({a, b} : Finset (Fin n)) := hEq ▸ mem_insert_self _ _
    have hv : v ∈ ({a, b} : Finset (Fin n)) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    have huv : u ≠ v := by
      intro huv_eq
      subst huv_eq
      have hc : #({a, b} : Finset (Fin n)) = 2 := Finset.card_pair (G.ne_of_adj hadj)
      rw [hEq] at hc
      simp at hc
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hadj
    · exact hadj.symm
    · exact absurd rfl huv

private lemma card_edgeFinset_toSimpleGraphTwo {n : ℕ} (H : UniformHypergraph 2 (Fin n)) :
    #(toSimpleGraphTwo H).edgeFinset = #H.edges := by
  refine card_bij (fun s _ ↦ s.toFinset) ?_ ?_ ?_
  · intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : (toSimpleGraphTwo H).Adj u v := SimpleGraph.mem_edgeFinset.mp hs
      simpa [toSimpleGraphTwo, Sym2.toFinset_mk_eq] using hadj
  · intro s₁ hs₁ s₂ hs₂ hEq
    induction s₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction s₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have hne₁ : u₁ ≠ v₁ :=
          (toSimpleGraphTwo H).ne_of_adj (SimpleGraph.mem_edgeFinset.mp hs₁)
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at hEq
        have hu₁ : u₁ ∈ ({u₂, v₂} : Finset (Fin n)) := hEq ▸ mem_insert_self _ _
        have hv₁ : v₁ ∈ ({u₂, v₂} : Finset (Fin n)) :=
          hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        simp only [mem_insert, mem_singleton] at hu₁ hv₁
        rw [Sym2.eq_iff]
        rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
        · exact absurd rfl hne₁
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne₁
  · intro e he
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (H.edge_card e he)
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr he, Sym2.toFinset_mk_eq⟩

private lemma isFree_complete_two_iff_cliqueFree {n m : ℕ} (H : UniformHypergraph 2 (Fin n)) :
    H.IsFree {⟨m, UniformHypergraph.complete 2 (Fin m)⟩} ↔
      (toSimpleGraphTwo H).CliqueFree m := by
  simp only [UniformHypergraph.isFree_iff, Set.mem_singleton_iff, forall_eq]
  refine ⟨fun hfree S hclique ↦ ?_, fun hcf hemb ↦ ?_⟩
  · rw [SimpleGraph.isNClique_iff] at hclique
    obtain ⟨hcl, hcard⟩ := hclique
    let φ : Fin m ≃ ↥S := (S.equivFinOfCardEq hcard).symm
    let f : Fin m → Fin n := fun i ↦ (φ i).1
    have hfinj : Function.Injective f := Subtype.val_injective.comp φ.injective
    refine hfree (UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr
      ⟨hfinj, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    obtain ⟨a, b, hab, rfl⟩ :=
      Finset.card_eq_two.mp (UniformHypergraph.mem_edges_complete.mp he)
    have himg : ({a, b} : Finset (Fin m)).image f = {f a, f b} := by simp
    rw [himg]
    exact hcl (φ a).2 (φ b).2 (hfinj.ne hab)
  · obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hemb
    obtain ⟨hfinj, hfhom⟩ := UniformHypergraph.isEmbed_iff.mp hf
    let S : Finset (Fin n) := (univ : Finset (Fin m)).image f
    refine hcf S (by
      rw [SimpleGraph.isNClique_iff]
      refine ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
      · rcases mem_image.mp (mem_coe.mp hx) with ⟨a, _, rfl⟩
        rcases mem_image.mp (mem_coe.mp hy) with ⟨b, _, rfl⟩
        have hab : a ≠ b := fun hEq ↦ hxy (congrArg f hEq)
        have hedge := (UniformHypergraph.isHom_iff.mp hfhom) {a, b}
          (UniformHypergraph.mem_edges_complete.mpr (Finset.card_pair hab))
        simpa [toSimpleGraphTwo] using hedge
      · rw [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin])

private lemma profile_pair {k : ℕ} {V : Type*} [DecidableEq V] (c : V → Fin k) {u v : V}
    (huv : u ≠ v) : profile c ({u, v} : Finset V) = c u ::ₘ {c v} := by
  rw [profile_insert (by simp [huv]), show ({v} : Finset V) = insert v ∅ from rfl,
    profile_insert (notMem_empty _), profile_empty]; rfl

/-- **Base case `completePattern 2 k` via Turán's theorem (standard axioms)**: for every `k ≥ 2`,
the singleton family `ℱ = {⟨k + 1, complete 2 (Fin (k + 1))⟩}` realizes `completePattern 2 k`:
every blowup is `ℱ`-free, `turanDensity 2 ℱ = (completePattern 2 k).lagrangian = 1 - 1 / k`, and
every maximum `ℱ`-free `2`-uniform hypergraph on `Fin n` is a `(completePattern 2 k)`-construction.
-/
theorem pikhurko_minimal_pattern_base_complete_two {k : ℕ} (hk : 2 ≤ k) :
    ∃ ℱ : Set (Σ s : ℕ, UniformHypergraph 2 (Fin s)),
      ℱ.Finite ∧
      (∀ (n : ℕ) (c : Fin n → Fin k), ((completePattern 2 k).blowup c).IsFree ℱ) ∧
      UniformHypergraph.turanDensity 2 ℱ = (completePattern 2 k).lagrangian ∧
      ∀ (n : ℕ) (H : UniformHypergraph 2 (Fin n)),
        H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber 2 ℱ n →
          (completePattern 2 k).IsConstruction H := by
  let ℱ : Set (Σ s : ℕ, UniformHypergraph 2 (Fin s)) :=
    {⟨k + 1, UniformHypergraph.complete 2 (Fin (k + 1))⟩}
  have hfree : ∀ (n : ℕ) (c : Fin n → Fin k), ((completePattern 2 k).blowup c).IsFree ℱ := by
    intro n c
    simp only [ℱ, UniformHypergraph.isFree_iff, Set.mem_singleton_iff, forall_eq]
    intro hemb
    obtain ⟨f, hf⟩ := UniformHypergraph.embeds_iff.mp hemb
    obtain ⟨hfinj, hfhom⟩ := UniformHypergraph.isEmbed_iff.mp hf
    obtain ⟨u, v, huv, hcf⟩ := Fintype.exists_ne_map_eq_of_card_lt (c ∘ f) (by simp)
    have hedge := (UniformHypergraph.isHom_iff.mp hfhom) {u, v}
      (UniformHypergraph.mem_edges_complete.mpr (Finset.card_pair huv))
    have himg : ({u, v} : Finset (Fin (k + 1))).image f = {f u, f v} := by simp
    rw [himg, mem_edges_blowup_iff, mem_edges_completePattern_iff,
      profile_pair c (hfinj.ne huv)] at hedge
    exact (Multiset.nodup_cons.mp hedge.2).1 (by simpa using hcf)
  have hextr : ∀ (n : ℕ) (H : UniformHypergraph 2 (Fin n)),
      H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber 2 ℱ n →
        (completePattern 2 k).IsConstruction H := by
    intro n H hHfree hHcard
    let G := toSimpleGraphTwo H
    have hGcf : G.CliqueFree (k + 1) := (isFree_complete_two_iff_cliqueFree H).mp hHfree
    have hGturan : G.IsTuranMaximal k := by
      refine ⟨hGcf, fun G' _ hG'cf ↦ ?_⟩
      let H' := ofSimpleGraphTwo G'
      have hH'free : H'.IsFree ℱ := by
        rw [isFree_complete_two_iff_cliqueFree, toSimpleGraphTwo_ofSimpleGraphTwo]; exact hG'cf
      have hed_eq : G'.edgeFinset = (toSimpleGraphTwo H').edgeFinset := by
        ext s; simp [SimpleGraph.mem_edgeFinset, toSimpleGraphTwo_ofSimpleGraphTwo, H']
      rw [show #G'.edgeFinset = #H'.edges by rw [hed_eq, card_edgeFinset_toSimpleGraphTwo H'],
        card_edgeFinset_toSimpleGraphTwo H, hHcard]
      exact UniformHypergraph.card_edges_le_turanNumber hH'free
    obtain ⟨ψ⟩ := hGturan.nonempty_iso_turanGraph
    let c : Fin n → Fin k := fun v ↦ ⟨(ψ v : ℕ) % k, Nat.mod_lt _ (by omega)⟩
    refine isConstruction_iff.mpr ⟨c, ?_⟩
    ext e
    by_cases he2 : #e = 2
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
      have hadj_iff : ({u, v} : Finset (Fin n)) ∈ H.edges ↔ c u ≠ c v := by
        change G.Adj u v ↔ c u ≠ c v
        rw [← ψ.map_adj_iff, SimpleGraph.turanGraph_adj]; simp [c, Fin.ext_iff]
      have hblow_iff : ({u, v} : Finset (Fin n)) ∈ ((completePattern 2 k).blowup c).edges ↔
          c u ≠ c v := by
        rw [mem_edges_blowup_iff, mem_edges_completePattern_iff, profile_pair c huv]
        simp [Multiset.nodup_cons]
      rw [hadj_iff, hblow_iff]
    · exact iff_of_false (fun h ↦ he2 (H.edge_card e h))
        (fun h ↦ he2 (((completePattern 2 k).blowup c).edge_card e h))
  exact ⟨ℱ, Set.finite_singleton _, hfree,
    turanDensity_eq_lagrangian_of_isFree_blowup (by omega) hfree hextr, hextr⟩

/-- Whenever `0 < m` and every `P`-blowup is `ℱ`-free, every member of `ℱ` has at least one
hyperedge and the empty `r`-uniform hypergraph on `Fin n` is `ℱ`-free for every `n : ℕ`. -/
theorem nonempty_edges_of_isFree_blowup {r m : ℕ} (hm : 0 < m)
    {P : UniformPattern r m} {ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))}
    (hfree : ∀ (n : ℕ) (c : Fin n → Fin m), (P.blowup c).IsFree ℱ) :
    (∀ G ∈ ℱ, G.2.edges.Nonempty) ∧
      ∀ n : ℕ, (UniformHypergraph.empty r (Fin n)).IsFree ℱ := by
  refine ⟨fun ⟨s, F⟩ hF ↦ ?_,
    fun n ↦ (hfree n (fun _ ↦ ⟨0, hm⟩)).mono_edges (by simp)⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hemb : F.Embeds (P.blowup (fun _ : Fin s ↦ ⟨0, hm⟩)) :=
    UniformHypergraph.embeds_iff.mpr ⟨id, UniformHypergraph.isEmbed_iff.mpr
      ⟨Function.injective_id, UniformHypergraph.isHom_iff.mpr fun _ he ↦ by
        rw [hemp] at he
        exact absurd he (notMem_empty _)⟩⟩
  exact UniformHypergraph.isFree_iff.mp (hfree s (fun _ ↦ ⟨0, hm⟩)) ⟨s, F⟩ hF hemb

/-- **Sharpness of `0 < m` in `IsMinimal` (standard axioms)**: for any `r`-uniform pattern `P` on
`0` parts and any family `ℱ` for which `empty r (Fin 1)` is `ℱ`-free, not every maximum `ℱ`-free
`r`-uniform hypergraph on `Fin n` is a `P`-construction (refuted at `n = 1`). -/
theorem not_pikhurko_zero_parts_of_empty_isFree {r : ℕ} (P : UniformPattern r 0)
    {ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))}
    (hempty : (UniformHypergraph.empty r (Fin 1)).IsFree ℱ) :
    ¬ ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber r ℱ n → P.IsConstruction H := by
  intro hextr
  obtain ⟨H, hHfree, hHcard⟩ :=
    UniformHypergraph.exists_isFree_card_edges_eq_turanNumber hempty
  obtain ⟨c, _⟩ := isConstruction_iff.mp (hextr 1 H hHfree hHcard)
  exact Fin.elim0 (c 0)

/-- **Sharpness of unbounded forbidden-family vertex order (standard axioms)**: for every
`M₀ : ℕ`, there is no family `ℱ` of `2`-uniform hypergraphs of vertex order at most `M₀ + 2`
such that every `(completePattern 2 (M₀ + 2))`-blowup is `ℱ`-free and
`turanDensity 2 ℱ = (completePattern 2 (M₀ + 2)).lagrangian`. -/
theorem not_exists_bounded_order_family_completePattern_two (M₀ : ℕ) :
    ¬ ∃ ℱ : Set (Σ s : ℕ, UniformHypergraph 2 (Fin s)),
      (∀ G ∈ ℱ, G.1 ≤ M₀ + 2) ∧
      (∀ (n : ℕ) (c : Fin n → Fin (M₀ + 2)),
        ((completePattern 2 (M₀ + 2)).blowup c).IsFree ℱ) ∧
      UniformHypergraph.turanDensity 2 ℱ = (completePattern 2 (M₀ + 2)).lagrangian := by
  rintro ⟨ℱ, hord, hfree, hdens⟩
  have hℱ_empty : ℱ = ∅ := by
    ext ⟨s, F⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hF
    have hs : s ≤ M₀ + 2 := hord ⟨s, F⟩ hF
    let ι : Fin s → Fin (M₀ + 2) := Fin.castLE hs
    have hι : Function.Injective ι := Fin.castLE_injective hs
    have hemb : F.Embeds ((completePattern 2 (M₀ + 2)).blowup id) := by
      refine UniformHypergraph.embeds_iff.mpr ⟨ι, UniformHypergraph.isEmbed_iff.mpr
        ⟨hι, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
      rw [mem_edges_blowup_iff, mem_edges_completePattern_iff, profile_def, Multiset.map_id]
      exact ⟨by rw [← Finset.card_def, card_image_of_injective e hι, F.edge_card e he],
        (e.image ι).nodup⟩
    exact UniformHypergraph.isFree_iff.mp (hfree (M₀ + 2) id) ⟨s, F⟩ hF hemb
  rw [hℱ_empty, UniformHypergraph.turanDensity_empty,
    lagrangian_completePattern_two (by omega)] at hdens
  have hpos : (0 : ℝ) < 1 / ((M₀ + 2 : ℕ) : ℝ) := by positivity
  linarith

end BaseCasesAndSharpness

/-! ### 3. Pikhurko's Minimal Pattern Theorem -/

section PikhurkoMinimalPattern

private def goodVertices {r m n : ℕ} (P : UniformPattern r m)
    (H : UniformHypergraph r (Fin n)) (c : Fin n → Fin m) (L : ℕ) : Finset (Fin n) :=
  univ.filter fun u ↦
    3 * (m * (m * (r - 1) + 1)) ^ (r - 1) * (r + m * (r - 1)) * P.localDefect H c u ≤ L ^ (r - 1)

private lemma exists_automorphism_on_subset_of_good {r m M n L : ℕ} (hr : 1 ≤ r)
    {P : UniformPattern r m} (hP : P.IsMinimal) {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree (P.nonSubconstructionFamily M)) (c : Fin n → Fin m)
    (hM : (r + m * (r - 1)) + m * (m * (r - 1) + 1) ≤ M) (hL : 1 ≤ L)
    (hfiber : ∀ i : Fin m, L + (r + m * (r - 1)) ≤ #(univ.filter (c · = i)))
    (hcoll : 3 * (m * (m * (r - 1) + 1)) ^ 2 < L)
    (hbase : 3 * (m * (m * (r - 1) + 1)) ^ r * #((P.blowup c).edges \ H.edges) ≤ L ^ r)
    {S₀ S₀' : Finset (Fin n)} (hS₀' : S₀' ⊆ S₀) (hS₀_card : #S₀ ≤ r + m * (r - 1))
    (hS₀'_good : S₀' ⊆ goodVertices P H c L) :
    ∃ c' : Fin n → Fin m, ∃ π : Fin m → Fin m,
      Function.Bijective π ∧
      (∀ Y : Multiset (Fin m), Y ∈ P.edges ↔ Y.map π ∈ P.edges) ∧
      (∀ e ∈ H.edges, e ⊆ S₀ → profile c' e ∈ P.edges) ∧
      (∀ u ∈ S₀', c' u = π (c u)) := by
  have hm : 0 < m := (isMinimal_iff.mp hP).1
  set B := m * (r - 1) + 1
  set R₀ := r + m * (r - 1)
  have hR₀_pos : 0 < R₀ := by omega
  have hpart_ge : ∀ i : Fin m, L ≤ #((univ.filter (c · = i)) \ S₀) := fun i ↦ by
    have hsplit := card_inter_add_card_sdiff (univ.filter (c · = i)) S₀
    have hinter : #(univ.filter (c · = i) ∩ S₀) ≤ #S₀ := card_le_card inter_subset_right
    have hfib := hfiber i
    omega
  have hS₀'_card : #S₀' ≤ R₀ := (card_le_card hS₀').trans hS₀_card
  have hlink_mul : R₀ * (3 * (m * B) ^ (r - 1) *
      ∑ u ∈ S₀', #(((P.blowup c).edges \ H.edges).filter (u ∈ ·))) ≤ R₀ * L ^ (r - 1) := by
    calc R₀ * (3 * (m * B) ^ (r - 1) *
          ∑ u ∈ S₀', #(((P.blowup c).edges \ H.edges).filter (u ∈ ·)))
        = ∑ u ∈ S₀', 3 * (m * B) ^ (r - 1) * R₀ *
            #(((P.blowup c).edges \ H.edges).filter (u ∈ ·)) := by
          rw [mul_sum, mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ _u ∈ S₀', L ^ (r - 1) := sum_le_sum fun u hu ↦ by
          have hgood := (mem_filter.mp (hS₀'_good hu)).2
          rw [localDefect_def] at hgood
          have hsub : ((P.blowup c).edges \ H.edges).filter (u ∈ ·) ⊆
              (H.edges ∆ (P.blowup c).edges).filter (u ∈ ·) := fun e he ↦ by
            rcases mem_filter.mp he with ⟨hesd, hue⟩
            rcases mem_sdiff.mp hesd with ⟨heB, heH⟩
            exact mem_filter.mpr ⟨mem_symmDiff.mpr (Or.inr ⟨heB, heH⟩), hue⟩
          exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans hgood
      _ = #S₀' * L ^ (r - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ R₀ * L ^ (r - 1) := Nat.mul_le_mul_right _ hS₀'_card
  have hlink : 3 * (m * B) ^ (r - 1) *
      (∑ u ∈ S₀', #(((P.blowup c).edges \ H.edges).filter (u ∈ ·))) ≤ L ^ (r - 1) :=
    Nat.le_of_mul_le_mul_left hlink_mul hR₀_pos
  obtain ⟨W, hW_card, hW_part, hW_base, hW_link⟩ :=
    exists_clean_template_of_bounds hm hL P H c hS₀' hpart_ge hcoll hbase hlink
  exact exists_automorphism_of_clean_template hr hP hfree c hS₀' W hW_card hW_part
    ((Nat.add_le_add_right hS₀_card _).trans hM) hW_base hW_link

private lemma mem_blowup_of_subset_goodVertices {r m M n L : ℕ} (hr : 1 ≤ r)
    {P : UniformPattern r m} (hP : P.IsMinimal) {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree (P.nonSubconstructionFamily M)) (c : Fin n → Fin m)
    (hM : (r + m * (r - 1)) + m * (m * (r - 1) + 1) ≤ M) (hL : 1 ≤ L)
    (hfiber : ∀ i : Fin m, L + (r + m * (r - 1)) ≤ #(univ.filter (c · = i)))
    (hcoll : 3 * (m * (m * (r - 1) + 1)) ^ 2 < L)
    (hbase : 3 * (m * (m * (r - 1) + 1)) ^ r * #((P.blowup c).edges \ H.edges) ≤ L ^ r)
    {e : Finset (Fin n)} (heH : e ∈ H.edges) (he_good : e ⊆ goodVertices P H c L) :
    e ∈ (P.blowup c).edges := by
  have he_card : #e ≤ r + m * (r - 1) := by rw [H.edge_card e heH]; exact Nat.le_add_right _ _
  obtain ⟨c', π, _, hπ_iff, hc', hagree⟩ :=
    exists_automorphism_on_subset_of_good hr hP hfree c hM hL hfiber hcoll hbase
      Subset.rfl he_card he_good
  have hprof : profile c' e = (profile c e).map π := by
    rw [profile_def, profile_def, Multiset.map_map]
    exact Multiset.map_congr rfl fun u hu ↦ hagree u hu
  have hmem' : profile c' e ∈ P.edges := hc' e heH Subset.rfl
  rw [hprof, ← hπ_iff] at hmem'
  exact mem_edges_blowup_iff.mpr hmem'

private lemma exists_update_stray_incident_le {r m M n L : ℕ} (hr : 2 ≤ r)
    {P : UniformPattern r m} (hP : P.IsMinimal) {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree (P.nonSubconstructionFamily M)) (c : Fin n → Fin m)
    (hM : (r + m * (r - 1)) + m * (m * (r - 1) + 1) ≤ M) (hL : 1 ≤ L)
    (hfiber : ∀ i : Fin m, L + (r + m * (r - 1)) ≤ #(univ.filter (c · = i)))
    (hcoll : 3 * (m * (m * (r - 1) + 1)) ^ 2 < L)
    (hbase : 3 * (m * (m * (r - 1) + 1)) ^ r * #((P.blowup c).edges \ H.edges) ≤ L ^ r)
    (v₀ : Fin n) :
    ∃ j₀ : Fin m,
      #((H.edges \ (P.blowup (Function.update c v₀ j₀)).edges).filter (v₀ ∈ ·)) ≤
        #(univ \ goodVertices P H c L) * n ^ (r - 2) := by
  classical
  have hr1 : 1 ≤ r := by omega
  have hex_j : ∃ j₀ : Fin m, ∀ e ∈ H.edges, v₀ ∈ e → e.erase v₀ ⊆ goodVertices P H c L →
      e ∈ (P.blowup (Function.update c v₀ j₀)).edges := by
    by_contra hall
    push Not at hall
    choose ej hej_H hv₀_ej hej_good hej_not using hall
    let S₀' : Finset (Fin n) := univ.biUnion fun j : Fin m ↦ (ej j).erase v₀
    let S₀ : Finset (Fin n) := insert v₀ S₀'
    have hS₀'_card : #S₀' ≤ m * (r - 1) := by
      calc #S₀' ≤ ∑ j : Fin m, #((ej j).erase v₀) := card_biUnion_le
        _ = ∑ _j : Fin m, (r - 1) := sum_congr rfl fun j _ ↦ by
            rw [card_erase_of_mem (hv₀_ej j), H.edge_card (ej j) (hej_H j)]
        _ = m * (r - 1) := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hS₀_card : #S₀ ≤ r + m * (r - 1) := by
      have h1 : #S₀ ≤ #S₀' + 1 := card_insert_le v₀ S₀'
      omega
    have hS₀'_good : S₀' ⊆ goodVertices P H c L :=
      biUnion_subset.mpr fun j _ ↦ hej_good j
    obtain ⟨c', π, hπ_bij, hπ_iff, hc', hagree⟩ :=
      exists_automorphism_on_subset_of_good hr1 hP hfree c hM hL hfiber hcoll hbase
        (subset_insert v₀ S₀') hS₀_card hS₀'_good
    obtain ⟨j₀, hj₀⟩ := hπ_bij.2 (c' v₀)
    have hej_sub : ej j₀ ⊆ S₀ := fun x hx ↦ by
      by_cases hxv : x = v₀
      · exact hxv ▸ mem_insert_self v₀ S₀'
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨j₀, mem_univ j₀, mem_erase.mpr ⟨hxv, hx⟩⟩)
    have hprof_c' : profile c' (ej j₀) ∈ P.edges := hc' (ej j₀) (hej_H j₀) hej_sub
    have hnot_er : v₀ ∉ (ej j₀).erase v₀ := notMem_erase v₀ (ej j₀)
    have hprof_er : profile c' ((ej j₀).erase v₀) = (profile c ((ej j₀).erase v₀)).map π := by
      rw [profile_def, profile_def, Multiset.map_map]
      exact Multiset.map_congr rfl fun u hu ↦
        hagree u (mem_biUnion.mpr ⟨j₀, mem_univ j₀, hu⟩)
    rw [← insert_erase (hv₀_ej j₀), profile_insert hnot_er, ← hj₀, hprof_er,
      ← Multiset.map_cons, ← hπ_iff] at hprof_c'
    have hupd_er : profile (Function.update c v₀ j₀) ((ej j₀).erase v₀) =
        profile c ((ej j₀).erase v₀) := by
      rw [profile_def, profile_def]
      refine Multiset.map_congr rfl fun u hu ↦ ?_
      have hu_ne : u ≠ v₀ := (mem_erase.mp hu).1
      simp [hu_ne]
    have hupd_mem : ej j₀ ∈ (P.blowup (Function.update c v₀ j₀)).edges := by
      rw [mem_edges_blowup_iff, ← insert_erase (hv₀_ej j₀), profile_insert hnot_er, hupd_er]
      simpa using hprof_c'
    exact hej_not j₀ hupd_mem
  obtain ⟨j₀, hj₀⟩ := hex_j
  refine ⟨j₀, ?_⟩
  let Bad := (univ \ goodVertices P H c L).erase v₀
  have hsub : (H.edges \ (P.blowup (Function.update c v₀ j₀)).edges).filter (v₀ ∈ ·) ⊆
      Bad.biUnion (fun u ↦ H.edges.filter ({v₀, u} ⊆ ·)) := by
    intro e he
    rcases mem_filter.mp he with ⟨hesd, hv₀e⟩
    rcases mem_sdiff.mp hesd with ⟨heH, henb⟩
    have hnot_sub : ¬ (e.erase v₀ ⊆ goodVertices P H c L) :=
      fun hgood ↦ henb (hj₀ e heH hv₀e hgood)
    rw [Finset.subset_iff] at hnot_sub
    push Not at hnot_sub
    rcases hnot_sub with ⟨u, hu_er, hu_ng⟩
    have hu_ne : u ≠ v₀ := (mem_erase.mp hu_er).1
    have hu_e : u ∈ e := (mem_erase.mp hu_er).2
    refine mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hu_ne, mem_sdiff.mpr ⟨mem_univ u, hu_ng⟩⟩, ?_⟩
    exact mem_filter.mpr ⟨heH, insert_subset hv₀e (singleton_subset_iff.mpr hu_e)⟩
  calc #((H.edges \ (P.blowup (Function.update c v₀ j₀)).edges).filter (v₀ ∈ ·))
      ≤ ∑ u ∈ Bad, #(H.edges.filter ({v₀, u} ⊆ ·)) :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _u ∈ Bad, n ^ (r - 2) := sum_le_sum fun u hu ↦ by
        have hvu : v₀ ≠ u := (mem_erase.mp hu).1.symm
        rw [← UniformHypergraph.codegree_def]
        calc H.codegree {v₀, u}
            ≤ (Fintype.card (Fin n) - 2).choose (r - 2) := H.codegree_pair_le_choose hr hvu
          _ ≤ (Fintype.card (Fin n) - 2).descFactorial (r - 2) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
          _ ≤ (Fintype.card (Fin n) - 2) ^ (r - 2) := Nat.descFactorial_le_pow _ _
          _ ≤ n ^ (r - 2) := by
              rw [Fintype.card_fin]
              exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
    _ = #Bad * n ^ (r - 2) := by rw [sum_const, smul_eq_mul]
    _ ≤ #(univ \ goodVertices P H c L) * n ^ (r - 2) :=
        Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

private lemma sum_degree_le_mul_degree_add_pow {r m M n : ℕ} (hr : 2 ≤ r) (hm : 0 < m)
    {P : UniformPattern r m} {H : UniformHypergraph r (Fin n)}
    (hfree : H.IsFree (P.nonSubconstructionFamily M))
    (hcard : #H.edges = UniformHypergraph.turanNumber r (P.nonSubconstructionFamily M) n)
    (v₀ : Fin n) :
    r * #H.edges ≤ n * H.degree v₀ + n ^ (r - 1) := by
  have hpow : n * n ^ (r - 2) = n ^ (r - 1) := by
    have hr2 : r - 1 = (r - 2) + 1 := by omega
    rw [hr2, pow_succ, mul_comm]
  calc r * #H.edges
      = ∑ u : Fin n, H.degree u := H.sum_degree_eq_mul_card_edges.symm
    _ ≤ ∑ _u : Fin n, (H.degree v₀ + n ^ (r - 2)) :=
        sum_le_sum fun u _ ↦
          degree_le_degree_add_pow_of_isFree_nonSubconstructionFamily hr hm hfree hcard u v₀
    _ = n * H.degree v₀ + n * n ^ (r - 2) := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_add]
    _ = n * H.degree v₀ + n ^ (r - 1) := by rw [hpow]

private lemma cast_choose_le_pow (n r : ℕ) : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
  have h1 : n.choose r ≤ n.descFactorial r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  exact_mod_cast h1.trans (Nat.descFactorial_le_pow n r)

private lemma fiberRatio_mem_stdSimplexSet_fin {m n : ℕ} (c : Fin n → Fin m) (hn : 0 < n) :
    (fun i : Fin m ↦ (#(univ.filter (c · = i)) : ℝ) / (n : ℝ)) ∈ stdSimplexSet m := by
  refine mem_stdSimplexSet_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  simp_rw [div_eq_mul_inv, ← sum_mul, ← div_eq_mul_inv]
  have hcard : ∑ i : Fin m, #(univ.filter (c · = i)) = n := by
    rw [← card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ ↦ mem_univ _),
      card_univ, Fintype.card_fin]
  have hcast : (∑ i : Fin m, (#(univ.filter (c · = i)) : ℝ)) = (n : ℝ) := by
    exact_mod_cast hcard
  rw [hcast, div_self (by positivity)]

private lemma isConstruction_of_large_of_isFree_nonSubconstructionFamily {r m M n : ℕ}
    (hr : 2 ≤ r) {P : UniformPattern r m} (hP : P.IsMinimal)
    {η₀ α₀ η_pd ε : ℝ} (hα₀ : 0 < α₀) (hε : 0 < ε)
    (hcoord : ∀ x ∈ stdSimplexSet m,
      P.lagrangian - η₀ ≤ P.lagrangianPoly x → ∀ i : Fin m, α₀ ≤ x i)
    (hpd_le : ∀ x ∈ stdSimplexSet m, P.lagrangian - η_pd ≤ P.lagrangianPoly x →
      ∀ j : Fin m, P.partialDeriv j x ≤
        P.lagrangian + ((r - 1).factorial : ℝ) *
          (((α₀ / 8) ^ (r - 1) /
            ((3 * (m * (m * (r - 1) + 1)) ^ (r - 1) * (r + m * (r - 1)) : ℕ) : ℝ)) / 4))
    (hε₁ : ε ≤ ((α₀ / 8) ^ (r - 1) /
        ((3 * (m * (m * (r - 1) + 1)) ^ (r - 1) * (r + m * (r - 1)) : ℕ) : ℝ)) ^ 2 /
      (16 * (r : ℝ)))
    (hε₂ : ε ≤ min η₀ η_pd / (4 * (r.factorial : ℝ)))
    (hε₃ : ε ≤ (α₀ / 8) ^ r / (6 * ((m * (m * (r - 1) + 1) : ℕ) : ℝ) ^ r))
    (hM_RB : (r + m * (r - 1)) + m * (m * (r - 1) + 1) ≤ M)
    (hn_coll : 8 * (3 * (((m * (m * (r - 1) + 1) : ℕ) : ℝ) ^ 2) + 1) / α₀ ≤ (n : ℝ))
    (hn_R₀ : 2 * ((r + m * (r - 1) : ℕ) : ℝ) / α₀ ≤ (n : ℝ))
    (hn_γ : 8 / ((α₀ / 8) ^ (r - 1) /
        ((3 * (m * (m * (r - 1) + 1)) ^ (r - 1) * (r + m * (r - 1)) : ℕ) : ℝ)) ≤ (n : ℝ))
    (hlim_lo : P.lagrangian - min (min η₀ η_pd / 2)
        (((r - 1).factorial : ℝ) * (((α₀ / 8) ^ (r - 1) /
          ((3 * (m * (m * (r - 1) + 1)) ^ (r - 1) * (r + m * (r - 1)) : ℕ) : ℝ)) / 8)) ≤
      (r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r)
    {H : UniformHypergraph r (Fin n)}
    (hHfree : H.IsFree (P.nonSubconstructionFamily M))
    (hHcard : #H.edges = UniformHypergraph.turanNumber r (P.nonSubconstructionFamily M) n)
    (hex_edit : ∃ c₀ : Fin n → Fin m, (H.editDist (P.blowup c₀) : ℝ) ≤ 2 * ε * (n.choose r : ℝ)) :
    P.IsConstruction H := by
  classical
  have hm : 0 < m := (isMinimal_iff.mp hP).1
  have hr1 : 1 ≤ r := by omega
  set B : ℕ := m * (r - 1) + 1
  set R₀ : ℕ := r + m * (r - 1)
  set C_link : ℕ := 3 * (m * B) ^ (r - 1) * R₀
  have hB_pos : 0 < B := by omega
  have hR₀_pos : 0 < R₀ := by omega
  have hC_link_pos : (0 : ℝ) < (C_link : ℝ) := by exact_mod_cast (show 0 < C_link by positivity)
  set γ : ℝ := (α₀ / 8) ^ (r - 1) / (C_link : ℝ)
  have hγ_pos : 0 < γ := by positivity
  set η₁ : ℝ := min η₀ η_pd
  have hn0_ge : (8 / α₀) ≤ (n : ℝ) := by
    have h1 : (8 / α₀) ≤ 8 * (3 * (((m * B : ℕ) : ℝ) ^ 2) + 1) / α₀ := by
      refine div_le_div_of_nonneg_right ?_ hα₀.le
      have hnn : (0 : ℝ) ≤ ((m * B : ℕ) : ℝ) ^ 2 := sq_nonneg _
      linarith
    exact h1.trans hn_coll
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) hn0_ge
  have hn_pos : 0 < n := by exact_mod_cast hn0
  obtain ⟨c₀, hc₀_edit⟩ := hex_edit
  let imgEdit := (univ : Finset (Fin n → Fin m)).image fun c ↦ H.editDist (P.blowup c)
  have himg_ne : imgEdit.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ c₀)⟩
  obtain ⟨cStar, _, hcStar_eq⟩ := mem_image.mp (min'_mem imgEdit himg_ne)
  have hcStar_min : ∀ c : Fin n → Fin m,
      H.editDist (P.blowup cStar) ≤ H.editDist (P.blowup c) :=
    fun c ↦ hcStar_eq.trans_le (min'_le imgEdit _ (mem_image_of_mem _ (mem_univ c)))
  have hedit_pow : (H.editDist (P.blowup cStar) : ℝ) ≤ 2 * ε * (n : ℝ) ^ r :=
    calc (H.editDist (P.blowup cStar) : ℝ)
        ≤ (H.editDist (P.blowup c₀) : ℝ) := by exact_mod_cast hcStar_min c₀
      _ ≤ 2 * ε * (n.choose r : ℝ) := hc₀_edit
      _ ≤ 2 * ε * (n : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (cast_choose_le_pow n r) (by positivity)
  have hmax_le_H : P.maxEdges n ≤ #H.edges :=
    hHcard ▸ maxEdges_le_turanNumber_nonSubconstructionFamily hm P M n
  let xStar : Fin m → ℝ := fun i ↦ (#(univ.filter (cStar · = i)) : ℝ) / (n : ℝ)
  have hxStar : xStar ∈ stdSimplexSet m := fiberRatio_mem_stdSimplexSet_fin cStar hn_pos
  have hpoly_ge : P.lagrangian - η₁ ≤ P.lagrangianPoly xStar := by
    have hH_le_blow : #H.edges ≤ #(P.blowup cStar).edges + H.editDist (P.blowup cStar) := by
      rw [UniformHypergraph.editDist_def]
      refine (card_le_card fun e he ↦ ?_).trans (card_union_le _ _)
      by_cases heB : e ∈ (P.blowup cStar).edges
      · exact mem_union_left _ heB
      · exact mem_union_right _ (mem_symmDiff.mpr (Or.inl ⟨he, heB⟩))
    have hblow_real : (P.maxEdges n : ℝ) - 2 * ε * (n : ℝ) ^ r ≤ (#(P.blowup cStar).edges : ℝ) := by
      have hcast : (P.maxEdges n : ℝ) ≤
          (#(P.blowup cStar).edges : ℝ) + (H.editDist (P.blowup cStar) : ℝ) := by
        exact_mod_cast hmax_le_H.trans hH_le_blow
      linarith
    have hfac_blow := P.factorial_mul_card_edges_blowup_le cStar (by simpa using hn_pos)
    rw [Fintype.card_fin] at hfac_blow
    have hdiv : (r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r -
        2 * (r.factorial : ℝ) * ε ≤ P.lagrangianPoly xStar := by
      have h1 : (r.factorial : ℝ) * ((P.maxEdges n : ℝ) - 2 * ε * (n : ℝ) ^ r) ≤
          (n : ℝ) ^ r * P.lagrangianPoly xStar :=
        (mul_le_mul_of_nonneg_left hblow_real (by positivity)).trans hfac_blow
      have hnp0 : (n : ℝ) ^ r ≠ 0 := by positivity
      calc ((r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r - 2 * (r.factorial : ℝ) * ε)
          = ((r.factorial : ℝ) * ((P.maxEdges n : ℝ) - 2 * ε * (n : ℝ) ^ r)) / (n : ℝ) ^ r := by
            field_simp [hnp0]
        _ ≤ P.lagrangianPoly xStar := (div_le_iff₀ (by positivity)).mpr
            (by simpa [mul_comm] using h1)
    have hrfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have h2ε : 2 * (r.factorial : ℝ) * ε ≤ η₁ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hε₂
        (show (0 : ℝ) ≤ 2 * (r.factorial : ℝ) by positivity)
      have hrf0 : (r.factorial : ℝ) ≠ 0 := hrfac_pos.ne'
      calc 2 * (r.factorial : ℝ) * ε
          ≤ 2 * (r.factorial : ℝ) * (η₁ / (4 * (r.factorial : ℝ))) := hmul
        _ = η₁ / 2 := by field_simp [hrf0]; ring
    have hlim1 : P.lagrangian - η₁ / 2 ≤ (r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r :=
      (sub_le_sub_left (min_le_left _ _) _).trans hlim_lo
    linarith
  have hcoord_cStar : ∀ i : Fin m, α₀ ≤ xStar i :=
    hcoord xStar hxStar ((sub_le_sub_left (min_le_left _ _) _).trans hpoly_ge)
  have hpd_cStar : ∀ j : Fin m, P.partialDeriv j xStar ≤
      P.lagrangian + ((r - 1).factorial : ℝ) * (γ / 4) :=
    hpd_le xStar hxStar ((sub_le_sub_left (min_le_right _ _) _).trans hpoly_ge)
  let L : ℕ := ⌊(α₀ / 4) * (n : ℝ)⌋₊
  have h_coll_mul : 3 * (((m * B : ℕ) : ℝ) ^ 2) + 1 ≤ (α₀ / 8) * (n : ℝ) := by
    have h1 := (div_le_iff₀ hα₀).mp hn_coll
    linarith
  have h_one_le : (1 : ℝ) ≤ (α₀ / 8) * (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ ((m * B : ℕ) : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hL_real_lo : (α₀ / 8) * (n : ℝ) ≤ (L : ℝ) := by
    have hfl := Nat.sub_one_lt_floor ((α₀ / 4) * (n : ℝ))
    linarith
  have hL_pos : 1 ≤ L := by exact_mod_cast h_one_le.trans hL_real_lo
  have hcoll : 3 * (m * B) ^ 2 < L := by
    have hcr : ((3 * (m * B) ^ 2 + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast at h_coll_mul ⊢; linarith
    exact_mod_cast hcr
  have hfiber : ∀ i : Fin m, L + R₀ ≤ #(univ.filter (cStar · = i)) := fun i ↦ by
    have hL_hi : (L : ℝ) ≤ (α₀ / 4) * (n : ℝ) := Nat.floor_le (by positivity)
    have hR₀_hi : (R₀ : ℝ) ≤ (α₀ / 2) * (n : ℝ) := by
      have h1 := (div_le_iff₀ hα₀).mp hn_R₀
      linarith
    have hfib_lo : α₀ * (n : ℝ) ≤ (#(univ.filter (cStar · = i)) : ℝ) :=
      (le_div_iff₀ hn0).mp (hcoord_cStar i)
    have hsum_le : ((L + R₀ : ℕ) : ℝ) ≤ (#(univ.filter (cStar · = i)) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hsum_le
  have hbase : 3 * (m * B) ^ r * #((P.blowup cStar).edges \ H.edges) ≤ L ^ r := by
    have hmiss_le : #((P.blowup cStar).edges \ H.edges) ≤ H.editDist (P.blowup cStar) := by
      rw [UniformHypergraph.editDist_def]
      exact card_le_card fun e he ↦
        mem_symmDiff.mpr (Or.inr ⟨(mem_sdiff.mp he).1, (mem_sdiff.mp he).2⟩)
    have hmiss_real : (#((P.blowup cStar).edges \ H.edges) : ℝ) ≤ 2 * ε * (n : ℝ) ^ r :=
      (by exact_mod_cast hmiss_le : (#((P.blowup cStar).edges \ H.edges) : ℝ) ≤ _).trans hedit_pow
    have hmBr_pos : (0 : ℝ) < ((m * B : ℕ) : ℝ) ^ r := by
      exact_mod_cast Nat.pow_pos (Nat.mul_pos hm hB_pos)
    have h6ε : 6 * (((m * B : ℕ) : ℝ) ^ r) * ε ≤ (α₀ / 8) ^ r := by
      have hmul := mul_le_mul_of_nonneg_left hε₃
        (show (0 : ℝ) ≤ 6 * (((m * B : ℕ) : ℝ) ^ r) by positivity)
      have hne0 : (((m * B : ℕ) : ℝ) ^ r) ≠ 0 := hmBr_pos.ne'
      calc 6 * (((m * B : ℕ) : ℝ) ^ r) * ε
          ≤ 6 * (((m * B : ℕ) : ℝ) ^ r) * ((α₀ / 8) ^ r / (6 * (((m * B : ℕ) : ℝ) ^ r))) := hmul
        _ = (α₀ / 8) ^ r := by field_simp [hne0]
    have hreal_base : ((3 * (m * B) ^ r * #((P.blowup cStar).edges \ H.edges) : ℕ) : ℝ) ≤
        ((L ^ r : ℕ) : ℝ) := by
      calc ((3 * (m * B) ^ r * #((P.blowup cStar).edges \ H.edges) : ℕ) : ℝ)
          = 3 * (((m * B : ℕ) : ℝ) ^ r) *
              (#((P.blowup cStar).edges \ H.edges) : ℝ) := by push_cast; ring
        _ ≤ 3 * (((m * B : ℕ) : ℝ) ^ r) * (2 * ε * (n : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hmiss_real (by positivity)
        _ = (6 * (((m * B : ℕ) : ℝ) ^ r) * ε) * (n : ℝ) ^ r := by ring
        _ ≤ (α₀ / 8) ^ r * (n : ℝ) ^ r := mul_le_mul_of_nonneg_right h6ε (by positivity)
        _ = ((α₀ / 8) * (n : ℝ)) ^ r := (mul_pow _ _ _).symm
        _ ≤ (L : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hL_real_lo r
        _ = ((L ^ r : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hreal_base
  let S_good := goodVertices P H cStar L
  have hgood_of_le : ∀ u : Fin n,
      (P.localDefect H cStar u : ℝ) ≤ γ * (n : ℝ) ^ (r - 1) → u ∈ S_good := fun u hle ↦ by
    refine mem_filter.mpr ⟨mem_univ u, ?_⟩
    have hreal : ((C_link * P.localDefect H cStar u : ℕ) : ℝ) ≤ ((L ^ (r - 1) : ℕ) : ℝ) := by
      have hc0 : (C_link : ℝ) ≠ 0 := hC_link_pos.ne'
      calc ((C_link * P.localDefect H cStar u : ℕ) : ℝ)
          = (C_link : ℝ) * (P.localDefect H cStar u : ℝ) := by push_cast; rfl
        _ ≤ (C_link : ℝ) * (γ * (n : ℝ) ^ (r - 1)) :=
            mul_le_mul_of_nonneg_left hle hC_link_pos.le
        _ = (α₀ / 8) ^ (r - 1) * (n : ℝ) ^ (r - 1) := by dsimp only [γ]; field_simp [hc0]
        _ = ((α₀ / 8) * (n : ℝ)) ^ (r - 1) := (mul_pow _ _ _).symm
        _ ≤ (L : ℝ) ^ (r - 1) := pow_le_pow_left₀ (by positivity) hL_real_lo (r - 1)
        _ = ((L ^ (r - 1) : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hreal
  have hbad_card : (#(univ \ S_good) : ℝ) ≤ (γ / 8) * (n : ℝ) := by
    have hpow_r : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ, mul_comm]
    have hmarkov : (#(univ \ S_good) : ℝ) * (γ * (n : ℝ) ^ (r - 1)) ≤
        (2 * (r : ℝ) * ε * (n : ℝ)) * (n : ℝ) ^ (r - 1) :=
      calc (#(univ \ S_good) : ℝ) * (γ * (n : ℝ) ^ (r - 1))
          = ∑ _u ∈ univ \ S_good, γ * (n : ℝ) ^ (r - 1) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ univ \ S_good, (P.localDefect H cStar u : ℝ) := sum_le_sum fun u hu ↦ by
            by_contra hlt; push Not at hlt
            exact (mem_sdiff.mp hu).2 (hgood_of_le u hlt.le)
        _ ≤ ∑ u : Fin n, (P.localDefect H cStar u : ℝ) :=
            sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = (r : ℝ) * (H.editDist (P.blowup cStar) : ℝ) := by
            exact_mod_cast P.sum_localDefect_eq_mul_editDist H cStar
        _ ≤ (r : ℝ) * (2 * ε * (n : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hedit_pow (by positivity)
        _ = (2 * (r : ℝ) * ε * (n : ℝ)) * (n : ℝ) ^ (r - 1) := by rw [hpow_r]; ring
    have hstep1 : (#(univ \ S_good) : ℝ) * γ ≤ 2 * (r : ℝ) * ε * (n : ℝ) :=
      le_of_mul_le_mul_right (by simpa [mul_assoc] using hmarkov) (by positivity)
    have hstep2 : 2 * (r : ℝ) * ε * (n : ℝ) ≤ ((γ / 8) * (n : ℝ)) * γ := by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hε₁ (show (0 : ℝ) ≤ 2 * (r : ℝ) by positivity)) hn0.le
      calc 2 * (r : ℝ) * ε * (n : ℝ)
          ≤ 2 * (r : ℝ) * (γ ^ 2 / (16 * (r : ℝ))) * (n : ℝ) := hmul
        _ = ((γ / 8) * (n : ℝ)) * γ := by field_simp [hr0]; ring
    exact le_of_mul_le_mul_right (hstep1.trans hstep2) hγ_pos
  have hall_good : ∀ v₀ : Fin n, v₀ ∈ S_good := fun v₀ ↦ by
    obtain ⟨j₀, hj₀_stray⟩ :=
      exists_update_stray_incident_le hr hP hHfree cStar hM_RB hL_pos hfiber hcoll hbase v₀
    have hpow_rm1 : (n : ℝ) * (n : ℝ) ^ (r - 2) = (n : ℝ) ^ (r - 1) := by
      have hr2 : r - 1 = (r - 2) + 1 := by omega
      rw [hr2, pow_succ, mul_comm]
    have hpiece1 : 2 * (#((H.edges \
        (P.blowup (Function.update cStar v₀ j₀)).edges).filter (v₀ ∈ ·)) : ℝ) ≤
        (γ / 4) * (n : ℝ) ^ (r - 1) := by
      have hcast : (#((H.edges \
          (P.blowup (Function.update cStar v₀ j₀)).edges).filter (v₀ ∈ ·)) : ℝ) ≤
          (#(univ \ S_good) : ℝ) * (n : ℝ) ^ (r - 2) := by exact_mod_cast hj₀_stray
      calc 2 * (#((H.edges \
            (P.blowup (Function.update cStar v₀ j₀)).edges).filter (v₀ ∈ ·)) : ℝ)
          ≤ 2 * ((#(univ \ S_good) : ℝ) * (n : ℝ) ^ (r - 2)) :=
            mul_le_mul_of_nonneg_left hcast (by positivity)
        _ ≤ 2 * (((γ / 8) * (n : ℝ)) * (n : ℝ) ^ (r - 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hbad_card (by positivity)) (by positivity)
        _ = (γ / 4) * ((n : ℝ) * (n : ℝ) ^ (r - 2)) := by ring
        _ = (γ / 4) * (n : ℝ) ^ (r - 1) := by rw [hpow_rm1]
    have hrmfac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (r - 1)
    have hpiece2 : ((P.blowup (Function.update cStar v₀ j₀)).degree v₀ : ℝ) ≤
        (P.lagrangian / ((r - 1).factorial : ℝ) + γ / 4) * (n : ℝ) ^ (r - 1) := by
      have h1 := P.factorial_mul_degree_blowup_update_le cStar v₀ j₀
      have h2 := mul_le_mul_of_nonneg_left (hpd_cStar j₀)
        (show (0 : ℝ) ≤ (n : ℝ) ^ (r - 1) by positivity)
      have h3 := h1.trans h2
      have hrm0 : ((r - 1).factorial : ℝ) ≠ 0 := hrmfac_pos.ne'
      have h4 : ((r - 1).factorial : ℝ) *
          ((P.lagrangian / ((r - 1).factorial : ℝ) + γ / 4) * (n : ℝ) ^ (r - 1)) =
          (n : ℝ) ^ (r - 1) * (P.lagrangian + ((r - 1).factorial : ℝ) * (γ / 4)) := by
        field_simp [hrm0]
      exact le_of_mul_le_mul_left (h3.trans_eq h4.symm) hrmfac_pos
    have hpiece3 : (P.lagrangian / ((r - 1).factorial : ℝ) - γ / 4) * (n : ℝ) ^ (r - 1) ≤
        (H.degree v₀ : ℝ) := by
      have hclon : (r : ℝ) * (#H.edges : ℝ) ≤
          (n : ℝ) * (H.degree v₀ : ℝ) + (n : ℝ) ^ (r - 1) := by
        exact_mod_cast sum_degree_le_mul_degree_add_pow hr hm hHfree hHcard v₀
      have hfac_eq : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
        have hnat : r.factorial = r * (r - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hr1, Nat.factorial_succ, Nat.sub_add_cancel hr1]
        exact_mod_cast hnat
      have hlim2 : P.lagrangian - ((r - 1).factorial : ℝ) * (γ / 8) ≤
          (r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r :=
        (sub_le_sub_left (min_le_right _ _) _).trans hlim_lo
      have hpow_r : (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ (r - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ, mul_comm]
      have h1_le_γn : (1 : ℝ) ≤ (γ / 8) * (n : ℝ) := by
        have h1 := (div_le_iff₀ hγ_pos).mp hn_γ
        linarith
      have hmul_lo : (P.lagrangian - ((r - 1).factorial : ℝ) * (γ / 8)) *
          ((n : ℝ) * (n : ℝ) ^ (r - 1)) ≤
          ((r - 1).factorial : ℝ) * (n : ℝ) * (H.degree v₀ : ℝ) +
            ((r - 1).factorial : ℝ) * (γ / 8) * ((n : ℝ) * (n : ℝ) ^ (r - 1)) := by
        calc (P.lagrangian - ((r - 1).factorial : ℝ) * (γ / 8)) * ((n : ℝ) * (n : ℝ) ^ (r - 1))
            = (P.lagrangian - ((r - 1).factorial : ℝ) * (γ / 8)) * (n : ℝ) ^ r := by rw [hpow_r]
          _ ≤ (r.factorial : ℝ) * (P.maxEdges n : ℝ) :=
              (le_div_iff₀ (by positivity)).mp hlim2
          _ ≤ (r.factorial : ℝ) * (#H.edges : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hmax_le_H) (by positivity)
          _ = ((r - 1).factorial : ℝ) * ((r : ℝ) * (#H.edges : ℝ)) := by rw [hfac_eq]; ring
          _ ≤ ((r - 1).factorial : ℝ) * ((n : ℝ) * (H.degree v₀ : ℝ) + (n : ℝ) ^ (r - 1)) :=
              mul_le_mul_of_nonneg_left hclon (by positivity)
          _ = ((r - 1).factorial : ℝ) * (n : ℝ) * (H.degree v₀ : ℝ) +
              ((r - 1).factorial : ℝ) * (1 * (n : ℝ) ^ (r - 1)) := by ring
          _ ≤ ((r - 1).factorial : ℝ) * (n : ℝ) * (H.degree v₀ : ℝ) +
              ((r - 1).factorial : ℝ) * (((γ / 8) * (n : ℝ)) * (n : ℝ) ^ (r - 1)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1_le_γn (pow_nonneg hn0.le _)) hrmfac_pos.le)
          _ = ((r - 1).factorial : ℝ) * (n : ℝ) * (H.degree v₀ : ℝ) +
              ((r - 1).factorial : ℝ) * (γ / 8) * ((n : ℝ) * (n : ℝ) ^ (r - 1)) := by ring
      have hrm0 : ((r - 1).factorial : ℝ) ≠ 0 := hrmfac_pos.ne'
      have hmul_deg : (((r - 1).factorial : ℝ) * (n : ℝ)) *
          ((P.lagrangian / ((r - 1).factorial : ℝ) - γ / 4) * (n : ℝ) ^ (r - 1)) ≤
          (((r - 1).factorial : ℝ) * (n : ℝ)) * (H.degree v₀ : ℝ) := by
        have hlhs : (((r - 1).factorial : ℝ) * (n : ℝ)) *
            ((P.lagrangian / ((r - 1).factorial : ℝ) - γ / 4) * (n : ℝ) ^ (r - 1)) =
            (P.lagrangian - ((r - 1).factorial : ℝ) * (γ / 8)) * ((n : ℝ) * (n : ℝ) ^ (r - 1)) -
              ((r - 1).factorial : ℝ) * (γ / 8) * ((n : ℝ) * (n : ℝ) ^ (r - 1)) := by
          field_simp [hrm0]; ring
        linarith
      exact le_of_mul_le_mul_left hmul_deg (by positivity)
    have hident : (P.localDefect H cStar v₀ : ℝ) + (H.degree v₀ : ℝ) ≤
        2 * (#((H.edges \
          (P.blowup (Function.update cStar v₀ j₀)).edges).filter (v₀ ∈ ·)) : ℝ) +
        ((P.blowup (Function.update cStar v₀ j₀)).degree v₀ : ℝ) := by
      exact_mod_cast P.localDefect_add_degree_le_of_editDist_le H cStar v₀ j₀ (hcStar_min _)
    have hnp_nn : (0 : ℝ) ≤ (n : ℝ) ^ (r - 1) := by positivity
    have hdef_le_γ : (P.localDefect H cStar v₀ : ℝ) ≤ γ * (n : ℝ) ^ (r - 1) := by nlinarith
    exact hgood_of_le v₀ hdef_le_γ
  have hsub_blow : H.edges ⊆ (P.blowup cStar).edges := fun e he ↦
    mem_blowup_of_subset_goodVertices hr1 hP hHfree cStar hM_RB hL_pos hfiber hcoll hbase he
      (fun u _ ↦ hall_good u)
  have hblow_le_H : #(P.blowup cStar).edges ≤ #H.edges := by
    rw [hHcard]
    exact UniformHypergraph.card_edges_le_turanNumber
      (P.isFree_blowup_nonSubconstructionFamily M n cStar)
  exact isConstruction_iff.mpr ⟨cStar,
    UniformHypergraph.ext (eq_of_subset_of_card_le hsub_blow hblow_le_H)⟩

/-- **Pikhurko's Minimal Pattern Theorem (2014)**: for every uniformity `r ≥ 2` and every minimal
`r`-uniform pattern `P` on `m` parts, there exists a finite forbidden family `ℱ` of finite
`r`-uniform hypergraphs such that every `P`-blowup is `ℱ`-free, `turanDensity r ℱ = P.lagrangian`,
and every maximum `ℱ`-free `r`-uniform hypergraph on `Fin n` is a `P`-construction. -/
theorem pikhurko_minimal_pattern_turan {r m : ℕ} (hr : 2 ≤ r)
    (P : UniformPattern r m) (hP : P.IsMinimal) :
    ∃ ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s)),
      ℱ.Finite ∧
      (∀ (n : ℕ) (c : Fin n → Fin m), (P.blowup c).IsFree ℱ) ∧
      UniformHypergraph.turanDensity r ℱ = P.lagrangian ∧
      ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
        H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber r ℱ n → P.IsConstruction H := by
  classical
  have hm : 0 < m := (isMinimal_iff.mp hP).1
  by_cases hm1 : m = 1
  · subst hm1
    exact pikhurko_minimal_pattern_base_one hr P hP
  have hr1 : 1 ≤ r := by omega
  let B : ℕ := m * (r - 1) + 1
  let R₀ : ℕ := r + m * (r - 1)
  have hB_pos : 0 < B := by omega
  have hR₀_pos : 0 < R₀ := by omega
  have hmB_pos : 0 < m * B := Nat.mul_pos hm hB_pos
  obtain ⟨η₀, hη₀, α₀, hα₀, hcoord⟩ := hP.exists_coord_lower_bound
  let C_link : ℕ := 3 * (m * B) ^ (r - 1) * R₀
  have hC_link_pos : (0 : ℝ) < (C_link : ℝ) := by exact_mod_cast (show 0 < C_link by positivity)
  let γ : ℝ := (α₀ / 8) ^ (r - 1) / (C_link : ℝ)
  have hγ_pos : 0 < γ := by positivity
  have hrfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hrmfac_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (r - 1)
  obtain ⟨η_pd, hη_pd, hpd_le⟩ := P.exists_partialDeriv_le_add_of_lagrangianPoly_ge hr1
    (show 0 < ((r - 1).factorial : ℝ) * (γ / 4) by positivity)
  let η₁ : ℝ := min η₀ η_pd
  have hη₁_pos : 0 < η₁ := lt_min hη₀ hη_pd
  let ε₁ : ℝ := γ ^ 2 / (16 * (r : ℝ))
  let ε₂ : ℝ := η₁ / (4 * (r.factorial : ℝ))
  let ε₃ : ℝ := (α₀ / 8) ^ r / (6 * (((m * B : ℕ) : ℝ) ^ r))
  let ε : ℝ := min ε₁ (min ε₂ ε₃)
  have hmB_r_pos : (0 : ℝ) < ((m * B : ℕ) : ℝ) := by exact_mod_cast hmB_pos
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨M_rem, _, hrem⟩ :=
    P.exists_editDist_blowup_le_of_isFree_nonSubconstructionFamily hr hm hε_pos
  let η_lim : ℝ := min (η₁ / 2) (((r - 1).factorial : ℝ) * (γ / 8))
  have hη_lim_pos : 0 < η_lim := lt_min (by positivity) (by positivity)
  obtain ⟨N_lim, hN_lim⟩ :=
    Metric.tendsto_atTop.mp P.tendsto_factorial_mul_maxEdges_div_pow η_lim hη_lim_pos
  let B_real : ℝ :=
    max (8 * (3 * (((m * B : ℕ) : ℝ) ^ 2) + 1) / α₀)
      (max (2 * (R₀ : ℝ) / α₀) (8 / γ))
  let N_arch : ℕ := ⌈B_real⌉₊ + 1
  let M : ℕ := max (max (R₀ + m * B) M_rem) (max N_lim N_arch)
  let ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s)) := P.nonSubconstructionFamily M
  have hfree_all : ∀ (n : ℕ) (c : Fin n → Fin m), (P.blowup c).IsFree ℱ :=
    P.isFree_blowup_nonSubconstructionFamily M
  have hextr : ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      H.IsFree ℱ → #H.edges = UniformHypergraph.turanNumber r ℱ n → P.IsConstruction H := by
    intro n H hHfree hHcard
    by_cases hnM : n ≤ M
    · exact isConstruction_of_le_of_isFree_nonSubconstructionFamily hnM hHfree hHcard
    push Not at hnM
    have hM_RB : R₀ + m * B ≤ M := (le_max_left _ _).trans (le_max_left _ _)
    have hM_rem : M_rem ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have hn_rem : M_rem ≤ n := hM_rem.trans hnM.le
    have hn_lim : N_lim ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnM.le
    have hn_arch : N_arch ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hnM.le
    have hB_le_n : B_real ≤ (n : ℝ) :=
      (Nat.le_ceil B_real).trans
        ((by exact_mod_cast Nat.le_succ ⌈B_real⌉₊ : (⌈B_real⌉₊ : ℝ) ≤ (N_arch : ℝ)).trans
          (by exact_mod_cast hn_arch))
    have hdist_lim := hN_lim n hn_lim
    rw [Real.dist_eq, abs_lt] at hdist_lim
    have hlim_lo : P.lagrangian - η_lim ≤
        (r.factorial : ℝ) * (P.maxEdges n : ℝ) / (n : ℝ) ^ r := by linarith [hdist_lim.1]
    exact isConstruction_of_large_of_isFree_nonSubconstructionFamily hr hP hα₀ hε_pos
      hcoord hpd_le (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))
      hM_RB ((le_max_left _ _).trans hB_le_n)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hB_le_n)
      (((le_max_right _ _).trans (le_max_right _ _)).trans hB_le_n)
      hlim_lo hHfree hHcard (hrem hM_rem hn_rem H hHfree hHcard)
  exact ⟨ℱ, P.finite_nonSubconstructionFamily M, hfree_all,
    turanDensity_eq_lagrangian_of_isFree_blowup hm hfree_all hextr, hextr⟩

end PikhurkoMinimalPattern

/-! ### 4. Explicit `Finset` and Turán-Spectrum Corollaries -/

section PikhurkoCorollaries

/-- Explicit `Finset` forbidden-family realization of any minimal `r`-uniform pattern (`2 ≤ r`),
matching Turán density with `P.lagrangian` and characterizing all extremal `ℱ`-free hypergraphs
as `P`-constructions. -/
theorem IsMinimal.exists_finset_turanDensity_eq_lagrangian {r m : ℕ} {P : UniformPattern r m}
    (hP : P.IsMinimal) (hr : 2 ≤ r) :
    ∃ ℱ : Finset (Σ s : ℕ, UniformHypergraph r (Fin s)),
      UniformHypergraph.turanDensity r (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) =
        P.lagrangian ∧
      ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
        H.IsFree (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) →
          #H.edges =
            UniformHypergraph.turanNumber r (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) n →
          P.IsConstruction H := by
  obtain ⟨ℱ, hfin, _, hdens, hextr⟩ := pikhurko_minimal_pattern_turan hr P hP
  refine ⟨hfin.toFinset, by simpa using hdens, fun n H hfree hmax ↦ ?_⟩
  exact hextr n H (by simpa using hfree) (by simpa using hmax)

/-- Full explicit `Finset` realization of a minimal `r`-uniform pattern (`2 ≤ r`), including
`ℱ`-freeness of all `P`-blowups and exact equality `turanNumber r ℱ n = P.maxEdges n` for every
`n : ℕ`. -/
theorem IsMinimal.exists_finset_turanNumber_eq_maxEdges {r m : ℕ} {P : UniformPattern r m}
    (hP : P.IsMinimal) (hr : 2 ≤ r) :
    ∃ ℱ : Finset (Σ s : ℕ, UniformHypergraph r (Fin s)),
      (∀ (n : ℕ) (c : Fin n → Fin m),
        (P.blowup c).IsFree (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s)))) ∧
      (∀ n : ℕ,
        UniformHypergraph.turanNumber r (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) n =
          P.maxEdges n) ∧
      UniformHypergraph.turanDensity r (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) =
        P.lagrangian ∧
      ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
        H.IsFree (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) →
          #H.edges =
            UniformHypergraph.turanNumber r (ℱ : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) n →
          P.IsConstruction H := by
  obtain ⟨ℱ, hfin, hfree, hdens, hextr⟩ := pikhurko_minimal_pattern_turan hr P hP
  have hm : 0 < m := (isMinimal_iff.mp hP).1
  have hfree' : ∀ (n : ℕ) (c : Fin n → Fin m),
      (P.blowup c).IsFree (hfin.toFinset : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) :=
    fun n c ↦ by simpa using hfree n c
  have hextr' : ∀ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      H.IsFree (hfin.toFinset : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) →
        #H.edges = UniformHypergraph.turanNumber r
          (hfin.toFinset : Set (Σ s : ℕ, UniformHypergraph r (Fin s))) n →
        P.IsConstruction H :=
    fun n H hH hcard ↦ hextr n H (by simpa using hH) (by simpa using hcard)
  exact ⟨hfin.toFinset, hfree',
    turanNumber_eq_maxEdges_of_isFree_blowup hm hfree' hextr',
    by simpa using hdens, hextr'⟩

/-- Every minimal `r`-uniform pattern (`2 ≤ r`) has Lagrangian in `finTuranDensities r`. -/
theorem IsMinimal.lagrangian_mem_finTuranDensities {r m : ℕ} {P : UniformPattern r m}
    (hP : P.IsMinimal) (hr : 2 ≤ r) :
    P.lagrangian ∈ UniformHypergraph.finTuranDensities r := by
  obtain ⟨ℱ, hfin, _, hdens, _⟩ := pikhurko_minimal_pattern_turan hr P hP
  exact ⟨ℱ, hfin, hdens⟩

end PikhurkoCorollaries

end TauCeti.UniformPattern
