module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.Combinatorics.SimpleGraph.Mycielskian
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
public import Mathlib.RingTheory.Nullstellensatz

import PaperLib.FieldTheory.IsAlgClosed.AxGrothendieck
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Countable.Small
import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.ModelTheory.Algebra.Field.CharP
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Rado's Selection Lemma, Infinite Hall's Theorem, Mal'cev's Local Theorems, and Lefschetz Transfer

This module develops four interconnected compactness and transfer principles in combinatorics,
group theory, graph theory, and first-order model theory of fields under standard Lean axioms:

1. **Rado's selection lemma**: `radoSelectionLemma_finiteChoice_global`, together with an
   explicit Tychonoff product-compactness proof (`radoSelectionLemma_finiteChoice_tychonoff`), an
   ultrafilter compactness proof (`radoSelectionLemma_finiteChoice_ultrafilter`), a `Set.Finite`
   variant (`radoSelectionLemma_setFinite`), and a sharp counterexample showing that finiteness of
   the fiber sets cannot be dropped (`radoSelectionLemma_infinite_counterexample`).
2. **Marshall Hall's infinite marriage theorem**: `hallMarriage_infiniteLocallyFinite_rado`,
   derived directly from `radoSelectionLemma_finiteChoice_global` and finite Hall's theorem, with a
   `Set.Finite` variant (`hallMarriage_setFinite_rado`) and a sharpness counterexample when one
   fiber is infinite (`hallMarriage_infinite_counterexample`).
3. **Mal'cev's local theorems**: linear embeddability of groups in fixed degree `n`
   (`malcevLocalTheorem_groupLinearEmbed` across arbitrary field universes via `Subfield.closure`,
   `Countable.toSmall`, and `Filter.Product` ultraproducts, with characteristic-`0` and prime-`p`
   specializations plus a counterexample when the degree `n` is not fixed), left- and
   bi-orderability (`malcevLocalTheorem_groupOrderable`, `malcevLocalTheorem_groupBiOrderable`),
   de Bruijn–Erdős graph colorability (`deBruijnErdos_colorable_iff_finset`,
   `chromaticNumber_eq_iSup_finset`), Cayley graph local colorability
   (`malcevLocal_cayleyColorable_iff_fg`, `malcevLocal_cayleyColorable_iff_fg_sub`) and Mycielskian
   chromatic bounds (`chromaticNumber_mycielskian`).
4. **Robinson–Lefschetz transfer principle**: `lefschetzPrinciple_charZeroACF_transfer` as a
   five-way `List.TFAE` equivalence between truth in `ℂ`, `Theory.ACF 0`, all algebraically
   closed fields of characteristic `0`, all sufficiently large prime-characteristic theories
   `Theory.ACF p`, and infinitely many primes `p`, together with Ax–Grothendieck polynomial
   endomorphism transfer corollaries on `ℂ` and sharpness counterexamples for dropping
   algebraically closedness or cofiniteness of primes.

## Main definitions

- `radoCounterexampleFiber`, `radoCounterexampleChoice`, `hallCounterexampleFamily`.
- `existsSqAddOneEqZeroSentence`, `existsTwoMulEqOneSentence`.

## Main results

- `radoSelectionLemma_finiteChoice_global`, `radoSelectionLemma_finiteChoice_tychonoff`,
  `radoSelectionLemma_finiteChoice_ultrafilter`, `radoSelectionLemma_setFinite`,
  `radoSelectionLemma_infinite_counterexample`.
- `hallMarriage_infiniteLocallyFinite_rado`, `hallMarriage_setFinite_rado`,
  `hallMarriage_infinite_counterexample`.
- `malcevLocalTheorem_groupLinearEmbed`, `malcevLocalTheorem_groupLinearEmbed_sameUniv`,
  `malcevLocalTheorem_groupLinearEmbed_charZero`, `malcevLocalTheorem_groupLinearEmbed_charP`,
  `malcevLocalTheorem_groupLinearEmbed_unboundedDegree_counterexample`,
  `malcevLocalTheorem_groupOrderable`, `malcevLocalTheorem_groupBiOrderable`.
- `deBruijnErdos_colorable_iff_finset`, `chromaticNumber_eq_iSup_finset`,
  `malcevLocal_cayleyColorable_iff_fg`, `malcevLocal_cayleyColorable_iff_fg_sub`,
  `chromaticNumber_mycielskian`, `exists_countable_cliqueFree_three_not_colorable`.
- `lefschetzPrinciple_charZeroACF_transfer`, `axGrothendieck_zeroLocus_complex_via_lefschetz`,
  `axGrothendieck_complex_via_lefschetz`.

## References

- R. Rado, *Axiomatic Treatment of Rank in Infinite Sets*, Canad. J. Math. **1** (1949),
  DOI `10.4153/cjm-1949-031-1`.
- M. Hall, *Distinct representatives of subsets*, Bull. Amer. Math. Soc. **54** (1948),
  DOI `10.1090/s0002-9904-1948-09098-x`.
- B. A. F. Wehrfritz, *Infinite Linear Groups*, Springer-Verlag, Berlin, 1973,
  DOI `10.1007/978-3-642-87081-1`.
- N. G. de Bruijn and P. Erdős, *A Colour Problem for Infinite Graphs and a Problem in the
  Theory of Relations*, Indag. Math. (1951), DOI `10.1016/s1385-7258(51)50053-7`.
- J. Mycielski, *Sur le coloriage des graphes*, Colloq. Math. **3** (1955),
  DOI `10.4064/cm-3-2-161-162`.
- J. Ax, *The Elementary Theory of Finite Fields*, Ann. of Math. **88** (1968),
  DOI `10.2307/1970573`.
- W. Hodges, *Model Theory*, Cambridge University Press, 1993,
  DOI `10.1017/cbo9780511551574`.
- D. Marker, *Model Theory: An Introduction*, Springer-Verlag, New York, 2002,
  DOI `10.1007/b98860`.
-/

public section

namespace PaperLib.ModelTheory.AECHanfRadoSelection

/-! ### 1. Rado's Selection Lemma -/

section RadoSelection

/-- **Rado's selection lemma** for finite-valued set systems `F : α → Finset γ`: any family of
local choice functions `g s : s → γ` taking values in `F` admits a global selector `χ : α → γ`
with `χ a ∈ F a` everywhere that agrees on every finite subset `s` with some extension `g t`
(`s ⊆ t`). -/
theorem radoSelectionLemma_finiteChoice_global {α γ : Type*}
    (F : α → Finset γ) (g : (s : Finset α) → (x : s) → γ)
    (hg : ∀ (s : Finset α) (x : s), g s x ∈ F x) :
    ∃ χ : α → γ, (∀ a : α, χ a ∈ F a) ∧
      ∀ s : Finset α, ∃ (t : Finset α) (hst : s ⊆ t),
        ∀ x : s, χ x = g t (Set.inclusion hst x) := by
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun a ↦ { y : γ // y ∈ F a })
    fun s x ↦ ⟨g s x, hg s x⟩
  exact ⟨fun a ↦ (χ a).1, fun a ↦ (χ a).2, fun s ↦
    let ⟨t, hst, ht⟩ := hχ s; ⟨t, hst, fun x ↦ congrArg Subtype.val (ht x)⟩⟩

/-- Tychonoff product-space proof of Rado's selection lemma via `CompactSpace.iInter_nonempty` on
the compact product `Π a : α, { y : γ // y ∈ F a }` endowed with the discrete topology on each
finite fiber. -/
theorem radoSelectionLemma_finiteChoice_tychonoff {α γ : Type*}
    (F : α → Finset γ) (g : (s : Finset α) → (x : s) → γ)
    (hg : ∀ (s : Finset α) (x : s), g s x ∈ F x) :
    ∃ χ : α → γ, (∀ a : α, χ a ∈ F a) ∧
      ∀ s : Finset α, ∃ (t : Finset α) (hst : s ⊆ t),
        ∀ x : s, χ x = g t (Set.inclusion hst x) := by
  classical
  let topFib : ∀ a : α, TopologicalSpace { y : γ // y ∈ F a } := fun _ ↦ ⊥; let _ := topFib
  have hDisc (a : α) : @DiscreteTopology { y : γ // y ∈ F a } (topFib a) := ⟨rfl⟩
  have _ (a : α) : @CompactSpace { y : γ // y ∈ F a } (topFib a) :=
    let _ : Finite { y : γ // y ∈ F a } := (F a).finite_toSet; Finite.compactSpace
  let K (s : Finset α) : Set ((a : α) → { y : γ // y ∈ F a }) :=
    { χ | ∃ (t : Finset α) (hst : s ⊆ t), ∀ x : s, (χ x).1 = g t (Set.inclusion hst x) }
  have hClosed (s : Finset α) : IsClosed (K s) := by
    let allowed : Set ((x : s) → { y : γ // y ∈ F x }) :=
      { φ | ∃ (t : Finset α) (hst : s ⊆ t), ∀ x : s, (φ x).1 = g t (Set.inclusion hst x) }
    have hOpen : IsOpen allowedᶜ := isOpen_iff_forall_mem_open.mpr fun φ hφ ↦ ⟨{φ},
      Set.singleton_subset_iff.mpr hφ, by
        rw [show ({φ} : Set _) = Set.pi Set.univ fun x : s ↦ {φ x} by ext ψ; simp [funext_iff]]
        exact isOpen_set_pi Set.finite_univ fun x _ ↦
          let _ := hDisc x; isOpen_discrete _, Set.mem_singleton φ⟩
    simpa [K, allowed, isOpen_compl_iff] using hOpen.preimage
      (continuous_pi fun x ↦ @continuous_apply α (fun a ↦ { y : γ // y ∈ F a }) topFib x.1)
  have hFip (𝒜 : Finset (Finset α)) : (⋂ s ∈ 𝒜, K s).Nonempty :=
    let T := 𝒜.sup id
    ⟨fun a ↦ if ha : a ∈ T then ⟨g T ⟨a, ha⟩, hg T ⟨a, ha⟩⟩ else
        ⟨g {a} ⟨a, by simp⟩, hg {a} ⟨a, by simp⟩⟩,
      Set.mem_iInter₂.mpr fun s hs ↦ ⟨T, Finset.le_sup (f := id) hs, fun x ↦ by
        have hxT : x.1 ∈ T := Finset.le_sup (f := id) hs x.2; simp [hxT, Set.inclusion]⟩⟩
  obtain ⟨χ, hχ⟩ := CompactSpace.iInter_nonempty hClosed hFip
  exact ⟨fun a ↦ (χ a).1, fun a ↦ (χ a).2, fun s ↦ Set.mem_iInter.mp hχ s⟩

/-- Ultrafilter compactness proof of Rado's selection lemma via an ultrafilter
`Ultrafilter.of (Filter.atTop : Filter (Finset α))` extending the cofinal filter on finite
subsets of `α`. -/
theorem radoSelectionLemma_finiteChoice_ultrafilter {α γ : Type*}
    (F : α → Finset γ) (g : (s : Finset α) → (x : s) → γ)
    (hg : ∀ (s : Finset α) (x : s), g s x ∈ F x) :
    ∃ χ : α → γ, (∀ a : α, χ a ∈ F a) ∧
      ∀ s : Finset α, ∃ (t : Finset α) (hst : s ⊆ t),
        ∀ x : s, χ x = g t (Set.inclusion hst x) := by
  classical
  let u := Ultrafilter.of (Filter.atTop : Filter (Finset α))
  have hu : (u : Filter (Finset α)) ≤ Filter.atTop := Ultrafilter.of_le _
  have hChoice (a : α) : ∃ y : { y : γ // y ∈ F a },
      ∀ᶠ t : Finset α in (u : Filter (Finset α)), ∃ ha : a ∈ t, g t ⟨a, ha⟩ = y.1 := by
    have _ : Finite { y : γ // y ∈ F a } := (F a).finite_toSet
    refine Ultrafilter.eventually_exists_iff.mp ?_
    filter_upwards [hu (Filter.eventually_atTop.mpr ⟨{a},
      fun _ ht ↦ ht (Finset.mem_singleton_self a)⟩)] with t ha
    exact ⟨⟨g t ⟨a, ha⟩, hg t ⟨a, ha⟩⟩, ha, rfl⟩
  refine ⟨fun a ↦ (hChoice a).choose.1, fun a ↦ (hChoice a).choose.2, fun s ↦ ?_⟩
  have hSub : ∀ᶠ t : Finset α in (u : Filter (Finset α)), s ⊆ t :=
    hu (Filter.eventually_atTop.mpr ⟨s, fun _ ht ↦ ht⟩)
  obtain ⟨t, hst, ht⟩ := (hSub.and
    (Filter.eventually_all.mpr fun x : s ↦ (hChoice x.1).choose_spec)).exists
  exact ⟨t, hst, fun x ↦ by obtain ⟨_, hgx⟩ := ht x; simpa [Set.inclusion] using hgx.symm⟩

/-- `Set.Finite` variant of Rado's selection lemma for arbitrary finite-valued set systems
`F : α → Set γ`. -/
theorem radoSelectionLemma_setFinite {α γ : Type*}
    (F : α → Set γ) (hfin : ∀ a : α, (F a).Finite) (g : (s : Finset α) → (x : s) → γ)
    (hg : ∀ (s : Finset α) (x : s), g s x ∈ F x) :
    ∃ χ : α → γ, (∀ a : α, χ a ∈ F a) ∧
      ∀ s : Finset α, ∃ (t : Finset α) (hst : s ⊆ t),
        ∀ x : s, χ x = g t (Set.inclusion hst x) :=
  let ⟨χ, hχF, hχg⟩ := radoSelectionLemma_finiteChoice_global (fun a ↦ (hfin a).toFinset) g
    fun s x ↦ (hfin x.1).mem_toFinset.mpr (hg s x)
  ⟨χ, fun a ↦ (hfin a).mem_toFinset.mp (hχF a), hχg⟩

/-- Sharpness counterexample for Rado's selection lemma: when the fiber `F n = Set.univ : Set ℕ`
is infinite, the local choice function `g s x = s.sup id + 1` admits no global selector agreeing on
some finite extension of every finite subset. -/
theorem radoSelectionLemma_infinite_counterexample :
    let F : ℕ → Set ℕ := fun _ ↦ Set.univ
    let g : (s : Finset ℕ) → (x : s) → ℕ := fun s _ ↦ s.sup id + 1
    (∀ (s : Finset ℕ) (x : s), g s x ∈ F x) ∧
      ¬ ∃ χ : ℕ → ℕ, (∀ n : ℕ, χ n ∈ F n) ∧
        ∀ s : Finset ℕ, ∃ (t : Finset ℕ) (hst : s ⊆ t),
          ∀ x : s, χ x = g t (Set.inclusion hst x) := by
  refine ⟨fun _ _ ↦ Set.mem_univ _, ?_⟩; rintro ⟨χ, -, hχ⟩
  obtain ⟨t, hst, ht⟩ := hχ ({0, χ 0} : Finset ℕ)
  have h0 : χ 0 = t.sup id + 1 := ht ⟨0, by simp⟩
  have hle : χ 0 ≤ t.sup id := Finset.le_sup (f := id) (hst (by simp)); omega

end RadoSelection

/-! ### 2. Marshall Hall's Infinite Marriage Theorem -/

section InfiniteHall

/-- **Marshall Hall's infinite marriage theorem** for locally finite families `t : ι → Finset α`,
derived directly from `radoSelectionLemma_finiteChoice_global` and finite Hall's theorem. -/
theorem hallMarriage_infiniteLocallyFinite_rado {ι α : Type*} [DecidableEq α]
    (t : ι → Finset α) :
    (∀ s : Finset ι, s.card ≤ (s.biUnion t).card) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ i : ι, f i ∈ t i := by
  refine ⟨fun ht ↦ ?_, fun ⟨f, hfI, hfM⟩ s ↦
    (Finset.card_image_of_injective s hfI).symm.trans_le <| Finset.card_le_card fun a ha ↦
      let ⟨i, hi, he⟩ := Finset.mem_image.mp ha; Finset.mem_biUnion.mpr ⟨i, hi, he ▸ hfM i⟩⟩
  classical
  have hLocal (s : Finset ι) : ∃ g : s → α, Function.Injective g ∧ ∀ x : s, g x ∈ t x.1 :=
    HallMarriageTheorem.hall_hard_inductive (t := fun x : s ↦ t x.1) fun s' ↦ by
      rw [← Finset.card_image_of_injective s' Subtype.val_injective, ← show
        (s'.image Subtype.val).biUnion t = s'.biUnion (fun x : s ↦ t x.1) by ext a; simp]
      exact ht (s'.image Subtype.val)
  obtain ⟨χ, hχM, hχE⟩ := radoSelectionLemma_finiteChoice_global t (fun s ↦ (hLocal s).choose)
    fun s x ↦ (hLocal s).choose_spec.2 x
  exact ⟨χ, fun i j hij ↦ let ⟨r, _, hr⟩ := hχE ({i, j} : Finset ι)
    congrArg Subtype.val ((hLocal r).choose_spec.1
      ((hr ⟨i, by simp⟩).symm.trans (hij.trans (hr ⟨j, by simp⟩)))), hχM⟩

/-- `Set.Finite` formulation of Marshall Hall's infinite marriage theorem using `ENat.card`. -/
theorem hallMarriage_setFinite_rado {ι α : Type*}
    (t : ι → Set α) (hfin : ∀ i : ι, (t i).Finite) :
    (∀ s : Finset ι, (s.card : ℕ∞) ≤ ENat.card ↥(⋃ i ∈ s, t i)) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ i : ι, f i ∈ t i := by
  classical
  let t' : ι → Finset α := fun i ↦ (hfin i).toFinset
  have hMem (i a) : a ∈ t' i ↔ a ∈ t i := (hfin i).mem_toFinset
  have hUnion (s : Finset ι) : (s.biUnion t' : Set α) = ⋃ i ∈ s, t i := by ext a; simp [hMem]
  have hCond : (∀ s : Finset ι, (s.card : ℕ∞) ≤ ENat.card ↥(⋃ i ∈ s, t i)) ↔
      (∀ s : Finset ι, s.card ≤ (s.biUnion t').card) := ⟨fun h s ↦ by
    have hs := h s; rw [ENat.card_coe_set_eq, ← hUnion s, Set.encard_coe_eq_coe_finsetCard] at hs
    exact Nat.cast_le.mp hs, fun h s ↦ by
    have hs := Nat.cast_le (α := ℕ∞).mpr (h s)
    rwa [ENat.card_coe_set_eq, ← hUnion s, Set.encard_coe_eq_coe_finsetCard]⟩
  rw [hCond, hallMarriage_infiniteLocallyFinite_rado t']; simp [hMem]

/-- Sharpness counterexample for Marshall Hall's infinite marriage theorem: when `t 0 = Set.univ`
is infinite and `t (n + 1) = {n}`, every finite subfamily satisfies both the Hall cardinality
condition and local injectivity, yet no global system of distinct representatives exists. -/
theorem hallMarriage_infinite_counterexample :
    let t : ℕ → Set ℕ := fun n ↦ match n with | 0 => Set.univ | k + 1 => {k}
    (∀ s : Finset ℕ, (s.card : ℕ∞) ≤ ENat.card ↥(⋃ i ∈ s, t i)) ∧
      (∀ s : Finset ℕ, ∃ f : s → ℕ, Function.Injective f ∧ ∀ x : s, f x ∈ t x.1) ∧
      ¬ ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i : ℕ, f i ∈ t i := by
  intro t
  have hLocal (s : Finset ℕ) : ∃ f : s → ℕ, Function.Injective f ∧ ∀ x : s, f x ∈ t x.1 :=
    ⟨fun x ↦ match x.1 with | 0 => s.sup id + 1 | k + 1 => k, fun ⟨nx, hx⟩ ⟨ny, hy⟩ hxy ↦ by
      cases nx <;> cases ny <;> try rfl
      · exact absurd hxy (by have := Finset.le_sup (f := id) hy; dsimp at *; omega)
      · exact absurd hxy (by have := Finset.le_sup (f := id) hx; dsimp at *; omega)
      · exact Subtype.ext (congrArg Nat.succ hxy),
    fun ⟨nx, _⟩ ↦ by cases nx with | zero => exact Set.mem_univ _ | succ k => simp [t]⟩
  refine ⟨fun s ↦ ?_, hLocal, fun ⟨f, hfI, hfM⟩ ↦
    Nat.succ_ne_zero (f 0) (hfI (Set.mem_singleton_iff.mp (hfM (f 0 + 1))))⟩
  obtain ⟨f, hfI, hfM⟩ := hLocal s
  rw [ENat.card_coe_set_eq]; simpa [Set.encard_coe_eq_coe_finsetCard] using
    Function.Embedding.encard_le ⟨fun x ↦ ⟨f ⟨x.1, x.2⟩, Set.mem_biUnion x.2 (hfM ⟨x.1, x.2⟩)⟩,
      fun _ _ hxy ↦ Subtype.ext (congrArg Subtype.val (hfI (congrArg Subtype.val hxy)))⟩

end InfiniteHall

/-! ### 3. Mal'cev's Local Theorems (Linearity, Orderability, Colorability) -/

section MalcevLinearity

private theorem countable_subfield_closure {K : Type*} [Field K] {s : Set K}
    (hs : s.Countable) : (Subfield.closure s : Set K).Countable := by
  let S : ℕ → Set K := Nat.rec (s ∪ {0, 1}) fun _ A ↦ A ∪ (Neg.neg '' A) ∪ (Inv.inv '' A) ∪
    ((fun p : K × K ↦ p.1 + p.2) '' (A ×ˢ A)) ∪ ((fun p : K × K ↦ p.1 * p.2) '' (A ×ˢ A))
  have hCount : ∀ n : ℕ, (S n).Countable := Nat.rec (hs.union (by simp)) fun _ ih ↦
    ((((ih.union (ih.image _)).union (ih.image _)).union
      ((ih.prod ih).image _)).union ((ih.prod ih).image _))
  have hMono : Monotone S :=
    monotone_nat_of_le_succ fun _ _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx)))
  let T : Subfield K :=
    { carrier := ⋃ n : ℕ, S n
      zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩
      one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩
      neg_mem' := fun {x} hx ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hn, rfl⟩)))⟩
      inv_mem' := fun {x} hx ↦ let ⟨n, hn⟩ := Set.mem_iUnion.mp hx
        Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inl (Or.inr ⟨x, hn, rfl⟩))⟩
      add_mem' := fun {x y} hx hy ↦ let ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        let ⟨k, hk⟩ := Set.mem_iUnion.mp hy; Set.mem_iUnion.mpr ⟨max m k + 1, Or.inl (Or.inr
          ⟨(x, y), ⟨hMono (le_max_left m k) hm, hMono (le_max_right m k) hk⟩, rfl⟩)⟩
      mul_mem' := fun {x y} hx hy ↦ let ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        let ⟨k, hk⟩ := Set.mem_iUnion.mp hy; Set.mem_iUnion.mpr ⟨max m k + 1, Or.inr
          ⟨(x, y), ⟨hMono (le_max_left m k) hm, hMono (le_max_right m k) hk⟩, rfl⟩⟩ }
  exact (Set.countable_iUnion hCount).mono
    ((Subfield.closure_le (t := T)).mpr (Set.subset_union_left.trans (Set.subset_iUnion S 0)))

private theorem shrink_fg_linear_rep.{u, v, w} {G : Type u} [Group G] {H : Subgroup G}
    (hfg : H.FG) {n : ℕ} {E : Type v} [Field E]
    (φ : H →* Matrix.GeneralLinearGroup (Fin n) E) (hφ : Function.Injective φ) :
    ∃ (K : Type w) (_ : Field K) (ψ : H →* Matrix.GeneralLinearGroup (Fin n) K)
      (f : K →+* E), Function.Injective ψ ∧ Function.Injective f := by
  classical
  obtain ⟨S, hS, hSFin⟩ := (Subgroup.fg_iff H).mp hfg
  let subH (g : S) : H := ⟨g.1, hS ▸ Subgroup.subset_closure g.2⟩
  let gen : Set E :=
    { x : E | ∃ (g : S) (i j : Fin n), x = (φ (subH g)).1 i j ∨ x = (φ (subH g))⁻¹.1 i j }
  have _ : Countable S := hSFin.countable.to_subtype
  have hGenCount : gen.Countable := ((Set.countable_range fun p : S × Fin n × Fin n ↦
      (φ (subH p.1)).1 p.2.1 p.2.2).union (Set.countable_range fun p : S × Fin n × Fin n ↦
      (φ (subH p.1))⁻¹.1 p.2.1 p.2.2)).mono fun x ⟨g, i, j, h⟩ ↦
    h.elim (fun e ↦ Or.inl ⟨(g, i, j), e.symm⟩) (fun e ↦ Or.inr ⟨(g, i, j), e.symm⟩)
  let L : Subfield E := Subfield.closure gen
  have _ : Countable L := Set.countable_coe_iff.mpr (countable_subfield_closure hGenCount)
  have _ : Small.{w} L := Countable.toSmall L
  let e : Shrink.{w} L ≃ L := (equivShrink L).symm; let instF : Field (Shrink.{w} L) := e.field
  let _ : Field (Shrink.{w} L) := instF
  let eRing : Shrink.{w} L ≃+* L :=
    ⟨e, fun _ _ ↦ e.apply_symm_apply _, fun _ _ ↦ e.apply_symm_apply _⟩
  have hClosed (h : H) :
      (∀ i j : Fin n, (φ h).1 i j ∈ L) ∧ (∀ i j : Fin n, (φ h)⁻¹.1 i j ∈ L) := by
    let P : Subgroup G :=
      { carrier := { g : G | ∃ hg : g ∈ H,
          (∀ i j, (φ ⟨g, hg⟩).1 i j ∈ L) ∧ (∀ i j, (φ ⟨g, hg⟩)⁻¹.1 i j ∈ L) }
        one_mem' := ⟨H.one_mem, by
          have hid (i j : Fin n) : (1 : Matrix (Fin n) (Fin n) E) i j ∈ L := by
            simp only [Matrix.one_apply]; split_ifs <;> simp [L.zero_mem, L.one_mem]
          simp only [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one, inv_one, Units.val_one]
          exact ⟨hid, hid⟩⟩
        mul_mem' := fun {a b} ⟨haH, ha⟩ ⟨hbH, hb⟩ ↦ ⟨H.mul_mem haH hbH, by
          simp only [show (⟨a * b, H.mul_mem haH hbH⟩ : H) = ⟨a, haH⟩ * ⟨b, hbH⟩ from rfl,
            map_mul, mul_inv_rev, Units.val_mul, Matrix.mul_apply]
          exact ⟨fun i j ↦ L.sum_mem fun k _ ↦ L.mul_mem (ha.1 i k) (hb.1 k j),
            fun i j ↦ L.sum_mem fun k _ ↦ L.mul_mem (hb.2 i k) (ha.2 k j)⟩⟩
        inv_mem' := fun {a} ⟨haH, ha⟩ ↦ ⟨H.inv_mem haH, by
          simpa [show (⟨a⁻¹, H.inv_mem haH⟩ : H) = (⟨a, haH⟩ : H)⁻¹ from rfl] using And.symm ha⟩ }
    exact ((hS ▸ (Subgroup.closure_le P).mpr fun g hg ↦ ⟨hS ▸ Subgroup.subset_closure hg,
      fun i j ↦ Subfield.subset_closure ⟨⟨g, hg⟩, i, j, Or.inl rfl⟩,
      fun i j ↦ Subfield.subset_closure ⟨⟨g, hg⟩, i, j, Or.inr rfl⟩⟩) h.2).2
  let M (h : H) : Matrix (Fin n) (Fin n) L := fun i j ↦ ⟨(φ h).1 i j, (hClosed h).1 i j⟩
  let Mi (h : H) : Matrix (Fin n) (Fin n) L := fun i j ↦ ⟨(φ h)⁻¹.1 i j, (hClosed h).2 i j⟩
  have hOneCoe (i j : Fin n) :
      ((1 : Matrix (Fin n) (Fin n) L) i j : E) = (1 : Matrix (Fin n) (Fin n) E) i j := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hMulCoe (A B : Matrix (Fin n) (Fin n) L) (i j : Fin n) :
      ((A * B) i j : E) = ∑ k : Fin n, (A i k : E) * (B k j : E) := by
    change L.subtype ((A * B) i j) = ∑ k : Fin n, L.subtype (A i k) * L.subtype (B k j)
    rw [Matrix.mul_apply, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ map_mul _ _ _
  have hInvEq {A B : Matrix (Fin n) (Fin n) L} {X Y : Matrix.GeneralLinearGroup (Fin n) E}
      (hX : ∀ i j, (A i j : E) = X.1 i j) (hY : ∀ i j, (B i j : E) = Y.1 i j)
      (hXY : X * Y = 1) : A * B = 1 := Matrix.ext fun i j ↦ Subtype.ext <| by
    have hm := ((Matrix.GeneralLinearGroup.ext_iff _ _).mp hXY) i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_one, Matrix.mul_apply]
      at hm; rw [hMulCoe, hOneCoe]; simp_rw [hX, hY]; exact hm
  let ψL : H →* Matrix.GeneralLinearGroup (Fin n) L :=
    { toFun := fun h ↦ ⟨M h, Mi h, hInvEq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (mul_inv_cancel (φ h)),
        hInvEq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (inv_mul_cancel (φ h))⟩
      map_one' := Matrix.GeneralLinearGroup.ext fun i j ↦ Subtype.ext <| by
        have hm := ((Matrix.GeneralLinearGroup.ext_iff _ _).mp (map_one φ)) i j
        rw [Matrix.GeneralLinearGroup.coe_one] at hm; exact hm.trans (hOneCoe i j).symm
      map_mul' := fun a b ↦ Matrix.GeneralLinearGroup.ext fun i j ↦ Subtype.ext <| by
        have hm := ((Matrix.GeneralLinearGroup.ext_iff _ _).mp (map_mul φ a b)) i j
        rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply] at hm
        exact hm.trans (hMulCoe (M a) (M b) i j).symm }
  let ψ := (Matrix.GeneralLinearGroup.map eRing.symm.toRingHom).comp ψL
  exact ⟨Shrink.{w} L, instF, ψ, L.subtype.comp eRing.toRingHom,
    fun a b hab ↦ hφ <| Matrix.GeneralLinearGroup.ext fun i j ↦ congrArg Subtype.val <|
      eRing.symm.injective <| by simpa [ψ, Matrix.GeneralLinearGroup.map_apply] using
        ((Matrix.GeneralLinearGroup.ext_iff _ _).mp hab) i j,
    L.subtype_injective.comp eRing.injective⟩

private theorem ultraproduct_linearEmbed_of_finset.{u} {G : Type u} [Group G] (n : ℕ)
    (K : Finset G → Type) [∀ s, Field (K s)]
    (ψ : ∀ s : Finset G, Subgroup.closure (s : Set G) →* Matrix.GeneralLinearGroup (Fin n) (K s))
    (hψ : ∀ s : Finset G, Function.Injective (ψ s))
    (u : Ultrafilter (Finset G)) (hu : (u : Filter (Finset G)) ≤ Filter.atTop) :
    let _ : ∀ s, FirstOrder.Language.ring.Structure (K s) :=
      fun s ↦ (FirstOrder.Ring.compatibleRingOfRing (K s)).toStructure
    ∃ (_ : Field ((u : Filter (Finset G)).Product K))
      (Φ : G →* Matrix.GeneralLinearGroup (Fin n) ((u : Filter (Finset G)).Product K)),
      Function.Injective Φ ∧
      ((∀ s, CharZero (K s)) → CharZero ((u : Filter (Finset G)).Product K)) ∧
      (∀ p : ℕ, (∀ s, CharP (K s) p) → CharP ((u : Filter (Finset G)).Product K) p) := by
  classical
  let _ := fun s ↦ (FirstOrder.Ring.compatibleRingOfRing (K s)).toStructure
  let instComp := fun s ↦ FirstOrder.Ring.compatibleRingOfRing (K s); let _ := instComp
  have _ : FirstOrder.Language.Theory.Model ((u : Filter (Finset G)).Product K)
      FirstOrder.Language.Theory.field := by
    rw [FirstOrder.Language.Theory.model_iff]; intro φ hφ
    rw [FirstOrder.Language.Ultraproduct.sentence_realize]
    exact Filter.Eventually.of_forall fun s ↦
      (FirstOrder.Language.Theory.models_sentence_of_mem hφ).realize_sentence (K s)
  let instField := FirstOrder.Field.fieldOfModelField ((u : Filter (Finset G)).Product K)
  let _ := instField
  let instCompF :=
    FirstOrder.Field.compatibleRingOfModelField ((u : Filter (Finset G)).Product K)
  let _ := instCompF; let _ : Setoid ((s : Finset G) → K s) := (u : Filter _).productSetoid K
  let mkP : ((s : Finset G) → K s) → (u : Filter (Finset G)).Product K := Quotient.mk'
  have hCoeEq (f g : (s : Finset G) → K s) : mkP f = mkP g ↔ ∀ᶠ s in (u : Filter _), f s = g s :=
    Quotient.eq
  have hCoe0 (fn : FirstOrder.Language.ring.Functions 0) (v : ∀ s, K s)
      (hs : ∀ s, FirstOrder.Language.Structure.funMap (M := K s) fn (fun _ ↦ 0) = v s)
      {y : (u : Filter (Finset G)).Product K}
      (hy : FirstOrder.Language.Structure.funMap (M := (u : Filter _).Product K) fn
        (fun _ ↦ 0) = y) : mkP v = y := by
    have hc := FirstOrder.Language.Ultraproduct.funMap_cast (u := u) (M := K) fn
      (fun (_ : Fin 0) (s : Finset G) ↦ (0 : K s))
    change Quotient.mk' v = y; rw [← funext hs, ← hc, ← hy]; congr 2
  have hCoeZero : mkP (fun _ ↦ 0) = 0 :=
    hCoe0 _ _ (fun s ↦ (instComp s).funMap_zero _) (instCompF.funMap_zero _)
  have hCoeOne : mkP (fun _ ↦ 1) = 1 :=
    hCoe0 _ _ (fun s ↦ (instComp s).funMap_one _) (instCompF.funMap_one _)
  have hCoe2 (fn : FirstOrder.Language.ring.Functions 2) (opK : ∀ s, K s → K s → K s)
      (opP : (u : Filter _).Product K → (u : Filter _).Product K →
        (u : Filter (Finset G)).Product K)
      (hk : ∀ s v, FirstOrder.Language.Structure.funMap (M := K s) fn v = opK s (v 0) (v 1))
      (hpP : ∀ v, FirstOrder.Language.Structure.funMap (M := (u : Filter _).Product K) fn v =
        opP (v 0) (v 1)) (f g : (s : Finset G) → K s) :
      mkP (fun s ↦ opK s (f s) (g s)) = opP (mkP f) (mkP g) := by
    let v : Fin 2 → ∀ s, K s := ![f, g]
    have hc : FirstOrder.Language.Structure.funMap (M := (u : Filter (Finset G)).Product K) fn
        (fun i ↦ mkP (v i)) = mkP (fun s ↦ FirstOrder.Language.Structure.funMap (M := K s) fn
        fun i ↦ v i s) := FirstOrder.Language.Ultraproduct.funMap_cast (u := u) (M := K) fn v
    have hp : (fun s ↦ FirstOrder.Language.Structure.funMap (M := K s) fn fun i ↦ v i s) =
        fun s ↦ opK s (f s) (g s) := by ext s; simp [v, hk]
    have hv : (fun i : Fin 2 ↦ mkP (v i)) = ![mkP f, mkP g] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [← hp, ← hc, hv, hpP]; rfl
  have hCoeAdd := hCoe2 FirstOrder.Ring.addFunc (fun _ ↦ (· + ·)) (· + ·)
    (fun s _ ↦ (instComp s).funMap_add _) (fun _ ↦ instCompF.funMap_add _)
  have hCoeMul := hCoe2 FirstOrder.Ring.mulFunc (fun _ ↦ (· * ·)) (· * ·)
    (fun s _ ↦ (instComp s).funMap_mul _) (fun _ ↦ instCompF.funMap_mul _)
  have hCoeSum {ι : Type} (t : Finset ι) (f : ι → (s : Finset G) → K s) :
      mkP (fun s ↦ ∑ i ∈ t, f i s) = ∑ i ∈ t, mkP (f i) := by
    induction t using Finset.induction_on with
    | empty => simpa using hCoeZero
    | @insert _ _ ha ih => simp only [Finset.sum_insert ha]; rw [hCoeAdd, ih]
  let mkMat (A : ∀ s, Matrix (Fin n) (Fin n) (K s)) :
      Matrix (Fin n) (Fin n) ((u : Filter (Finset G)).Product K) := fun i j ↦ mkP fun s ↦ A s i j
  have hMatMulEq (A B C : ∀ s, Matrix (Fin n) (Fin n) (K s))
      (hEv : ∀ᶠ s in (u : Filter (Finset G)), A s * B s = C s) : mkMat A * mkMat B = mkMat C := by
    ext i j; rw [Matrix.mul_apply]; simp only [mkMat]
    rw [show (∑ k : Fin n, mkP (fun s ↦ A s i k) * mkP (fun s ↦ B s k j)) =
        mkP (fun s ↦ ∑ k : Fin n, A s i k * B s k j) by
      rw [hCoeSum]; exact Finset.sum_congr rfl fun k _ ↦ (hCoeMul _ _).symm, hCoeEq]
    filter_upwards [hEv] with s hs; simpa [Matrix.mul_apply] using congr_fun (congr_fun hs i) j
  have hMatOne : mkMat (fun s ↦ (1 : Matrix (Fin n) (Fin n) (K s))) = 1 := by
    ext i j; by_cases hij : i = j <;> simp only [mkMat, Matrix.one_apply, hij, ↓reduceIte]
    exacts [hCoeOne, hCoeZero]
  let loc (g : G) (s : Finset G) : Matrix.GeneralLinearGroup (Fin n) (K s) :=
    if hg : g ∈ s then ψ s ⟨g, Subgroup.subset_closure hg⟩ else 1
  let ΦFun (g : G) : Matrix.GeneralLinearGroup (Fin n) ((u : Filter (Finset G)).Product K) :=
    ⟨mkMat fun s ↦ (loc g s).val, mkMat fun s ↦ (loc g s)⁻¹.val,
      by rw [hMatMulEq _ _ _ (Filter.Eventually.of_forall fun s ↦ Units.mul_inv _), hMatOne],
      by rw [hMatMulEq _ _ _ (Filter.Eventually.of_forall fun s ↦ Units.inv_mul _), hMatOne]⟩
  refine ⟨instField, { toFun := ΦFun, map_one' := ?_, map_mul' := ?_ }, ?_, ?_, ?_⟩
  · exact Matrix.GeneralLinearGroup.ext fun i j ↦ by
      change mkP (fun s ↦ (loc 1 s).val i j) = (1 : Matrix _ _ _) i j
      rw [← hMatOne]; refine (hCoeEq _ _).mpr <| Filter.Eventually.of_forall fun s ↦ ?_
      by_cases h1 : (1 : G) ∈ s
      · simp [loc, h1, show (⟨1, Subgroup.subset_closure h1⟩ : Subgroup.closure (s : Set G)) = 1
          from rfl]
      · simp [loc, h1]
  · intro g h; exact Matrix.GeneralLinearGroup.ext fun i j ↦ by
      have hEv : ∀ᶠ s in (u : Filter (Finset G)), (loc g s).val * (loc h s).val =
          (loc (g * h) s).val := by
        filter_upwards [hu (Filter.eventually_atTop.mpr ⟨{g, h, g * h}, fun _ hs ↦ hs⟩)] with s hs
        simp only [loc, hs (by simp : g ∈ _), hs (by simp : h ∈ _),
          hs (by simp : g * h ∈ _), ↓reduceDIte]; rw [← Units.val_mul, ← map_mul (ψ s)]; rfl
      exact congr_fun (congr_fun (hMatMulEq _ _ _ hEv).symm i) j
  · intro g h hgh
    have hEvAll : ∀ᶠ s : Finset G in (u : Filter (Finset G)),
        ∀ i j : Fin n, (loc g s).val i j = (loc h s).val i j :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        (hCoeEq _ _).mp (((Matrix.GeneralLinearGroup.ext_iff _ _).mp hgh) i j)
    have hMem : ∀ᶠ s in (u : Filter (Finset G)), {g, h} ⊆ s :=
      hu (Filter.eventually_atTop.mpr ⟨{g, h}, fun _ hs ↦ hs⟩)
    obtain ⟨s, hsSub, hMat⟩ := (hMem.and hEvAll).exists
    have hEqLoc : loc g s = loc h s := Matrix.GeneralLinearGroup.ext hMat
    simp only [loc, hsSub (by simp : g ∈ _), hsSub (by simp : h ∈ _), ↓reduceDIte] at hEqLoc
    exact congrArg Subtype.val (hψ s hEqLoc)
  · intro instCZ; refine ⟨fun {m k} hmk ↦ ?_⟩
    have hLt {a b : ℕ} (hlt : a < b) (hab : (a : (u : Filter (Finset G)).Product K) = b) :
        False := by
      have hEq : (u : Filter (Finset G)).Product K ⊨ FirstOrder.Field.eqZero (b - a) :=
        (FirstOrder.Field.realize_eqZero (b - a) default).mpr
          (by rw [Nat.cast_sub hlt.le, hab, sub_self])
      rw [FirstOrder.Language.Ultraproduct.sentence_realize] at hEq
      obtain ⟨s, hs⟩ := hEq.exists
      exact ((instCZ s).cast_injective.ne (Nat.sub_ne_zero_of_lt hlt))
        (by simpa using (FirstOrder.Field.realize_eqZero (b - a) default).mp hs)
    rcases lt_trichotomy m k with h | h | h <;>
      [exact False.elim (hLt h hmk); exact h; exact False.elim (hLt h hmk.symm)]
  · intro p hp; refine ⟨fun m ↦ ?_⟩
    have hmEq : (m : (u : Filter (Finset G)).Product K) = 0 ↔
        (u : Filter (Finset G)).Product K ⊨ FirstOrder.Field.eqZero m :=
      (FirstOrder.Field.realize_eqZero m default).symm
    rw [hmEq, FirstOrder.Language.Ultraproduct.sentence_realize]
    exact (Filter.eventually_congr (Filter.Eventually.of_forall fun s ↦ by
      dsimp [FirstOrder.Language.Sentence.Realize]
      rw [FirstOrder.Field.realize_eqZero]; exact (hp s).cast_eq_zero_iff m)).trans
      Filter.eventually_const

private theorem malcev_linear_ultraproduct.{u, v} {G : Type u} [Group G] (n : ℕ)
    (Pv : ∀ (E : Type v) [Field E], Prop) (P0 : ∀ (K : Type) [Field K], Prop)
    (hShrink : ∀ {E : Type v} [Field E] {K : Type} [Field K] (f : K →+* E),
      Function.Injective f → Pv E → P0 K)
    (hLoc : ∀ H : Subgroup G, H.FG → ∃ (F : Type v) (_ : Field F) (_ : Pv F)
      (φ : H →* Matrix.GeneralLinearGroup (Fin n) F), Function.Injective φ) :
    ∃ (F : Type u) (_ : Field F) (Φ : G →* Matrix.GeneralLinearGroup (Fin n) F),
      Function.Injective Φ ∧
      ((∀ (K : Type) [Field K], P0 K → CharZero K) → CharZero F) ∧
      (∀ p : ℕ, (∀ (K : Type) [Field K], P0 K → CharP K p) → CharP F p) := by
  have hFG (s : Finset G) : (Subgroup.closure (s : Set G)).FG :=
    (Subgroup.fg_iff _).mpr ⟨(s : Set G), rfl, s.finite_toSet⟩
  have hShrunk (s : Finset G) : ∃ (K : Type) (_ : Field K) (_ : P0 K)
      (ψ : Subgroup.closure (s : Set G) →* Matrix.GeneralLinearGroup (Fin n) K),
      Function.Injective ψ := by
    obtain ⟨F, instF, hPv, φ, hφ⟩ := hLoc (Subgroup.closure (s : Set G)) (hFG s)
    let _ : Field F := instF
    obtain ⟨K, instK, ψ, f, hψ, hf⟩ := shrink_fg_linear_rep.{u, v, 0} (hFG s) φ hφ
    let _ : Field K := instK; exact ⟨K, instK, hShrink f hf hPv, ψ, hψ⟩
  let K := fun s ↦ (hShrunk s).choose
  let _ : ∀ s, Field (K s) := fun s ↦ (hShrunk s).choose_spec.choose
  let hPK := fun s ↦ (hShrunk s).choose_spec.choose_spec.choose
  obtain ⟨instF, Φ, hΦ, hCZ, hCP⟩ := ultraproduct_linearEmbed_of_finset.{u} n K
    (fun s ↦ (hShrunk s).choose_spec.choose_spec.choose_spec.choose)
    (fun s ↦ (hShrunk s).choose_spec.choose_spec.choose_spec.choose_spec)
    (Ultrafilter.of (Filter.atTop : Filter (Finset G))) (Ultrafilter.of_le _)
  exact ⟨_, instF, Φ, hΦ, fun h ↦ hCZ fun s ↦ h (K s) (hPK s),
    fun p h ↦ hCP p fun s ↦ h (K s) (hPK s)⟩

/-- **Mal'cev's local theorem for linear groups** across arbitrary field universes `u, v`: a
group `G : Type u` embeds into `Matrix.GeneralLinearGroup (Fin n) F` for some field `F : Type u`
if and only if every finitely generated subgroup `H ≤ G` embeds into
`Matrix.GeneralLinearGroup (Fin n) F_H` for some field `F_H : Type v`. -/
theorem malcevLocalTheorem_groupLinearEmbed.{u, v} (G : Type u) [Group G] (n : ℕ) :
    (∃ (F : Type u) (_ : Field F) (φ : G →* Matrix.GeneralLinearGroup (Fin n) F),
      Function.Injective φ) ↔
    (∀ H : Subgroup G, H.FG →
      ∃ (F : Type v) (_ : Field F) (φ : H →* Matrix.GeneralLinearGroup (Fin n) F),
        Function.Injective φ) := by
  refine ⟨fun ⟨F, instF, φ, hφ⟩ H hfg ↦ ?_, fun hLoc ↦ ?_⟩
  · let _ : Field F := instF
    obtain ⟨K, instK, ψ, -, hψ, -⟩ :=
      shrink_fg_linear_rep.{u, u, v} hfg (φ.comp H.subtype) (hφ.comp Subtype.val_injective)
    exact ⟨K, instK, ψ, hψ⟩
  · obtain ⟨F, instF, Φ, hΦ, -, -⟩ := malcev_linear_ultraproduct.{u, v} n
      (fun _ _ ↦ True) (fun _ _ ↦ True) (fun _ _ _ ↦ trivial)
      (fun H hfg ↦ let ⟨F, iF, φ, hφ⟩ := hLoc H hfg; ⟨F, iF, trivial, φ, hφ⟩)
    exact ⟨F, instF, Φ, hΦ⟩

/-- Same-universe specialization of `malcevLocalTheorem_groupLinearEmbed`. -/
theorem malcevLocalTheorem_groupLinearEmbed_sameUniv.{u} (G : Type u) [Group G] (n : ℕ) :
    (∃ (F : Type u) (_ : Field F) (φ : G →* Matrix.GeneralLinearGroup (Fin n) F),
      Function.Injective φ) ↔
    (∀ H : Subgroup G, H.FG →
      ∃ (F : Type u) (_ : Field F) (φ : H →* Matrix.GeneralLinearGroup (Fin n) F),
        Function.Injective φ) :=
  malcevLocalTheorem_groupLinearEmbed.{u, u} G n

/-- Characteristic-`0` specialization of Mal'cev's local theorem for linear groups. -/
theorem malcevLocalTheorem_groupLinearEmbed_charZero.{u, v} (G : Type u) [Group G] (n : ℕ) :
    (∃ (F : Type u) (_ : Field F) (_ : CharZero F)
        (φ : G →* Matrix.GeneralLinearGroup (Fin n) F), Function.Injective φ) ↔
    (∀ H : Subgroup G, H.FG →
      ∃ (F : Type v) (_ : Field F) (_ : CharZero F)
        (φ : H →* Matrix.GeneralLinearGroup (Fin n) F), Function.Injective φ) := by
  refine ⟨fun ⟨F, instF, instCZ, φ, hφ⟩ H hfg ↦ ?_, fun hLoc ↦ ?_⟩
  · let _ : Field F := instF; let _ : CharZero F := instCZ
    obtain ⟨K, instK, ψ, f, hψ, -⟩ :=
      shrink_fg_linear_rep.{u, u, v} hfg (φ.comp H.subtype) (hφ.comp Subtype.val_injective)
    let _ : Field K := instK; exact ⟨K, instK, RingHom.charZero f, ψ, hψ⟩
  · obtain ⟨F, instF, Φ, hΦ, hCZ, -⟩ := malcev_linear_ultraproduct.{u, v} n
      (fun E _ ↦ CharZero E) (fun K _ ↦ CharZero K) (fun f _ _ ↦ RingHom.charZero f) hLoc
    exact ⟨F, instF, hCZ (fun _ _ h ↦ h), Φ, hΦ⟩

/-- Characteristic-`p` specialization of Mal'cev's local theorem for linear groups (for any `p : ℕ`,
including prime characteristic `p` and `p = 0`). -/
theorem malcevLocalTheorem_groupLinearEmbed_charP.{u, v} (G : Type u) [Group G] (n p : ℕ) :
    (∃ (F : Type u) (_ : Field F) (_ : CharP F p)
        (φ : G →* Matrix.GeneralLinearGroup (Fin n) F), Function.Injective φ) ↔
    (∀ H : Subgroup G, H.FG →
      ∃ (F : Type v) (_ : Field F) (_ : CharP F p)
        (φ : H →* Matrix.GeneralLinearGroup (Fin n) F), Function.Injective φ) := by
  refine ⟨fun ⟨F, instF, instCP, φ, hφ⟩ H hfg ↦ ?_, fun hLoc ↦ ?_⟩
  · let _ : Field F := instF; let _ : CharP F p := instCP
    obtain ⟨K, instK, ψ, f, hψ, hf⟩ :=
      shrink_fg_linear_rep.{u, u, v} hfg (φ.comp H.subtype) (hφ.comp Subtype.val_injective)
    let _ : Field K := instK; exact ⟨K, instK, RingHom.charP f hf p, ψ, hψ⟩
  · obtain ⟨F, instF, Φ, hΦ, -, hCP⟩ := malcev_linear_ultraproduct.{u, v} n
      (fun E _ ↦ CharP E p) (fun K _ ↦ CharP K p) (fun f hf _ ↦ RingHom.charP f hf p) hLoc
    exact ⟨F, instF, hCP p (fun _ _ h ↦ h), Φ, hΦ⟩

private def matProd {R : Type*} [Monoid R] : ∀ {m : ℕ}, (Fin m → R) → R
  | 0, _ => 1
  | _ + 1, f => f 0 * matProd (fun i ↦ f i.succ)

private theorem matProd_one {R : Type*} [Monoid R] (m : ℕ) :
    matProd (fun _ : Fin m ↦ (1 : R)) = 1 := by
  induction m with | zero => rfl | succ _ ih => simp [matProd, ih]

private theorem matProd_eq_zero {R : Type*} [MonoidWithZero R] {m : ℕ} (f : Fin m → R) (i : Fin m)
    (hi : f i = 0) : matProd f = 0 := by
  induction m with | zero => exact Fin.elim0 i | succ _ ih =>
    cases i using Fin.cases with
    | zero => simp [matProd, hi] | succ j => simp [matProd, ih (fun r ↦ f r.succ) j hi]

private theorem matProd_comm {R : Type*} [Monoid R] {m : ℕ} (x : R) (f : Fin m → R)
    (hx : ∀ i, x * f i = f i * x) : x * matProd f = matProd f * x := by
  induction m with | zero => simp [matProd] | succ _ ih =>
    simp only [matProd]; rw [← mul_assoc, hx 0, mul_assoc, ih _ (fun i ↦ hx i.succ), ← mul_assoc]

private theorem matProd_mul_of_comm {R : Type*} [Monoid R] {m : ℕ} (f g : Fin m → R)
    (hcomm : ∀ i j, f i * g j = g j * f i) :
    matProd f * matProd g = matProd (fun i ↦ f i * g i) := by
  induction m with | zero => simp [matProd] | succ _ ih =>
    simp only [matProd]
    rw [mul_assoc (f 0), ← mul_assoc (matProd _), ← matProd_comm (g 0) (fun i ↦ f i.succ)
      (fun i ↦ (hcomm i.succ 0).symm), mul_assoc (g 0), ← mul_assoc (f 0),
      ih _ _ (fun i j ↦ hcomm i.succ j.succ)]

private theorem matProd_sum {R : Type*} [Semiring R] {m p : ℕ} (q : Fin m → Fin p → R) :
    matProd (fun i ↦ ∑ r : Fin p, q i r) = ∑ ε : Fin m → Fin p, matProd (fun i ↦ q i (ε i)) := by
  induction m with | zero => simp [matProd] | succ m ih =>
    let e : (Fin p × (Fin m → Fin p)) ≃ (Fin (m + 1) → Fin p) :=
      ⟨fun x ↦ Fin.cons x.1 x.2, fun ε ↦ (ε 0, fun i ↦ ε i.succ),
        fun ⟨_, _⟩ ↦ Prod.ext rfl rfl, fun ε ↦ funext (Fin.cases rfl fun _ ↦ rfl)⟩
    have hL : matProd (fun i : Fin (m + 1) ↦ ∑ r : Fin p, q i r) =
        ∑ x : Fin p × (Fin m → Fin p), q 0 x.1 * matProd fun i ↦ q i.succ (x.2 i) := by
      rw [matProd, ih (fun i ↦ q i.succ), Finset.sum_mul]; simp_rw [Finset.mul_sum]
      exact (Fintype.sum_prod_type' fun (r : Fin p) (ε : Fin m → Fin p) ↦
        q 0 r * matProd fun i ↦ q i.succ (ε i)).symm
    exact hL.trans (Fintype.sum_equiv e _ _ fun _ ↦ rfl)

private theorem monoidHom_coe_prod {n m : ℕ} {G : Type*} [CommGroup G] {E : Type*} [Field E]
    (φ : G →* Matrix.GeneralLinearGroup (Fin n) E) (g : Fin m → G) :
    (φ (∏ i : Fin m, g i) : Matrix (Fin n) (Fin n) E) =
      matProd (fun i ↦ (φ (g i) : Matrix (Fin n) (Fin n) E)) := by
  induction m with | zero => simp [matProd] | succ _ ih =>
    rw [Fin.prod_univ_succ, map_mul, Matrix.GeneralLinearGroup.coe_mul, ih, matProd]

private theorem matProd_pow_mul_Q {n p m : ℕ} {E : Type*} [Field E] (ζ₀ : E)
    (AA : Fin m → Matrix (Fin n) (Fin n) E) (qq : Fin m → Fin p → Matrix (Fin n) (Fin n) E)
    (hqc : ∀ i r j s, qq i r * qq j s = qq j s * qq i r)
    (hqo : ∀ i r s, qq i r * qq i s = if r = s then qq i r else 0)
    (hqr : ∀ i, AA i = ∑ r : Fin p, (ζ₀ ^ (r : ℕ)) • qq i r) (v ε : Fin m → Fin p) :
    matProd (fun i ↦ AA i ^ (v i : ℕ)) * matProd (fun i ↦ qq i (ε i)) =
      (ζ₀ ^ (∑ i : Fin m, (v i : ℕ) * (ε i : ℕ))) • matProd (fun i ↦ qq i (ε i)) := by
  induction m with | zero => simp [matProd] | succ m ih =>
    have hBase : AA 0 * qq 0 (ε 0) = (ζ₀ ^ (ε 0 : ℕ)) • qq 0 (ε 0) := by
      rw [hqr 0, Finset.sum_mul]; simp_rw [smul_mul_assoc, hqo 0]; simp
    have hPow (r : ℕ) : AA 0 ^ r * qq 0 (ε 0) = (ζ₀ ^ (r * (ε 0 : ℕ))) • qq 0 (ε 0) := by
      induction r with | zero => simp | succ _ ihr =>
        rw [pow_succ, mul_assoc, hBase, mul_smul_comm, ihr, smul_smul, ← pow_add,
          Nat.succ_mul, add_comm]
    have hqCommTail : matProd (fun i : Fin m ↦ AA i.succ ^ (v i.succ : ℕ)) * qq 0 (ε 0) =
        qq 0 (ε 0) * matProd (fun i : Fin m ↦ AA i.succ ^ (v i.succ : ℕ)) :=
      (matProd_comm _ _ fun i ↦ (Commute.pow_right (by
        rw [hqr i.succ]; exact Commute.sum_right _ _ _ fun s _ ↦ by
          rw [Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc, hqc 0 (ε 0) i.succ s]) _).eq).symm
    simp only [matProd, Fin.sum_univ_succ]
    rw [mul_assoc (AA 0 ^ (v 0 : ℕ)), ← mul_assoc (matProd _), hqCommTail, mul_assoc (qq 0 (ε 0)),
      ← mul_assoc (AA 0 ^ (v 0 : ℕ)), hPow (v 0 : ℕ), ih (fun i ↦ AA i.succ) (fun i ↦ qq i.succ)
        (fun i r j s ↦ hqc i.succ r j.succ s) (fun i r s ↦ hqo i.succ r s)
        (fun i ↦ hqr i.succ) (fun i ↦ v i.succ) (fun i ↦ ε i.succ),
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_add]

private theorem matrix_idempotent_pigeonhole {n p : ℕ} (hp : 2 ≤ p) {E : Type*} [Field E]
    (A : Fin (n * n + 1) → Matrix (Fin n) (Fin n) E)
    (q : Fin (n * n + 1) → Fin p → Matrix (Fin n) (Fin n) E) (ζ₀ : E) (hζ : ζ₀ ^ p = 1)
    (hcomm : ∀ i r j s, q i r * q j s = q j s * q i r) (hsum : ∀ i, ∑ r : Fin p, q i r = 1)
    (horth : ∀ i r s, q i r * q i s = if r = s then q i r else 0)
    (hrep : ∀ i, A i = ∑ r : Fin p, (ζ₀ ^ (r : ℕ)) • q i r) :
    ∃ v₁ v₂ : Fin (n * n + 1) → Fin p,
      v₁ ≠ v₂ ∧ matProd (fun i ↦ A i ^ (v₁ i : ℕ)) = matProd (fun i ↦ A i ^ (v₂ i : ℕ)) := by
  classical
  let k : ℕ := n * n + 1
  let Q (ε : Fin k → Fin p) : Matrix (Fin n) (Fin n) E := matProd fun i ↦ q i (ε i)
  have hQSum : ∑ ε : Fin k → Fin p, Q ε = 1 := by
    rw [← matProd_sum (R := Matrix (Fin n) (Fin n) E) q,
      show (fun i : Fin k ↦ ∑ r : Fin p, q i r) = fun _ ↦ 1 from funext hsum, matProd_one]
  have hQOrth (ε₁ ε₂ : Fin k → Fin p) : Q ε₁ * Q ε₂ = if ε₁ = ε₂ then Q ε₁ else 0 := by
    rw [show Q ε₁ * Q ε₂ = matProd (fun i ↦ q i (ε₁ i) * q i (ε₂ i)) from
      matProd_mul_of_comm _ _ (fun i j ↦ hcomm i (ε₁ i) j (ε₂ j))]
    by_cases hEq : ε₁ = ε₂
    · subst hEq; simp only [↓reduceIte, Q]
      congr 1; ext i; rw [horth, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · simp only [hEq, ↓reduceIte]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, ε₁ i₀ ≠ ε₂ i₀ := not_forall.mp (mt funext hEq)
      exact matProd_eq_zero _ i₀ (by rw [horth, ite_eq_right_iff.mpr fun h ↦ absurd h hi₀])
  let S : Finset (Fin k → Fin p) := Finset.univ.filter fun ε ↦ Q ε ≠ 0
  have hLinInd : LinearIndependent E (fun ε : S ↦ Q ε.1) := by
    rw [Fintype.linearIndependent_iff]; intro c hc ε₀
    have hMul : (∑ ε : S, c ε • Q ε.1) * Q ε₀.1 = 0 := by rw [hc, zero_mul]
    rw [Finset.sum_mul] at hMul
    have hTerm (ε : S) : (c ε • Q ε.1) * Q ε₀.1 = if ε = ε₀ then c ε₀ • Q ε₀.1 else 0 := by
      rw [smul_mul_assoc, hQOrth]; by_cases h : ε = ε₀
      · subst h; simp
      · simp [h, show ε.1 ≠ ε₀.1 from fun hv ↦ h (Subtype.ext hv)]
    simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hMul
    exact (smul_eq_zero.mp hMul).resolve_right (Finset.mem_filter.mp ε₀.2).2
  have hCardS : S.card ≤ n * n := by
    simpa [Fintype.card_coe, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self] using
      hLinInd.fintype_card_le_finrank
  have hExpand (v : Fin k → Fin p) : matProd (fun i ↦ A i ^ (v i : ℕ)) =
      ∑ ε ∈ S, (ζ₀ ^ ((∑ i : Fin k, (v i : ℕ) * (ε i : ℕ)) % p)) • Q ε := by
    have hAll : matProd (fun i ↦ A i ^ (v i : ℕ)) = ∑ ε : Fin k → Fin p,
        (ζ₀ ^ ((∑ i : Fin k, (v i : ℕ) * (ε i : ℕ)) % p)) • Q ε := by
      rw [← mul_one (matProd _), ← hQSum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [matProd_pow_mul_Q ζ₀ A q hcomm horth hrep v ε]
      conv_lhs => rw [← Nat.div_add_mod (∑ i : Fin k, (v i : ℕ) * (ε i : ℕ)) p,
        pow_add, pow_mul, hζ, one_pow, one_mul]
    rw [hAll]; symm; refine Finset.sum_subset (Finset.subset_univ S) fun ε _ hε ↦ ?_
    simp [not_not.mp fun hne ↦ hε (Finset.mem_filter.mpr ⟨Finset.mem_univ ε, hne⟩)]
  let sig (v : Fin k → Fin p) (ε : S) : Fin p :=
    ⟨(∑ i : Fin k, (v i : ℕ) * (ε.1 i : ℕ)) % p, Nat.mod_lt _ (lt_of_lt_of_le (by decide) hp)⟩
  obtain ⟨v₁, v₂, hne, hSig⟩ := Fintype.exists_ne_map_eq_of_card_lt sig (by
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_lt_pow_right hp (lt_of_le_of_lt hCardS (Nat.lt_succ_self (n * n))))
  refine ⟨v₁, v₂, hne, ?_⟩; rw [hExpand v₁, hExpand v₂]
  exact Finset.sum_congr rfl fun ε hε ↦
    congrArg (fun x : Fin p ↦ (ζ₀ ^ (x : ℕ)) • Q ε) (congr_fun hSig ⟨ε, hε⟩)

private theorem commute_quadPoly {n : ℕ} {E : Type*} [CommRing E] {A B : Matrix (Fin n) (Fin n) E}
    (hc : Commute A B) (a₀ a₁ a₂ b₀ b₁ b₂ : E) :
    Commute (a₀ • 1 + a₁ • A + a₂ • A ^ 2) (b₀ • 1 + b₁ • B + b₂ • B ^ 2) :=
  let hR (X : Matrix (Fin n) (Fin n) E) (hX : Commute X B) :
      Commute X (b₀ • 1 + b₁ • B + b₂ • B ^ 2) :=
    (((Commute.one_right X).smul_right b₀).add_right (hX.smul_right b₁)).add_right
      ((hX.pow_right 2).smul_right b₂)
  (((hR 1 (Commute.one_left _)).smul_left a₀).add_left ((hR A hc).smul_left a₁)).add_left
    ((hR (A ^ 2) (hc.pow_left 2)).smul_left a₂)

private theorem commute_pm_lin {n : ℕ} {E : Type*} [CommRing E] {A B : Matrix (Fin n) (Fin n) E}
    (hc : Commute A B) (c : E) :
    Commute (c • (1 + A)) (c • (1 + B)) ∧ Commute (c • (1 + A)) (c • (1 - B)) ∧
    Commute (c • (1 - A)) (c • (1 + B)) ∧ Commute (c • (1 - A)) (c • (1 - B)) :=
  have h1 (s₁ s₂ : E) : Commute (c • (1 + s₁ • A)) (c • (1 + s₂ • B)) :=
    (((Commute.one_left _).add_left (((Commute.one_right _).add_right
      (hc.smul_right s₂)).smul_left s₁)).smul_left c).smul_right c
  ⟨by simpa only [one_smul] using h1 1 1,
   by simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using h1 1 (-1),
   by simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using h1 (-1) 1,
   by simpa only [neg_one_smul, ← sub_eq_add_neg] using h1 (-1) (-1)⟩

private theorem zmod3_poly_mul {n : ℕ} {E : Type*} [CommRing E]
    (M : Matrix (Fin n) (Fin n) E) (hM : M ^ 3 = 1) (a₀ a₁ a₂ b₀ b₁ b₂ : E) :
    (a₀ • 1 + a₁ • M + a₂ • M ^ 2) * (b₀ • 1 + b₁ • M + b₂ • M ^ 2) =
      (a₀ * b₀ + a₁ * b₂ + a₂ * b₁) • 1 + (a₀ * b₁ + a₁ * b₀ + a₂ * b₂) • M +
        (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) • M ^ 2 := by
  have hM2 : M * M = M ^ 2 := (pow_two M).symm
  have hM12 : M * M ^ 2 = 1 := by rw [← pow_succ', hM]
  have hM21 : M ^ 2 * M = 1 := by rw [← pow_succ, hM]
  have hM22 : M ^ 2 * M ^ 2 = M := by
    rw [← pow_add, show (2 + 2 : ℕ) = 3 + 1 by rfl, pow_add, hM, one_mul, pow_one]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, hM2, hM12, hM21, hM22]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private theorem zmod3_idem_ortho {n : ℕ} {E : Type*} [CommRing E] (h2E : (2 : E) = 0)
    (ω : E) (hω2 : ω ^ 2 + ω + 1 = 0) (M : Matrix (Fin n) (Fin n) E) (hM : M ^ 3 = 1) :
    let q : Fin 3 → Matrix (Fin n) (Fin n) E := fun r ↦ match r with
      | 0 => (1 : E) • 1 + (1 : E) • M + (1 : E) • M ^ 2
      | 1 => (1 : E) • 1 + ω ^ 2 • M + ω • M ^ 2
      | 2 => (1 : E) • 1 + ω • M + ω ^ 2 • M ^ 2
    (∑ r : Fin 3, q r = 1) ∧ (∀ r s : Fin 3, q r * q s = if r = s then q r else 0) ∧
    (M = ∑ r : Fin 3, (ω ^ (r : ℕ)) • q r) := by
  intro q; have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
  have hcomb {a₀ a₁ a₂ b₀ b₁ b₂ : E} (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
      a₀ • (1 : Matrix (Fin n) (Fin n) E) + a₁ • M + a₂ • M ^ 2 =
        b₀ • 1 + b₁ • M + b₂ • M ^ 2 := by rw [h₀, h₁, h₂]
  have hzero {a₀ a₁ a₂ : E} (h₀ : a₀ = 0) (h₁ : a₁ = 0) (h₂ : a₂ = 0) :
      a₀ • (1 : Matrix (Fin n) (Fin n) E) + a₁ • M + a₂ • M ^ 2 = 0 := by
    rw [h₀, h₁, h₂, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]; simp only [q, one_smul]
    rw [show (1 + M + M ^ 2) + (1 + ω ^ 2 • M + ω • M ^ 2) + (1 + ω • M + ω ^ 2 • M ^ 2) =
        (3 : E) • 1 + (1 + ω ^ 2 + ω) • M + (1 + ω + ω ^ 2) • M ^ 2 by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    rw [show (3 : E) = 1 by linear_combination h2E, show (1 + ω ^ 2 + ω : E) = 0 by
      linear_combination hω2, show (1 + ω + ω ^ 2 : E) = 0 by linear_combination hω2]
    simp only [one_smul, zero_smul, add_zero]
  · intro r s; fin_cases r <;> fin_cases s <;> dsimp only
    all_goals try rw [ite_eq_right_iff.mpr fun hrs ↦ absurd hrs (by decide)]
    all_goals simp only [q, ↓reduceIte]; rw [zmod3_poly_mul M hM]
    · apply hcomb <;> linear_combination h2E
    · apply hzero <;> linear_combination hω2
    · apply hzero <;> linear_combination hω2
    · apply hzero <;> linear_combination hω2
    · apply hcomb <;> [linear_combination h2E * ω ^ 3; linear_combination h2E * ω ^ 2;
        linear_combination h2E * ω + ω * hω3]
    · apply hzero <;> [linear_combination hω2 + ω * hω3; linear_combination hω2 + hω3;
        linear_combination hω2 + hω3]
    · apply hzero <;> linear_combination hω2
    · apply hzero <;> [linear_combination hω2 + ω * hω3; linear_combination hω2 + hω3;
        linear_combination hω2 + hω3]
    · apply hcomb <;> [linear_combination h2E * ω ^ 3; linear_combination h2E * ω + ω * hω3;
        linear_combination h2E * ω ^ 2]
  · rw [Fin.sum_univ_three]
    simp only [q, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul]
    rw [show (1 + M + M ^ 2) + ω • (1 + ω ^ 2 • M + ω • M ^ 2) +
        ω ^ 2 • (1 + ω • M + ω ^ 2 • M ^ 2) = (1 + ω + ω ^ 2) • 1 +
          (1 + ω * ω ^ 2 + ω ^ 2 * ω) • M + (1 + ω * ω + ω ^ 2 * ω ^ 2) • M ^ 2 by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring]
    rw [show (1 + ω + ω ^ 2 : E) = 0 by linear_combination hω2,
      show (1 + ω * ω ^ 2 + ω ^ 2 * ω : E) = 1 by linear_combination h2E * ω ^ 3,
      show (1 + ω * ω + ω ^ 2 * ω ^ 2 : E) = 0 by linear_combination hω2 + ω * hω3]
    simp only [zero_smul, one_smul, zero_add, add_zero]

private theorem zmod2_idem_ortho {n : ℕ} {E : Type*} [Field E] (h2 : (2 : E) ≠ 0)
    (M : Matrix (Fin n) (Fin n) E) (hM : M ^ 2 = 1) :
    let q : Fin 2 → Matrix (Fin n) (Fin n) E := fun r ↦
      match r with | 0 => (2 : E)⁻¹ • (1 + M) | 1 => (2 : E)⁻¹ • (1 - M)
    (∑ r : Fin 2, q r = 1) ∧ (∀ r s : Fin 2, q r * q s = if r = s then q r else 0) ∧
    (M = ∑ r : Fin 2, ((-1 : E) ^ (r : ℕ)) • q r) := by
  intro q; have hM2 : M * M = 1 := by rw [← pow_two, hM]
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; simp only [q, ← smul_add]
    rw [show (1 + M) + (1 - M) = (2 : E) • (1 : Matrix (Fin n) (Fin n) E) by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ h2, one_smul]
  · intro r s; fin_cases r <;> fin_cases s <;> dsimp only
    all_goals try rw [ite_eq_right_iff.mpr fun hrs ↦ absurd hrs (by decide)]
    all_goals simp only [q, ↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
    · rw [show (1 + M) * (1 + M) = (2 : E) • (1 + M) by
          simp only [add_mul, mul_add, one_mul, mul_one, hM2, two_smul]; abel,
        smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]
    · rw [show (1 + M) * (1 - M) = 0 by
          simp only [add_mul, mul_sub, one_mul, mul_one, hM2]; abel, smul_zero]
    · rw [show (1 - M) * (1 + M) = 0 by
          simp only [sub_mul, mul_add, one_mul, mul_one, hM2]; abel, smul_zero]
    · rw [show (1 - M) * (1 - M) = (2 : E) • (1 - M) by
          simp only [sub_mul, mul_sub, one_mul, mul_one, hM2, two_smul]; abel,
        smul_smul, mul_assoc, inv_mul_cancel₀ h2, mul_one]
  · rw [Fin.sum_univ_two]; simp only [q, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul]
    rw [show (2 : E)⁻¹ • (1 + M) + (-1 : E) • (2 : E)⁻¹ • (1 - M) =
        (2 : E)⁻¹ • ((1 + M) - (1 - M)) by
      rw [neg_one_smul, ← smul_neg, ← smul_add, ← sub_eq_add_neg],
      show (1 + M) - (1 - M) = (2 : E) • M by rw [two_smul]; abel,
      smul_smul, inv_mul_cancel₀ h2, one_smul]

private theorem deg_quadratic_ne_zero {E : Type*} [Field E] :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial E).degree ≠ 0 := fun h ↦ by
  have h2 := congrArg (fun p : Polynomial E ↦ p.coeff 2) (Polynomial.eq_C_of_degree_eq_zero h)
  simp [Polynomial.coeff_X, Polynomial.coeff_one] at h2

private theorem coord_prod_fin {k p : ℕ} {A : Type*} [AddCommMonoid A]
    (g : Fin k → Multiplicative A) (c : Fin k → A →+ ZMod p)
    (h : ∀ i j : Fin k, c i (Multiplicative.toAdd (g j)) = if j = i then 1 else 0)
    (v : Fin k → Fin p) (i₀ : Fin k) :
    c i₀ (Multiplicative.toAdd (∏ i, g i ^ (v i : ℕ))) = (v i₀ : ZMod p) := by
  rw [toAdd_prod, map_sum, Finset.sum_eq_single i₀]
  · rw [toAdd_pow, map_nsmul, h i₀ i₀, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      nsmul_eq_mul, mul_one]
  · intro j _ hj; rw [toAdd_pow, map_nsmul, h i₀ j, ite_eq_right_iff.mpr fun hc ↦ absurd hc hj,
      smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ _))

private theorem fin_zmod_cast_inj {p : ℕ} (hp : 0 < p) (a b : Fin p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have : NeZero p := ⟨hp.ne'⟩; have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hv
  exact Fin.ext hv

private theorem gl_pow_and_comm {n p : ℕ} {G : Type*} [CommGroup G] {E : Type*} [Field E]
    (ψ : G →* Matrix.GeneralLinearGroup (Fin n) E) (g : Fin (n * n + 1) → G)
    (hg : ∀ i, g i ^ p = 1) :
    (∀ i, (ψ (g i) : Matrix (Fin n) (Fin n) E) ^ p = 1) ∧
    (∀ i j, Commute (ψ (g i) : Matrix (Fin n) (Fin n) E)
      (ψ (g j) : Matrix (Fin n) (Fin n) E)) := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · simpa [map_pow] using congrArg (fun x ↦ (ψ x : Matrix (Fin n) (Fin n) E)) (hg i)
  · simpa [Commute, SemiconjBy, map_mul] using
      congrArg (fun x ↦ (ψ x : Matrix (Fin n) (Fin n) E)) (mul_comm (g i) (g j))

private theorem zmod_pigeonhole_finish {n p : ℕ} (hp : 2 ≤ p) {E : Type*} [Field E]
    {G : Type*} [CommGroup G] (ψ : G →* Matrix.GeneralLinearGroup (Fin n) E)
    (hψ : Function.Injective ψ) (g : Fin (n * n + 1) → G)
    (q : Fin (n * n + 1) → Fin p → Matrix (Fin n) (Fin n) E) (ζ₀ : E) (hζ : ζ₀ ^ p = 1)
    (hcomm : ∀ i r j s, q i r * q j s = q j s * q i r) (hsum : ∀ i, ∑ r : Fin p, q i r = 1)
    (horth : ∀ i r s, q i r * q i s = if r = s then q i r else 0)
    (hrep : ∀ i, (ψ (g i) : Matrix (Fin n) (Fin n) E) = ∑ r : Fin p, (ζ₀ ^ (r : ℕ)) • q i r)
    (coord : G → Fin (n * n + 1) → ZMod p)
    (hcoord : ∀ (v : Fin (n * n + 1) → Fin p) (i₀ : Fin (n * n + 1)),
      coord (∏ i, g i ^ (v i : ℕ)) i₀ = (v i₀ : ZMod p)) : False := by
  obtain ⟨v₁, v₂, hne, hEqMat⟩ :=
    matrix_idempotent_pigeonhole hp (fun i ↦ ψ (g i)) q ζ₀ hζ hcomm hsum horth hrep
  have hEqG : ψ (∏ i, g i ^ (v₁ i : ℕ)) = ψ (∏ i, g i ^ (v₂ i : ℕ)) :=
    Matrix.GeneralLinearGroup.ext fun a b ↦ by
      have h1 := monoidHom_coe_prod ψ (fun i ↦ g i ^ (v₁ i : ℕ))
      have h2 := monoidHom_coe_prod ψ (fun i ↦ g i ^ (v₂ i : ℕ))
      simp only [map_pow, Units.val_pow_eq_pow_val] at h1 h2
      exact congr_fun (congr_fun (h1.trans (hEqMat.trans h2.symm)) a) b
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n * n + 1), v₁ i₀ ≠ v₂ i₀ := not_forall.mp (mt funext hne)
  have hc := congrArg (fun x ↦ coord x i₀) (hψ hEqG); rw [hcoord v₁ i₀, hcoord v₂ i₀] at hc
  exact hi₀ (fin_zmod_cast_inj (lt_of_lt_of_le (by decide) hp) _ _ hc)

private theorem perm_embed_of_finite (H : Type*) [Group H] [Finite H] :
    ∃ (m : ℕ) (φ : H →* Matrix.GeneralLinearGroup (Fin m) ℚ), Function.Injective φ := by
  classical
  let _ := Fintype.ofFinite H; let m : ℕ := Fintype.card H; let e : H ≃ Fin m := Fintype.equivFin H
  let permMat : Equiv.Perm (Fin m) → Matrix (Fin m) (Fin m) ℚ :=
    fun σ i j ↦ if σ j = i then 1 else 0
  have hPermMul (σ τ : Equiv.Perm (Fin m)) : permMat (σ * τ) = permMat σ * permMat τ := by
    ext i j; rw [Matrix.mul_apply]; simp only [permMat, Equiv.Perm.mul_apply]
    rw [Finset.sum_eq_single (τ j) (fun k _ hk ↦ by simp [hk.symm])
      (fun hj ↦ False.elim (hj (Finset.mem_univ _)))]
    by_cases h : σ (τ j) = i <;> simp [h]
  have hPermOne : permMat 1 = 1 := by
    ext i j; by_cases hij : i = j <;> simp [permMat, Matrix.one_apply, hij, eq_comm]
  let φ : H →* Matrix.GeneralLinearGroup (Fin m) ℚ :=
    { toFun := fun h ↦ let σ := e.permCongr (Equiv.mulLeft h)
        ⟨permMat σ, permMat σ⁻¹, by rw [← hPermMul, mul_inv_cancel, hPermOne],
          by rw [← hPermMul, inv_mul_cancel, hPermOne]⟩
      map_one' := Matrix.GeneralLinearGroup.ext fun _ _ ↦ by
        dsimp only; rw [show e.permCongr (Equiv.mulLeft (1 : H)) = 1 from by ext x; simp,
          hPermOne]; rfl
      map_mul' := fun a b ↦ Matrix.GeneralLinearGroup.ext fun _ _ ↦ by
        dsimp only; rw [show e.permCongr (Equiv.mulLeft (a * b)) =
          e.permCongr (Equiv.mulLeft a) * e.permCongr (Equiv.mulLeft b) from by ext x; simp,
          hPermMul]; rfl }
  refine ⟨m, φ, fun a b hab ↦ ?_⟩
  have hMat := ((Matrix.GeneralLinearGroup.ext_iff _ _).mp hab) (e a) (e 1)
  simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, permMat, Equiv.permCongr_apply,
    Equiv.coe_mulLeft, Equiv.symm_apply_apply, mul_one, ↓reduceIte] at hMat
  exact if hEq : e b = e a then (e.injective hEq).symm else by simp [hEq] at hMat

/-- Sharpness counterexample showing that the fixed degree `n : ℕ` in Mal'cev's local theorem
cannot be dropped: the locally finite torsion group `Multiplicative ((ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 3))`
has every finitely generated subgroup embeddable in some `GL (Fin m) ℚ`, yet admits no injective
homomorphism into `GL (Fin n) F` for any single `n : ℕ` and field `F`. -/
theorem malcevLocalTheorem_groupLinearEmbed_unboundedDegree_counterexample :
    ∃ (G : Type) (_ : Group G),
      (∀ H : Subgroup G, H.FG →
        ∃ (n : ℕ) (F : Type) (_ : Field F) (φ : H →* Matrix.GeneralLinearGroup (Fin n) F),
          Function.Injective φ) ∧
      ¬ ∃ (n : ℕ) (F : Type) (_ : Field F) (φ : G →* Matrix.GeneralLinearGroup (Fin n) F),
          Function.Injective φ := by
  let G := Multiplicative ((ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 3))
  refine ⟨G, inferInstance, ?_, ?_⟩
  · intro H hfg; classical
    obtain ⟨S, hS, hSFin⟩ := (Subgroup.fg_iff H).mp hfg; let T : Finset G := hSFin.toFinset
    have hPow6 (g : G) : g ^ 6 = 1 := Multiplicative.toAdd.injective (by
      rw [toAdd_pow, toAdd_one]; ext i <;>
        simp [nsmul_eq_mul, show (6 : ZMod 2) = 0 by decide, show (6 : ZMod 3) = 0 by decide])
    have hPowMod (x : G) (r : ℕ) : x ^ r = x ^ (r % 6) := by
      conv_lhs => rw [← Nat.div_add_mod r 6, pow_add, pow_mul, hPow6 x, one_pow, one_mul]
    have _ : Finite H := by
      let P : Subgroup G :=
        { carrier := { g : G | ∃ c : T → Fin 6, g = ∏ x : T, x.1 ^ (c x : ℕ) }
          one_mem' := ⟨fun _ ↦ 0, by simp⟩
          mul_mem' := fun ⟨ca, ha⟩ ⟨cb, hb⟩ ↦
            ⟨fun x ↦ ⟨((ca x : ℕ) + (cb x : ℕ)) % 6, Nat.mod_lt _ (by decide)⟩, by
              rw [ha, hb, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun x _ ↦ by rw [← pow_add, hPowMod]⟩
          inv_mem' := fun {a} ⟨ca, ha⟩ ↦
            ⟨fun x ↦ ⟨((ca x : ℕ) * 5) % 6, Nat.mod_lt _ (by decide)⟩, by
              rw [show a⁻¹ = a ^ 5 by rw [inv_eq_iff_mul_eq_one, ← pow_succ', hPow6],
                ha, ← Finset.prod_pow]
              exact Finset.prod_congr rfl fun x _ ↦ by rw [← pow_mul, hPowMod]⟩ }
      have hSub : H ≤ P := hS ▸ (Subgroup.closure_le P).mpr fun g hg ↦ by
        let g0 : T := ⟨g, hSFin.mem_toFinset.mpr hg⟩; refine ⟨fun x ↦ if x = g0 then 1 else 0, ?_⟩
        rw [Finset.prod_eq_single g0 (fun y _ hy ↦ by simp [hy])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [g0]
      exact Finite.of_surjective (fun c : T → Fin 6 ↦
          if hc : (∏ x : T, x.1 ^ (c x : ℕ)) ∈ H then ⟨_, hc⟩ else 1) fun ⟨h, hh⟩ ↦ by
        obtain ⟨c, hc⟩ := hSub hh
        exact ⟨c, Subtype.ext (by simp only [hc ▸ hh, ↓reduceDIte]; exact hc.symm)⟩
    obtain ⟨m, φ, hφ⟩ := perm_embed_of_finite H; exact ⟨m, ℚ, inferInstance, φ, hφ⟩
  · rintro ⟨n, F, instF, φ, hφ⟩; let _ : Field F := instF; let k : ℕ := n * n + 1
    by_cases h2 : (2 : F) = 0
    · let E := AlgebraicClosure F; let _ : Field E := @AlgebraicClosure.instField F instF
      let algMap : F →+* E := algebraMap F E
      let ψ := (Matrix.GeneralLinearGroup.map algMap).comp φ
      have hψ : Function.Injective ψ := fun a b hab ↦ hφ <| Matrix.GeneralLinearGroup.ext fun i j ↦
        algMap.injective <| by simpa [ψ, Matrix.GeneralLinearGroup.map_apply] using
          ((Matrix.GeneralLinearGroup.ext_iff _ _).mp hab) i j
      have h2E : (2 : E) = 0 := by rw [← map_ofNat algMap 2, h2, map_zero]
      obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root _ (deg_quadratic_ne_zero (E := E))
      have hω2 : ω ^ 2 + ω + 1 = 0 := by simpa using hω
      have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω2
      let g : Fin k → G := fun i ↦ Multiplicative.ofAdd (0, Finsupp.single (i : ℕ) (1 : ZMod 3))
      let A (i : Fin k) : Matrix (Fin n) (Fin n) E := (ψ (g i) : Matrix (Fin n) (Fin n) E)
      obtain ⟨hAPow, hAComm⟩ := gl_pow_and_comm (p := 3) ψ g fun i ↦
        Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; ext j <;>
          simp [g, nsmul_eq_mul, show (3 : ZMod 3) = 0 by decide])
      let q : Fin k → Fin 3 → Matrix (Fin n) (Fin n) E := fun i r ↦ match r with
        | 0 => (1 : E) • 1 + (1 : E) • A i + (1 : E) • A i ^ 2
        | 1 => (1 : E) • 1 + ω ^ 2 • A i + ω • A i ^ 2
        | 2 => (1 : E) • 1 + ω • A i + ω ^ 2 • A i ^ 2
      have hIO := fun i ↦ zmod3_idem_ortho h2E ω hω2 (A i) (hAPow i)
      let eval3 (n₀ : ℕ) : (ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 3) →+ ZMod 3 :=
        (Finsupp.applyAddHom n₀).comp (AddMonoidHom.snd _ _)
      exact zmod_pigeonhole_finish (by decide) ψ hψ g q ω hω3
        (fun i r j s ↦ by
          fin_cases r <;> fin_cases s <;> exact (commute_quadPoly (hAComm i j) _ _ _ _ _ _).eq)
        (fun i ↦ (hIO i).1) (fun i ↦ (hIO i).2.1) (fun i ↦ (hIO i).2.2)
        (fun x i ↦ eval3 i (Multiplicative.toAdd x)) (coord_prod_fin g (fun i ↦ eval3 i)
          fun i j ↦ by simp [eval3, g, Finsupp.single_apply, Fin.val_inj])
    · let g : Fin k → G := fun i ↦ Multiplicative.ofAdd (Finsupp.single (i : ℕ) (1 : ZMod 2), 0)
      let A (i : Fin k) : Matrix (Fin n) (Fin n) F := (φ (g i) : Matrix (Fin n) (Fin n) F)
      obtain ⟨hAPow, hAComm⟩ := gl_pow_and_comm (p := 2) φ g fun i ↦
        Multiplicative.toAdd.injective (by rw [toAdd_pow, toAdd_one]; ext j <;>
          simp [g, nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide])
      let q : Fin k → Fin 2 → Matrix (Fin n) (Fin n) F := fun i r ↦
        match r with | 0 => (2 : F)⁻¹ • (1 + A i) | 1 => (2 : F)⁻¹ • (1 - A i)
      have hIO := fun i ↦ zmod2_idem_ortho h2 (A i) (hAPow i)
      let eval2 (n₀ : ℕ) : (ℕ →₀ ZMod 2) × (ℕ →₀ ZMod 3) →+ ZMod 2 :=
        (Finsupp.applyAddHom n₀).comp (AddMonoidHom.fst _ _)
      exact zmod_pigeonhole_finish (by decide) φ hφ g q (-1) (by ring)
        (fun i r j s ↦ by fin_cases r <;> fin_cases s <;>
          [exact (commute_pm_lin (hAComm i j) _).1.eq;
           exact (commute_pm_lin (hAComm i j) _).2.1.eq;
           exact (commute_pm_lin (hAComm i j) _).2.2.1.eq;
           exact (commute_pm_lin (hAComm i j) _).2.2.2.eq])
        (fun i ↦ (hIO i).1) (fun i ↦ (hIO i).2.1) (fun i ↦ (hIO i).2.2)
        (fun x i ↦ eval2 i (Multiplicative.toAdd x)) (coord_prod_fin g (fun i ↦ eval2 i)
          fun i j ↦ by simp [eval2, g, Finsupp.single_apply, Fin.val_inj])

end MalcevLinearity

/-! ### 4. Mal'cev's Local Theorems for Orderable Groups -/

section MalcevOrderability

private theorem leftPositiveCone_of_rado {G : Type*} [Group G]
    (P_s : ∀ s : Finset G, Set (Subgroup.closure (s : Set G)))
    (hP_s : ∀ s : Finset G, Group.IsLeftPositiveCone (P_s s)) :
    ∃ χ : G → Bool, Group.IsLeftPositiveCone { a : G | χ a = true } ∧
      (∀ s : Finset G, ∃ (t : Finset G) (hst : s ⊆ t), ∀ x : s, χ x.1 = true ↔
        (⟨x.1, Subgroup.subset_closure (hst x.2)⟩ : Subgroup.closure (t : Set G)) ∈ P_s t) := by
  classical
  obtain ⟨χ, -, hχ⟩ := radoSelectionLemma_finiteChoice_global
    (fun _ : G ↦ (Finset.univ : Finset Bool)) (fun s x ↦ decide
      ((⟨x.1, Subgroup.subset_closure x.2⟩ : Subgroup.closure (s : Set G)) ∈ P_s s))
    fun _ _ ↦ Finset.mem_univ _
  have hχ' (s : Finset G) : ∃ (t : Finset G) (hst : s ⊆ t), ∀ x : s, χ x.1 = true ↔
      (⟨x.1, Subgroup.subset_closure (hst x.2)⟩ : Subgroup.closure (t : Set G)) ∈ P_s t :=
    let ⟨t, hst, ht⟩ := hχ s; ⟨t, hst, fun x ↦ by rw [ht x]; exact decide_eq_true_iff⟩
  refine ⟨χ, Group.isLeftPositiveCone_iff.mpr ⟨fun a b ha hb ↦ ?_, ?_, fun a ↦ ?_⟩, hχ'⟩
  · obtain ⟨t, _, ht⟩ := hχ' ({a, b, a * b} : Finset G)
    exact (ht ⟨a * b, by simp⟩).mpr
      ((hP_s t).mul_mem ((ht ⟨a, by simp⟩).mp ha) ((ht ⟨b, by simp⟩).mp hb))
  · obtain ⟨t, _, ht⟩ := hχ' ({1} : Finset G)
    exact fun h1 ↦ (hP_s t).one_notMem ((ht ⟨1, by simp⟩).mp h1)
  · obtain ⟨t, hst, ht⟩ := hχ' ({a, a⁻¹} : Finset G)
    rcases (hP_s t).trichotomy ⟨a, Subgroup.subset_closure (hst (by simp))⟩ with h1 | ha | hainv
    · exact Or.inl (congrArg Subtype.val h1)
    · exact Or.inr (Or.inl ((ht ⟨a, by simp⟩).mpr ha))
    · exact Or.inr (Or.inr ((ht ⟨a⁻¹, by simp⟩).mpr hainv))

/-- **Mal'cev's local theorem for left-orderable groups** derived directly from Rado's selection
lemma: a group `G` is left-orderable if and only if every finitely generated subgroup `H ≤ G`
is left-orderable. -/
theorem malcevLocalTheorem_groupOrderable {G : Type*} [Group G] :
    Group.IsLeftOrderable G ↔ ∀ H : Subgroup G, H.FG → Group.IsLeftOrderable H := by
  classical
  refine ⟨fun hG H _ ↦ hG.subgroup H, fun hLoc ↦ ?_⟩
  have hC (s : Finset G) : ∃ P : Set (Subgroup.closure (s : Set G)), Group.IsLeftPositiveCone P :=
    Group.isLeftOrderable_iff_exists_leftPositiveCone.mp
      (hLoc _ ((Subgroup.fg_iff _).mpr ⟨(s : Set G), rfl, s.finite_toSet⟩))
  exact Group.isLeftOrderable_iff_exists_leftPositiveCone.mpr
    ⟨_, (leftPositiveCone_of_rado (fun s ↦ (hC s).choose)
      (fun s ↦ (hC s).choose_spec)).choose_spec.1⟩

/-- **Mal'cev's local theorem for bi-orderable groups** derived directly from Rado's selection
lemma: a group `G` is bi-orderable if and only if every finitely generated subgroup `H ≤ G` is
bi-orderable. -/
theorem malcevLocalTheorem_groupBiOrderable {G : Type*} [Group G] :
    Group.IsBiOrderable G ↔ ∀ H : Subgroup G, H.FG → Group.IsBiOrderable H := by
  classical
  refine ⟨fun hG H _ ↦ hG.subgroup H, fun hLoc ↦ ?_⟩
  have hC (s : Finset G) : ∃ P : Set (Subgroup.closure (s : Set G)), Group.IsBiPositiveCone P :=
    Group.isBiOrderable_iff_exists_biPositiveCone.mp
      (hLoc _ ((Subgroup.fg_iff _).mpr ⟨(s : Set G), rfl, s.finite_toSet⟩))
  obtain ⟨χ, hLeft, hχ⟩ := leftPositiveCone_of_rado (fun s ↦ (hC s).choose)
    fun s ↦ (hC s).choose_spec.isLeftPositiveCone
  refine Group.isBiOrderable_iff_exists_biPositiveCone.mpr
    ⟨{ a : G | χ a = true }, Group.isBiPositiveCone_iff.mpr ⟨hLeft, fun c a ha ↦ ?_⟩⟩
  obtain ⟨t, hst, ht⟩ := hχ ({a, c, c * a * c⁻¹} : Finset G)
  exact (ht ⟨c * a * c⁻¹, by simp⟩).mpr ((hC t).choose_spec.conj_mem
    ⟨c, Subgroup.subset_closure (hst (by simp))⟩ ((ht ⟨a, by simp⟩).mp ha))

end MalcevOrderability

/-! ### 5. De Bruijn–Erdős Theorem, Cayley Colorability, and Mycielskian Bounds -/

section MalcevColorability

/-- **De Bruijn–Erdős theorem** derived directly from Rado's selection lemma: a simple graph `G`
is `k`-colorable if and only if every finite induced subgraph `G.induce S` is `k`-colorable. -/
theorem deBruijnErdos_colorable_iff_finset {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.Colorable k ↔ ∀ S : Finset V, (G.induce (S : Set V)).Colorable k := by
  refine ⟨fun hc S ↦ hc.of_hom (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom,
    fun hFin ↦ ?_⟩
  cases k with
  | zero => rw [SimpleGraph.colorable_zero_iff]
            exact ⟨fun v ↦ let ⟨C⟩ := hFin {v}; Fin.elim0 (C ⟨v, by simp⟩)⟩
  | succ m =>
    classical
    let C_S : ∀ S : Finset V, (G.induce (S : Set V)).Coloring (Fin (m + 1)) := fun S ↦ (hFin S).some
    obtain ⟨χ, -, hχ⟩ := radoSelectionLemma_finiteChoice_global
      (fun _ : V ↦ (Finset.univ : Finset (Fin (m + 1)))) (fun S x ↦ C_S S x) fun _ _ ↦ by simp
    refine ⟨SimpleGraph.Coloring.mk χ fun {u v} huv ↦ ?_⟩
    obtain ⟨T, _, hT⟩ := hχ ({u, v} : Finset V)
    rw [hT ⟨u, by simp⟩, hT ⟨v, by simp⟩]; exact (C_S T).valid huv

/-- Chromatic number of any graph equals the supremum of chromatic numbers of its finite induced
subgraphs (`ENat`-valued). -/
theorem chromaticNumber_eq_iSup_finset {V : Type*} (G : SimpleGraph V) :
    G.chromaticNumber = ⨆ S : Finset V, (G.induce (S : Set V)).chromaticNumber := by
  refine le_antisymm ?_ (iSup_le fun S ↦ SimpleGraph.chromaticNumber_mono_of_hom
    (SimpleGraph.Embedding.induce (G := G) (S : Set V)).toHom)
  by_cases htop : (⨆ S : Finset V, (G.induce (S : Set V)).chromaticNumber) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk, SimpleGraph.chromaticNumber_le_iff_colorable, deBruijnErdos_colorable_iff_finset]
    intro S; rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hk]
    exact le_iSup (fun S : Finset V ↦ (G.induce (S : Set V)).chromaticNumber) S

/-- Restricting the symmetric Cayley graph `SimpleGraph.mulCayley E` on `G` to a subgroup `H ≤ G`
equals the Cayley graph on `H` with generator set `H.subtype ⁻¹' E`. -/
theorem mulCayley_induce_subgroup_eq {G : Type*} [Group G] (E : Set G) (H : Subgroup G) :
    (SimpleGraph.mulCayley E).induce (H : Set G) = SimpleGraph.mulCayley (H.subtype ⁻¹' E) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩; simp only [SimpleGraph.induce_adj, SimpleGraph.mulCayley_adj,
    Set.mem_preimage, Subgroup.coe_subtype]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun e ↦ hne (congrArg Subtype.val e), by simpa using h⟩,
    fun ⟨hne, h⟩ ↦ ⟨fun e ↦ hne (Subtype.ext e), by simpa using h⟩⟩

/-- **Mal'cev local theorem for Cayley graph colorability**: `SimpleGraph.mulCayley E` is
`k`-colorable if and only if its induced restriction to every finitely generated subgroup `H ≤ G`
is `k`-colorable. -/
theorem malcevLocal_cayleyColorable_iff_fg {G : Type*} [Group G] (E : Set G) (k : ℕ) :
    (SimpleGraph.mulCayley E).Colorable k ↔
      ∀ H : Subgroup G, H.FG → ((SimpleGraph.mulCayley E).induce (H : Set G)).Colorable k :=
  ⟨fun hc H _ ↦ hc.of_hom
      (SimpleGraph.Embedding.induce (G := SimpleGraph.mulCayley E) (H : Set G)).toHom,
   fun hLoc ↦ (deBruijnErdos_colorable_iff_finset _ _).mpr fun S ↦
      (hLoc (Subgroup.closure (S : Set G))
        ((Subgroup.fg_iff _).mpr ⟨(S : Set G), rfl, S.finite_toSet⟩)).of_hom
        (SimpleGraph.induceHomOfLE (SimpleGraph.mulCayley E) Subgroup.subset_closure).toHom⟩

/-- Equivalent form of `malcevLocal_cayleyColorable_iff_fg` phrased via
`SimpleGraph.mulCayley (H.subtype ⁻¹' E)`. -/
theorem malcevLocal_cayleyColorable_iff_fg_sub {G : Type*} [Group G] (E : Set G) (k : ℕ) :
    (SimpleGraph.mulCayley E).Colorable k ↔
      ∀ H : Subgroup G, H.FG → (SimpleGraph.mulCayley (H.subtype ⁻¹' E)).Colorable k := by
  simpa [mulCayley_induce_subgroup_eq] using malcevLocal_cayleyColorable_iff_fg E k

/-- A `k`-coloring of `G` extends to a `(k + 1)`-coloring of `G.mycielskian`. -/
theorem colorable_mycielskian_succ {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hc : G.Colorable k) : G.mycielskian.Colorable (k + 1) := hc.mycielskian_succ

/-- The Mycielskian construction preserves triangle-freeness (`CliqueFree 3`). -/
theorem cliqueFree_three_mycielskian {V : Type*} {G : SimpleGraph V}
    (hG : G.CliqueFree 3) : G.mycielskian.CliqueFree 3 := hG.mycielskian

/-- Chromatic number bound for the Mycielskian construction:
`G.mycielskian.chromaticNumber = G.chromaticNumber + 1`. -/
theorem chromaticNumber_mycielskian {V : Type*} (G : SimpleGraph V) :
    G.mycielskian.chromaticNumber = G.chromaticNumber + 1 :=
  SimpleGraph.chromaticNumber_mycielskian G

/-- Disjoint union of iterated Mycielskians yields a countable triangle-free graph that is not
`k`-colorable for any `k : ℕ`. -/
theorem exists_countable_cliqueFree_three_not_colorable :
    ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V),
      G.CliqueFree 3 ∧ ∀ k : ℕ, ¬ G.Colorable k := by
  let hSpec := SimpleGraph.exists_finite_cliqueFree_three_chromaticNumber_eq
  let Gk (k : ℕ) : Σ n : ℕ, SimpleGraph (Fin n) := ⟨(hSpec k).choose, (hSpec k).choose_spec.choose⟩
  let V := Σ k : ℕ, Fin (Gk k).1
  let G : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ h : x.1 = y.1, (Gk x.1).2.Adj x.2 (h ▸ y.2)
      symm := ⟨fun {x y} ⟨h, hadj⟩ ↦ ⟨h.symm, by cases x; cases y; cases h; exact hadj.symm⟩⟩
      loopless := ⟨fun x ⟨_, hadj⟩ ↦ (Gk x.1).2.loopless.irrefl x.2 hadj⟩ }
  refine ⟨V, inferInstance, G, fun t ht ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨⟨kx, ux⟩, ⟨_, uy⟩, ⟨_, uz⟩, ⟨h1, hxy⟩, ⟨h2, hxz⟩, ⟨_, hyz⟩, -⟩ :=
      SimpleGraph.is3Clique_iff.mp ht
    dsimp at h1 h2 hxy hxz hyz; subst h1 h2
    exact (hSpec kx).choose_spec.choose_spec.1 {ux, uy, uz}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · let f : (Gk (k + 1)).2 →g G := ⟨fun v ↦ ⟨k + 1, v⟩, fun hadj ↦ ⟨rfl, hadj⟩⟩
    exact Nat.not_succ_le_self k <| ENat.natCast_le_natCast.mp <|
      (hSpec (k + 1)).choose_spec.choose_spec.2 ▸ (hk.of_hom f).chromaticNumber_le

end MalcevColorability

/-! ### 6. Robinson–Lefschetz Transfer Principle and Sharpness -/

section LefschetzTransfer

private structure UnivRat.{u} : Type u where
  val : ℚ

/-- **Robinson–Lefschetz transfer principle**: for any first-order sentence `φ` in the language
of rings, truth in `ℂ`, entailment from `Theory.ACF 0`, truth in all algebraically closed fields of
characteristic `0`, truth in `Theory.ACF p` for all sufficiently large primes `p`, and truth in
`Theory.ACF p` for infinitely many primes `p` are pairwise equivalent. -/
theorem lefschetzPrinciple_charZeroACF_transfer.{u}
    (φ : FirstOrder.Language.ring.Sentence) :
    List.TFAE [
      @FirstOrder.Language.Sentence.Realize _ ℂ
        (FirstOrder.Ring.compatibleRingOfRing ℂ).toStructure φ,
      FirstOrder.Language.Theory.ACF 0 ⊨ᵇ φ,
      ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
        [FirstOrder.Ring.CompatibleRing K], K ⊨ φ,
      ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → FirstOrder.Language.Theory.ACF p ⊨ᵇ φ,
      Set.Infinite { p : Nat.Primes | FirstOrder.Language.Theory.ACF p ⊨ᵇ φ }
    ] := by
  tfae_have 1 ↔ 2 := by
    let _ := FirstOrder.Ring.compatibleRingOfRing ℂ
    exact FirstOrder.Field.realize_sentence_iff_models_ACF (K := ℂ) (p := 0) φ
  tfae_have 2 → 3 := fun h0 K _ _ _ _ ↦
    (FirstOrder.Field.realize_sentence_iff_models_ACF (K := K) (p := 0) φ).mpr h0
  tfae_have 3 → 2 := fun hAll ↦ by
    let e : UnivRat.{u} ≃ ℚ := ⟨UnivRat.val, UnivRat.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
    let _ : Field UnivRat.{u} := e.field
    let eR : UnivRat.{u} ≃+* ℚ :=
      ⟨e, fun _ _ ↦ e.apply_symm_apply _, fun _ _ ↦ e.apply_symm_apply _⟩
    let _ : CharZero UnivRat.{u} := RingHom.charZero eR.toRingHom
    let K := AlgebraicClosure UnivRat.{u}; let _ := FirstOrder.Ring.compatibleRingOfRing K
    exact (FirstOrder.Field.realize_sentence_iff_models_ACF (K := K) (p := 0) φ).mp (hAll K)
  tfae_have 2 → 4 := fun h0 ↦ by
    have hFin := FirstOrder.Field.finite_ACF_prime_not_realize_of_ACF_zero_realize φ h0
    refine ⟨hFin.toFinset.sup (fun p ↦ (p : ℕ)) + 1, fun p hp hNp ↦ ?_⟩; by_contra hNot
    have hLe : p ≤ hFin.toFinset.sup (fun q : Nat.Primes ↦ (q : ℕ)) :=
      Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ)) (hFin.mem_toFinset.mpr
        (show ¬ FirstOrder.Language.Theory.ACF (⟨p, hp⟩ : Nat.Primes) ⊨ᵇ φ from hNot))
    omega
  tfae_have 4 → 5 := fun ⟨N, hN⟩ ↦ by
    have hInf : Set.Infinite { p : ℕ | p.Prime ∧ N ≤ p } := Set.infinite_iff_exists_gt.mpr fun m ↦
      let ⟨p, _, hp⟩ := Nat.exists_infinite_primes (max m N + 1); ⟨p, ⟨hp, by omega⟩, by omega⟩
    have _ := hInf.to_subtype
    exact Set.infinite_coe_iff.mp (Infinite.of_injective (fun p : { p : ℕ | p.Prime ∧ N ≤ p } ↦
      (⟨⟨p.1, p.2.1⟩, hN p.1 p.2.1 p.2.2⟩ :
        { p : Nat.Primes | FirstOrder.Language.Theory.ACF p ⊨ᵇ φ }))
      fun _ _ hab ↦ Subtype.ext (congrArg (fun x : { q : Nat.Primes | _ } ↦ (x.1 : ℕ)) hab))
  tfae_have 5 → 2 := FirstOrder.Field.ACF_zero_realize_iff_infinite_ACF_prime_realize.mpr
  tfae_finish

/-- Ax–Grothendieck theorem over `ℂ` for closed affine varieties `MvPolynomial.zeroLocus ℂ I`,
derived via Hilbert's basis theorem and `lefschetzPrinciple_charZeroACF_transfer`. -/
theorem axGrothendieck_zeroLocus_complex_via_lefschetz {σ : Type*} [Finite σ]
    (I : Ideal (MvPolynomial σ ℂ)) (f : σ → MvPolynomial σ ℂ)
    (hmaps : Set.MapsTo (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I))
    (hinj : Set.InjOn (fun x i ↦ MvPolynomial.eval x (f i)) (MvPolynomial.zeroLocus ℂ I)) :
    Set.SurjOn (fun x i ↦ MvPolynomial.eval x (f i))
      (MvPolynomial.zeroLocus ℂ I) (MvPolynomial.zeroLocus ℂ I) := by
  classical
  let _ := Fintype.ofFinite σ; let n := Fintype.card σ; let e := Fintype.equivFin σ
  let ePoly := MvPolynomial.renameEquiv ℂ e
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (I.map ePoly.toRingHom)
  let m := Fintype.card S; let eS : Fin m ≃ S := (Fintype.equivFin S).symm
  let g (j : Fin m) := (eS j).1; let f' (i : Fin n) := ePoly (f (e.symm i))
  let D := Finset.univ.sup fun j : Fin m ↦ (g j).totalDegree
  let d := Finset.univ.sup fun i : Fin n ↦ (f' i).totalDegree
  let φ := FirstOrder.Field.axGrothendieckVarietySentence n m d D
  have hLarge : ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → FirstOrder.Language.Theory.ACF p ⊨ᵇ φ :=
    ⟨0, fun p hp _ ↦ by
      have _ : Fact p.Prime := ⟨hp⟩
      exact (FirstOrder.Field.realize_sentence_algebraicClosure_zmod_iff p φ).mp
        (FirstOrder.Field.realize_axGrothendieckVarietySentence_algebraicClosure_zmod
          p n m d D)⟩
  have hC := ((lefschetzPrinciple_charZeroACF_transfer.{0} φ).out 4 1).mp hLarge
  let _ := FirstOrder.Ring.compatibleRingOfRing ℂ
  have hEval := (FirstOrder.Field.realize_axGrothendieckVarietySentence (K := ℂ) n m d D).mp hC g
    f' (fun j ↦ Finset.le_sup (f := fun r : Fin m ↦ (g r).totalDegree) (Finset.mem_univ j))
    (fun i ↦ Finset.le_sup (f := fun r : Fin n ↦ (f' r).totalDegree) (Finset.mem_univ i))
  have hZeroIff (x : Fin n → ℂ) :
      (∀ j : Fin m, MvPolynomial.eval x (g j) = 0) ↔ x ∘ e ∈ MvPolynomial.zeroLocus ℂ I :=
    ⟨fun hx p hp ↦ by
      have hSpan (q) (hq : q ∈ Submodule.span (MvPolynomial (Fin n) ℂ)
          (S : Set (MvPolynomial (Fin n) ℂ))) : MvPolynomial.eval x q = 0 := by
        induction hq using Submodule.span_induction with
        | mem q hq => simpa [g] using hx (eS.symm ⟨q, hq⟩)
        | zero => simp | add _ _ _ _ h₁ h₂ => simp [h₁, h₂] | smul _ _ _ h => simp [h]
      simpa [ePoly, MvPolynomial.eval_rename] using
        hSpan (ePoly p) (hS ▸ Ideal.mem_map_of_mem _ hp),
    fun hx j ↦ by
      obtain ⟨q, hq, hqe⟩ := (Ideal.mem_map_iff_of_surjective ePoly.toRingHom
        ePoly.surjective).mp (hS ▸ Submodule.subset_span (eS j).2)
      simpa [g, ← hqe, ePoly, MvPolynomial.eval_rename] using hx q hq⟩
  have hComp (x : Fin n → ℂ) :
      (fun i ↦ MvPolynomial.eval x (f' i)) ∘ e = fun s ↦ MvPolynomial.eval (x ∘ e) (f s) :=
    funext fun s ↦ by simp [f', ePoly, MvPolynomial.eval_rename]
  intro y hy
  obtain ⟨x', hx', hfx'⟩ := hEval
    (fun x hx ↦ by dsimp at hx ⊢; rw [hZeroIff] at hx ⊢; rw [hComp x]; exact hmaps hx)
    (fun x hx y hy hxy ↦ by
      dsimp at hx hy hxy; rw [hZeroIff] at hx hy
      have hEq : (fun s ↦ MvPolynomial.eval (x ∘ e) (f s)) =
          (fun s ↦ MvPolynomial.eval (y ∘ e) (f s)) := by rw [← hComp x, ← hComp y, hxy]
      ext j; simpa using congr_fun (hinj hx hy hEq) (e.symm j))
    (by dsimp; rw [hZeroIff, show (y ∘ e.symm) ∘ e = y from funext fun s ↦ by simp]; exact hy)
  exact ⟨x' ∘ e, (hZeroIff x').mp hx',
    funext fun s ↦ by simpa [f', ePoly, MvPolynomial.eval_rename] using congr_fun hfx' (e s)⟩

/-- Ax–Grothendieck theorem over `ℂ` for polynomial endomorphisms of affine space `σ → ℂ`,
derived via `lefschetzPrinciple_charZeroACF_transfer`. -/
theorem axGrothendieck_complex_via_lefschetz {σ : Type*} [Finite σ]
    (f : σ → MvPolynomial σ ℂ)
    (hinj : Function.Injective (fun x i ↦ MvPolynomial.eval x (f i))) :
    Function.Surjective (fun x i ↦ MvPolynomial.eval x (f i)) := fun y ↦
  let ⟨x, _, hx⟩ := axGrothendieck_zeroLocus_complex_via_lefschetz (⊥ : Ideal (MvPolynomial σ ℂ)) f
    (fun _ _ ↦ by simp [MvPolynomial.zeroLocus_bot]) hinj.injOn
    (by simp [MvPolynomial.zeroLocus_bot] : y ∈ MvPolynomial.zeroLocus ℂ ⊥)
  ⟨x, hx⟩

/-- First-order ring sentence `∃ x, x * x + 1 = 0`. -/
@[expose] def existsSqAddOneEqZeroSentence : FirstOrder.Language.ring.Sentence :=
  FirstOrder.Language.BoundedFormula.ex (FirstOrder.Language.Term.bdEqual
    (FirstOrder.Language.Term.var (Sum.inr 0) * FirstOrder.Language.Term.var (Sum.inr 0) + 1) 0)

/-- Definitional unfolding of `existsSqAddOneEqZeroSentence`. -/
theorem existsSqAddOneEqZeroSentence_def : existsSqAddOneEqZeroSentence =
    FirstOrder.Language.BoundedFormula.ex (FirstOrder.Language.Term.bdEqual
      (FirstOrder.Language.Term.var (Sum.inr 0) *
        FirstOrder.Language.Term.var (Sum.inr 0) + 1) 0) := rfl

/-- Realization equivalence for `existsSqAddOneEqZeroSentence`. -/
@[simp, grind =]
theorem realize_existsSqAddOneEqZeroSentence (R : Type*) [Ring R]
    [FirstOrder.Ring.CompatibleRing R] :
    R ⊨ existsSqAddOneEqZeroSentence ↔ ∃ x : R, x * x + 1 = 0 := by
  simp [existsSqAddOneEqZeroSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul,
    FirstOrder.Ring.realize_one, FirstOrder.Ring.realize_zero, Fin.snoc_zero]

/-- `Theory.ACF 0` entails `existsSqAddOneEqZeroSentence`. -/
theorem acf_zero_models_existsSqAddOneEqZeroSentence :
    FirstOrder.Language.Theory.ACF 0 ⊨ᵇ existsSqAddOneEqZeroSentence := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℂ
  rw [← FirstOrder.Field.realize_sentence_iff_models_ACF (K := ℂ) (p := 0)]
  exact (realize_existsSqAddOneEqZeroSentence ℂ).mpr ⟨Complex.I, by simp⟩

/-- Sharpness counterexample for dropping `IsAlgClosed`: `ℝ` is a field of characteristic `0`
that does not satisfy `existsSqAddOneEqZeroSentence`. -/
theorem real_not_realize_existsSqAddOneEqZeroSentence :
    ¬ @FirstOrder.Language.Sentence.Realize _ ℝ
        (FirstOrder.Ring.compatibleRingOfRing ℝ).toStructure existsSqAddOneEqZeroSentence := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℝ; rw [realize_existsSqAddOneEqZeroSentence]
  exact fun ⟨x, hx⟩ ↦ (by positivity : (0 : ℝ) < x ^ 2 + 1).ne' (by simpa [sq] using hx)

/-- First-order ring sentence `∃ x, (1 + 1) * x = 1`. -/
@[expose] def existsTwoMulEqOneSentence : FirstOrder.Language.ring.Sentence :=
  FirstOrder.Language.BoundedFormula.ex
    (FirstOrder.Language.Term.bdEqual ((1 + 1) * FirstOrder.Language.Term.var (Sum.inr 0)) 1)

/-- Definitional unfolding of `existsTwoMulEqOneSentence`. -/
theorem existsTwoMulEqOneSentence_def : existsTwoMulEqOneSentence =
    FirstOrder.Language.BoundedFormula.ex (FirstOrder.Language.Term.bdEqual
      ((1 + 1) * FirstOrder.Language.Term.var (Sum.inr 0)) 1) := rfl

/-- Realization equivalence for `existsTwoMulEqOneSentence`. -/
@[simp, grind =]
theorem realize_existsTwoMulEqOneSentence (R : Type*) [Ring R] [FirstOrder.Ring.CompatibleRing R] :
    R ⊨ existsTwoMulEqOneSentence ↔ ∃ x : R, ((1 : R) + 1) * x = 1 := by
  simp [existsTwoMulEqOneSentence, FirstOrder.Language.Sentence.Realize,
    FirstOrder.Language.Formula.Realize, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_add,
    FirstOrder.Ring.realize_one, Fin.snoc_zero]

/-- `Theory.ACF 0` entails `existsTwoMulEqOneSentence`. -/
theorem acf_zero_models_existsTwoMulEqOneSentence :
    FirstOrder.Language.Theory.ACF 0 ⊨ᵇ existsTwoMulEqOneSentence := by
  let _ := FirstOrder.Ring.compatibleRingOfRing ℂ
  rw [← FirstOrder.Field.realize_sentence_iff_models_ACF (K := ℂ) (p := 0)]
  exact (realize_existsTwoMulEqOneSentence ℂ).mpr ⟨(2 : ℂ)⁻¹, by norm_num⟩

/-- `Theory.ACF p` entails `existsTwoMulEqOneSentence` for every prime `p ≥ 3`. -/
theorem acf_prime_models_existsTwoMulEqOneSentence_of_three_le (p : ℕ) (hp : p.Prime)
    (hp3 : 3 ≤ p) : FirstOrder.Language.Theory.ACF p ⊨ᵇ existsTwoMulEqOneSentence := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure (ZMod p))
  rw [← FirstOrder.Field.realize_sentence_algebraicClosure_zmod_iff p,
    realize_existsTwoMulEqOneSentence]
  refine ⟨((1 : AlgebraicClosure (ZMod p)) + 1)⁻¹, mul_inv_cancel₀ fun h0 ↦ ?_⟩
  rw [one_add_one_eq_two] at h0; exact absurd (Nat.le_of_dvd (by decide)
    ((CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod p)) p 2).mp h0)) (by omega)

/-- Sharpness counterexample for dropping `N ≤ p`: `Theory.ACF 2` does not entail
`existsTwoMulEqOneSentence`, even though `Theory.ACF 0` and `Theory.ACF p` for all primes `p ≥ 3`
entail it. -/
theorem acf_two_not_models_existsTwoMulEqOneSentence :
    ¬ (FirstOrder.Language.Theory.ACF 2 ⊨ᵇ existsTwoMulEqOneSentence) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := FirstOrder.Ring.compatibleRingOfRing (AlgebraicClosure (ZMod 2))
  rw [← FirstOrder.Field.realize_sentence_algebraicClosure_zmod_iff 2,
    realize_existsTwoMulEqOneSentence]; rintro ⟨x, hx⟩
  have h2 : (1 : AlgebraicClosure (ZMod 2)) + 1 = 0 := by simpa [one_add_one_eq_two] using
    (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod 2)) 2 2).mpr (dvd_refl 2)
  exact zero_ne_one (by rwa [h2, zero_mul] at hx)

end LefschetzTransfer

end PaperLib.ModelTheory.AECHanfRadoSelection
