module

public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import Mathlib.Data.Finset.Sort

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Prefix Subsets, Governance, and Single-Coloring End-Homogeneity

This module develops prefix subsets (`Finset.prefixSub`), prefix governance
(`Finset.IsGovernedByOn`), and the classical Erdős–Rado single-coloring end-homogeneity
(stepping-down) theorems for uniform hypergraph colorings, together with concrete separation
witnesses and palette-cardinality sharpness counterexamples.

## Main declarations

- `Finset.prefixSub`: the initial `l`-element subset of a finite set `e` in a linear order.
- `Finset.IsGovernedByOn`: governance of an $r$-uniform coloring by an $l$-uniform coloring on
  `X` via `Finset.prefixSub`.
- `Finset.exists_isGovernedByOn_single_of_card_le`, `Finset.exists_isGovernedByOn_single`,
  `Finset.exists_isGovernedByOn_single_fin`: single-coloring end-homogeneity theorems.
- `Finset.exists_nontrivial_isGovernedByOn`: positive and negative separation witness for
  `Finset.IsGovernedByOn` on `Fin 3` and `Bool`.
- `Finset.not_exists_isGovernedByOn_single_unit`: sharpness counterexample for `[Nontrivial Γ]`.
-/

public section

namespace Finset

private lemma mul_sub_one_add_two_le {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    a * (b - 1) + 2 ≤ a * b := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le' hb
  rw [Nat.add_sub_cancel, Nat.mul_succ]; omega

section Helpers

variable {V : Type*} [LinearOrder V]

private lemma orderEmbOfFin_cons_max {k : ℕ} {S : Finset V} (hS : S.card = k) {y : V}
    (hSy : ∀ x ∈ S, x < y) (hy : y ∉ S) (hcard : (S.cons y hy).card = k + 1)
    (i : Fin (k + 1)) :
    (S.cons y hy).orderEmbOfFin hcard i =
      if hi : (i : ℕ) < k then S.orderEmbOfFin hS ⟨i, hi⟩ else y := by
  let φ : Fin (k + 1) → V := fun j ↦
    if hj : (j : ℕ) < k then S.orderEmbOfFin hS ⟨j, hj⟩ else y
  have hmem : ∀ j, φ j ∈ S.cons y hy := fun j ↦ by
    dsimp only [φ]; split_ifs with hj
    · exact mem_cons_of_mem (S.orderEmbOfFin_mem hS ⟨j, hj⟩)
    · exact mem_cons_self y S
  have hmono : StrictMono φ := fun a b hab ↦ by
    have hab' : (a : ℕ) < (b : ℕ) := hab
    dsimp only [φ]; split_ifs with ha hb hb
    · exact (S.orderEmbOfFin hS).strictMono (Fin.mk_lt_mk.mpr hab')
    · exact hSy _ (S.orderEmbOfFin_mem hS ⟨a, ha⟩)
    · omega
    · omega
  exact (congrFun (orderEmbOfFin_unique hcard hmem hmono) i).symm

private lemma orderEmbOfFin_congr {k₁ k₂ : ℕ} {s t : Finset V} (hst : s = t)
    (hs : s.card = k₁) (ht : t.card = k₂) (i : Fin k₁) (j : Fin k₂) (hij : (i : ℕ) = (j : ℕ)) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht j := by
  subst hst; exact orderEmbOfFin_eq_orderEmbOfFin_iff.mpr hij

private lemma exists_cons_max_of_card_succ {k : ℕ} {e : Finset V} (he : e.card = k + 1) :
    ∃ (S : Finset V) (hS : S.card = k) (y : V) (hy : y ∉ S),
      (∀ x ∈ S, x < y) ∧ S.cons y hy = e ∧
      y = e.orderEmbOfFin he ⟨k, Nat.lt_succ_self k⟩ ∧
      ∀ (i : Fin (k + 1)) (hi : (i : ℕ) < k),
        S.orderEmbOfFin hS ⟨i, hi⟩ = e.orderEmbOfFin he i := by
  let y := e.orderEmbOfFin he ⟨k, Nat.lt_succ_self k⟩
  let S := e.erase y
  have hy_mem : y ∈ e := orderEmbOfFin_mem e he ⟨k, Nat.lt_succ_self k⟩
  have hS : S.card = k := by rw [card_erase_of_mem hy_mem, he, Nat.add_sub_cancel]
  have hy : y ∉ S := notMem_erase y e
  have hSy : ∀ x ∈ S, x < y := by
    intro x hx
    obtain ⟨hxne, hxe⟩ := mem_erase.mp hx
    obtain ⟨j, hj⟩ := Set.mem_range.mp ((e.range_orderEmbOfFin he).symm ▸ mem_coe.mpr hxe)
    have hjlt : j < ⟨k, Nat.lt_succ_self k⟩ :=
      lt_of_le_of_ne (Fin.le_last j) (fun h ↦ hxne (by rw [← hj, h]))
    rw [← hj]; exact (e.orderEmbOfFin he).strictMono hjlt
  have hcons : S.cons y hy = e := by rw [cons_eq_insert, insert_erase hy_mem]
  refine ⟨S, hS, y, hy, hSy, hcons, rfl, fun i hi ↦ ?_⟩
  have hcard : (S.cons y hy).card = k + 1 := by rw [hcons, he]
  have h1 := orderEmbOfFin_cons_max hS hSy hy hcard i
  simp only [hi, ↓reduceDIte] at h1
  exact h1.symm.trans (orderEmbOfFin_congr hcons hcard he i i rfl)

private lemma exists_lt_pair_of_card_two {e : Finset V}
    (he : e.card = 2) : ∃ x y, x < y ∧ e = {x, y} := by
  let x := e.orderEmbOfFin he 0
  let y := e.orderEmbOfFin he 1
  have hxy : x < y := (e.orderEmbOfFin he).strictMono (by decide)
  have hsub : {x, y} ⊆ e := fun a ha ↦ (mem_insert.mp ha).elim
    (fun h ↦ h ▸ orderEmbOfFin_mem e he 0) (fun h ↦ (mem_singleton.mp h) ▸ orderEmbOfFin_mem e he 1)
  exact ⟨x, y, hxy, (eq_of_subset_of_card_le hsub (by rw [card_pair (ne_of_lt hxy), he])).symm⟩

end Helpers

/-! ### 1. Prefix Subsets and Governance (`IsGovernedByOn`) -/

section Governance

variable {V : Type*} [LinearOrder V]

/-- The initial `l`-element subset of `e : Finset V` in the linear order on `V`, obtained by
restricting `e.orderEmbOfFin rfl` along `Fin.castLEEmb hle`. -/
def prefixSub (l : ℕ) {e : Finset V} (hle : l ≤ e.card) : {u : Finset V // u.card = l} :=
  ⟨univ.map ((Fin.castLEEmb hle).trans (e.orderEmbOfFin rfl).toEmbedding),
    by rw [card_map, card_fin]⟩

/-- Definitional equality for `Finset.prefixSub`. -/
lemma prefixSub_def (l : ℕ) {e : Finset V} (hle : l ≤ e.card) :
    prefixSub l hle =
      ⟨univ.map ((Fin.castLEEmb hle).trans (e.orderEmbOfFin rfl).toEmbedding),
        by rw [card_map, card_fin]⟩ := by rfl

/-- Cardinality of the underlying finset of `Finset.prefixSub`. -/
@[simp, grind =]
lemma card_prefixSub (l : ℕ) {e : Finset V} (hle : l ≤ e.card) :
    (prefixSub l hle).1.card = l := (prefixSub l hle).2

/-- Membership characterization for the underlying finset of `Finset.prefixSub l hle`. -/
theorem mem_prefixSub_iff {l : ℕ} {e : Finset V} (hle : l ≤ e.card) {x : V} :
    x ∈ (prefixSub l hle).1 ↔ ∃ i : Fin l, e.orderEmbOfFin rfl (Fin.castLE hle i) = x := by
  simp only [prefixSub, mem_map, mem_univ, Function.Embedding.trans_apply,
    RelEmbedding.coe_toEmbedding, Fin.castLEEmb_apply, true_and]

/-- The initial `l`-element subset `Finset.prefixSub l hle` is contained in `e`. -/
theorem prefixSub_coe_subset (l : ℕ) {e : Finset V} (hle : l ≤ e.card) :
    (prefixSub l hle).1 ⊆ e := fun _ hx ↦ by
  obtain ⟨_, rfl⟩ := (mem_prefixSub_iff hle).mp hx
  exact orderEmbOfFin_mem e rfl _

/-- Order-embedding identification for `Finset.prefixSub l hle`. -/
@[simp]
lemma prefixSub_orderEmbOfFin {l : ℕ} {e : Finset V} (hle : l ≤ e.card)
    (hcard : (prefixSub l hle).1.card = l) (i : Fin l) :
    (prefixSub l hle).1.orderEmbOfFin hcard i = e.orderEmbOfFin rfl (Fin.castLE hle i) := by
  let φ : Fin l → V := fun j ↦ e.orderEmbOfFin rfl (Fin.castLE hle j)
  have hmem : ∀ j, φ j ∈ (prefixSub l hle).1 := fun j ↦ (mem_prefixSub_iff hle).mpr ⟨j, rfl⟩
  have hmono : StrictMono φ :=
    (e.orderEmbOfFin rfl).strictMono.comp (Fin.castLEOrderEmb hle).strictMono
  exact (congrFun (orderEmbOfFin_unique hcard hmem hmono) i).symm

/-- Order-embedding identification for `Finset.prefixSub` relative to an explicit cardinality
witness `he : e.card = r`. -/
lemma prefixSub_orderEmbOfFin_of_card {l r : ℕ} {e : Finset V} (he : e.card = r) (hlr : l ≤ r)
    (hcard : (prefixSub l (hlr.trans_eq he.symm)).1.card = l) (i : Fin l) :
    (prefixSub l (hlr.trans_eq he.symm)).1.orderEmbOfFin hcard i =
      e.orderEmbOfFin he (Fin.castLE hlr i) := by
  rw [prefixSub_orderEmbOfFin]; exact orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl

/-- Taking an initial prefix of an initial prefix agrees with taking the shorter initial prefix
directly. -/
theorem prefixSub_prefixSub {l₁ l₂ : ℕ} {e : Finset V} (h₁ : l₁ ≤ l₂) (h₂ : l₂ ≤ e.card) :
    prefixSub l₁ (h₁.trans_eq (card_prefixSub l₂ h₂).symm) = prefixSub l₁ (h₁.trans h₂) := by
  ext x; rw [mem_prefixSub_iff, mem_prefixSub_iff]
  have hcast : ∀ i : Fin l₁, (prefixSub l₂ h₂).1.orderEmbOfFin rfl
      (Fin.castLE (h₁.trans_eq (card_prefixSub l₂ h₂).symm) i) =
      e.orderEmbOfFin rfl (Fin.castLE (h₁.trans h₂) i) := fun i ↦ by
    have h1 := (orderEmbOfFin_eq_orderEmbOfFin_iff (s := (prefixSub l₂ h₂).1) (h := rfl)
      (h' := card_prefixSub l₂ h₂)
      (i := Fin.castLE (h₁.trans_eq (card_prefixSub l₂ h₂).symm) i)
      (j := Fin.castLE h₁ i)).mpr rfl
    rw [h1, prefixSub_orderEmbOfFin h₂ (card_prefixSub l₂ h₂) (Fin.castLE h₁ i)]; rfl
  constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, (by first | exact (hcast i).symm | exact hcast i)⟩

/-- Full-length `Finset.prefixSub` recovers the original set `e`. -/
theorem prefixSub_self {r : ℕ} {e : Finset V} (he : e.card = r) :
    prefixSub r (le_rfl.trans_eq he.symm) = ⟨e, he⟩ := by
  ext x; rw [mem_prefixSub_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h ▸ orderEmbOfFin_mem e rfl _, fun hx ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Set.mem_range.mp ((e.range_orderEmbOfFin rfl).symm ▸ mem_coe.mpr hx)
  exact ⟨⟨j.1, he ▸ j.2⟩, orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl⟩

/-- Adjoining a new strict upper bound `y` via `Finset.cons` leaves `Finset.prefixSub l`
unchanged. -/
theorem prefixSub_cons_max {l : ℕ} {S : Finset V} (hS : S.card = l) {y : V}
    (hSy : ∀ x ∈ S, x < y) (hy : y ∉ S) (hle : l ≤ (S.cons y hy).card) :
    prefixSub l hle = ⟨S, hS⟩ := by
  ext x; rw [mem_prefixSub_iff]
  have hcard : (S.cons y hy).card = l + 1 := by rw [card_cons, hS]
  have hstep : ∀ i : Fin l,
      (S.cons y hy).orderEmbOfFin rfl (Fin.castLE hle i) = S.orderEmbOfFin hS i := fun i ↦ by
    have h1 := (orderEmbOfFin_eq_orderEmbOfFin_iff (h := rfl) (h' := hcard)
      (s := S.cons y hy) (i := Fin.castLE hle i) (j := ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).mpr rfl
    have h2 := orderEmbOfFin_cons_max hS hSy hy hcard ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    simp only [i.2, ↓reduceDIte] at h2; exact h1.trans h2
  refine ⟨fun ⟨i, h⟩ ↦ h ▸ hstep i ▸ orderEmbOfFin_mem S hS i, fun hx ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Set.mem_range.mp ((S.range_orderEmbOfFin hS).symm ▸ mem_coe.mpr hx)
  exact ⟨i, hstep i⟩

/-- Inserting a new strict upper bound `y` above `S` leaves `Finset.prefixSub l` unchanged. -/
theorem prefixSub_insert_max {l : ℕ} {S : Finset V} (hS : S.card = l) {y : V}
    (hSy : ∀ x ∈ S, x < y) (hle : l ≤ (insert y S).card) : prefixSub l hle = ⟨S, hS⟩ := by
  have hy : y ∉ S := fun h ↦ lt_irrefl y (hSy y h)
  have hcons : S.cons y hy = insert y S := cons_eq_insert y S hy
  have hsub := prefixSub_cons_max hS hSy hy (by rw [hcons]; exact hle)
  ext x; rw [mem_prefixSub_iff, ← hsub, mem_prefixSub_iff]
  constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
  · exact orderEmbOfFin_congr hcons rfl rfl
      (Fin.castLE (by rw [hcons]; exact hle) i) (Fin.castLE hle i) rfl
  · exact orderEmbOfFin_congr hcons.symm rfl rfl
      (Fin.castLE hle i) (Fin.castLE (by rw [hcons]; exact hle) i) rfl

private lemma prefixSub_pair_eq_singleton {a b : V} (hab : a < b)
    (hle : 1 ≤ ({a, b} : Finset V).card) :
    prefixSub 1 hle = ⟨{a}, card_singleton a⟩ := by
  have hsub := prefixSub_insert_max (card_singleton a)
    (fun x hx ↦ by rw [mem_singleton.mp hx]; exact hab) (by rw [pair_comm]; exact hle)
  ext x; rw [mem_prefixSub_iff, ← hsub, mem_prefixSub_iff]
  constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
  · exact orderEmbOfFin_congr (pair_comm b a) rfl rfl
      (Fin.castLE (by rw [pair_comm]; exact hle) i) (Fin.castLE hle i) rfl
  · exact orderEmbOfFin_congr (pair_comm a b) rfl rfl
      (Fin.castLE hle i) (Fin.castLE (by rw [pair_comm]; exact hle) i) rfl

/-- An $r$-uniform coloring `f` is governed on `X : Finset V` by an $l$-uniform coloring `g` if
`l ≤ r` and for every $r$-subset `e ⊆ X`, `f ⟨e, he⟩` depends only on the smallest `l` elements
of `e`, matching `g (prefixSub l _)`. -/
def IsGovernedByOn {Γ : Type*} {r l : ℕ} (f : {e : Finset V // e.card = r} → Γ)
    (g : {e : Finset V // e.card = l} → Γ) (X : Finset V) : Prop :=
  ∃ h : l ≤ r, ∀ ⦃e : Finset V⦄ (he : e.card = r), e ⊆ X →
    f ⟨e, he⟩ = g (prefixSub l (h.trans_eq he.symm))

/-- Definitional equality for `Finset.IsGovernedByOn`. -/
lemma isGovernedByOn_def {Γ : Type*} {r l : ℕ} (f : {e : Finset V // e.card = r} → Γ)
    (g : {e : Finset V // e.card = l} → Γ) (X : Finset V) :
    IsGovernedByOn f g X = (∃ h : l ≤ r, ∀ ⦃e : Finset V⦄ (he : e.card = r), e ⊆ X →
      f ⟨e, he⟩ = g (prefixSub l (h.trans_eq he.symm))) := by rfl

/-- Unfolding characterization of `Finset.IsGovernedByOn`. -/
lemma isGovernedByOn_iff {Γ : Type*} {r l : ℕ} {f : {e : Finset V // e.card = r} → Γ}
    {g : {e : Finset V // e.card = l} → Γ} {X : Finset V} :
    IsGovernedByOn f g X ↔ ∃ h : l ≤ r, ∀ ⦃e : Finset V⦄ (he : e.card = r), e ⊆ X →
      f ⟨e, he⟩ = g (prefixSub l (h.trans_eq he.symm)) := by rfl

/-- Downward subset closure for `Finset.IsGovernedByOn`. -/
theorem IsGovernedByOn.subset {Γ : Type*} {r l : ℕ} {f : {e : Finset V // e.card = r} → Γ}
    {g : {e : Finset V // e.card = l} → Γ} {X Y : Finset V}
    (h : IsGovernedByOn f g X) (hYX : Y ⊆ X) : IsGovernedByOn f g Y := by
  obtain ⟨hlr, hgov⟩ := isGovernedByOn_iff.mp h
  exact isGovernedByOn_iff.mpr ⟨hlr, fun _ he heY ↦ hgov he (heY.trans hYX)⟩

/-- Transitivity of `Finset.IsGovernedByOn`: if `f` is governed by `g` on `X` and `g` is governed
by `h` on `X`, then `f` is governed by `h` on `X`. -/
theorem IsGovernedByOn.trans {Γ : Type*} {r l₁ l₂ : ℕ} {f : {e : Finset V // e.card = r} → Γ}
    {g : {e : Finset V // e.card = l₁} → Γ} {h : {e : Finset V // e.card = l₂} → Γ}
    {X : Finset V} (hfg : IsGovernedByOn f g X) (hgh : IsGovernedByOn g h X) :
    IsGovernedByOn f h X := by
  obtain ⟨hl₁r, h1⟩ := isGovernedByOn_iff.mp hfg
  obtain ⟨hl₂l₁, h2⟩ := isGovernedByOn_iff.mp hgh
  refine isGovernedByOn_iff.mpr ⟨hl₂l₁.trans hl₁r, fun _ he heX ↦ ?_⟩
  let u := prefixSub l₁ (hl₁r.trans_eq he.symm)
  exact (h1 he heX).trans ((h2 u.2 ((prefixSub_coe_subset l₁ _).trans heX)).trans
    (congrArg h (prefixSub_prefixSub hl₂l₁ (hl₁r.trans_eq he.symm))))

/-- Postcomposition functoriality of `Finset.IsGovernedByOn` along `φ : Γ → Γ'`. -/
theorem IsGovernedByOn.comp {Γ Γ' : Type*} {r l : ℕ} {f : {e : Finset V // e.card = r} → Γ}
    {g : {e : Finset V // e.card = l} → Γ} {X : Finset V}
    (h : IsGovernedByOn f g X) (φ : Γ → Γ') : IsGovernedByOn (φ ∘ f) (φ ∘ g) X := by
  obtain ⟨hlr, hgov⟩ := isGovernedByOn_iff.mp h
  exact isGovernedByOn_iff.mpr ⟨hlr, fun _ he heX ↦ congrArg φ (hgov he heX)⟩

/-- Every $r$-uniform coloring governs itself on every subset `X : Finset V`. -/
theorem isGovernedByOn_self {Γ : Type*} {r : ℕ} (f : {e : Finset V // e.card = r} → Γ)
    (X : Finset V) : IsGovernedByOn f f X :=
  isGovernedByOn_iff.mpr ⟨le_rfl, fun _ he _ ↦ congrArg f (prefixSub_self he).symm⟩

/-- Monochromaticity transfers upward from a governing coloring `g` to the governed coloring `f`
on `X`. -/
theorem IsUniformMono.of_isGovernedByOn {Γ : Type*} {r l : ℕ}
    {f : {e : Finset V // e.card = r} → Γ} {g : {e : Finset V // e.card = l} → Γ}
    {c : Γ} {X : Finset V} (hmono : IsUniformMono l g c X) (hgov : IsGovernedByOn f g X) :
    IsUniformMono r f c X := by
  rw [isUniformMono_iff] at hmono ⊢
  obtain ⟨_, hg⟩ := isGovernedByOn_iff.mp hgov
  intro e he heX; rw [hg he heX]
  exact hmono _ (card_prefixSub l _) ((prefixSub_coe_subset l _).trans heX)

end Governance

/-! ### 2. End-Homogeneity Theorems -/

section EndHomogeneity

private lemma exists_insert_prefixSub {V : Type*} [LinearOrder V] {k : ℕ} {e : Finset V}
    (he : e.card = k + 1) :
    ∃ d ∈ e, (∀ x ∈ (prefixSub k (by omega : k ≤ e.card)).1, x < d) ∧
      insert d (prefixSub k (by omega : k ≤ e.card)).1 = e := by
  obtain ⟨S, hS, d, hdS, hSd, hcons, -, -⟩ := exists_cons_max_of_card_succ he
  have hpre : prefixSub k (by omega : k ≤ e.card) = ⟨S, hS⟩ := by
    have hsub := prefixSub_cons_max hS hSd hdS (by rw [hcons, he]; exact Nat.le_succ k)
    ext x; rw [mem_prefixSub_iff, ← hsub, mem_prefixSub_iff]
    constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
    · exact orderEmbOfFin_congr hcons rfl rfl
        (Fin.castLE (by rw [hcons, he]; exact Nat.le_succ k) i)
        (Fin.castLE (by omega : k ≤ e.card) i) rfl
    · exact orderEmbOfFin_congr hcons.symm rfl rfl
        (Fin.castLE (by omega : k ≤ e.card) i)
        (Fin.castLE (by rw [hcons, he]; exact Nat.le_succ k) i) rfl
  have hpre1 : (prefixSub k (by omega : k ≤ e.card)).1 = S := congrArg Subtype.val hpre
  refine ⟨d, hcons ▸ mem_cons_self _ _, fun x hx ↦ hSd x (hpre1 ▸ hx), ?_⟩
  rw [hpre1, ← cons_eq_insert d S hdS, hcons]

private lemma isGovernedByOn_of_prefix_cond {V Γ : Type*} [LinearOrder V] {r l : ℕ}
    {f : {e : Finset V // e.card = r} → Γ} {g : {e : Finset V // e.card = l} → Γ}
    {Z A : Finset V} (hlr : l ≤ r)
    (hcond : ∀ ⦃e : Finset V⦄ (he : e.card = r) (hle : l ≤ e.card),
      e ⊆ Z ∪ A → (prefixSub l hle).1 ⊆ Z → f ⟨e, he⟩ = g (prefixSub l hle)) :
    IsGovernedByOn f g Z :=
  isGovernedByOn_iff.mpr ⟨hlr, fun _ he heZ ↦
    hcond he (hlr.trans_eq he.symm) (heZ.trans subset_union_left)
      ((prefixSub_coe_subset l _).trans heZ)⟩

private lemma choose_governed_extension {V Γ : Type*} [LinearOrder V] [Fintype Γ] [Nonempty Γ]
    {Z A D'' : Finset V} {r Rnext : ℕ} (hr : 2 ≤ r) (hRnext : 1 ≤ Rnext)
    {znext : V} (hznext_A : znext ∈ A) (hZA_lt : ∀ z ∈ Z, ∀ a ∈ A, z < a) (hD''A : D'' ⊆ A)
    {f : {e : Finset V // e.card = r} → Γ}
    {f' : {e : Finset V // e.card = r - 1} → Γ}
    (hcond1 : ∀ ⦃e : Finset V⦄ (he : e.card = r) (hle : r - 1 ≤ e.card),
      e ⊆ Z ∪ A → (prefixSub (r - 1) hle).1 ⊆ Z → f ⟨e, he⟩ = f' (prefixSub (r - 1) hle))
    (hlt : (Fintype.card Γ) ^ (Z.card.choose (r - 2)) * (Rnext - 1) < D''.card) :
    ∃ (A' : Finset V) (f'' : {e : Finset V // e.card = r - 1} → Γ),
      A' ⊆ D'' ∧ Rnext ≤ A'.card ∧
      (∀ (u : {e : Finset V // e.card = r - 1}), u.1 ⊆ Z → f'' u = f' u) ∧
      (∀ ⦃e : Finset V⦄ (he : e.card = r) (hle : r - 1 ≤ e.card),
        e ⊆ insert znext Z ∪ A' → (prefixSub (r - 1) hle).1 ⊆ insert znext Z →
        f ⟨e, he⟩ = f'' (prefixSub (r - 1) hle)) := by
  classical
  have hznext_nmem_Z : znext ∉ Z := fun hz ↦ lt_irrefl znext (hZA_lt znext hz znext hznext_A)
  let Φ (d'' : V) (S : Z.powersetCard (r - 2)) : Γ :=
    if h : (insert d'' (insert znext S.1)).card = r then
      f ⟨insert d'' (insert znext S.1), h⟩
    else Classical.arbitrary Γ
  have hcod_card : (univ : Finset (Z.powersetCard (r - 2) → Γ)).card =
      (Fintype.card Γ) ^ (Z.card.choose (r - 2)) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_powersetCard]
  have hmaps : ∀ d'' ∈ D'', Φ d'' ∈ (univ : Finset (Z.powersetCard (r - 2) → Γ)) :=
    fun _ _ ↦ mem_univ _
  obtain ⟨hstar, -, hAnext_card⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    hmaps (by rwa [hcod_card])
  let A' := D''.filter fun d'' ↦ Φ d'' = hstar
  have hA'D'' : A' ⊆ D'' := filter_subset _ _
  have hA'A : A' ⊆ A := hA'D''.trans hD''A
  have hA'card : Rnext ≤ A'.card := by change Rnext - 1 < A'.card at hAnext_card; omega
  let f'' : {e : Finset V // e.card = r - 1} → Γ := fun u ↦
    if hu : znext ∈ u.1 ∧ u.1.erase znext ⊆ Z then
      hstar ⟨u.1.erase znext, mem_powersetCard.mpr
        ⟨hu.2, by rw [card_erase_of_mem hu.1, u.2]; omega⟩⟩
    else f' u
  refine ⟨A', f'', hA'D'', hA'card, fun u huZ ↦ ?_, fun e he hle hesub hpre ↦ ?_⟩
  · have hnmem : znext ∉ u.1 := fun h ↦ hznext_nmem_Z (huZ h)
    simp only [f'', hnmem, false_and, ↓reduceDIte]
  · by_cases hz_pre : znext ∈ (prefixSub (r - 1) hle).1
    · obtain ⟨d, hd_e, hUd, hd_ins⟩ := exists_insert_prefixSub (by omega : e.card = (r - 1) + 1)
      have hzd : znext < d := hUd znext hz_pre
      have hdA' : d ∈ A' := by
        rcases mem_union.mp (hesub hd_e) with hdZ' | hdA'
        · exfalso
          have hle_z : d ≤ znext := (mem_insert.mp hdZ').elim le_of_eq
            (fun h ↦ le_of_lt (hZA_lt d h znext hznext_A))
          exact lt_irrefl _ (lt_of_lt_of_le hzd hle_z)
        · exact hdA'
      let U := (prefixSub (r - 1) hle).1
      let S := U.erase znext
      have hSZ : S ⊆ Z := fun x hx ↦
        (mem_insert.mp (hpre (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have hScard : S.card = r - 2 := by rw [card_erase_of_mem hz_pre, card_prefixSub]; omega
      have he_eq : insert d (insert znext S) = e := by rw [insert_erase hz_pre]; exact hd_ins
      have hS_pow : S ∈ Z.powersetCard (r - 2) := mem_powersetCard.mpr ⟨hSZ, hScard⟩
      have hval := congrFun (mem_filter.mp hdA').2 ⟨S, hS_pow⟩
      dsimp only [Φ] at hval
      have hins_card : (insert d (insert znext S)).card = r := by rw [he_eq, he]
      have hval' : f ⟨insert d (insert znext S), hins_card⟩ = hstar ⟨S, hS_pow⟩ := by
        simpa [hins_card] using hval
      have hf_eq : f ⟨e, he⟩ = f ⟨insert d (insert znext S), hins_card⟩ :=
        congrArg f (Subtype.ext he_eq.symm)
      have hf''_eq : f'' (prefixSub (r - 1) hle) = hstar ⟨S, hS_pow⟩ := by
        dsimp only [f'']; split_ifs with hu
        · rfl
        · exact absurd ⟨hz_pre, hSZ⟩ hu
      rw [hf_eq, hf''_eq, hval']
    · have hpreZ : (prefixSub (r - 1) hle).1 ⊆ Z := fun x hx ↦
        (mem_insert.mp (hpre hx)).resolve_left fun hxz ↦ hz_pre (hxz ▸ hx)
      have heZA : e ⊆ Z ∪ A := hesub.trans
        (union_subset (insert_subset_iff.mpr ⟨subset_union_right hznext_A, subset_union_left⟩)
          (hA'A.trans subset_union_right))
      rw [hcond1 he hle heZA hpreZ]
      dsimp only [f'']; split_ifs with hu
      · exact absurd hu.1 hz_pre
      · rfl

private lemma init_governed_singleton {V Γ : Type*} [LinearOrder V] [Fintype Γ] [Nonempty Γ]
    {X : Finset V} (hXne : X.Nonempty) {r B : ℕ} (hr : 2 ≤ r) (hB : 1 ≤ B)
    (f : {e : Finset V // e.card = r} → Γ)
    (hr2_bound : r = 2 → Fintype.card Γ * (B - 1) < (X.erase (X.min' hXne)).card)
    (hr3_bound : 3 ≤ r → B ≤ (X.erase (X.min' hXne)).card) :
    ∃ (A : Finset V) (f' : {e : Finset V // e.card = r - 1} → Γ),
      A ⊆ X.erase (X.min' hXne) ∧ B ≤ A.card ∧
      (∀ ⦃e : Finset V⦄ (he : e.card = r) (hle : r - 1 ≤ e.card),
        e ⊆ {X.min' hXne} ∪ A → (prefixSub (r - 1) hle).1 ⊆ {X.min' hXne} →
        f ⟨e, he⟩ = f' (prefixSub (r - 1) hle)) := by
  classical
  let z₁ := X.min' hXne
  by_cases hr2 : r = 2
  · subst hr2
    let col : V → Γ := fun a ↦
      if haz : z₁ = a then Classical.arbitrary Γ else f ⟨{z₁, a}, card_pair haz⟩
    have hmaps : ∀ a ∈ X.erase z₁, col a ∈ (univ : Finset Γ) := fun _ _ ↦ mem_univ _
    obtain ⟨γ₀, -, hAcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      hmaps (by rw [card_univ]; exact hr2_bound rfl)
    let A := (X.erase z₁).filter fun a ↦ col a = γ₀
    have hAcard' : B ≤ A.card := by change B - 1 < A.card at hAcard; omega
    refine ⟨A, fun _ ↦ γ₀, filter_subset _ _, hAcard', fun e he hle hesub hpre ↦ ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := exists_lt_pair_of_card_two he
    have ha_pre : a ∈ (prefixSub (2 - 1) hle).1 := by
      have h1 : (prefixSub 1 hle).1 = {a} :=
        congrArg Subtype.val (prefixSub_pair_eq_singleton hab hle)
      have h2 : a ∈ ({a} : Finset V) := mem_singleton_self a
      rwa [← h1] at h2
    have ha_eq : a = z₁ := mem_singleton.mp (hpre ha_pre)
    subst ha_eq
    have hbA : b ∈ A :=
      (mem_union.mp (hesub (mem_insert_of_mem (mem_singleton_self b)))).resolve_left
        fun hbz ↦ absurd (mem_singleton.mp hbz).symm (ne_of_lt hab)
    have hcol := (mem_filter.mp hbA).2
    have hne : z₁ ≠ b := ne_of_lt hab
    dsimp only [col] at hcol
    split_ifs at hcol with h
    · exact absurd h hne
    · exact hcol
  · refine ⟨X.erase z₁, fun _ ↦ Classical.arbitrary Γ, Subset.rfl, hr3_bound (by omega),
      fun _ _ _ _ hpre ↦ ?_⟩
    have hle' := card_le_card hpre
    rw [card_prefixSub, card_singleton] at hle'
    omega

private def IsSingleSecure {V Γ : Type*} [LinearOrder V] [Fintype Γ]
    (X : Finset V) (r n : ℕ) (f : {e : Finset V // e.card = r} → Γ) (ν : ℕ) : Prop :=
  ∃ (Z A : Finset V) (f' : {e : Finset V // e.card = r - 1} → Γ),
    Z ⊆ X ∧ A ⊆ X ∧ Z.card = ν ∧ (∀ z ∈ Z, ∀ a ∈ A, z < a) ∧
    (∀ ⦃e : Finset V⦄ (he : e.card = r) (hle : r - 1 ≤ e.card),
      e ⊆ Z ∪ A → (prefixSub (r - 1) hle).1 ⊆ Z → f ⟨e, he⟩ = f' (prefixSub (r - 1) hle)) ∧
    (Fintype.card Γ) ^ (n ^ (r - 2) * (n - ν)) ≤ A.card

private lemma isSingleSecure_one {V Γ : Type*} [LinearOrder V] [Fintype Γ]
    {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) (hΓ2 : 2 ≤ Fintype.card Γ) {X : Finset V}
    (hcard : (Fintype.card Γ) ^ (n ^ (r - 1)) ≤ X.card)
    (f : {e : Finset V // e.card = r} → Γ) :
    IsSingleSecure X r n f 1 := by
  have hΓ_pos : 1 ≤ Fintype.card Γ := by omega
  have hΓ_ne : Nonempty Γ := Fintype.card_pos_iff.mp hΓ_pos
  have hn_pos : 1 ≤ n := by omega
  have hXne : X.Nonempty := card_pos.mp ((Nat.one_le_pow _ _ hΓ_pos).trans hcard)
  let z₁ := X.min' hXne
  have hz₁X : z₁ ∈ X := min'_mem X hXne
  let B := (Fintype.card Γ) ^ (n ^ (r - 2) * (n - 1))
  have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ hΓ_pos
  have hr2_b : r = 2 → Fintype.card Γ * (B - 1) < (X.erase z₁).card := by
    intro hr2; subst hr2
    have hpow : (Fintype.card Γ) ^ (n ^ (2 - 1)) = Fintype.card Γ * B := by
      have hexp : n ^ (2 - 1) = (n - 1) + 1 := by simp; omega
      rw [hexp, pow_succ']; simp [B]
    have hdiff := mul_sub_one_add_two_le hΓ2 hB_pos
    rw [card_erase_of_mem hz₁X]; omega
  have hr3_b : 3 ≤ r → B ≤ (X.erase z₁).card := by
    intro hr3
    have hsplit : n ^ (r - 1) = n ^ (r - 2) + n ^ (r - 2) * (n - 1) := by
      have hr1 : r - 1 = (r - 2) + 1 := by omega
      calc n ^ (r - 1) = n ^ ((r - 2) + 1) := by rw [hr1]
        _ = n ^ (r - 2) * n := pow_succ _ _
        _ = n ^ (r - 2) * (1 + (n - 1)) := by rw [Nat.add_sub_cancel' hn_pos]
        _ = n ^ (r - 2) + n ^ (r - 2) * (n - 1) := by rw [mul_add, mul_one]
    have hge2 : 2 ≤ (Fintype.card Γ) ^ (n ^ (r - 2)) :=
      hΓ2.trans ((pow_one _).symm.trans_le
        (Nat.pow_le_pow_right hΓ_pos (Nat.one_le_pow _ _ hn_pos)))
    have hX_ge : 2 * B ≤ X.card :=
      (Nat.mul_le_mul_right B hge2).trans ((by rw [← pow_add, ← hsplit]; exact hcard))
    rw [card_erase_of_mem hz₁X]; omega
  obtain ⟨A, f', hAer, hAB, hcond1⟩ := init_governed_singleton hXne hr hB_pos f hr2_b hr3_b
  refine ⟨{z₁}, A, f', singleton_subset_iff.mpr hz₁X, hAer.trans (erase_subset z₁ X),
    card_singleton z₁, fun z hz a ha ↦ ?_, hcond1, hAB⟩
  rw [mem_singleton.mp hz]
  exact lt_of_le_of_ne (min'_le X a (mem_of_mem_erase (hAer ha))) (mem_erase.mp (hAer ha)).1.symm

private lemma isSingleSecure_succ {V Γ : Type*} [LinearOrder V] [Fintype Γ]
    {X : Finset V} {r n ν : ℕ} (hr : 2 ≤ r) (hν1 : 1 ≤ ν) (hνn : ν < n)
    (hΓ2 : 2 ≤ Fintype.card Γ) (f : {e : Finset V // e.card = r} → Γ)
    (hsec : IsSingleSecure X r n f ν) :
    IsSingleSecure X r n f (ν + 1) := by
  obtain ⟨Z, A, f', hZX, hAX, hZcard, hZA_lt, hcond1, hAcard⟩ := hsec
  have hΓ_pos : 1 ≤ Fintype.card Γ := by omega
  have hΓ_ne : Nonempty Γ := Fintype.card_pos_iff.mp hΓ_pos
  have hn_pos : 1 ≤ n := by omega
  let Rnext := (Fintype.card Γ) ^ (n ^ (r - 2) * (n - (ν + 1)))
  have hRnext_pos : 1 ≤ Rnext := Nat.one_le_pow _ _ hΓ_pos
  have hbase_eq : (Fintype.card Γ) ^ (n ^ (r - 2) * (n - ν)) =
      (Fintype.card Γ) ^ (n ^ (r - 2)) * Rnext := by
    have h1 : n ^ (r - 2) * (n - ν) = n ^ (r - 2) + n ^ (r - 2) * (n - (ν + 1)) := by
      have hnv : n - ν = 1 + (n - (ν + 1)) := by omega
      rw [hnv, mul_add, mul_one]
    simp only [Rnext, h1, pow_add]
  have hpow_ge2 : 2 ≤ (Fintype.card Γ) ^ (n ^ (r - 2)) :=
    hΓ2.trans ((pow_one _).symm.trans_le
      (Nat.pow_le_pow_right hΓ_pos (Nat.one_le_pow _ _ hn_pos)))
  have hAne : A.Nonempty := card_pos.mp ((Nat.one_le_pow _ _ hΓ_pos).trans hAcard)
  let znext := A.min' hAne
  have hznext_A : znext ∈ A := min'_mem A hAne
  have hZ_lt_znext : ∀ x ∈ Z, x < znext := fun x hx ↦ hZA_lt x hx znext hznext_A
  have hznext_nmem_Z : znext ∉ Z := fun h ↦ lt_irrefl znext (hZ_lt_znext znext h)
  let D'' := A.erase znext
  have hD''card : D''.card = A.card - 1 := card_erase_of_mem hznext_A
  have hznext_lt_D'' : ∀ d'' ∈ D'', znext < d'' := fun d'' hd'' ↦
    lt_of_le_of_ne (min'_le A d'' (mem_of_mem_erase hd'')) (mem_erase.mp hd'').1.symm
  have hlt_D'' : (Fintype.card Γ) ^ (Z.card.choose (r - 2)) * (Rnext - 1) < D''.card := by
    have hcod_le : (Fintype.card Γ) ^ (Z.card.choose (r - 2)) ≤ (Fintype.card Γ) ^ (n ^ (r - 2)) :=
      Nat.pow_le_pow_right hΓ_pos (hZcard ▸ (Nat.choose_le_pow ν (r - 2)).trans
        (Nat.pow_le_pow_left (le_of_lt hνn) _))
    have hC_pos : 1 ≤ (Fintype.card Γ) ^ (Z.card.choose (r - 2)) := Nat.one_le_pow _ _ hΓ_pos
    have h1 : (Fintype.card Γ) ^ (Z.card.choose (r - 2)) * (Rnext - 1) <
        (Fintype.card Γ) ^ (n ^ (r - 2)) * Rnext - 1 := by
      rcases eq_or_lt_of_le hC_pos with hC1 | hC2
      · rw [← hC1, one_mul]
        have h2R : 2 * Rnext ≤ (Fintype.card Γ) ^ (n ^ (r - 2)) * Rnext :=
          Nat.mul_le_mul_right Rnext hpow_ge2
        omega
      · have hC_mul := mul_sub_one_add_two_le hC2 hRnext_pos
        have hCR := Nat.mul_le_mul_right Rnext hcod_le
        omega
    have h2 : (Fintype.card Γ) ^ (n ^ (r - 2)) * Rnext ≤ A.card := by rwa [← hbase_eq]
    rw [hD''card]; omega
  obtain ⟨A', f'', hA'D'', hA'card, -, hf''_cond⟩ := choose_governed_extension hr hRnext_pos
    hznext_A hZA_lt (erase_subset znext A) hcond1 hlt_D''
  refine ⟨insert znext Z, A', f'', insert_subset_iff.mpr ⟨hAX hznext_A, hZX⟩,
    hA'D''.trans ((erase_subset znext A).trans hAX),
    by rw [card_insert_of_notMem hznext_nmem_Z, hZcard], ?_, hf''_cond, hA'card⟩
  intro w hw a ha
  rcases mem_insert.mp hw with rfl | hwZ
  · exact hznext_lt_D'' a (hA'D'' ha)
  · exact hZA_lt w hwZ a (erase_subset znext A (hA'D'' ha))

/-- Single-coloring end-homogeneity under `[Nonempty Γ]` and explicit `n ≤ X.card`: if
`2 ≤ r ≤ n`, `n ≤ X.card`, and `(Fintype.card Γ) ^ (n ^ (r - 1)) ≤ X.card`, then every
`r`-uniform coloring `f` into `Γ` is governed on some `n`-subset `Z ⊆ X` by an `(r - 1)`-uniform
coloring `f'`. -/
theorem exists_isGovernedByOn_single_of_card_le
    {V Γ : Type*} [LinearOrder V] [Fintype Γ] [Nonempty Γ]
    {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) {X : Finset V}
    (hnX : n ≤ X.card) (hcard : (Fintype.card Γ) ^ (n ^ (r - 1)) ≤ X.card)
    (f : {e : Finset V // e.card = r} → Γ) :
    ∃ (Z : Finset V) (f' : {e : Finset V // e.card = r - 1} → Γ),
      Z ⊆ X ∧ Z.card = n ∧ IsGovernedByOn f f' Z := by
  by_cases hΓ1 : Fintype.card Γ = 1
  · have hsub : Subsingleton Γ := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hΓ1)
    obtain ⟨Z, hZX, hZcard⟩ := exists_subset_card_eq hnX
    exact ⟨Z, fun _ ↦ Classical.arbitrary Γ, hZX, hZcard,
      isGovernedByOn_iff.mpr ⟨by omega, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
  · have hΓ2 : 2 ≤ Fintype.card Γ := by have hpos := Fintype.card_pos (α := Γ); omega
    have hsec_rec : ∀ ν, 1 ≤ ν → ν ≤ n → IsSingleSecure X r n f ν := by
      intro ν hν1 hνn; induction ν with
      | zero => omega
      | succ m ih => cases m with
        | zero => exact isSingleSecure_one hr hrn hΓ2 hcard f
        | succ k =>
          exact isSingleSecure_succ hr (by omega) (by omega) hΓ2 f (ih (by omega) (by omega))
    obtain ⟨Z, _, f', hZX, _, hZcard, _, hcond1, -⟩ := hsec_rec n (by omega) le_rfl
    exact ⟨Z, f', hZX, hZcard, isGovernedByOn_of_prefix_cond (by omega) hcond1⟩

/-- Single-coloring end-homogeneity for nontrivial finite palettes `[Nontrivial Γ]`: if
`2 ≤ r ≤ n` and `(Fintype.card Γ) ^ (n ^ (r - 1)) ≤ X.card`, then every `r`-uniform coloring
`f` into `Γ` is governed on some `n`-subset `Z ⊆ X` by an `(r - 1)`-uniform coloring `f'`. -/
theorem exists_isGovernedByOn_single
    {V Γ : Type*} [LinearOrder V] [Fintype Γ] [Nontrivial Γ]
    {r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) {X : Finset V}
    (hcard : (Fintype.card Γ) ^ (n ^ (r - 1)) ≤ X.card)
    (f : {e : Finset V // e.card = r} → Γ) :
    ∃ (Z : Finset V) (f' : {e : Finset V // e.card = r - 1} → Γ),
      Z ⊆ X ∧ Z.card = n ∧ IsGovernedByOn f f' Z := by
  have hn_le_two : n ≤ 2 ^ (n ^ (r - 1)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow (by omega) n))
  exact exists_isGovernedByOn_single_of_card_le hr hrn
    (hn_le_two.trans ((Nat.pow_le_pow_left Fintype.one_lt_card _).trans hcard)) hcard f

/-- Convenience specialization of `Finset.exists_isGovernedByOn_single` to `Fin N`. -/
theorem exists_isGovernedByOn_single_fin
    {Γ : Type*} [Fintype Γ] [Nontrivial Γ]
    {N r n : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcard : (Fintype.card Γ) ^ (n ^ (r - 1)) ≤ N)
    (f : {e : Finset (Fin N) // e.card = r} → Γ) :
    ∃ (Z : Finset (Fin N)) (f' : {e : Finset (Fin N) // e.card = r - 1} → Γ),
      Z.card = n ∧ IsGovernedByOn f f' Z := by
  obtain ⟨Z, f', _, hZcard, hgov⟩ := exists_isGovernedByOn_single hr hrn
    (X := (univ : Finset (Fin N))) (by simpa using hcard) f
  exact ⟨Z, f', hZcard, hgov⟩

end EndHomogeneity

/-! ### 3. Separation Witnesses and Boundary Counterexamples -/

section Witnesses

/-- Positive and negative separation witnesses for `Finset.IsGovernedByOn` on the nontrivial
carriers `Fin 3` and `Bool`. -/
theorem exists_nontrivial_isGovernedByOn :
    Nontrivial (Fin 3) ∧ Nontrivial Bool ∧
      (∃ (f : {e : Finset (Fin 3) // e.card = 2} → Bool)
         (g : {e : Finset (Fin 3) // e.card = 1} → Bool), IsGovernedByOn f g univ) ∧
      (∃ f : {e : Finset (Fin 3) // e.card = 2} → Bool,
        ¬ ∃ g : {e : Finset (Fin 3) // e.card = 1} → Bool, IsGovernedByOn f g univ) := by
  refine ⟨inferInstance, inferInstance,
    ⟨fun e ↦ decide ((0 : Fin 3) ∈ e.1), fun u ↦ decide ((0 : Fin 3) ∈ u.1), ?_⟩,
    ⟨fun e ↦ decide ((2 : Fin 3) ∈ e.1), ?_⟩⟩
  · refine isGovernedByOn_iff.mpr ⟨by omega, fun e he _ ↦ ?_⟩
    obtain ⟨a, b, hab, rfl⟩ := exists_lt_pair_of_card_two he
    have hpre : (prefixSub 1 (by omega : 1 ≤ ({a, b} : Finset (Fin 3)).card)).1 = {a} :=
      congrArg Subtype.val (prefixSub_pair_eq_singleton hab _)
    fin_cases a <;> fin_cases b <;> simp_all
  · rintro ⟨g, hgov⟩
    obtain ⟨_, hg⟩ := isGovernedByOn_iff.mp hgov
    have h01 := hg (by decide : ({0, 1} : Finset (Fin 3)).card = 2) (subset_univ _)
    have h02 := hg (by decide : ({0, 2} : Finset (Fin 3)).card = 2) (subset_univ _)
    have hp1 : prefixSub 1 (by decide : 1 ≤ ({0, 1} : Finset (Fin 3)).card) = ⟨{0}, rfl⟩ :=
      prefixSub_pair_eq_singleton (by decide : (0 : Fin 3) < 1) _
    have hp2 : prefixSub 1 (by decide : 1 ≤ ({0, 2} : Finset (Fin 3)).card) = ⟨{0}, rfl⟩ :=
      prefixSub_pair_eq_singleton (by decide : (0 : Fin 3) < 2) _
    rw [hp1] at h01; rw [hp2] at h02
    exact absurd (h01.trans h02.symm) (by decide)

/-- Counterexample witnessing why `[Nontrivial Γ]` (or explicit `n ≤ X.card`) is required for the
single-coloring end-homogeneity corollary: at `Γ = Unit`, `N = 1`, `n = r = 2`, the cardinality
bound `1 ^ (2 ^ 1) ≤ 1` holds vacuously while `Fin 1` contains no `2`-element subset. -/
theorem not_exists_isGovernedByOn_single_unit :
    let f : {e : Finset (Fin 1) // e.card = 2} → Unit := fun _ ↦ ()
    (Fintype.card Unit) ^ (2 ^ (2 - 1)) ≤ 1 ∧
      ¬ ∃ (Z : Finset (Fin 1)) (f' : {e : Finset (Fin 1) // e.card = 1} → Unit),
        Z.card = 2 ∧ IsGovernedByOn f f' Z := by
  refine ⟨by simp, ?_⟩
  rintro ⟨Z, _, hZcard, _⟩
  have hle := card_le_univ Z; rw [hZcard, Fintype.card_fin] at hle; omega

end Witnesses

end Finset
