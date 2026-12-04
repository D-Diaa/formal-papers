module

public import PaperLib.Combinatorics.Ramsey.CanonicalEquiv

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Combinatorics.Pigeonhole

/-!
# Classification of Canonical Equivalence Relations and Erdős–Rado Canonical Ramsey Theorem

This module proves the Erdős–Rado classification theorem for canonical equivalence relations on
uniform set families (`2 * k + 1 ≤ X.card` makes `IsCanonicalEquivOn k S X` equivalent to
`IsOrderIsoInvariantOn k S X`, and `canonicalSetoid k I` is unique whenever `2 * k ≤ X.card`,
giving `2 ^ k` canonical equivalence relations), establishes a sharpness counterexample at `2 * k`
on `Fin 4` separating `IsOrderIsoInvariantOn` from `IsCanonicalEquivOn`, proves the Erdős–Rado
canonical Ramsey theorem (`PaperLib.Combinatorics.Ramsey.exists_isErdosRadoCanonical`), and
evaluates `PaperLib.Combinatorics.Ramsey.erdosRadoNumber k n` in the boundary (`n ≤ k`,
`4 ≤ erdosRadoNumber 2 3`) and `1`-uniform regimes (`erdosRadoNumber 1 n = (n - 1) ^ 2 + 1` for
`1 ≤ n`).

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.Combinatorics.Ramsey.isCanonicalEquivOn_zero`,
  `PaperLib.Combinatorics.Ramsey.isOrderIsoInvariantOn_of_card_le_succ`,
  `PaperLib.Combinatorics.Ramsey.canonicalSetoid_eq_iff`,
  `PaperLib.Combinatorics.Ramsey.isCanonicalEquivOn_of_isOrderIsoInvariantOn`,
  `PaperLib.Combinatorics.Ramsey.isCanonicalEquivOn_iff_isOrderIsoInvariantOn`,
  `PaperLib.Combinatorics.Ramsey.canonicalEquivEquiv`,
  `PaperLib.Combinatorics.Ramsey.canonicalEquivEquiv_apply`,
  `PaperLib.Combinatorics.Ramsey.canonicalEquivEquiv_symm_canonicalSetoid`,
  `PaperLib.Combinatorics.Ramsey.card_canonicalEquivSubtype`,
  `PaperLib.Combinatorics.Ramsey.exists_noncanonical_isOrderIsoInvariantOn_fin_four`.
- `PaperLib.Combinatorics.Ramsey.exists_isErdosRadoCanonical`,
  `PaperLib.Combinatorics.Ramsey.isErdosRadoCanonical_erdosRadoNumber`,
  `PaperLib.Combinatorics.Ramsey.erdosRadoNumber_le_iff`,
  `PaperLib.Combinatorics.Ramsey.erdosRadoNumber_mono_target`,
  `PaperLib.Combinatorics.Ramsey.erdosRadoNumber_zero`,
  `PaperLib.Combinatorics.Ramsey.erdosRadoNumber_of_le`,
  `PaperLib.Combinatorics.Ramsey.four_le_erdosRadoNumber_two_three`,
  `PaperLib.Combinatorics.Ramsey.erdosRadoNumber_one_eq`.

## References

- P. Erdős and R. Rado, *A Combinatorial Theorem*, J. London Math. Soc. **25** (1950), 249–255,
  DOI `10.1112/jlms/s1-25.4.249`.
- H. Lefmann and V. Rödl, *On Erdős–Rado numbers*, Combinatorica **15** (1995), 85–104,
  DOI `10.1007/bf01294461`.
- R. L. Graham, B. L. Rothschild, and J. H. Spencer, *Ramsey Theory*, 2nd ed., John Wiley &
  Sons, 1990.
-/

public section

namespace PaperLib.Combinatorics.Ramsey

open Finset

section Helpers

private lemma eq_of_orderEmbOfFin_eq {V : Type*} [LinearOrder V] {k : ℕ}
    {e₁ e₂ : {e : Finset V // e.card = k}}
    (h : ∀ r : Fin k, e₁.1.orderEmbOfFin e₁.2 r = e₂.1.orderEmbOfFin e₂.2 r) : e₁ = e₂ := by
  apply Subtype.ext; rw [← image_orderEmbOfFin_univ e₁.1 e₁.2, ← image_orderEmbOfFin_univ e₂.1 e₂.2]
  exact congrArg (fun f : Fin k → V ↦ Finset.univ.image f) (funext h)

private lemma orderEmbOfFin_image_strictMono {V : Type*} [LinearOrder V] {k : ℕ}
    {f : Fin k → V} (hf : StrictMono f) (hc : (Finset.univ.image f).card = k) (r : Fin k) :
    (Finset.univ.image f).orderEmbOfFin hc r = f r :=
  (congrFun (orderEmbOfFin_unique hc (fun m ↦ mem_image.mpr ⟨m, mem_univ _, rfl⟩) hf) r).symm

private lemma singleton_orderEmbOfFin_zero {V : Type*} [LinearOrder V] (u : V) :
    ({u} : Finset V).orderEmbOfFin (card_singleton u) 0 = u :=
  mem_singleton.mp (({u} : Finset V).orderEmbOfFin_mem (card_singleton u) 0)

private def iDeciderSubset {V : Type*} [LinearOrder V] (k : ℕ) (s : Finset V)
    (hs : s.card = k + 1) (i : Fin k) (sign : ℤˣ) : {e : Finset V // e.card = k} :=
  ⟨s.erase (s.orderEmbOfFin hs (if sign = 1 then i.succ else i.castSucc)),
    by rw [card_erase_of_mem (s.orderEmbOfFin_mem hs _), hs]; rfl⟩

private lemma iDeciderSubset_subset {V : Type*} [LinearOrder V] {k : ℕ} {s : Finset V}
    (hs : s.card = k + 1) (i : Fin k) (sign : ℤˣ) : (iDeciderSubset k s hs i sign).1 ⊆ s :=
  erase_subset _ _

private lemma iDeciderSubset_orderEmbOfFin {V : Type*} [LinearOrder V] {k : ℕ} {s : Finset V}
    (hs : s.card = k + 1) (i : Fin k) (sign : ℤˣ) (j : Fin k) :
    (iDeciderSubset k s hs i sign).1.orderEmbOfFin (iDeciderSubset k s hs i sign).2 j =
      s.orderEmbOfFin hs ((if sign = 1 then i.succ else i.castSucc).succAbove j) :=
  (congrFun (orderEmbOfFin_unique (iDeciderSubset k s hs i sign).2 (fun r ↦ mem_erase.mpr
    ⟨(s.orderEmbOfFin hs).injective.ne (Fin.succAbove_ne _ r), s.orderEmbOfFin_mem hs _⟩)
    ((s.orderEmbOfFin hs).strictMono.comp (Fin.strictMono_succAbove _))) j).symm

private lemma card_union_eq_succ_of_eq_of_ne {V : Type*} [LinearOrder V] {k : ℕ}
    {e₁ e₂ : {e : Finset V // e.card = k}} {i : Fin k}
    (hagree : ∀ j : Fin k, j ≠ i → e₁.1.orderEmbOfFin e₁.2 j = e₂.1.orderEmbOfFin e₂.2 j)
    (hlt : e₁.1.orderEmbOfFin e₁.2 i < e₂.1.orderEmbOfFin e₂.2 i) :
    ∃ hs : (e₁.1 ∪ e₂.1).card = k + 1,
      iDeciderSubset k (e₁.1 ∪ e₂.1) hs i 1 = e₁ ∧
      iDeciderSubset k (e₁.1 ∪ e₂.1) hs i (-1) = e₂ := by
  have hnotmem : ∀ {a b : {e : Finset V // e.card = k}},
      (∀ j ≠ i, a.1.orderEmbOfFin a.2 j = b.1.orderEmbOfFin b.2 j) →
      a.1.orderEmbOfFin a.2 i ≠ b.1.orderEmbOfFin b.2 i → a.1.orderEmbOfFin a.2 i ∉ b.1 := by
    intro a b hag hne hm
    obtain ⟨j, hj⟩ := Set.mem_range.mp ((b.1.range_orderEmbOfFin b.2).symm ▸ mem_coe.mpr hm)
    by_cases hji : j = i
    · exact hne (hj.symm.trans (congrArg (b.1.orderEmbOfFin b.2) hji))
    · have := hag j hji; rw [← this] at hj; exact hji ((a.1.orderEmbOfFin a.2).injective hj)
  have hx₂ : e₂.1.orderEmbOfFin e₂.2 i ∉ e₁.1 :=
    hnotmem (fun j hj ↦ (hagree j hj).symm) (ne_of_gt hlt)
  have hx₁ : e₁.1.orderEmbOfFin e₁.2 i ∉ e₂.1 := hnotmem hagree (ne_of_lt hlt)
  have hu₁ : e₁.1 ∪ e₂.1 = insert (e₂.1.orderEmbOfFin e₂.2 i) e₁.1 := by
    ext y; simp only [mem_union, mem_insert]; refine ⟨?_, ?_⟩
    · rintro (hy | hy); · exact Or.inr hy
      obtain ⟨j, rfl⟩ := Set.mem_range.mp ((e₂.1.range_orderEmbOfFin e₂.2).symm ▸ mem_coe.mpr hy)
      exact if hj : j = i then Or.inl (hj ▸ rfl)
        else Or.inr (hagree j hj ▸ e₁.1.orderEmbOfFin_mem e₁.2 j)
    · rintro (rfl | hy); exacts [Or.inr (e₂.1.orderEmbOfFin_mem e₂.2 i), Or.inl hy]
  have hu₂ : e₁.1 ∪ e₂.1 = insert (e₁.1.orderEmbOfFin e₁.2 i) e₂.1 := by
    ext y; simp only [mem_union, mem_insert]; refine ⟨?_, ?_⟩
    · rintro (hy | hy)
      · obtain ⟨j, rfl⟩ := Set.mem_range.mp ((e₁.1.range_orderEmbOfFin e₁.2).symm ▸ mem_coe.mpr hy)
        exact if hj : j = i then Or.inl (hj ▸ rfl)
          else Or.inr ((hagree j hj).symm ▸ e₂.1.orderEmbOfFin_mem e₂.2 j)
      · exact Or.inr hy
    · rintro (rfl | hy); exacts [Or.inl (e₁.1.orderEmbOfFin_mem e₁.2 i), Or.inr hy]
  have hs : (e₁.1 ∪ e₂.1).card = k + 1 := by rw [hu₁, card_insert_of_notMem hx₂, e₁.2]
  let φ : Fin (k + 1) → V := fun m ↦
    if hm : (m : ℕ) ≤ i.1 then e₁.1.orderEmbOfFin e₁.2 ⟨m.1, lt_of_le_of_lt hm i.2⟩
    else e₂.1.orderEmbOfFin e₂.2 ⟨m.1 - 1, by omega⟩
  have hφ_mono : StrictMono φ := fun a b hab ↦ by
    have hab' : (a : ℕ) < (b : ℕ) := hab; dsimp only [φ]; split_ifs with ha hb hb
    · exact (e₁.1.orderEmbOfFin e₁.2).strictMono (Fin.mk_lt_mk.mpr hab')
    · exact lt_of_le_of_lt ((e₁.1.orderEmbOfFin e₁.2).monotone (Fin.mk_le_mk.mpr ha))
        (lt_of_lt_of_le hlt ((e₂.1.orderEmbOfFin e₂.2).monotone (Fin.mk_le_mk.mpr (by omega))))
    · omega
    · exact (e₂.1.orderEmbOfFin e₂.2).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hemb : ∀ m, (e₁.1 ∪ e₂.1).orderEmbOfFin hs m = φ m := fun m ↦
    (congrFun (orderEmbOfFin_unique hs (fun r ↦ by
      dsimp only [φ]; split_ifs
      · exact mem_union_left _ (e₁.1.orderEmbOfFin_mem e₁.2 _)
      · exact mem_union_right _ (e₂.1.orderEmbOfFin_mem e₂.2 _)) hφ_mono) m).symm
  have h_succ : (e₁.1 ∪ e₂.1).orderEmbOfFin hs i.succ = e₂.1.orderEmbOfFin e₂.2 i := by
    rw [hemb]; dsimp only [φ]; split_ifs with hm
    · rw [Fin.val_succ] at hm; omega
    · exact congrArg (e₂.1.orderEmbOfFin e₂.2) (Fin.ext (by simp))
  have h_cast : (e₁.1 ∪ e₂.1).orderEmbOfFin hs i.castSucc = e₁.1.orderEmbOfFin e₁.2 i := by
    rw [hemb]; dsimp only [φ]; split_ifs with hm
    · rfl
    · rw [Fin.val_castSucc] at hm; exact absurd le_rfl hm
  refine ⟨hs, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (e₁.1 ∪ e₂.1).erase _ = e₁.1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h_succ, hu₁, erase_insert hx₂]
  · change (e₁.1 ∪ e₂.1).erase _ = e₂.1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide : (-1 : ℤˣ) ≠ 1)),
      h_cast, hu₂, erase_insert hx₁]

private def diffIndices {V : Type*} [LinearOrder V] {k : ℕ}
    (e₁ e₂ : {e : Finset V // e.card = k}) : Finset (Fin k) :=
  Finset.univ.filter fun r ↦ e₁.1.orderEmbOfFin e₁.2 r ≠ e₂.1.orderEmbOfFin e₂.2 r

private lemma mem_diffIndices_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {e₁ e₂ : {e : Finset V // e.card = k}} {r : Fin k} :
    r ∈ diffIndices e₁ e₂ ↔ e₁.1.orderEmbOfFin e₁.2 r ≠ e₂.1.orderEmbOfFin e₂.2 r := by
  simp [diffIndices]

private lemma diffIndices_comm {V : Type*} [LinearOrder V] {k : ℕ}
    (e₁ e₂ : {e : Finset V // e.card = k}) : diffIndices e₁ e₂ = diffIndices e₂ e₁ := by
  ext r; simp [diffIndices, ne_comm]

private lemma diffIndices_eq_empty_iff {V : Type*} [LinearOrder V] {k : ℕ}
    {e₁ e₂ : {e : Finset V // e.card = k}} : diffIndices e₁ e₂ = ∅ ↔ e₁ = e₂ :=
  ⟨fun h ↦ eq_of_orderEmbOfFin_eq fun r ↦
      not_ne_iff.mp (mt mem_diffIndices_iff.mpr (by simp [h])),
   fun h ↦ by subst h; ext r; simp [diffIndices]⟩

private lemma orderIsoImage_canonicalOrderIso_iDeciderSubset {V : Type*} [LinearOrder V]
    {k : ℕ} {s₁ s₂ : Finset V} (hs₁ : s₁.card = k + 1) (hs₂ : s₂.card = k + 1)
    (i : Fin k) (u : ℤˣ) :
    (⟨orderIsoImage (canonicalOrderIsoOfCardEq s₁ s₂ (hs₁.trans hs₂.symm))
        (iDeciderSubset_subset hs₁ i u),
      (card_orderIsoImage _ _).trans (iDeciderSubset k s₁ hs₁ i u).2⟩ :
      {e : Finset V // e.card = k}) = iDeciderSubset k s₂ hs₂ i u := by
  let f := canonicalOrderIsoOfCardEq s₁ s₂ (hs₁.trans hs₂.symm)
  apply eq_of_orderEmbOfFin_eq; intro j
  let idx : Fin (k + 1) := if u = 1 then i.succ else i.castSucc
  have hsub : (⟨(iDeciderSubset k s₁ hs₁ i u).1.orderEmbOfFin (iDeciderSubset k s₁ hs₁ i u).2 j,
      iDeciderSubset_subset hs₁ i u ((iDeciderSubset k s₁ hs₁ i u).1.orderEmbOfFin_mem _ j)⟩ : s₁) =
      s₁.orderIsoOfFin hs₁ (idx.succAbove j) := Subtype.ext (iDeciderSubset_orderEmbOfFin hs₁ i u j)
  rw [orderIsoImage_orderEmbOfFin f (iDeciderSubset_subset hs₁ i u)
    (iDeciderSubset k s₁ hs₁ i u).2 j, hsub, orderIso_apply_orderIsoOfFin f hs₁ hs₂,
    iDeciderSubset_orderEmbOfFin hs₂]

private lemma orderIsoImage_orderEmbOfFin_val {V : Type*} [LinearOrder V] {k : ℕ}
    {U W : Finset V} (f : U ≃o W) (w : {e : Finset V // e.card = k}) (hwU : w.1 ⊆ U) (r : Fin k)
    (q : Fin U.card) (hq : U.orderEmbOfFin rfl q = w.1.orderEmbOfFin w.2 r) :
    (orderIsoImage f hwU).orderEmbOfFin ((card_orderIsoImage f hwU).trans w.2) r =
      (f (U.orderIsoOfFin rfl q)).1 := by
  rw [orderIsoImage_orderEmbOfFin f hwU w.2 r]
  exact congrArg (fun z : U ↦ (f z).1) (Subtype.ext hq.symm)

private lemma image_orderEmb_iso {V : Type*} [LinearOrder V] {X U : Finset V}
    (idx : Fin U.card → Fin X.card) (hidx : StrictMono idx) :
    ∃ (W : Finset V) (_ : W ⊆ X) (_ : U.card = W.card) (f : U ≃o W),
      ∀ m : Fin U.card, (f (U.orderIsoOfFin rfl m)).1 = X.orderEmbOfFin rfl (idx m) := by
  let ψ : Fin U.card ↪o V :=
    ⟨⟨fun m ↦ X.orderEmbOfFin rfl (idx m),
      fun _ _ h ↦ hidx.injective ((X.orderEmbOfFin rfl).injective h)⟩,
      fun {_ _} ↦ (X.orderEmbOfFin rfl).le_iff_le.trans hidx.le_iff_le⟩
  let W : Finset V := Finset.univ.image ψ
  have hWX : W ⊆ X := fun _ hv ↦ by
    obtain ⟨m, _, rfl⟩ := mem_image.mp hv; exact X.orderEmbOfFin_mem rfl (idx m)
  have hW : W.card = U.card := by
    rw [card_image_of_injective _ ψ.injective, card_univ, Fintype.card_fin]
  refine ⟨W, hWX, hW.symm, canonicalOrderIsoOfCardEq U W hW.symm, fun m ↦ ?_⟩
  rw [orderIso_apply_orderIsoOfFin _ rfl hW m]
  exact orderEmbOfFin_image_strictMono ψ.strictMono hW m

private lemma exists_gap_below_orderIso {V : Type*} [LinearOrder V]
    {X U : Finset V} (huX : U.card + 1 ≤ X.card) (t : Fin U.card) :
    ∃ (W : Finset V) (_ : W ⊆ X) (_ : U.card = W.card) (f : U ≃o W)
      (W₂ : Finset V) (_ : W₂ ⊆ X) (_ : W.card = W₂.card) (f₂ : W ≃o W₂) (a : V),
      a < (f (U.orderIsoOfFin rfl t)).1 ∧
      (∀ m : Fin U.card, (f₂ (f (U.orderIsoOfFin rfl m))).1 =
        if m = t then a else (f (U.orderIsoOfFin rfl m)).1) := by
  let idx : Fin U.card → Fin X.card := fun m ↦
    ⟨if m < t then (m : ℕ) else (m : ℕ) + 1, by have hm := m.isLt; split_ifs <;> omega⟩
  have hidx : StrictMono idx := fun _ _ hm ↦ by
    rw [Fin.lt_def]; dsimp only [idx]; split_ifs <;> simp only [Fin.lt_def] at * <;> omega
  obtain ⟨W, hWX, hUW, f, hf⟩ := image_orderEmb_iso idx hidx
  let idx₂ : Fin U.card → Fin X.card := fun m ↦ ⟨if m = t then (t : ℕ) else (idx m : ℕ), by
    split_ifs
    · exact lt_trans t.isLt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) huX)
    · exact (idx m).2⟩
  have hidx₂ : StrictMono idx₂ := fun _ _ hm ↦ by
    rw [Fin.lt_def]; dsimp only [idx₂, idx]
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega
  obtain ⟨W₂, hW₂X, hUW₂, f', hf'⟩ := image_orderEmb_iso idx₂ hidx₂
  let f₂ : W ≃o W₂ := canonicalOrderIsoOfCardEq W W₂ (hUW.symm.trans hUW₂)
  refine ⟨W, hWX, hUW, f, W₂, hW₂X, hUW.symm.trans hUW₂, f₂,
    X.orderEmbOfFin rfl ⟨(t : ℕ), by omega⟩, ?_, fun m ↦ ?_⟩
  · rw [hf t, (X.orderEmbOfFin rfl).lt_iff_lt, Fin.lt_def]; simp [idx]
  · change ((f.trans f₂) (U.orderIsoOfFin rfl m)).1 = _
    rw [orderIso_unique (f.trans f₂) f', hf' m, hf m]
    split_ifs with h <;> congr 1 <;> ext <;> simp [idx₂, h]

private lemma exists_replace_coord_lt {V : Type*} [LinearOrder V] {k : ℕ}
    {X : Finset V} {u v : {e : Finset V // e.card = k}} (huX : u.1 ⊆ X) (hvX : v.1 ⊆ X)
    {i₀ : Fin k} (hmax : ∀ r ∈ diffIndices u v, r ≤ i₀)
    (huv : u.1.orderEmbOfFin u.2 i₀ < v.1.orderEmbOfFin v.2 i₀) :
    ∃ u' : {e : Finset V // e.card = k}, u'.1 ⊆ X ∧
      (∀ r : Fin k, u'.1.orderEmbOfFin u'.2 r =
        if r = i₀ then v.1.orderEmbOfFin v.2 i₀ else u.1.orderEmbOfFin u.2 r) ∧
      (diffIndices u' v).card < (diffIndices u v).card := by
  let f : Fin k → V := fun r ↦
    if r = i₀ then v.1.orderEmbOfFin v.2 i₀ else u.1.orderEmbOfFin u.2 r
  have hf_mono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]; split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) (ne_of_lt hab)
    · have hbv : u.1.orderEmbOfFin u.2 b = v.1.orderEmbOfFin v.2 b := by
        by_contra hne; exact not_le_of_gt (ha ▸ hab) (hmax b (mem_diffIndices_iff.mpr hne))
      rw [hbv]; exact (v.1.orderEmbOfFin v.2).strictMono (ha ▸ hab)
    · exact lt_trans ((u.1.orderEmbOfFin u.2).strictMono (hb ▸ hab)) huv
    · exact (u.1.orderEmbOfFin u.2).strictMono hab
  have hc : (Finset.univ.image f).card = k := by
    rw [card_image_of_injective _ hf_mono.injective, card_univ, Fintype.card_fin]
  have hu'e := orderEmbOfFin_image_strictMono hf_mono hc
  have hsub : diffIndices ⟨Finset.univ.image f, hc⟩ v ⊆ (diffIndices u v).erase i₀ := fun r hr ↦ by
    rw [mem_erase, mem_diffIndices_iff]; rw [mem_diffIndices_iff, hu'e r] at hr
    dsimp only [f] at hr; by_cases hri : r = i₀
    · subst hri; simp at hr
    · exact ⟨hri, by rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hri)] at hr⟩
  have hi₀_mem : i₀ ∈ diffIndices u v := mem_diffIndices_iff.mpr (ne_of_lt huv)
  have h1 := card_le_card hsub; rw [card_erase_of_mem hi₀_mem] at h1
  have hpos : 0 < (diffIndices u v).card := card_pos.mpr ⟨i₀, hi₀_mem⟩
  exact ⟨⟨Finset.univ.image f, hc⟩, fun z hz ↦ by
    obtain ⟨r, _, rfl⟩ := mem_image.mp hz; dsimp only [f]; split_ifs
    · exact hvX (v.1.orderEmbOfFin_mem v.2 i₀)
    · exact huX (u.1.orderEmbOfFin_mem u.2 r), hu'e, by omega⟩

end Helpers

section EquivClassificationAndErdosRado

private lemma exists_canonicalSetoid_contra {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X : Finset V}
    (hX : 2 * k + 1 ≤ X.card) (hinv : IsOrderIsoInvariantOn k S X) {I : Finset (Fin k)}
    (hdec : ∀ (i : Fin k) ⦃s : Finset V⦄, s ⊆ X → ∀ (hs : s.card = k + 1),
      S.r (iDeciderSubset k s hs i 1) (iDeciderSubset k s hs i (-1)) ↔ i ∉ I)
    {i₀ : Fin k} (hi₀I : i₀ ∈ I) {u v : {e : Finset V // e.card = k}}
    (huX : u.1 ⊆ X) (hvX : v.1 ⊆ X) (hSuv : S.r u v) (hmax : ∀ r ∈ diffIndices u v, r ≤ i₀)
    (huv : u.1.orderEmbOfFin u.2 i₀ < v.1.orderEmbOfFin v.2 i₀) : False := by
  let U := u.1 ∪ v.1; have hUX : U ⊆ X := union_subset huX hvX
  have hU2k : U.card ≤ 2 * k := (card_union_le u.1 v.1).trans (by rw [u.2, v.2]; omega)
  have huU : u.1 ⊆ U := subset_union_left; have hvU : v.1 ⊆ U := subset_union_right
  have hmem : ∀ z ∈ U, ∃ q : Fin U.card, U.orderEmbOfFin rfl q = z :=
    fun z hz ↦ Set.mem_range.mp ((U.range_orderEmbOfFin rfl).symm ▸ mem_coe.mpr hz)
  obtain ⟨pv, hpv⟩ := hmem (v.1.orderEmbOfFin v.2 i₀) (hvU (v.1.orderEmbOfFin_mem v.2 i₀))
  obtain ⟨W, hWX, hUW, f, W₂, hW₂X, hWW₂, f₂, a, ha_lt, hf₂_eq⟩ :=
    exists_gap_below_orderIso (by omega : U.card + 1 ≤ X.card) pv
  let u' : {e : Finset V // e.card = k} :=
    ⟨orderIsoImage f huU, (card_orderIsoImage f huU).trans u.2⟩
  let v' : {e : Finset V // e.card = k} :=
    ⟨orderIsoImage f hvU, (card_orderIsoImage f hvU).trans v.2⟩
  have hu'W : u'.1 ⊆ W := orderIsoImage_subset f huU
  have hv'W : v'.1 ⊆ W := orderIsoImage_subset f hvU
  have hSu'v' : S.r u' v' :=
    ((isOrderIsoInvariantOn_iff.mp hinv) hUX hWX hUW f u.2 v.2 huU hvU).mp hSuv
  let u'' : {e : Finset V // e.card = k} :=
    ⟨orderIsoImage f₂ hu'W, (card_orderIsoImage f₂ hu'W).trans u'.2⟩
  let v'' : {e : Finset V // e.card = k} :=
    ⟨orderIsoImage f₂ hv'W, (card_orderIsoImage f₂ hv'W).trans v'.2⟩
  have hSu''v'' : S.r u'' v'' :=
    ((isOrderIsoInvariantOn_iff.mp hinv) hWX hW₂X hWW₂ f₂ u'.2 v'.2 hu'W hv'W).mp hSu'v'
  have himg : ∀ (w : {e : Finset V // e.card = k}) (hwU : w.1 ⊆ U)
      (hw'W : orderIsoImage f hwU ⊆ W) (r : Fin k) (q : Fin U.card),
      U.orderEmbOfFin rfl q = w.1.orderEmbOfFin w.2 r →
      (orderIsoImage f₂ hw'W).orderEmbOfFin
        ((card_orderIsoImage f₂ hw'W).trans ((card_orderIsoImage f hwU).trans w.2)) r =
        if q = pv then a else
          (orderIsoImage f hwU).orderEmbOfFin ((card_orderIsoImage f hwU).trans w.2) r := by
    intro w hwU hw'W r q hq
    rw [orderIsoImage_orderEmbOfFin f₂ hw'W ((card_orderIsoImage f hwU).trans w.2) r]
    have hsub : (⟨(orderIsoImage f hwU).orderEmbOfFin ((card_orderIsoImage f hwU).trans w.2) r,
        hw'W ((orderIsoImage f hwU).orderEmbOfFin_mem _ r)⟩ : W) = f (U.orderIsoOfFin rfl q) :=
      Subtype.ext (orderIsoImage_orderEmbOfFin_val f w hwU r q hq)
    rw [hsub, hf₂_eq q, orderIsoImage_orderEmbOfFin_val f w hwU r q hq]
  have hv_not_u : v.1.orderEmbOfFin v.2 i₀ ∉ u.1 := fun hm ↦ by
    obtain ⟨r, hr⟩ := Set.mem_range.mp ((u.1.range_orderEmbOfFin u.2).symm ▸ mem_coe.mpr hm)
    rcases lt_trichotomy r i₀ with hlt | rfl | hgt
    · exact ne_of_lt (lt_trans ((u.1.orderEmbOfFin u.2).strictMono hlt) huv) hr
    · exact ne_of_lt huv hr
    · have hreq : u.1.orderEmbOfFin u.2 r = v.1.orderEmbOfFin v.2 r := by
        by_contra hne; exact not_le_of_gt hgt (hmax r (mem_diffIndices_iff.mpr hne))
      exact ne_of_gt ((v.1.orderEmbOfFin v.2).strictMono hgt) (hreq.symm.trans hr)
  have hu''_eq : u'' = u' := eq_of_orderEmbOfFin_eq fun r ↦ by
    obtain ⟨q, hq⟩ := hmem (u.1.orderEmbOfFin u.2 r) (huU (u.1.orderEmbOfFin_mem u.2 r))
    have hqp : q ≠ pv := fun heq ↦ hv_not_u (hpv ▸ heq ▸ hq ▸ u.1.orderEmbOfFin_mem u.2 r)
    rw [himg u huU hu'W r q hq, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
  have hv''_agree : ∀ r : Fin k, r ≠ i₀ →
      v''.1.orderEmbOfFin v''.2 r = v'.1.orderEmbOfFin v'.2 r := fun r hr ↦ by
    obtain ⟨q, hq⟩ := hmem (v.1.orderEmbOfFin v.2 r) (hvU (v.1.orderEmbOfFin_mem v.2 r))
    have hqp : q ≠ pv :=
      fun heq ↦ hr ((v.1.orderEmbOfFin v.2).injective (hq.symm.trans (heq ▸ hpv)))
    rw [himg v hvU hv'W r q hq, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
  have hv''_lt : v''.1.orderEmbOfFin v''.2 i₀ < v'.1.orderEmbOfFin v'.2 i₀ := by
    rw [himg v hvU hv'W i₀ pv hpv, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      orderIsoImage_orderEmbOfFin_val f v hvU i₀ pv hpv]; exact ha_lt
  rw [hu''_eq] at hSu''v''; obtain ⟨hs, h1, h2⟩ := card_union_eq_succ_of_eq_of_ne hv''_agree hv''_lt
  have hbad := hdec i₀
    (union_subset ((orderIsoImage_subset f₂ hv'W).trans hW₂X) (hv'W.trans hWX)) hs
  rw [h1, h2] at hbad; exact hbad.mp (S.trans (S.symm hSu''v'') hSu'v') hi₀I

/-- Any equivalence relation of arity `0` is canonical on every subset `X : Finset V`. -/
theorem isCanonicalEquivOn_zero {V : Type*} [LinearOrder V]
    (S : Setoid {e : Finset V // e.card = 0}) (X : Finset V) : IsCanonicalEquivOn 0 S X := by
  rw [isCanonicalEquivOn_iff]
  refine ⟨∅, fun e₁ e₂ he₁ he₂ _ _ ↦ ?_⟩
  have h1 := card_eq_zero.mp he₁; have h2 := card_eq_zero.mp he₂; subst h1 h2
  exact iff_of_true (S.refl _) ((canonicalSetoid 0 ∅).refl _)

/-- Any equivalence relation of arity `k` is order-isomorphism invariant on every subset
`X : Finset V` of cardinality at most `k + 1`. -/
theorem isOrderIsoInvariantOn_of_card_le_succ {V : Type*} [LinearOrder V] {k : ℕ}
    (S : Setoid {e : Finset V // e.card = k}) {X : Finset V} (hX : X.card ≤ k + 1) :
    IsOrderIsoInvariantOn k S X := by
  rw [isOrderIsoInvariantOn_iff]; intro A B hAX hBX _ f e₁ e₂ he₁ he₂ he₁A he₂A
  by_cases hAk : A.card ≤ k
  · have h1 := eq_of_subset_of_card_le he₁A (he₁.symm ▸ hAk)
    have h2 := eq_of_subset_of_card_le he₂A (he₂.symm ▸ hAk); subst h1 h2
    exact iff_of_true (S.refl _) (S.refl _)
  · have hAX_eq : A = X := eq_of_subset_of_card_le hAX (by omega)
    have hBX_eq : B = X := eq_of_subset_of_card_le hBX (by omega); subst hAX_eq hBX_eq
    have hf := orderIso_unique f (OrderIso.refl _); subst hf; simp only [orderIsoImage_refl]

/-- Uniqueness of the index subset `I : Finset (Fin k)` in `canonicalSetoid k I` when
`2 * k ≤ X.card`. -/
theorem canonicalSetoid_eq_iff {V : Type*} [LinearOrder V] {k : ℕ} {X : Finset V}
    (hX : 2 * k ≤ X.card) {I₁ I₂ : Finset (Fin k)} :
    (∀ e₁ e₂ : {e : Finset V // e.card = k}, e₁.1 ⊆ X → e₂.1 ⊆ X →
      ((canonicalSetoid k I₁).r e₁ e₂ ↔ (canonicalSetoid k I₂).r e₁ e₂)) ↔ I₁ = I₂ := by
  refine ⟨fun h ↦ ?_, fun h _ _ _ _ ↦ by subst h; rfl⟩
  cases k with
  | zero => exact Subsingleton.elim I₁ I₂
  | succ k' =>
    obtain ⟨s, hsX, hscard⟩ := exists_subset_card_eq (by omega : (k' + 1) + 1 ≤ X.card)
    ext i
    have hdec : ∀ I : Finset (Fin (k' + 1)),
        (canonicalSetoid (k' + 1) I).r (iDeciderSubset (k' + 1) s hscard i 1)
          (iDeciderSubset (k' + 1) s hscard i (-1)) ↔ i ∉ I := fun I ↦ by
      rw [canonicalSetoid_r_iff]; refine ⟨fun hI hi ↦ ?_, fun hi j hj ↦ ?_⟩
      · have heq := hI i hi; rw [iDeciderSubset_orderEmbOfFin, iDeciderSubset_orderEmbOfFin] at heq
        simp only [↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide,
          Fin.succAbove_of_castSucc_lt i.succ i Fin.castSucc_lt_succ,
          Fin.succAbove_of_le_castSucc i.castSucc i le_rfl] at heq
        exact ne_of_lt ((s.orderEmbOfFin hscard).strictMono Fin.castSucc_lt_succ) heq
      · have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
        rw [iDeciderSubset_orderEmbOfFin, iDeciderSubset_orderEmbOfFin]
        simp only [↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide]; congr 1
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [Fin.succAbove_of_castSucc_lt i.succ j
              (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt) Fin.castSucc_lt_succ),
            Fin.succAbove_of_castSucc_lt i.castSucc j (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
        · rw [Fin.succAbove_of_le_castSucc i.succ j (Fin.succ_le_castSucc_iff.mpr hgt),
            Fin.succAbove_of_le_castSucc i.castSucc j
              (le_of_lt (Fin.castSucc_lt_castSucc_iff.mpr hgt))]
    have hiff := h (iDeciderSubset (k' + 1) s hscard i 1) (iDeciderSubset (k' + 1) s hscard i (-1))
      ((iDeciderSubset_subset hscard i 1).trans hsX)
      ((iDeciderSubset_subset hscard i (-1)).trans hsX)
    rw [hdec I₁, hdec I₂] at hiff; exact not_iff_not.mp hiff

/-- **Classification of canonical equivalence relations**: if `2 * k + 1 ≤ X.card` and `S` is
order-isomorphism invariant on `X`, then `S` is Erdős–Rado canonical on `X` (agrees on `X` with
`canonicalSetoid k I` for some `I : Finset (Fin k)`). -/
theorem isCanonicalEquivOn_of_isOrderIsoInvariantOn {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X : Finset V}
    (hX : 2 * k + 1 ≤ X.card) (hinv : IsOrderIsoInvariantOn k S X) :
    IsCanonicalEquivOn k S X := by
  classical
  cases k with
  | zero => exact isCanonicalEquivOn_zero S X
  | succ k' =>
    let k := k' + 1
    obtain ⟨s₀, hs₀X, hs₀card⟩ := exists_subset_card_eq (by omega : k + 1 ≤ X.card)
    let I : Finset (Fin k) := Finset.univ.filter fun i ↦
      ¬ S.r (iDeciderSubset k s₀ hs₀card i 1) (iDeciderSubset k s₀ hs₀card i (-1))
    have hdec : ∀ (i : Fin k) ⦃s : Finset V⦄, s ⊆ X → ∀ (hs : s.card = k + 1),
        S.r (iDeciderSubset k s hs i 1) (iDeciderSubset k s hs i (-1)) ↔ i ∉ I := by
      intro i s hsX hs
      have hiff := (isOrderIsoInvariantOn_iff.mp hinv) hs₀X hsX (hs₀card.trans hs.symm)
        (canonicalOrderIsoOfCardEq s₀ s (hs₀card.trans hs.symm))
        (iDeciderSubset k s₀ hs₀card i 1).2 (iDeciderSubset k s₀ hs₀card i (-1)).2
        (iDeciderSubset_subset hs₀card i 1) (iDeciderSubset_subset hs₀card i (-1))
      rw [orderIsoImage_canonicalOrderIso_iDeciderSubset hs₀card hs i 1,
        orderIsoImage_canonicalOrderIso_iDeciderSubset hs₀card hs i (-1)] at hiff
      simp only [I, mem_filter, mem_univ, true_and, not_not]; exact hiff.symm
    have hstep_agree : ∀ {u v : {e : Finset V // e.card = k}} {i : Fin k},
        u.1 ⊆ X → v.1 ⊆ X → i ∉ I →
        (∀ r : Fin k, r ≠ i → u.1.orderEmbOfFin u.2 r = v.1.orderEmbOfFin v.2 r) → S.r u v := by
      intro u v i huX hvX hi hag
      rcases lt_trichotomy (u.1.orderEmbOfFin u.2 i) (v.1.orderEmbOfFin v.2 i) with hlt | heq | hgt
      · obtain ⟨hs, h1, h2⟩ := card_union_eq_succ_of_eq_of_ne hag hlt
        have hbad := hdec i (union_subset huX hvX) hs; rw [h1, h2] at hbad; exact hbad.mpr hi
      · have huv := eq_of_orderEmbOfFin_eq fun r ↦ if hri : r = i then hri ▸ heq else hag r hri
        subst huv; exact S.refl _
      · obtain ⟨hs, h1, h2⟩ := card_union_eq_succ_of_eq_of_ne (fun r hr ↦ (hag r hr).symm) hgt
        have hbad := hdec i (union_subset hvX huX) hs
        rw [h1, h2] at hbad; exact S.symm (hbad.mpr hi)
    have hind : ∀ m : ℕ, ∀ x y : {e : Finset V // e.card = k}, x.1 ⊆ X → y.1 ⊆ X →
        (diffIndices x y).card ≤ m → (S.r x y ↔ (canonicalSetoid k I).r x y) := by
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro x y hxX hyX hcard
        by_cases hne : (diffIndices x y).Nonempty
        · let i₀ := (diffIndices x y).max' hne
          have hi₀_mem : i₀ ∈ diffIndices x y := max'_mem _ hne
          have hi₀_max : ∀ r ∈ diffIndices x y, r ≤ i₀ := fun r hr ↦ le_max' _ r hr
          by_cases hi₀I : i₀ ∈ I
          · refine iff_of_false (fun hSxy ↦ ?_) (fun hC ↦
              mem_diffIndices_iff.mp hi₀_mem ((canonicalSetoid_r_iff.mp hC) i₀ hi₀I))
            rcases lt_or_gt_of_ne (mem_diffIndices_iff.mp hi₀_mem) with hlt | hgt
            · exact exists_canonicalSetoid_contra hX hinv hdec hi₀I hxX hyX hSxy hi₀_max hlt
            · exact exists_canonicalSetoid_contra hX hinv hdec hi₀I hyX hxX (S.symm hSxy)
                (fun r hr ↦ hi₀_max r (by rwa [diffIndices_comm] at hr)) hgt
          · have hstep_eq : ∀ {u v : {e : Finset V // e.card = k}},
                u.1 ⊆ X → v.1 ⊆ X → (diffIndices u v).card ≤ m →
                (∀ r ∈ diffIndices u v, r ≤ i₀) →
                u.1.orderEmbOfFin u.2 i₀ < v.1.orderEmbOfFin v.2 i₀ →
                (S.r u v ↔ (canonicalSetoid k I).r u v) := fun {u v} huX hvX hcd hmax huv ↦ by
              obtain ⟨u', hu'X, hu'e, hcd'⟩ := exists_replace_coord_lt huX hvX hmax huv
              have hS_uu' : S.r u u' := hstep_agree huX hu'X hi₀I fun r hr ↦ by
                rw [hu'e r, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
              have hC_uu' : (canonicalSetoid k I).r u u' := by
                rw [canonicalSetoid_r_iff]; intro r hr; rw [hu'e r]; split_ifs with heq
                · exact absurd (heq ▸ hr) hi₀I
                · rfl
              have hih := ih (diffIndices u' v).card (lt_of_lt_of_le hcd' hcd) u' v hu'X hvX le_rfl
              exact ⟨fun h ↦ (canonicalSetoid k I).trans hC_uu'
                  (hih.mp (S.trans (S.symm hS_uu') h)),
                fun h ↦ S.trans hS_uu' (hih.mpr ((canonicalSetoid k I).trans
                  ((canonicalSetoid k I).symm hC_uu') h))⟩
            rcases lt_or_gt_of_ne (mem_diffIndices_iff.mp hi₀_mem) with hlt | hgt
            · exact hstep_eq hxX hyX hcard hi₀_max hlt
            · have hrev := hstep_eq hyX hxX (by rw [diffIndices_comm]; exact hcard)
                (fun r hr ↦ hi₀_max r (by rwa [diffIndices_comm] at hr)) hgt
              exact ⟨fun h ↦ (canonicalSetoid k I).symm (hrev.mp (S.symm h)),
                fun h ↦ S.symm (hrev.mpr ((canonicalSetoid k I).symm h))⟩
        · have heq : x = y := diffIndices_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp hne)
          subst heq; exact iff_of_true (S.refl _) ((canonicalSetoid k I).refl _)
    rw [isCanonicalEquivOn_iff]
    exact ⟨I, fun e₁ e₂ he₁ he₂ h1X h2X ↦
      hind k ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h1X h2X ((card_le_univ _).trans (by simp))⟩

/-- For `2 * k + 1 ≤ X.card`, Erdős–Rado canonicity on `X` is equivalent to order-isomorphism
invariance on `X`. -/
theorem isCanonicalEquivOn_iff_isOrderIsoInvariantOn {V : Type*} [LinearOrder V] {k : ℕ}
    {S : Setoid {e : Finset V // e.card = k}} {X : Finset V} (hX : 2 * k + 1 ≤ X.card) :
    IsCanonicalEquivOn k S X ↔ IsOrderIsoInvariantOn k S X :=
  ⟨IsCanonicalEquivOn.isOrderIsoInvariantOn, isCanonicalEquivOn_of_isOrderIsoInvariantOn hX⟩

/-- Classification equivalence between `Finset (Fin k)` and canonical equivalence relations on
`{e : Finset V // e.card = k}` when `2 * k ≤ Fintype.card V`. -/
noncomputable def canonicalEquivEquiv {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ}
    (hV : 2 * k ≤ Fintype.card V) :
    Finset (Fin k) ≃
      {S : Setoid {e : Finset V // e.card = k} // IsCanonicalEquivOn k S Finset.univ} where
  toFun I := ⟨canonicalSetoid k I, isCanonicalEquivOn_canonicalSetoid k I Finset.univ⟩
  invFun S := (isCanonicalEquivOn_iff.mp S.2).choose
  left_inv I := by
    let h := isCanonicalEquivOn_iff.mp
      (isCanonicalEquivOn_canonicalSetoid k I (Finset.univ : Finset V))
    exact (canonicalSetoid_eq_iff (X := (Finset.univ : Finset V))
      (by simpa only [card_univ] using hV)).mp
      (fun e₁ e₂ he₁ he₂ ↦ (h.choose_spec e₁.2 e₂.2 he₁ he₂).symm)
  right_inv S := by
    let h := isCanonicalEquivOn_iff.mp S.2
    exact Subtype.ext (Setoid.ext fun e₁ e₂ ↦
      (h.choose_spec e₁.2 e₂.2 (subset_univ _) (subset_univ _)).symm)

/-- Evaluation of `canonicalEquivEquiv` on `I : Finset (Fin k)`. -/
@[simp]
theorem canonicalEquivEquiv_apply {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ}
    (hV : 2 * k ≤ Fintype.card V) (I : Finset (Fin k)) :
    (canonicalEquivEquiv hV I).1 = canonicalSetoid k I := by rfl

/-- Evaluation of `(canonicalEquivEquiv hV).symm` on `canonicalSetoid k I`. -/
@[simp]
theorem canonicalEquivEquiv_symm_canonicalSetoid {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ}
    (hV : 2 * k ≤ Fintype.card V) (I : Finset (Fin k))
    (hcan : IsCanonicalEquivOn k (canonicalSetoid k I) Finset.univ) :
    (canonicalEquivEquiv hV).symm ⟨canonicalSetoid k I, hcan⟩ = I :=
  (canonicalEquivEquiv hV).symm_apply_apply I

/-- Exact enumeration of canonical equivalence relations on `{e : Finset V // e.card = k}` when
`2 * k ≤ Fintype.card V`: there are `2 ^ k` such equivalence relations. -/
theorem card_canonicalEquivSubtype {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ}
    (hV : 2 * k ≤ Fintype.card V)
    [Fintype {S : Setoid {e : Finset V // e.card = k} // IsCanonicalEquivOn k S Finset.univ}] :
    Fintype.card {S : Setoid {e : Finset V // e.card = k} // IsCanonicalEquivOn k S Finset.univ} =
      2 ^ k := by
  rw [Fintype.card_congr (canonicalEquivEquiv hV).symm, Fintype.card_finset, Fintype.card_fin]

/-- **Sharpness witness at `2 * k = 4 < 2 * k + 1`**: on `Fin 4` for `k = 2`, equating the
disjoint pairs `{0, 3}` and `{1, 2}` (with all other pairs forming singleton classes) yields an
order-isomorphism invariant equivalence relation on `Finset.univ` that is not Erdős–Rado
canonical on `Finset.univ`. -/
theorem exists_noncanonical_isOrderIsoInvariantOn_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ S : Setoid {e : Finset (Fin 4) // e.card = 2},
        IsOrderIsoInvariantOn 2 S Finset.univ ∧ ¬ IsCanonicalEquivOn 2 S Finset.univ := by
  let cls : {e : Finset (Fin 4) // e.card = 2} → Finset (Fin 4) := fun e ↦
    if e.1 = {0, 3} ∨ e.1 = {1, 2} then {0, 3} else e.1
  let S : Setoid {e : Finset (Fin 4) // e.card = 2} := Setoid.ker cls
  refine ⟨inferInstance, S, ?_, ?_⟩
  · rw [isOrderIsoInvariantOn_iff]; intro A B _ _ hAB f e₁ e₂ he₁ he₂ he₁A he₂A
    by_cases hA4 : A.card = 4
    · have hAu : A = Finset.univ := eq_of_subset_of_card_le (subset_univ A) (by simp [hA4])
      have hBu : B = Finset.univ := eq_of_subset_of_card_le (subset_univ B) (by simp [← hAB, hA4])
      subst hAu hBu; rw [orderIso_unique f (OrderIso.refl _)]; simp only [orderIsoImage_refl]
    · have hA3 : A.card ≤ 3 := by have := card_le_univ A; rw [Fintype.card_fin] at this; omega
      have hS_eq : ∀ {T : Finset (Fin 4)} {u v : {e : Finset (Fin 4) // e.card = 2}},
          T.card ≤ 3 → u.1 ⊆ T → v.1 ⊆ T → (S.r u v ↔ u.1 = v.1) := fun {T u v} hT huT hvT ↦ by
        refine ⟨fun h ↦ ?_, fun h ↦ congrArg cls (Subtype.ext h)⟩; by_contra hne
        have hboth : ({0, 3} : Finset (Fin 4)) ⊆ T ∧ {1, 2} ⊆ T := by
          change cls u = cls v at h; dsimp only [cls] at h; split_ifs at h with hu hv hv
          · rcases hu with hu | hu <;> rcases hv with hv | hv <;> first
              | exact absurd (hu.trans hv.symm) hne | exact ⟨hu ▸ huT, hv ▸ hvT⟩
              | exact ⟨hv ▸ hvT, hu ▸ huT⟩
          · rcases hu with hu | hu <;> [exact absurd (hu.trans h) hne; exact ⟨h ▸ hvT, hu ▸ huT⟩]
          · rcases hv with hv | hv <;> [exact absurd (h.trans hv.symm) hne;
              exact ⟨h.symm ▸ huT, hv ▸ hvT⟩]
          · exact absurd h hne
        have hle := card_le_card (union_subset hboth.1 hboth.2)
        rw [show ({0, 3} : Finset (Fin 4)) ∪ {1, 2} = Finset.univ by decide,
          card_univ, Fintype.card_fin] at hle; omega
      rw [hS_eq hA3 he₁A he₂A,
        hS_eq (by omega) (orderIsoImage_subset f he₁A) (orderIsoImage_subset f he₂A)]
      refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
      have heq := congrArg (fun x : Finset (Fin 4) ↦ x) h
      have hsub1 : orderIsoImage f.symm (orderIsoImage_subset f he₁A) =
          orderIsoImage f.symm (orderIsoImage_subset f he₂A) := by congr 1
      simpa [orderIsoImage_symm_orderIsoImage] using hsub1
  · rw [isCanonicalEquivOn_iff]; intro ⟨I, heq⟩
    have hr1 := (heq (e₁ := {0, 3}) (e₂ := {1, 2}) (by decide) (by decide)
      (subset_univ _) (subset_univ _)).mp
      (by change cls ⟨{0, 3}, by decide⟩ = cls ⟨{1, 2}, by decide⟩; decide)
    rw [canonicalSetoid_r_iff] at hr1
    have h03 : ⇑(({0, 3} : Finset (Fin 4)).orderEmbOfFin (k := 2) (by decide)) = ![0, 3] :=
      (orderEmbOfFin_unique (by decide) (fun m ↦ by fin_cases m <;> decide)
        (Fin.strictMono_iff_lt_succ.mpr fun m ↦ by fin_cases m; decide)).symm
    have h12 : ⇑(({1, 2} : Finset (Fin 4)).orderEmbOfFin (k := 2) (by decide)) = ![1, 2] :=
      (orderEmbOfFin_unique (by decide) (fun m ↦ by fin_cases m <;> decide)
        (Fin.strictMono_iff_lt_succ.mpr fun m ↦ by fin_cases m; decide)).symm
    have hI_empty : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      have h := hr1 i hi; simp only [h03, h12] at h; fin_cases i <;> exact absurd h (by decide)
    exact absurd ((heq (e₁ := {0, 1}) (e₂ := {0, 2}) (by decide) (by decide)
      (subset_univ _) (subset_univ _)).mpr (by simp [hI_empty, canonicalSetoid_r_iff]))
      (by change ¬ (cls ⟨{0, 1}, by decide⟩ = cls ⟨{0, 2}, by decide⟩); decide)

private theorem exists_isOrderIsoInvariant_host (k n : ℕ) :
    ∃ N : ℕ, ∀ S : Setoid {e : Finset (Fin N) // e.card = k},
      ∃ W : Finset (Fin N), W.card = n ∧ IsOrderIsoInvariantOn k S W := by
  classical
  cases k with
  | zero =>
    exact ⟨n, fun S ↦ ⟨Finset.univ, by simp, (isCanonicalEquivOn_zero S _).isOrderIsoInvariantOn⟩⟩
  | succ k' =>
    let k := k' + 1; let κ := Setoid {e : Finset (Fin (2 * k)) // e.card = k}
    have hfin : Finite κ := Finite.of_injective (fun (S : κ) e₁ e₂ ↦ decide (S.r e₁ e₂))
      fun S₁ S₂ h ↦ Setoid.ext fun e₁ e₂ ↦ by simpa using congrFun (congrFun h e₁) e₂
    let M := n + 2 * k; let N := hypergraphRamsey (2 * k) (fun _ : κ ↦ M)
    refine ⟨N, fun S ↦ ?_⟩
    let c : {A : Finset (Fin N) // A.card = 2 * k} → κ := fun A ↦
      S.comap (fun e ↦ ⟨e.1.map (A.1.orderEmbOfFin A.2).toEmbedding, (card_map _).trans e.2⟩)
    obtain ⟨col, Z, hZcard, hZmono⟩ :=
      isHypergraphRamsey_iff.mp (isHypergraphRamsey_hypergraphRamsey (2 * k) (fun _ : κ ↦ M)) c
    let gZ : Fin M ↪o Fin N := Z.orderEmbOfFin hZcard
    let W : Finset (Fin N) := Finset.univ.image fun i : Fin n ↦ gZ ⟨i.1, by omega⟩
    have hWcard : W.card = n := by
      dsimp only [W]
      rw [card_image_of_injective _ (fun _ _ h ↦ Fin.ext <| by
        have := Fin.ext_iff.mp (gZ.injective h); dsimp only at this; exact this),
        card_univ, Fintype.card_fin]
    refine ⟨W, hWcard, ?_⟩
    rw [isOrderIsoInvariantOn_iff]; intro A B hAW hBW hAB f e₁ e₂ he₁ he₂ he₁A he₂A
    let U := e₁ ∪ e₂; have hUA : U ⊆ A := union_subset he₁A he₂A
    let V := orderIsoImage f hUA; have hUV : U.card = V.card := (card_orderIsoImage f hUA).symm
    let m := U.card; have hm : m ≤ 2 * k := (card_union_le e₁ e₂).trans (by rw [he₁, he₂]; omega)
    let T : Finset (Fin N) := Finset.univ.image fun j : Fin (2 * k - m) ↦ gZ ⟨n + j.1, by omega⟩
    have hTcard : T.card = 2 * k - m := by
      dsimp only [T]
      rw [card_image_of_injective _ fun _ _ h ↦ Fin.ext (by
        have := Fin.ext_iff.mp (gZ.injective h); dsimp only at this; omega),
        card_univ, Fintype.card_fin]
    have hWT_lt : ∀ w ∈ W, ∀ t ∈ T, w < t := fun w hw t ht ↦ by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hw; obtain ⟨j, _, rfl⟩ := mem_image.mp ht
      exact gZ.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
    have hTZ : T ⊆ Z := fun t ht ↦ by
      obtain ⟨j, _, rfl⟩ := mem_image.mp ht; exact Z.orderEmbOfFin_mem hZcard _
    have hunion_emb : ∀ {S₀ : Finset (Fin N)} (hS₀W : S₀ ⊆ W) (hS₀ : S₀.card = m),
        S₀ ∪ T ⊆ Z ∧ ∃ hST : (S₀ ∪ T).card = 2 * k, ∀ r : Fin m,
          (S₀ ∪ T).orderEmbOfFin hST (Fin.castLE hm r) = S₀.orderEmbOfFin hS₀ r := by
      intro S₀ hS₀W hS₀
      have hdisj : Disjoint S₀ T :=
        disjoint_left.mpr fun w hwS hwT ↦ ne_of_lt (hWT_lt w (hS₀W hwS) w hwT) rfl
      have hST : (S₀ ∪ T).card = 2 * k := by rw [card_union_of_disjoint hdisj, hS₀, hTcard]; omega
      have hSZ : S₀ ⊆ Z := fun w hw ↦ by
        obtain ⟨i, _, rfl⟩ := mem_image.mp (hS₀W hw); exact Z.orderEmbOfFin_mem hZcard _
      let φ : Fin (2 * k) → Fin N := fun r ↦ if hr : (r : ℕ) < m
        then S₀.orderEmbOfFin hS₀ ⟨r, hr⟩ else gZ ⟨n + ((r : ℕ) - m), by omega⟩
      have hφ_mem : ∀ r, φ r ∈ S₀ ∪ T := fun r ↦ by
        dsimp only [φ]; split_ifs with hr
        · exact mem_union_left _ (S₀.orderEmbOfFin_mem hS₀ ⟨r, hr⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨⟨(r : ℕ) - m, by omega⟩, mem_univ _, rfl⟩)
      have hφ_mono : StrictMono φ := fun a b hab ↦ by
        have hab' : (a : ℕ) < (b : ℕ) := hab; dsimp only [φ]; split_ifs with ha hb hb
        · exact (S₀.orderEmbOfFin hS₀).strictMono (Fin.mk_lt_mk.mpr hab')
        · exact hWT_lt _ (hS₀W (S₀.orderEmbOfFin_mem hS₀ ⟨a, ha⟩)) _
            (mem_image.mpr ⟨⟨(b : ℕ) - m, by omega⟩, mem_univ _, rfl⟩)
        · omega
        · exact gZ.strictMono (Fin.lt_def.mpr (by dsimp only; omega))
      refine ⟨union_subset hSZ hTZ, hST, fun r ↦ ?_⟩
      simpa [φ, r.isLt] using
        (congrFun (orderEmbOfFin_unique hST hφ_mem hφ_mono) (Fin.castLE hm r)).symm
    obtain ⟨hPZ, hP, hP_emb⟩ := hunion_emb (hUA.trans hAW) rfl
    obtain ⟨hQZ, hQ, hQ_emb⟩ := hunion_emb ((orderIsoImage_subset f hUA).trans hBW) hUV.symm
    let P := U ∪ T; let Q := V ∪ T
    let fUV : U ≃o V :=
      { toEquiv := Equiv.ofBijective
          (fun x ↦ ⟨(f ⟨x.1, hUA x.2⟩).1,
            (mem_orderIsoImage_exists_iff f hUA).mpr ⟨x.1, x.2, rfl⟩⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun x y h ↦ Subtype.ext (congrArg (Subtype.val : A → Fin N)
                (f.injective (Subtype.ext (congrArg (Subtype.val : V → Fin N) h)))),
             by simp [Fintype.card_coe, hUV]⟩)
        map_rel_iff' := fun {_ _} ↦ f.le_iff_le }
    have hfUV : ∀ r : Fin m, (f ⟨U.orderEmbOfFin rfl r, hUA (U.orderEmbOfFin_mem rfl r)⟩).1 =
        V.orderEmbOfFin hUV.symm r := fun r ↦ orderIso_apply_orderIsoOfFin fUV rfl hUV.symm r
    have hmap_pair : ∀ {e : Finset (Fin N)}, e.card = k → ∀ (heA : e ⊆ A), e ⊆ U →
        ∃ (E : Finset (Fin (2 * k))) (_ : E.card = k),
          E.map (P.orderEmbOfFin hP).toEmbedding = e ∧
          E.map (Q.orderEmbOfFin hQ).toEmbedding = orderIsoImage f heA := by
      intro e he heA heU
      let E := (Finset.univ.filter fun r : Fin m ↦ U.orderEmbOfFin rfl r ∈ e).image (Fin.castLE hm)
      have hEP : E.map (P.orderEmbOfFin hP).toEmbedding = e := by
        ext y; simp only [E, mem_map, mem_image, mem_filter, mem_univ, true_and,
          RelEmbedding.coe_toEmbedding]
        refine ⟨fun ⟨_, ⟨r, hr, rfl⟩, hy⟩ ↦ by rw [← hy, hP_emb r]; exact hr, fun hy ↦ ?_⟩
        obtain ⟨r, hr⟩ :=
          Set.mem_range.mp ((U.range_orderEmbOfFin rfl).symm ▸ mem_coe.mpr (heU hy))
        exact ⟨Fin.castLE hm r, ⟨r, hr.symm ▸ hy, rfl⟩, (hP_emb r).trans hr⟩
      have hEcard : E.card = k := by
        rw [← card_map (P.orderEmbOfFin hP).toEmbedding (s := E), hEP, he]
      have hEQ : E.map (Q.orderEmbOfFin hQ).toEmbedding = orderIsoImage f heA := by
        ext y; simp only [E, mem_map, mem_image, mem_filter, mem_univ, true_and,
          RelEmbedding.coe_toEmbedding, mem_orderIsoImage_exists_iff]
        refine ⟨fun ⟨_, ⟨r, hr, rfl⟩, hy⟩ ↦
          ⟨U.orderEmbOfFin rfl r, hr, by rw [← hy, hQ_emb r, ← hfUV r]⟩, fun ⟨x, hx, hy⟩ ↦ ?_⟩
        obtain ⟨r, hr⟩ :=
          Set.mem_range.mp ((U.range_orderEmbOfFin rfl).symm ▸ mem_coe.mpr (heU hx))
        exact ⟨Fin.castLE hm r, ⟨r, hr.symm ▸ hx, rfl⟩, by
          rw [hQ_emb r, ← hfUV r]; exact (congrArg (fun z : A ↦ (f z).1) (Subtype.ext hr)).trans hy⟩
      exact ⟨E, hEcard, hEP, hEQ⟩
    obtain ⟨E₁, hE1, h1P, h1Q⟩ := hmap_pair he₁ he₁A subset_union_left
    obtain ⟨E₂, hE2, h2P, h2Q⟩ := hmap_pair he₂ he₂A subset_union_right
    have hPQ := Setoid.ext_iff.mp ((isUniformMono_iff.mp hZmono P hP hPZ).trans
      (isUniformMono_iff.mp hZmono Q hQ hQZ).symm) ⟨E₁, hE1⟩ ⟨E₂, hE2⟩
    have hsP₁ : (⟨E₁.map (P.orderEmbOfFin hP).toEmbedding, (card_map _).trans hE1⟩ :
        {e : Finset (Fin N) // e.card = k}) = ⟨e₁, he₁⟩ := Subtype.ext h1P
    have hsP₂ : (⟨E₂.map (P.orderEmbOfFin hP).toEmbedding, (card_map _).trans hE2⟩ :
        {e : Finset (Fin N) // e.card = k}) = ⟨e₂, he₂⟩ := Subtype.ext h2P
    have hsQ₁ : (⟨E₁.map (Q.orderEmbOfFin hQ).toEmbedding, (card_map _).trans hE1⟩ :
        {e : Finset (Fin N) // e.card = k}) =
        ⟨orderIsoImage f he₁A, (card_orderIsoImage f he₁A).trans he₁⟩ := Subtype.ext h1Q
    have hsQ₂ : (⟨E₂.map (Q.orderEmbOfFin hQ).toEmbedding, (card_map _).trans hE2⟩ :
        {e : Finset (Fin N) // e.card = k}) =
        ⟨orderIsoImage f he₂A, (card_orderIsoImage f he₂A).trans he₂⟩ := Subtype.ext h2Q
    have hPQ' : S.r ⟨E₁.map (P.orderEmbOfFin hP).toEmbedding, (card_map _).trans hE1⟩
          ⟨E₂.map (P.orderEmbOfFin hP).toEmbedding, (card_map _).trans hE2⟩ ↔
        S.r ⟨E₁.map (Q.orderEmbOfFin hQ).toEmbedding, (card_map _).trans hE1⟩
          ⟨E₂.map (Q.orderEmbOfFin hQ).toEmbedding, (card_map _).trans hE2⟩ := by
      change (c ⟨P, hP⟩).r ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ ↔ (c ⟨Q, hQ⟩).r ⟨E₁, hE1⟩ ⟨E₂, hE2⟩ at hPQ
      exact hPQ
    rwa [hsP₁, hsP₂, hsQ₁, hsQ₂] at hPQ'

/-- Every arity `k` and target size `n` admits a finite Erdős–Rado canonical host `Fin N`. -/
theorem exists_isErdosRadoCanonical (k n : ℕ) : ∃ N : ℕ, IsErdosRadoCanonical k (Fin N) n := by
  obtain ⟨N, hN⟩ := exists_isOrderIsoInvariant_host k (max n (2 * k + 1))
  refine ⟨N, isErdosRadoCanonical_iff.mpr fun S ↦ ?_⟩
  obtain ⟨W, hWcard, hWinv⟩ := hN S
  have hWcan : IsCanonicalEquivOn k S W :=
    isCanonicalEquivOn_of_isOrderIsoInvariantOn (by omega : 2 * k + 1 ≤ W.card) hWinv
  obtain ⟨X, hXW, hXcard⟩ := exists_subset_card_eq (by omega : n ≤ W.card)
  exact ⟨X, hXcard, hWcan.subset hXW⟩

/-- `erdosRadoNumber k n` satisfies `IsErdosRadoCanonical k (Fin (erdosRadoNumber k n)) n`. -/
theorem isErdosRadoCanonical_erdosRadoNumber (k n : ℕ) :
    IsErdosRadoCanonical k (Fin (erdosRadoNumber k n)) n :=
  Nat.sInf_mem (show {N : ℕ | IsErdosRadoCanonical k (Fin N) n}.Nonempty from
    exists_isErdosRadoCanonical k n)

/-- Threshold characterization: `erdosRadoNumber k n ≤ N ↔ IsErdosRadoCanonical k (Fin N) n`. -/
@[simp, grind =]
theorem erdosRadoNumber_le_iff {k n N : ℕ} :
    erdosRadoNumber k n ≤ N ↔ IsErdosRadoCanonical k (Fin N) n :=
  ⟨fun h ↦ (isErdosRadoCanonical_erdosRadoNumber k n).of_orderEmbedding
    (OrderEmbedding.ofStrictMono (Fin.castLE h) fun _ _ hab ↦ hab),
   fun h ↦ Nat.sInf_le h⟩

/-- Monotonicity of `erdosRadoNumber` in the target size `n`. -/
theorem erdosRadoNumber_mono_target {k n n' : ℕ} (hn : n' ≤ n) :
    erdosRadoNumber k n' ≤ erdosRadoNumber k n :=
  erdosRadoNumber_le_iff.mpr ((isErdosRadoCanonical_erdosRadoNumber k n).mono_target hn)

/-- Exact arity-`0` formula for Erdős–Rado canonical Ramsey numbers: `erdosRadoNumber 0 n = n`. -/
@[simp]
theorem erdosRadoNumber_zero (n : ℕ) : erdosRadoNumber 0 n = n := by
  apply le_antisymm
  · exact erdosRadoNumber_le_iff.mpr (isErdosRadoCanonical_iff.mpr fun S ↦
      ⟨Finset.univ, by simp, isCanonicalEquivOn_zero S _⟩)
  · obtain ⟨X, hXcard, _⟩ := isErdosRadoCanonical_iff.mp
      (isErdosRadoCanonical_erdosRadoNumber 0 n) (canonicalSetoid 0 Finset.univ)
    simpa [← hXcard] using card_le_univ X

/-- Exact boundary formula for Erdős–Rado canonical Ramsey numbers:
`erdosRadoNumber k n = n` whenever `n ≤ k`. -/
theorem erdosRadoNumber_of_le {k n : ℕ} (hn : n ≤ k) : erdosRadoNumber k n = n := by
  apply le_antisymm
  · exact erdosRadoNumber_le_iff.mpr (isErdosRadoCanonical_iff.mpr fun S ↦
      ⟨Finset.univ, by simp, isCanonicalEquivOn_of_card_le S (by simp [hn])⟩)
  · obtain ⟨X, hXcard, _⟩ := isErdosRadoCanonical_iff.mp
      (isErdosRadoCanonical_erdosRadoNumber k n) (canonicalSetoid k Finset.univ)
    simpa [← hXcard] using card_le_univ X

/-- Strict boundary lower bound at `(k, n) = (2, 3)`: `4 ≤ erdosRadoNumber 2 3`. -/
theorem four_le_erdosRadoNumber_two_three : 4 ≤ erdosRadoNumber 2 3 := by
  by_contra! hlt
  exact not_isErdosRadoCanonical_fin_three
    ((isErdosRadoCanonical_erdosRadoNumber 2 3).of_orderEmbedding
      (OrderEmbedding.ofStrictMono (Fin.castLE (Nat.le_of_lt_succ hlt)) fun _ _ hab ↦ hab))

private lemma isCanonicalEquivOn_one_of_eq {N : ℕ}
    (S : Setoid {e : Finset (Fin N) // e.card = 1}) (X : Finset (Fin N)) (I : Finset (Fin 1))
    (heq : ∀ x₁ x₂ : Fin N, x₁ ∈ X → x₂ ∈ X →
      (S.r ⟨{x₁}, card_singleton x₁⟩ ⟨{x₂}, card_singleton x₂⟩ ↔
        (canonicalSetoid 1 I).r ⟨{x₁}, card_singleton x₁⟩ ⟨{x₂}, card_singleton x₂⟩)) :
    IsCanonicalEquivOn 1 S X := by
  rw [isCanonicalEquivOn_iff]
  refine ⟨I, fun e₁ e₂ he₁ he₂ h1X h2X ↦ ?_⟩
  obtain ⟨x₁, hx₁⟩ := card_eq_one.mp he₁; obtain ⟨x₂, hx₂⟩ := card_eq_one.mp he₂
  have hs1 : (⟨e₁, he₁⟩ : {e : Finset (Fin N) // e.card = 1}) = ⟨{x₁}, card_singleton x₁⟩ :=
    Subtype.ext hx₁
  have hs2 : (⟨e₂, he₂⟩ : {e : Finset (Fin N) // e.card = 1}) = ⟨{x₂}, card_singleton x₂⟩ :=
    Subtype.ext hx₂
  rw [hs1, hs2]
  exact heq x₁ x₂ (h1X (hx₁ ▸ mem_singleton_self x₁)) (h2X (hx₂ ▸ mem_singleton_self x₂))

/-- Exact arity-`1` formula for Erdős–Rado canonical Ramsey numbers via the pigeonhole principle:
`erdosRadoNumber 1 n = (n - 1) ^ 2 + 1` for all `1 ≤ n`. -/
theorem erdosRadoNumber_one_eq {n : ℕ} (hn : 1 ≤ n) :
    erdosRadoNumber 1 n = (n - 1) ^ 2 + 1 := by
  classical
  apply le_antisymm
  · rw [erdosRadoNumber_le_iff, isErdosRadoCanonical_iff]; intro S
    let N := (n - 1) ^ 2 + 1
    let q : Fin N → Quotient S := fun x ↦ Quotient.mk S ⟨{x}, card_singleton x⟩
    let classes : Finset (Quotient S) := Finset.univ.image q
    by_cases hclasses : n ≤ classes.card
    · obtain ⟨C, hCsub, hCcard⟩ := exists_subset_card_eq hclasses
      have hpre : ∀ c ∈ C, ∃ x : Fin N, q x = c := fun c hc ↦
        let ⟨x, _, hx⟩ := mem_image.mp (hCsub hc); ⟨x, hx⟩
      let pick : {c : Quotient S // c ∈ C} → Fin N := fun c ↦ (hpre c.1 c.2).choose
      have hpick_spec : ∀ c, q (pick c) = c.1 := fun c ↦ (hpre c.1 c.2).choose_spec
      have hpick_inj : Function.Injective pick := fun c₁ c₂ h ↦ Subtype.ext <| by
        rw [← hpick_spec c₁, ← hpick_spec c₂, h]
      refine ⟨C.attach.image pick, by rw [card_image_of_injective _ hpick_inj, card_attach, hCcard],
        isCanonicalEquivOn_one_of_eq S _ Finset.univ fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
      obtain ⟨c₁, _, hpc₁⟩ := mem_image.mp hx₁; obtain ⟨c₂, _, hpc₂⟩ := mem_image.mp hx₂
      refine ⟨fun hS ↦ ?_, fun hC ↦ ?_⟩
      · have hqx : q x₁ = q x₂ := Quotient.sound hS
        rw [← hpc₁, ← hpc₂, hpick_spec c₁, hpick_spec c₂] at hqx
        rw [← hpc₁, ← hpc₂, Subtype.ext hqx]
      · have h0 := (canonicalSetoid_r_iff.mp hC) 0 (mem_univ 0)
        rw [singleton_orderEmbOfFin_zero, singleton_orderEmbOfFin_zero] at h0
        subst h0; exact S.refl _
    · have hmul : classes.card * (n - 1) < (Finset.univ : Finset (Fin N)).card := by
        rw [card_univ, Fintype.card_fin]
        calc classes.card * (n - 1) ≤ (n - 1) * (n - 1) :=
              Nat.mul_le_mul_right _ (by have := not_le.mp hclasses; omega)
          _ = (n - 1) ^ 2 := (sq (n - 1)).symm
          _ < (n - 1) ^ 2 + 1 := Nat.lt_succ_self _
      obtain ⟨c₀, _, hc₀⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (fun x _ ↦ mem_image_of_mem q (mem_univ x)) hmul
      obtain ⟨X, hXsub, hXcard⟩ := exists_subset_card_eq (by omega :
        n ≤ (Finset.univ.filter fun x : Fin N ↦ q x = c₀).card)
      exact ⟨X, hXcard, isCanonicalEquivOn_one_of_eq S X ∅ fun x₁ x₂ hx₁ hx₂ ↦ iff_of_true
        (Quotient.exact ((mem_filter.mp (hXsub hx₁)).2.trans (mem_filter.mp (hXsub hx₂)).2.symm))
        (by simp [canonicalSetoid_r_iff])⟩
  · by_cases hn2 : n ≤ 2
    · rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
      · rw [erdosRadoNumber_of_le (le_refl 1)]; decide
      · obtain ⟨X, hXcard, _⟩ := isErdosRadoCanonical_iff.mp
          (isErdosRadoCanonical_erdosRadoNumber 1 2) (canonicalSetoid 1 Finset.univ)
        have hle : 2 ≤ erdosRadoNumber 1 2 := by simpa [← hXcard] using card_le_univ X
        exact le_trans (by decide : (2 - 1) ^ 2 + 1 ≤ 2) hle
    · by_contra! hlt
      have hR := erdosRadoNumber_le_iff.mp (Nat.le_of_lt_succ hlt)
      let M := (n - 1) * (n - 1); rw [show (n - 1) ^ 2 = M from sq (n - 1)] at hR
      let S : Setoid {e : Finset (Fin M) // e.card = 1} :=
        Setoid.ker fun e ↦ (finProdFinEquiv.symm (e.1.orderEmbOfFin e.2 0)).1
      obtain ⟨X, hXcard, hXcan⟩ := isErdosRadoCanonical_iff.mp hR S
      obtain ⟨I, heq⟩ := isCanonicalEquivOn_iff.mp hXcan
      by_cases h0I : (0 : Fin 1) ∈ I
      · have hle := Fintype.card_le_of_injective (fun x : X ↦ (finProdFinEquiv.symm x.1).1)
          fun x y hxy ↦ Subtype.ext <| by
            have hr : S.r ⟨{x.1}, card_singleton x.1⟩ ⟨{y.1}, card_singleton y.1⟩ := by
              change (finProdFinEquiv.symm (({x.1} : Finset _).orderEmbOfFin _ 0)).1 =
                (finProdFinEquiv.symm (({y.1} : Finset _).orderEmbOfFin _ 0)).1
              simpa [singleton_orderEmbOfFin_zero] using hxy
            have h0 := (canonicalSetoid_r_iff.mp ((heq (card_singleton x.1) (card_singleton y.1)
              (singleton_subset_iff.mpr x.2) (singleton_subset_iff.mpr y.2)).mp hr)) 0 h0I
            rwa [singleton_orderEmbOfFin_zero, singleton_orderEmbOfFin_zero] at h0
        rw [Fintype.card_coe, hXcard, Fintype.card_fin] at hle; omega
      · have hXne : X.Nonempty := card_pos.mp (by omega)
        let x₀ := X.min' hXne; have hx₀ : x₀ ∈ X := min'_mem X hXne
        have hle := Fintype.card_le_of_injective (fun x : X ↦ (finProdFinEquiv.symm x.1).2)
          fun x y hxy ↦ Subtype.ext <| by
            have hfst : ∀ z ∈ X, (finProdFinEquiv.symm z).1 = (finProdFinEquiv.symm x₀).1 :=
              fun z hz ↦ by
                have hc : (canonicalSetoid 1 I).r ⟨{z}, card_singleton z⟩
                    ⟨{x₀}, card_singleton x₀⟩ := by
                  rw [canonicalSetoid_r_iff]; intro i hi
                  obtain rfl : i = 0 := Subsingleton.elim i 0; exact absurd hi h0I
                simpa [S, singleton_orderEmbOfFin_zero] using
                  (heq (card_singleton z) (card_singleton x₀) (singleton_subset_iff.mpr hz)
                    (singleton_subset_iff.mpr hx₀)).mpr hc
            exact finProdFinEquiv.symm.injective
              (Prod.ext ((hfst x.1 x.2).trans (hfst y.1 y.2).symm) hxy)
        rw [Fintype.card_coe, hXcard, Fintype.card_fin] at hle; omega

end EquivClassificationAndErdosRado

end PaperLib.Combinatorics.Ramsey
