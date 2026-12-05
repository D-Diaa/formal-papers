module

public import PaperLib.Combinatorics.Partition.MultiPartition
public import TauCeti.Combinatorics.Young.RSK
import Mathlib.Order.Hom.Set

/-!
# Standard Multi-Tableaux, Colored RSK, and Corner-Bubbling Connectedness

Standard multi-tableaux on $d$-partitions (`MultiPartition d`) for cyclotomic Hecke algebras:
`SizedMultiPartition`, `StandardMultiTableau` (`cellAt`, `boxCoord`, `sigma_mk_eq_iff_boxCoord`),
colored RSK (`colorTableauEquiv`, `coloredRskEquiv`, `sum_card_standardMultiTableau_sq`), and
admissible adjacent swaps (`IsAdmissibleSwap`, `swap`, content bounds, `admissibleSwap_connected`).

## Main declarations

* `SizedMultiPartition`, `SizedMultiPartition.instFintype`.
* `StandardMultiTableau`, `StandardMultiTableau.cellAt`, `StandardMultiTableau.boxCoord`,
  `StandardMultiTableau.boxCoord_injective`, `StandardMultiTableau.sigma_mk_eq_iff_boxCoord`.
* `StandardMultiTableau.colorTableauEquiv`, `StandardMultiTableau.coloredRskEquiv`,
  `StandardMultiTableau.sum_card_standardMultiTableau_sq`, `StandardMultiTableau.IsAdmissibleSwap`,
  `StandardMultiTableau.swap`, `StandardMultiTableau.not_isAdmissibleSwap_iff`,
  `StandardMultiTableau.admissibleSwap_connected`.
-/

public section
open scoped BigOperators

/-! ### Finite Multi-Partitions of Fixed Size -/

/-- A $d$-partition of fixed total size $n$: `{lam : MultiPartition d // lam.size = n}`. -/
abbrev SizedMultiPartition (d n : ℕ) : Type := {lam : MultiPartition d // lam.size = n}

namespace SizedMultiPartition

/-- Decidable equality on `SizedMultiPartition d n`. -/
instance instDecidableEq (d n : ℕ) : DecidableEq (SizedMultiPartition d n) := inferInstance

/-- Every component of a $d$-partition has cardinality bounded by its total size. -/
theorem card_component_le_size {d : ℕ} (lam : MultiPartition d) (r : Fin d) :
    (lam r).card ≤ lam.size :=
  MultiPartition.size_def lam ▸
    Finset.single_le_sum (f := fun i ↦ (lam i).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)

/-- Finite type instance on `SizedMultiPartition d n` via componentwise bounded Young diagrams. -/
noncomputable instance instFintype (d n : ℕ) : Fintype (SizedMultiPartition d n) :=
  let _ : Fintype {μ : YoungDiagram // μ.card ≤ n} :=
    Fintype.ofInjective (fun μ ↦ (⟨μ.1.cells, Finset.mem_powerset.mpr fun ⟨_, _⟩ hc ↦
      Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr <| (YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le <|
          (μ.1.colLen_eq_card ▸ Finset.card_le_card fun _ hx ↦
            (YoungDiagram.mem_col_iff.mp hx).1).trans μ.2,
         Finset.mem_range.mpr <| (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le <|
          (μ.1.rowLen_eq_card ▸ Finset.card_le_card fun _ hx ↦
            (YoungDiagram.mem_row_iff.mp hx).1).trans μ.2⟩⟩ :
      ↥(Finset.range n ×ˢ Finset.range n).powerset))
      fun _ _ h ↦ Subtype.ext (YoungDiagram.ext (congrArg Subtype.val h))
  Fintype.ofInjective (fun (lam : SizedMultiPartition d n) (r : Fin d) ↦
    (⟨lam.1 r, (card_component_le_size lam.1 r).trans lam.2.le⟩ : {μ : YoungDiagram // μ.card ≤ n}))
    fun _ _ h ↦ Subtype.ext (funext fun r ↦ congrArg Subtype.val (congrFun h r))

end SizedMultiPartition

/-! ### Standard Multi-Tableaux and Coordinate Sequences -/

/-- A standard multi-tableau of shape `lam : MultiPartition d` is a bijective labeling of all boxes
`(Σ r : Fin d, ↥(lam r).cells)` by `Fin lam.size` strictly increasing along rows and columns. -/
structure StandardMultiTableau {d : ℕ} (lam : MultiPartition d) where
  /-- Underlying bijective labeling of the boxes of `lam` by `Fin lam.size`. -/
  equiv : (Σ r : Fin d, ↥(lam r).cells) ≃ Fin lam.size
  /-- Labels increase strictly from left to right along each row of `lam r`. -/
  row_strict' : ∀ {r : Fin d} {i j₁ j₂ : ℕ} (h : j₁ < j₂) (hcell : (i, j₂) ∈ lam r),
    equiv ⟨r, ⟨(i, j₁), (lam r).up_left_mem le_rfl h.le hcell⟩⟩ < equiv ⟨r, ⟨(i, j₂), hcell⟩⟩
  /-- Labels increase strictly from top to bottom down each column of `lam r`. -/
  col_strict' : ∀ {r : Fin d} {i₁ i₂ j : ℕ} (h : i₁ < i₂) (hcell : (i₂, j) ∈ lam r),
    equiv ⟨r, ⟨(i₁, j), (lam r).up_left_mem h.le le_rfl hcell⟩⟩ < equiv ⟨r, ⟨(i₂, j), hcell⟩⟩

namespace StandardMultiTableau

section Basic
variable {d : ℕ} {lam : MultiPartition d}

/-- `FunLike` coercion evaluating a standard multi-tableau at a component-indexed cell. -/
instance instFunLike :
    FunLike (StandardMultiTableau lam) (Σ r : Fin d, ↥(lam r).cells) (Fin lam.size) where
  coe t := t.equiv
  coe_injective t₁ t₂ h := by cases t₁; cases t₂; congr; exact Equiv.ext (congrFun h)

@[simp, grind =] theorem equiv_apply (t : StandardMultiTableau lam)
    (x : Σ r : Fin d, ↥(lam r).cells) : t.equiv x = t x := rfl

@[ext] theorem ext {t₁ t₂ : StandardMultiTableau lam} (h : ∀ x, t₁ x = t₂ x) : t₁ = t₂ :=
  DFunLike.ext t₁ t₂ h

/-- Decidable equality on `StandardMultiTableau lam`. -/
instance instDecidableEq : DecidableEq (StandardMultiTableau lam) :=
  fun t₁ t₂ ↦ decidable_of_iff (∀ x, t₁ x = t₂ x) DFunLike.ext_iff.symm

/-- Standard multi-tableaux of a fixed shape form a finite type. -/
noncomputable instance instFintype : Fintype (StandardMultiTableau lam) :=
  FunLike.fintype (StandardMultiTableau lam)

/-- Entries of a standard multi-tableau increase strictly along rows. -/
theorem row_strict (t : StandardMultiTableau lam) {r : Fin d} {i j₁ j₂ : ℕ} (h : j₁ < j₂)
    (h₁ : (i, j₁) ∈ lam r) (h₂ : (i, j₂) ∈ lam r) :
    t ⟨r, ⟨(i, j₁), h₁⟩⟩ < t ⟨r, ⟨(i, j₂), h₂⟩⟩ := t.row_strict' h h₂

/-- Entries of a standard multi-tableau increase strictly down columns. -/
theorem col_strict (t : StandardMultiTableau lam) {r : Fin d} {i₁ i₂ j : ℕ} (h : i₁ < i₂)
    (h₁ : (i₁, j) ∈ lam r) (h₂ : (i₂, j) ∈ lam r) :
    t ⟨r, ⟨(i₁, j), h₁⟩⟩ < t ⟨r, ⟨(i₂, j), h₂⟩⟩ := t.col_strict' h h₂

/-- Entries in a fixed component are weakly monotone with respect to the product order on cells. -/
theorem mono_of_le (t : StandardMultiTableau lam) {r : Fin d} {c₁ c₂ : ↥(lam r).cells}
    (hle : c₁.1 ≤ c₂.1) : t ⟨r, c₁⟩ ≤ t ⟨r, c₂⟩ := by
  rcases c₁ with ⟨⟨i₁, j₁⟩, h₁⟩; rcases c₂ with ⟨⟨i₂, j₂⟩, h₂⟩
  obtain ⟨hi, hj⟩ := Prod.le_def.mp hle; have hm := (lam r).up_left_mem hi le_rfl h₂
  exact ((eq_or_lt_of_le hj).elim (fun h ↦ by subst h; exact le_rfl)
      fun h ↦ (t.row_strict h h₁ hm).le).trans
    ((eq_or_lt_of_le hi).elim (fun h ↦ by subst h; exact le_rfl) fun h ↦ (t.col_strict h hm h₂).le)

/-- Entries in a fixed component are strictly monotone with respect to the strict product order. -/
theorem strictMono_of_lt (t : StandardMultiTableau lam) {r : Fin d} {c₁ c₂ : ↥(lam r).cells}
    (hlt : c₁.1 < c₂.1) : t ⟨r, c₁⟩ < t ⟨r, c₂⟩ := lt_of_le_of_ne (t.mono_of_le hlt.le) fun heq ↦
  hlt.ne (congrArg (fun x : Σ r : Fin d, ↥(lam r).cells ↦ x.2.1) (t.equiv.injective heq))

/-- The box `(r, c)` of `lam` carrying label `k : Fin lam.size` in `t`. -/
@[expose] def cellAt (t : StandardMultiTableau lam) (k : Fin lam.size) :
    Σ r : Fin d, ↥(lam r).cells := t.equiv.symm k

@[simp, grind =] theorem cellAt_apply (t : StandardMultiTableau lam)
    (x : Σ r : Fin d, ↥(lam r).cells) : t.cellAt (t x) = x := t.equiv.symm_apply_apply x

@[simp, grind =] theorem apply_cellAt (t : StandardMultiTableau lam) (k : Fin lam.size) :
    t (t.cellAt k) = k := t.equiv.apply_symm_apply k

/-- `cellAt` is injective on `Fin lam.size`. -/
theorem cellAt_injective (t : StandardMultiTableau lam) : Function.Injective t.cellAt :=
  t.equiv.symm.injective

/-- Triple `(r, i, j) : Fin d × ℕ × ℕ` giving the component and matrix coordinates of label `k`. -/
@[expose] def boxCoord (t : StandardMultiTableau lam) (k : Fin lam.size) : Fin d × ℕ × ℕ :=
  ((t.cellAt k).1, (t.cellAt k).2.1.1, (t.cellAt k).2.1.2)

@[simp, grind =] theorem boxCoord_fst (t : StandardMultiTableau lam) (k : Fin lam.size) :
    (t.boxCoord k).1 = (t.cellAt k).1 := rfl

@[simp, grind =] theorem boxCoord_snd (t : StandardMultiTableau lam) (k : Fin lam.size) :
    (t.boxCoord k).2 = (t.cellAt k).2.1 := rfl

@[simp, grind =] theorem boxCoord_apply (t : StandardMultiTableau lam) (r : Fin d)
    (c : ↥(lam r).cells) : t.boxCoord (t ⟨r, c⟩) = (r, c.1.1, c.1.2) := by
  rw [boxCoord, cellAt_apply]

/-- The cell coordinates `(i, j) = (t.boxCoord k).2` belong to component `(t.boxCoord k).1`. -/
theorem boxCoord_snd_mem (t : StandardMultiTableau lam) (k : Fin lam.size) :
    (t.boxCoord k).2 ∈ lam (t.boxCoord k).1 := (t.cellAt k).2.2

private theorem cellAt_eq_of_boxCoord_eq {t₁ t₂ : StandardMultiTableau lam}
    {k₁ k₂ : Fin lam.size} (h : t₁.boxCoord k₁ = t₂.boxCoord k₂) : t₁.cellAt k₁ = t₂.cellAt k₂ := by
  rcases h1 : t₁.cellAt k₁ with ⟨_, ⟨⟨_, _⟩, _⟩⟩; rcases h2 : t₂.cellAt k₂ with ⟨_, ⟨⟨_, _⟩, _⟩⟩
  rw [boxCoord, boxCoord, h1, h2] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- `boxCoord` is injective: distinct labels occupy distinct `(r, i, j)` coordinates. -/
theorem boxCoord_injective (t : StandardMultiTableau lam) : Function.Injective t.boxCoord :=
  fun _ _ h ↦ t.cellAt_injective (cellAt_eq_of_boxCoord_eq h)

/-- Two pairs `(lam₁, t₁)` and `(lam₂, t₂)` in `Σ lam : SizedMultiPartition d n,
StandardMultiTableau lam.1` are equal iff their `Fin n → Fin d × ℕ × ℕ` coordinate sequences
coincide. -/
theorem sigma_mk_eq_iff_boxCoord {n : ℕ} {lam₁ lam₂ : SizedMultiPartition d n}
    {t₁ : StandardMultiTableau lam₁.1} {t₂ : StandardMultiTableau lam₂.1} :
    (⟨lam₁, t₁⟩ : Σ lam : SizedMultiPartition d n, StandardMultiTableau lam.1) = ⟨lam₂, t₂⟩ ↔
      (fun k : Fin n ↦ t₁.boxCoord (k.cast lam₁.2.symm)) =
        (fun k : Fin n ↦ t₂.boxCoord (k.cast lam₂.2.symm)) := by
  refine ⟨fun h ↦ by cases h; rfl, fun h ↦ ?_⟩; have hfn := congrFun h
  have hsub : ∀ {a b : SizedMultiPartition d n} (ta : StandardMultiTableau a.1)
      (tb : StandardMultiTableau b.1),
      (∀ k : Fin n, ta.boxCoord (k.cast a.2.symm) = tb.boxCoord (k.cast b.2.symm)) →
      ∀ {r : Fin d} {c : ℕ × ℕ}, c ∈ a.1 r → c ∈ b.1 r := fun {a b} ta tb hab {r c} hc ↦ by
    let k : Fin n := (ta ⟨r, ⟨c, hc⟩⟩).cast a.2; have hk := (hab k).symm
    rw [show k.cast a.2.symm = ta ⟨r, ⟨c, hc⟩⟩ from Fin.ext rfl, boxCoord_apply] at hk
    have hm := tb.boxCoord_snd_mem (k.cast b.2.symm); rwa [hk] at hm
  have hlam : lam₁ = lam₂ := Subtype.ext <| funext fun r ↦ YoungDiagram.ext <| Finset.ext fun c ↦ by
    simp only [YoungDiagram.mem_cells]; exact ⟨hsub t₁ t₂ hfn, hsub t₂ t₁ fun k ↦ (hfn k).symm⟩
  subst hlam; refine congrArg (Sigma.mk lam₁) (StandardMultiTableau.ext fun x ↦
    t₂.cellAt_injective ?_)
  have hk := hfn ((t₁ x).cast lam₁.2)
  rw [show ((t₁ x).cast lam₁.2).cast lam₁.2.symm = t₁ x from Fin.ext rfl] at hk
  rw [cellAt_apply, ← cellAt_eq_of_boxCoord_eq hk, cellAt_apply]
end Basic

/-! ### Colored Robinson–Schensted Bijection and Sum-of-Squares Formula -/

section ColoredRSK
section Helpers
variable {d n : ℕ}
private abbrev fiberCard (c : Fin n → Fin d) (r : Fin d) : ℕ := (Finset.univ.filter (c · = r)).card

@[irreducible] private def fiberOrderIso (c : Fin n → Fin d) (r : Fin d) {m : ℕ}
    (hm : fiberCard c r = m) : Fin m ≃o ↥(Finset.univ.filter (c · = r)) :=
  (Finset.univ.filter (c · = r)).orderIsoOfFin hm

private lemma fiberOrderIso_coe_congr {m : ℕ} {c₁ c₂ : Fin n → Fin d} (hc : c₁ = c₂) (r : Fin d)
    (hm₁ : fiberCard c₁ r = m) (hm₂ : fiberCard c₂ r = m) (i : Fin m) :
    (fiberOrderIso c₁ r hm₁ i).1 = (fiberOrderIso c₂ r hm₂ i).1 := by subst hc; rfl

private def singleSigmaEquiv {β : Fin d → Type*} (r : Fin d) :
    β r ≃ {p : Σ r' : Fin d, β r' // p.1 = r} :=
  ⟨fun x ↦ ⟨⟨r, x⟩, rfl⟩, fun p ↦ p.2 ▸ p.1.2, fun _ ↦ rfl, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩

private theorem card_filter_colorTableau (lam : SizedMultiPartition d n)
    (t : StandardMultiTableau lam.1) (r : Fin d) :
    fiberCard (fun k : Fin n ↦ (t.cellAt (k.cast lam.2.symm)).1) r = (lam.1 r).card := by
  have hsub : ↥(Finset.univ.filter fun k : Fin n ↦ (t.cellAt (k.cast lam.2.symm)).1 = r) ≃
      ↥(lam.1 r).cells :=
    (Equiv.subtypeEquivRight fun k ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k)))
      |>.trans <| (Equiv.subtypeEquiv ((finCongr lam.2.symm).trans t.equiv.symm) fun _ ↦ Iff.rfl)
      |>.trans (singleSigmaEquiv r).symm
  rw [fiberCard, ← Fintype.card_coe, Fintype.card_congr hsub, Fintype.card_coe]

private lemma mem_colorFilter (lam : SizedMultiPartition d n) (t : StandardMultiTableau lam.1)
    (r : Fin d) (x : ↥(lam.1 r).cells) :
    (t ⟨r, x⟩).cast lam.2 ∈ Finset.univ.filter
      (fun k : Fin n ↦ (t.cellAt (k.cast lam.2.symm)).1 = r) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [show ((t ⟨r, x⟩).cast lam.2).cast lam.2.symm = t ⟨r, x⟩ from Fin.ext rfl, cellAt_apply]⟩

private noncomputable def toCompSYT (lam : SizedMultiPartition d n)
    (t : StandardMultiTableau lam.1) (r : Fin d) : TauCeti.StandardYoungTableau (lam.1 r) :=
  let iso := fiberOrderIso (fun k : Fin n ↦ (t.cellAt (k.cast lam.2.symm)).1) r
    (card_filter_colorTableau lam t r)
  let f : ↥(lam.1 r).cells → Fin (lam.1 r).card :=
    fun x ↦ iso.symm ⟨(t ⟨r, x⟩).cast lam.2, mem_colorFilter lam t r x⟩
  { toTableau := Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h ↦ Subtype.ext <| congrArg (fun z : Σ r', ↥(lam.1 r').cells ↦ z.2.1) <|
        t.equiv.injective <| Fin.ext <| congrArg (Fin.val (n := n)) <|
          congrArg Subtype.val (iso.symm.injective h), by rw [Fintype.card_coe, Fintype.card_fin]⟩
    row_strict' := fun h hc ↦
      iso.symm.strictMono (Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr (t.row_strict' h hc)))
    col_strict' := fun h hc ↦
      iso.symm.strictMono (Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr (t.col_strict' h hc))) }

private noncomputable def ofColorSYT (lam : SizedMultiPartition d n)
    (c : {c : Fin n → Fin d // ∀ r : Fin d, (Finset.univ.filter (c · = r)).card = (lam.1 r).card})
    (T : ∀ r : Fin d, TauCeti.StandardYoungTableau (lam.1 r)) : StandardMultiTableau lam.1 where
  equiv := (Equiv.sigmaCongrRight fun r ↦ (T r).toTableau.trans <|
      (fiberOrderIso c.1 r (c.2 r)).toEquiv.trans <| Equiv.subtypeEquivRight fun k ↦
        Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k))).trans <|
      (Equiv.sigmaFiberEquiv c.1).trans (finCongr lam.2.symm)
  row_strict' {r _ _ _} h hc := Fin.lt_def.mpr (Fin.lt_def.mp (Subtype.coe_lt_coe.mpr
    ((fiberOrderIso c.1 r (c.2 r)).strictMono ((T r).row_strict h hc))))
  col_strict' {r _ _ _} h hc := Fin.lt_def.mpr (Fin.lt_def.mp (Subtype.coe_lt_coe.mpr
    ((fiberOrderIso c.1 r (c.2 r)).strictMono ((T r).col_strict h hc))))
end Helpers

/-- Explicit bijection between `StandardMultiTableau lam.1` (for `lam : SizedMultiPartition d n`)
and pairs of a color profile `c : Fin n → Fin d` with fiber cardinalities `(lam.1 r).card` and
componentwise standard Young tableaux `∀ r : Fin d, TauCeti.StandardYoungTableau (lam.1 r)`. -/
noncomputable def colorTableauEquiv {d n : ℕ} (lam : SizedMultiPartition d n) :
    StandardMultiTableau lam.1 ≃
      {c : Fin n → Fin d // ∀ r : Fin d, (Finset.univ.filter (c · = r)).card = (lam.1 r).card} ×
        (∀ r : Fin d, TauCeti.StandardYoungTableau (lam.1 r)) where
  toFun t := (⟨fun k ↦ (t.cellAt (k.cast lam.2.symm)).1, card_filter_colorTableau lam t⟩,
    toCompSYT lam t)
  invFun p := ofColorSYT lam p.1 p.2
  left_inv t := StandardMultiTableau.ext fun ⟨r, x⟩ ↦ by
    let iso := fiberOrderIso (fun k : Fin n ↦ (t.cellAt (k.cast lam.2.symm)).1) r
      (card_filter_colorTableau lam t r)
    change Fin.cast lam.2.symm (iso (iso.symm ⟨(t ⟨r, x⟩).cast lam.2,
      mem_colorFilter lam t r x⟩)).1 = t ⟨r, x⟩
    rw [iso.apply_symm_apply]; exact Fin.ext rfl
  right_inv := fun ⟨⟨c, hc⟩, T⟩ ↦ by
    let t := ofColorSYT lam ⟨c, hc⟩ T
    have hcolor : (fun k : Fin n ↦ (t.cellAt (k.cast lam.2.symm)).1) = c := funext fun k ↦ by
      have hk : ((k.cast lam.2.symm).cast lam.2 : Fin n) = k := Fin.ext rfl
      simp only [t, ofColorSYT, cellAt, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, hk]
      rfl
    refine Prod.ext (Subtype.ext hcolor) (funext fun r ↦
      TauCeti.StandardYoungTableau.ext fun x ↦ ?_)
    let iso' := fiberOrderIso (fun k : Fin n ↦ (t.cellAt (k.cast lam.2.symm)).1) r
      (card_filter_colorTableau lam t r)
    apply (fiberOrderIso c r (hc r)).injective; apply Subtype.ext
    rw [← fiberOrderIso_coe_congr hcolor r (card_filter_colorTableau lam t r) (hc r)]
    change (iso' (iso'.symm ⟨(t ⟨r, x⟩).cast lam.2, mem_colorFilter lam t r x⟩)).1 = _
    rw [iso'.apply_symm_apply]; exact Fin.ext rfl

section RSKHelpers
variable {d n : ℕ}
private abbrev SizedProfile (d n : ℕ) : Type := {m : Fin d → ℕ // ∑ r : Fin d, m r = n}

private abbrev ColorFiber (n : ℕ) (m : Fin d → ℕ) : Type :=
  {c : Fin n → Fin d // ∀ r : Fin d, fiberCard c r = m r}

private theorem sum_card_colorFibers (c : Fin n → Fin d) : ∑ r : Fin d, fiberCard c r = n := by
  simpa [fiberCard] using (Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin d))) (f := c) (fun x _ ↦ Finset.mem_univ (c x))).symm

private theorem card_filter_comp_perm (c : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) (r : Fin d) :
    fiberCard (c ∘ σ) r = fiberCard c r := Finset.card_equiv σ fun _ ↦ by simp

private def colorFlattenEquiv (c : Fin n → Fin d) {m : Fin d → ℕ} (hm : ∀ r, fiberCard c r = m r) :
    Fin n ≃ Σ r : Fin d, Fin (m r) :=
  (Equiv.sigmaFiberEquiv c).symm.trans <| Equiv.sigmaCongrRight fun r ↦
    (Equiv.subtypeEquivRight fun k ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k)))
      |>.symm.trans (fiberOrderIso c r (hm r)).symm.toEquiv

private lemma colorFlattenEquiv_symm (c : Fin n → Fin d) {m : Fin d → ℕ}
    (hm : ∀ r, fiberCard c r = m r) (r : Fin d) (i : Fin (m r)) :
    (colorFlattenEquiv c hm).symm ⟨r, i⟩ = (fiberOrderIso c r (hm r) i).1 := rfl

private def restrictPerm (cP : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) (r : Fin d) :
    Equiv.Perm (Fin (fiberCard cP r)) where
  toFun i := (fiberOrderIso cP r rfl).symm
    ⟨σ (fiberOrderIso (cP ∘ σ) r (card_filter_comp_perm cP σ r) i).1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp (fiberOrderIso (cP ∘ σ) r _ i).2).2⟩⟩
  invFun j := (fiberOrderIso (cP ∘ σ) r (card_filter_comp_perm cP σ r)).symm
    ⟨σ.symm (fiberOrderIso cP r rfl j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp [(Finset.mem_filter.mp (fiberOrderIso cP r rfl j).2).2]⟩⟩
  left_inv _ := by simp
  right_inv _ := by simp

private def ofProfilePerm {m : Fin d → ℕ} (cP cQ : ColorFiber n m)
    (τ : ∀ r : Fin d, Equiv.Perm (Fin (m r))) : Equiv.Perm (Fin n) :=
  (colorFlattenEquiv cQ.1 cQ.2).trans
    ((Equiv.sigmaCongrRight τ).trans (colorFlattenEquiv cP.1 cP.2).symm)

private lemma ofProfilePerm_symm_apply {m : Fin d → ℕ} (cP cQ : ColorFiber n m)
    (τ : ∀ r : Fin d, Equiv.Perm (Fin (m r))) (r : Fin d) (i : Fin (m r)) :
    ofProfilePerm cP cQ τ ((colorFlattenEquiv cQ.1 cQ.2).symm ⟨r, i⟩) =
      (fiberOrderIso cP.1 r (cP.2 r) (τ r i)).1 := by
  rw [ofProfilePerm, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

private def coloredPermToProfileEquiv (d n : ℕ) :
    (Fin n → Fin d) × Equiv.Perm (Fin n) ≃ Σ m : SizedProfile d n,
      ColorFiber n m.1 × ColorFiber n m.1 × (∀ r : Fin d, Equiv.Perm (Fin (m.1 r))) where
  toFun p := ⟨⟨fun r ↦ fiberCard p.1 r, sum_card_colorFibers p.1⟩,
    ⟨p.1, fun _ ↦ rfl⟩, ⟨p.1 ∘ p.2, card_filter_comp_perm p.1 p.2⟩, restrictPerm p.1 p.2⟩
  invFun q := (q.2.1.1, ofProfilePerm q.2.1 q.2.2.1 q.2.2.2)
  left_inv := fun (cP, σ) ↦ Prod.ext rfl <| Equiv.ext fun x ↦ by
    let cQ : ColorFiber n (fun r ↦ fiberCard cP r) := ⟨cP ∘ σ, card_filter_comp_perm cP σ⟩
    obtain ⟨⟨r, i⟩, rfl⟩ := (colorFlattenEquiv cQ.1 cQ.2).symm.surjective x
    rw [ofProfilePerm_symm_apply ⟨cP, fun _ ↦ rfl⟩ cQ (restrictPerm cP σ) r i,
      colorFlattenEquiv_symm]
    change ((fiberOrderIso cP r rfl) ((fiberOrderIso cP r rfl).symm _)).1 = _
    rw [OrderIso.apply_symm_apply]
  right_inv := fun ⟨⟨m, hm_sum⟩, ⟨cP, hcP⟩, ⟨cQ, hcQ⟩, τ⟩ ↦ by
    have hm : m = fun r ↦ fiberCard cP r := funext fun r ↦ (hcP r).symm; subst hm
    let σ := ofProfilePerm ⟨cP, hcP⟩ ⟨cQ, hcQ⟩ τ
    have hcQ_eq : cP ∘ σ = cQ := funext fun x ↦ by
      obtain ⟨⟨r, i⟩, rfl⟩ := (colorFlattenEquiv cQ hcQ).symm.surjective x
      change cP (σ ((colorFlattenEquiv cQ hcQ).symm ⟨r, i⟩)) = _
      rw [ofProfilePerm_symm_apply, colorFlattenEquiv_symm]
      exact (Finset.mem_filter.mp (fiberOrderIso cP r _ (τ r i)).2).2.trans
        (Finset.mem_filter.mp (fiberOrderIso cQ r _ i).2).2.symm
    refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext (Subtype.ext hcQ_eq)
      (funext fun r ↦ Equiv.ext fun i ↦ ?_))))
    apply (fiberOrderIso cP r rfl).injective; apply Subtype.ext
    change ((fiberOrderIso cP r rfl) ((fiberOrderIso cP r rfl).symm _)).1 = _
    rw [OrderIso.apply_symm_apply, Subtype.coe_mk, fiberOrderIso_coe_congr hcQ_eq r _ (hcQ r),
      ← colorFlattenEquiv_symm cQ hcQ r i, ofProfilePerm_symm_apply]

private noncomputable def rskYoungEquiv (m : ℕ) : Equiv.Perm (Fin m) ≃
    Σ μ : {μ : YoungDiagram // μ.card = m},
      TauCeti.StandardYoungTableau μ.1 × TauCeti.StandardYoungTableau μ.1 :=
  (TauCeti.rsk m).trans <| Equiv.sigmaCongrLeft
    (β := fun μ : {μ : YoungDiagram // μ.card = m} ↦
      TauCeti.StandardYoungTableau μ.1 × TauCeti.StandardYoungTableau μ.1)
    ⟨fun p ↦ ⟨YoungDiagram.ofPartition p, YoungDiagram.card_ofPartition p⟩,
     fun μ ↦ μ.1.toPartition μ.2, fun _ ↦ YoungDiagram.toPartition_ofPartition,
     fun μ ↦ Subtype.ext (YoungDiagram.ofPartition_toPartition μ.2)⟩

private noncomputable def tableauPairToProfileEquiv (d n : ℕ) :
    (Σ lam : SizedMultiPartition d n, StandardMultiTableau lam.1 × StandardMultiTableau lam.1) ≃
      Σ m : SizedProfile d n, ColorFiber n m.1 × ColorFiber n m.1 ×
        ∀ r : Fin d, Σ μ : {μ : YoungDiagram // μ.card = m.1 r},
          TauCeti.StandardYoungTableau μ.1 × TauCeti.StandardYoungTableau μ.1 where
  toFun p := let eP := colorTableauEquiv p.1 p.2.1; let eQ := colorTableauEquiv p.1 p.2.2
    ⟨⟨fun r ↦ (p.1.1 r).card, MultiPartition.size_def p.1.1 ▸ p.1.2⟩,
      eP.1, eQ.1, fun r ↦ ⟨⟨p.1.1 r, rfl⟩, eP.2 r, eQ.2 r⟩⟩
  invFun q :=
    let lam : SizedMultiPartition d n := ⟨fun r ↦ (q.2.2.2 r).1.1, by
      rw [MultiPartition.size_def]; simp only [(q.2.2.2 _).1.2]; exact q.1.2⟩
    ⟨lam, (colorTableauEquiv lam).symm
        (⟨q.2.1.1, fun r ↦ (q.2.1.2 r).trans ((q.2.2.2 r).1.2).symm⟩, fun r ↦ (q.2.2.2 r).2.1),
      (colorTableauEquiv lam).symm
        (⟨q.2.2.1.1, fun r ↦ (q.2.2.1.2 r).trans ((q.2.2.2 r).1.2).symm⟩, fun r ↦ (q.2.2.2 r).2.2)⟩
  left_inv := fun ⟨lam, P, Q⟩ ↦ congrArg (Sigma.mk lam) (Prod.ext
    ((colorTableauEquiv lam).left_inv P) ((colorTableauEquiv lam).left_inv Q))
  right_inv := fun ⟨⟨m, hm_sum⟩, cP, cQ, g⟩ ↦ by
    obtain ⟨μ₀, P₀, Q₀, hcard, rfl⟩ : ∃ (μ₀ : MultiPartition d)
        (P₀ Q₀ : ∀ r, TauCeti.StandardYoungTableau (μ₀ r)) (hcard : ∀ r, (μ₀ r).card = m r),
        g = fun r ↦ ⟨⟨μ₀ r, hcard r⟩, P₀ r, Q₀ r⟩ :=
      ⟨fun r ↦ (g r).1.1, fun r ↦ (g r).2.1, fun r ↦ (g r).2.2, fun r ↦ (g r).1.2, rfl⟩
    have hm : m = fun r ↦ (μ₀ r).card := funext fun r ↦ (hcard r).symm
    subst hm; dsimp only; simp only [Equiv.apply_symm_apply]
end RSKHelpers

/-- **Colored Robinson–Schensted bijection**: explicit equivalence between colored permutations
`(Fin n → Fin d) × Equiv.Perm (Fin n)` of $G(d, 1, n)$ and pairs of standard multi-tableaux of
common shape in `SizedMultiPartition d n`. -/
noncomputable def coloredRskEquiv (d n : ℕ) :
    (Fin n → Fin d) × Equiv.Perm (Fin n) ≃
      Σ lam : SizedMultiPartition d n, StandardMultiTableau lam.1 × StandardMultiTableau lam.1 :=
  (coloredPermToProfileEquiv d n).trans <|
    (Equiv.sigmaCongrRight fun (m : SizedProfile d n) ↦ Equiv.prodCongr (Equiv.refl _) <|
      Equiv.prodCongr (Equiv.refl _) <| Equiv.piCongrRight fun r ↦ rskYoungEquiv (m.1 r)).trans
      (tableauPairToProfileEquiv d n).symm

/-- **Sum-of-squares formula for standard multi-tableaux**: the sum of squared counts of standard
multi-tableaux over all $d$-partitions of size $n$ equals $d^n \cdot n! = |G(d, 1, n)|$. -/
theorem sum_card_standardMultiTableau_sq (d n : ℕ) :
    ∑ lam : SizedMultiPartition d n, Fintype.card (StandardMultiTableau lam.1) ^ 2 =
      d ^ n * n.factorial := by
  have hcard := Fintype.card_congr (coloredRskEquiv d n)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_sigma] at hcard
  simp only [Fintype.card_fin, Fintype.card_prod, ← sq] at hcard; exact hcard.symm

end ColoredRSK

/-! ### Admissible Adjacent Swaps, Content Separation, and Corner-Bubbling Connectedness -/

section Swaps
variable {d : ℕ} {lam : MultiPartition d}

/-- An adjacent swap `(k, k + 1)` (`hk : k + 1 < lam.size`) is admissible for `t` if post-composing
`t.equiv` with `Equiv.swap ⟨k, _⟩ ⟨k + 1, hk⟩` yields a valid `StandardMultiTableau lam`. -/
@[expose] def IsAdmissibleSwap (t : StandardMultiTableau lam) (k : ℕ) (hk : k + 1 < lam.size) :
    Prop :=
  ∃ u : StandardMultiTableau lam, u.equiv = t.equiv.trans (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)

/-- Decidability of `StandardMultiTableau.IsAdmissibleSwap`. -/
noncomputable instance instDecidableIsAdmissibleSwap (t : StandardMultiTableau lam) (k : ℕ)
    (hk : k + 1 < lam.size) : Decidable (t.IsAdmissibleSwap k hk) := by
  unfold IsAdmissibleSwap; exact inferInstance

/-- Standard multi-tableau obtained from `t` by an admissible adjacent swap `(k, k + 1)`. -/
@[expose] def swap (t : StandardMultiTableau lam) {k : ℕ} {hk : k + 1 < lam.size}
    (hadm : t.IsAdmissibleSwap k hk) : StandardMultiTableau lam where
  equiv := t.equiv.trans (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
  row_strict' h hc := by obtain ⟨u, hu⟩ := hadm; rw [← hu]; exact u.row_strict' h hc
  col_strict' h hc := by obtain ⟨u, hu⟩ := hadm; rw [← hu]; exact u.col_strict' h hc

@[simp, grind =] theorem swap_apply (t : StandardMultiTableau lam) {k : ℕ} {hk : k + 1 < lam.size}
    (hadm : t.IsAdmissibleSwap k hk) (x : Σ r : Fin d, ↥(lam r).cells) :
    t.swap hadm x = Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (t x) := rfl

@[simp, grind =] theorem swap_cellAt (t : StandardMultiTableau lam) {k : ℕ} {hk : k + 1 < lam.size}
    (hadm : t.IsAdmissibleSwap k hk) (m : Fin lam.size) :
    (t.swap hadm).cellAt m = t.cellAt (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ m) := by
  simp [cellAt, swap]

@[simp, grind =] theorem swap_boxCoord (t : StandardMultiTableau lam) {k : ℕ}
    {hk : k + 1 < lam.size} (hadm : t.IsAdmissibleSwap k hk) (m : Fin lam.size) :
    (t.swap hadm).boxCoord m = t.boxCoord (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ m) := by
  rw [boxCoord, boxCoord, swap_cellAt]

/-- Admissibility is preserved under applying `swap`. -/
theorem isAdmissibleSwap_swap (t : StandardMultiTableau lam) {k : ℕ} {hk : k + 1 < lam.size}
    (hadm : t.IsAdmissibleSwap k hk) : (t.swap hadm).IsAdmissibleSwap k hk :=
  ⟨t, Equiv.ext fun _ ↦ by simp [swap]⟩

@[simp, grind =] theorem swap_swap (t : StandardMultiTableau lam) {k : ℕ} {hk : k + 1 < lam.size}
    (hadm : t.IsAdmissibleSwap k hk) : (t.swap hadm).swap (t.isAdmissibleSwap_swap hadm) = t :=
  StandardMultiTableau.ext fun _ ↦ by simp

private theorem swap_lt_swap_of_lt_of_not_pair {n k : ℕ} (hk : k + 1 < n) {u v : Fin n}
    (huv : u < v) (hnot : ¬ (u = ⟨k, by omega⟩ ∧ v = ⟨k + 1, hk⟩)) :
    Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ u < Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ v := by
  simp only [Fin.ext_iff, Fin.lt_def, not_and] at huv hnot
  simp only [Equiv.swap_apply_def, Fin.lt_def, apply_ite Fin.val, Fin.ext_iff]; split_ifs <;> omega

private theorem sigma_cell_eq_iff {r₁ r₂ : Fin d} {p₁ p₂ : ℕ × ℕ}
    {h₁ : p₁ ∈ lam r₁} {h₂ : p₂ ∈ lam r₂} :
    (⟨r₁, ⟨p₁, h₁⟩⟩ : Σ r : Fin d, ↥(lam r).cells) = ⟨r₂, ⟨p₂, h₂⟩⟩ ↔ r₁ = r₂ ∧ p₁ = p₂ :=
  ⟨fun h ↦ ⟨congrArg Sigma.fst h, congrArg (fun z : Σ r, ↥(lam r).cells ↦ z.2.1) h⟩,
   fun ⟨hr, hp⟩ ↦ by subst hr hp; rfl⟩

private theorem adjacent_of_le_consec {t : StandardMultiTableau lam} {r : Fin d}
    {i₁ j₁ i₂ j₂ k : ℕ} {hm₁ : (i₁, j₁) ∈ lam r} {hm₂ : (i₂, j₂) ∈ lam r}
    (ht0 : (t ⟨r, ⟨(i₁, j₁), hm₁⟩⟩).val = k) (ht1 : (t ⟨r, ⟨(i₂, j₂), hm₂⟩⟩).val = k + 1)
    (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) : (i₁ = i₂ ∧ j₂ = j₁ + 1) ∨ (j₁ = j₂ ∧ i₂ = i₁ + 1) := by
  have hne : ¬ (i₁ = i₂ ∧ j₁ = j₂) := fun ⟨h1, h2⟩ ↦ by subst h1 h2; omega
  by_cases hsum : (i₂ - i₁) + (j₂ - j₁) = 1
  · omega
  · let cm := if i₁ = i₂ then (i₁, j₁ + 1) else if j₁ = j₂ then (i₁ + 1, j₁) else (i₁, j₂)
    have hcm_le : cm.1 ≤ i₂ ∧ cm.2 ≤ j₂ := by dsimp [cm]; split_ifs <;> omega
    have hcm_mem : cm ∈ lam r := (lam r).up_left_mem hcm_le.1 hcm_le.2 hm₂
    have hm_gt := t.strictMono_of_lt (c₁ := ⟨(i₁, j₁), hm₁⟩) (c₂ := ⟨cm, hcm_mem⟩)
      (Prod.lt_iff.mpr (by dsimp [cm]; split_ifs <;> omega))
    have hm_lt := t.strictMono_of_lt (c₁ := ⟨cm, hcm_mem⟩) (c₂ := ⟨(i₂, j₂), hm₂⟩)
      (Prod.lt_iff.mpr (by dsimp [cm]; split_ifs <;> omega))
    rw [Fin.lt_def] at hm_gt hm_lt; omega

/-- **Exact geometric characterization of non-admissible adjacent swaps**: `(k, k + 1)` is
non-admissible iff `r₁ = r₂` and `(i₂, j₂)` equals `(i₁, j₁ + 1)` or `(i₁ + 1, j₁)`. -/
theorem not_isAdmissibleSwap_iff (t : StandardMultiTableau lam) (k : ℕ) (hk : k + 1 < lam.size) :
    ¬ t.IsAdmissibleSwap k hk ↔ (t.boxCoord ⟨k, by omega⟩).1 = (t.boxCoord ⟨k + 1, hk⟩).1 ∧
      (((t.boxCoord ⟨k, by omega⟩).2.1 = (t.boxCoord ⟨k + 1, hk⟩).2.1 ∧
          (t.boxCoord ⟨k + 1, hk⟩).2.2 = (t.boxCoord ⟨k, by omega⟩).2.2 + 1) ∨
        ((t.boxCoord ⟨k, by omega⟩).2.2 = (t.boxCoord ⟨k + 1, hk⟩).2.2 ∧
          (t.boxCoord ⟨k + 1, hk⟩).2.1 = (t.boxCoord ⟨k, by omega⟩).2.1 + 1)) := by
  rcases hx0 : t.cellAt ⟨k, by omega⟩ with ⟨r₁, ⟨⟨i₁, j₁⟩, hm₁⟩⟩
  rcases hx1 : t.cellAt ⟨k + 1, hk⟩ with ⟨r₂, ⟨⟨i₂, j₂⟩, hm₂⟩⟩
  have ht0 : t ⟨r₁, ⟨(i₁, j₁), hm₁⟩⟩ = ⟨k, by omega⟩ := by rw [← hx0, apply_cellAt]
  have ht1 : t ⟨r₂, ⟨(i₂, j₂), hm₂⟩⟩ = ⟨k + 1, hk⟩ := by rw [← hx1, apply_cellAt]
  rw [boxCoord, boxCoord, hx0, hx1]; dsimp only; refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hgeom
    have hsw : ∀ {r : Fin d} {c₁ c₂ : ↥(lam r).cells}, c₁.1 < c₂.1 →
        Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (t ⟨r, c₁⟩) <
          Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (t ⟨r, c₂⟩) := fun {r c₁ c₂} hlt ↦ by
      rcases c₁ with ⟨⟨a₁, b₁⟩, hc₁⟩; rcases c₂ with ⟨⟨a₂, b₂⟩, hc₂⟩
      refine swap_lt_swap_of_lt_of_not_pair hk (t.strictMono_of_lt hlt) fun ⟨hu, hv⟩ ↦ ?_
      obtain ⟨rfl, hp1⟩ := sigma_cell_eq_iff.mp (t.equiv.injective (hu.trans ht0.symm))
      obtain ⟨rfl, hp2⟩ := sigma_cell_eq_iff.mp (t.equiv.injective (hv.trans ht1.symm))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp2
      obtain ⟨ha, hb⟩ := Prod.le_def.mp hlt.le
      exact hgeom ⟨rfl, adjacent_of_le_consec (congrArg Fin.val ht0) (congrArg Fin.val ht1) ha hb⟩
    exact hnot ⟨{ equiv := t.equiv.trans (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩)
                  row_strict' := fun h _ ↦ hsw (Prod.mk_lt_mk_iff_right.mpr h)
                  col_strict' := fun h _ ↦ hsw (Prod.mk_lt_mk_iff_left.mpr h) }, rfl⟩
  · rintro ⟨rfl, hadj⟩ ⟨u, hu⟩
    have hle := u.mono_of_le (r := r₁) (c₁ := ⟨(i₁, j₁), hm₁⟩) (c₂ := ⟨(i₂, j₂), hm₂⟩)
      (by rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Prod.le_def])
    change u.equiv _ ≤ u.equiv _ at hle
    rw [hu, Equiv.trans_apply, Equiv.trans_apply, equiv_apply, equiv_apply, ht0, ht1,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Fin.le_iff_val_le_val] at hle
    exact absurd hle (by dsimp only; omega)

/-- When `(k, k + 1)` is not admissible, `k` and `k + 1` lie in the same component `r₁ = r₂`. -/
theorem boxCoord_fst_eq_of_not_isAdmissibleSwap {t : StandardMultiTableau lam} {k : ℕ}
    {hk : k + 1 < lam.size} (hnot : ¬ t.IsAdmissibleSwap k hk) :
    (t.boxCoord ⟨k, by omega⟩).1 = (t.boxCoord ⟨k + 1, hk⟩).1 :=
  ((not_isAdmissibleSwap_iff t k hk).mp hnot).1

/-- Non-admissible `(k, k + 1)` implies strict lexicographic order on `Fin d × ℕ × ℕ`. -/
theorem boxCoord_lex_lt_of_not_isAdmissibleSwap {t : StandardMultiTableau lam} {k : ℕ}
    {hk : k + 1 < lam.size} (hnot : ¬ t.IsAdmissibleSwap k hk) :
    (t.boxCoord ⟨k, by omega⟩).1 < (t.boxCoord ⟨k + 1, hk⟩).1 ∨
      ((t.boxCoord ⟨k, by omega⟩).1 = (t.boxCoord ⟨k + 1, hk⟩).1 ∧
        ((t.boxCoord ⟨k, by omega⟩).2.1 < (t.boxCoord ⟨k + 1, hk⟩).2.1 ∨
          ((t.boxCoord ⟨k, by omega⟩).2.1 = (t.boxCoord ⟨k + 1, hk⟩).2.1 ∧
            (t.boxCoord ⟨k, by omega⟩).2.2 < (t.boxCoord ⟨k + 1, hk⟩).2.2))) := by
  rcases (not_isAdmissibleSwap_iff t k hk).mp hnot with ⟨hr, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩
  · exact Or.inr ⟨hr, Or.inr ⟨hi, by omega⟩⟩
  · exact Or.inr ⟨hr, Or.inl (by omega)⟩

/-- When `(k, k + 1)` is not admissible, the content difference `(j₂ - i₂) - (j₁ - i₁)` is `±1`. -/
theorem content_sub_eq_one_or_neg_one_of_not_isAdmissibleSwap {t : StandardMultiTableau lam}
    {k : ℕ} {hk : k + 1 < lam.size} (hnot : ¬ t.IsAdmissibleSwap k hk) :
    (((t.boxCoord ⟨k + 1, hk⟩).2.2 : ℤ) - ((t.boxCoord ⟨k + 1, hk⟩).2.1 : ℤ)) -
        (((t.boxCoord ⟨k, by omega⟩).2.2 : ℤ) - ((t.boxCoord ⟨k, by omega⟩).2.1 : ℤ)) = 1 ∨
      (((t.boxCoord ⟨k + 1, hk⟩).2.2 : ℤ) - ((t.boxCoord ⟨k + 1, hk⟩).2.1 : ℤ)) -
        (((t.boxCoord ⟨k, by omega⟩).2.2 : ℤ) - ((t.boxCoord ⟨k, by omega⟩).2.1 : ℤ)) = -1 := by
  rcases (not_isAdmissibleSwap_iff t k hk).mp hnot with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩
  · left; omega
  · right; omega

/-- **Consecutive-label content separation**: `t.IsAdmissibleSwap k hk` at `r₁ = r₂` gives `≥ 2`. -/
theorem two_le_natAbs_content_sub_of_isAdmissibleSwap {t : StandardMultiTableau lam} {k : ℕ}
    {hk : k + 1 < lam.size} (hadm : t.IsAdmissibleSwap k hk)
    (hr : (t.boxCoord ⟨k, by omega⟩).1 = (t.boxCoord ⟨k + 1, hk⟩).1) :
    2 ≤ ((((t.boxCoord ⟨k + 1, hk⟩).2.2 : ℤ) - ((t.boxCoord ⟨k + 1, hk⟩).2.1 : ℤ)) -
      (((t.boxCoord ⟨k, by omega⟩).2.2 : ℤ) - ((t.boxCoord ⟨k, by omega⟩).2.1 : ℤ))).natAbs := by
  rcases hx0 : t.cellAt ⟨k, by omega⟩ with ⟨r₁, ⟨⟨i₁, j₁⟩, hm₁⟩⟩
  rcases hx1 : t.cellAt ⟨k + 1, hk⟩ with ⟨r₂, ⟨⟨i₂, j₂⟩, hm₂⟩⟩
  obtain rfl : r₁ = r₂ := by rw [boxCoord, boxCoord, hx0, hx1] at hr; exact hr
  have ht0 : t ⟨r₁, ⟨(i₁, j₁), hm₁⟩⟩ = ⟨k, by omega⟩ := by rw [← hx0, apply_cellAt]
  have ht1 : t ⟨r₁, ⟨(i₂, j₂), hm₂⟩⟩ = ⟨k + 1, hk⟩ := by rw [← hx1, apply_cellAt]
  have hnot_le12 : ¬ (i₁ ≤ i₂ ∧ j₁ ≤ j₂) := fun ⟨hi, hj⟩ ↦ (not_isAdmissibleSwap_iff _ _ hk).mpr
    (by rw [boxCoord, boxCoord, hx0, hx1]; exact ⟨rfl,
      adjacent_of_le_consec (congrArg Fin.val ht0) (congrArg Fin.val ht1) hi hj⟩) hadm
  have hnot_le21 : ¬ (i₂ ≤ i₁ ∧ j₂ ≤ j₁) := fun ⟨hi, hj⟩ ↦ by
    have hle := t.mono_of_le (c₁ := ⟨(i₂, j₂), hm₂⟩) (c₂ := ⟨(i₁, j₁), hm₁⟩)
      (Prod.le_def.mpr ⟨hi, hj⟩)
    rw [ht0, ht1] at hle; exact absurd (show k + 1 ≤ k from hle) (by omega)
  rw [boxCoord, boxCoord, hx0, hx1]; dsimp only; omega

/-- `YoungDiagram.cellContent` form of `two_le_natAbs_content_sub_of_isAdmissibleSwap`. -/
theorem two_le_natAbs_cellContent_sub_of_isAdmissibleSwap {t : StandardMultiTableau lam} {k : ℕ}
    {hk : k + 1 < lam.size} (hadm : t.IsAdmissibleSwap k hk)
    (hr : (t.boxCoord ⟨k, by omega⟩).1 = (t.boxCoord ⟨k + 1, hk⟩).1) :
    2 ≤ (YoungDiagram.cellContent (t.boxCoord ⟨k + 1, hk⟩).2 -
      YoungDiagram.cellContent (t.boxCoord ⟨k, by omega⟩).2).natAbs := by
  simpa only [YoungDiagram.cellContent_def] using
    two_le_natAbs_content_sub_of_isAdmissibleSwap hadm hr

/-- **Content bound**: for any box `(r, ⟨(i, j), hmem⟩)` of `lam`, `|j - i| < lam.size`. -/
theorem natAbs_content_lt_size (r : Fin d) (c : ↥(lam r).cells) :
    ((c.1.2 : ℤ) - (c.1.1 : ℤ)).natAbs < lam.size := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  have hi : i < (lam r).card := (YoungDiagram.mem_iff_lt_colLen.mp hc).trans_le <|
    (lam r).colLen_eq_card ▸ Finset.card_le_card fun _ hx ↦ (YoungDiagram.mem_col_iff.mp hx).1
  have hj : j < (lam r).card := (YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le <|
    (lam r).rowLen_eq_card ▸ Finset.card_le_card fun _ hx ↦ (YoungDiagram.mem_row_iff.mp hx).1
  have := SizedMultiPartition.card_component_le_size lam r; dsimp only; omega

/-- **Content bound for fixed size `n`**: `((c.1.2 : ℤ) - (c.1.1 : ℤ)).natAbs < n`. -/
theorem natAbs_content_lt_of_size_eq {n : ℕ} (hlam : lam.size = n) (r : Fin d)
    (c : ↥(lam r).cells) : ((c.1.2 : ℤ) - (c.1.1 : ℤ)).natAbs < n :=
  hlam ▸ natAbs_content_lt_size r c

/-! #### Corner-Bubbling Connectedness -/

private abbrev AdjSwapStep (mu : MultiPartition d) (a b : StandardMultiTableau mu) : Prop :=
  ∃ (k : ℕ) (hk : k + 1 < mu.size) (hadm : a.IsAdmissibleSwap k hk), b = a.swap hadm

private theorem reflTransGen_swap_symm {a b : StandardMultiTableau lam}
    (h : Relation.ReflTransGen (AdjSwapStep lam) a b) :
    Relation.ReflTransGen (AdjSwapStep lam) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    rcases hs with ⟨k, hk, hadm, rfl⟩; exact ih.head ⟨k, hk, _, (swap_swap _ hadm).symm⟩

private abbrev eraseCorner (mu : MultiPartition d) (r₀ : Fin d) (c₀ : ℕ × ℕ) : MultiPartition d :=
  Function.update mu r₀ ((mu r₀).erase c₀)

section CornerErase
variable {n : ℕ} {r₀ : Fin d} {c₀ : ℕ × ℕ}
private theorem isAdmissibleSwap_of_isCorner (hc₀ : (lam r₀).IsCorner c₀)
    (t : StandardMultiTableau lam) (hk : (t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val + 1 < lam.size) :
    t.IsAdmissibleSwap (t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val hk := by
  by_contra hnot
  have h0 : t.boxCoord ⟨(t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val, (t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).isLt⟩ =
      (r₀, c₀.1, c₀.2) := by simpa only [Fin.eta] using t.boxCoord_apply r₀ ⟨c₀, hc₀.mem⟩
  have hmem := t.boxCoord_snd_mem ⟨(t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val + 1, hk⟩
  rcases (not_isAdmissibleSwap_iff t _ hk).mp hnot with ⟨hr, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ <;>
    (rw [h0] at hr hi hj; dsimp only at hr hi hj)
  · rw [← hr, ← Prod.eta (t.boxCoord ⟨_, hk⟩).2, ← hi, hj] at hmem; exact hc₀.right_notMem hmem
  · rw [← hr, ← Prod.eta (t.boxCoord ⟨_, hk⟩).2, hi, ← hj] at hmem; exact hc₀.below_notMem hmem

private theorem exists_reflTransGen_max_of_isCorner (hsize : lam.size = n + 1)
    (hc₀ : (lam r₀).IsCorner c₀) (t : StandardMultiTableau lam) :
    ∃ t' : StandardMultiTableau lam,
      Relation.ReflTransGen (AdjSwapStep lam) t t' ∧ (t' ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n := by
  let x₀ : Σ r : Fin d, ↥(lam r).cells := ⟨r₀, ⟨c₀, hc₀.mem⟩⟩
  suffices h : ∀ (rem : ℕ) (v : StandardMultiTableau lam), n - (v x₀).val = rem →
      ∃ v' : StandardMultiTableau lam,
        Relation.ReflTransGen (AdjSwapStep lam) v v' ∧ (v' x₀).val = n from h (n - (t x₀).val) t rfl
  intro rem; induction rem with
  | zero =>
    intro v hv; have hlt : (v x₀).val < n + 1 := hsize ▸ (v x₀).isLt; exact ⟨v, .refl, by omega⟩
  | succ _ ih =>
    intro v hv; have hk : (v x₀).val + 1 < lam.size := by omega
    have hadm := isAdmissibleSwap_of_isCorner hc₀ v hk
    have hv₁ : ((v.swap hadm) x₀).val = (v x₀).val + 1 := by
      change (Equiv.swap ⟨(v x₀).val, _⟩ ⟨(v x₀).val + 1, hk⟩ (v x₀)).val = _
      rw [show (⟨(v x₀).val, _⟩ : Fin lam.size) = v x₀ from Fin.eta _ _, Equiv.swap_apply_left]
    obtain ⟨v', hrel, hv'⟩ := ih (v.swap hadm) (by omega)
    exact ⟨v', .head ⟨(v x₀).val, hk, hadm, rfl⟩ hrel, hv'⟩

private theorem mem_eraseCorner_iff {r : Fin d} {p : ℕ × ℕ} (hc₀ : (lam r₀).IsCorner c₀) :
    p ∈ eraseCorner lam r₀ c₀ r ↔ p ∈ lam r ∧ ¬ (r = r₀ ∧ p = c₀) := by
  by_cases hr : r = r₀
  · subst hr; simp [eraseCorner, hc₀.mem_erase_iff]
  · simp [eraseCorner, hr]

private theorem size_eraseCorner (hsize : lam.size = n + 1) (hc₀ : (lam r₀).IsCorner c₀) :
    (eraseCorner lam r₀ c₀).size = n := by
  have hadd : MultiPartition.HasSingleBoxAdd (eraseCorner lam r₀ c₀) lam := ⟨r₀, by
    rw [eraseCorner, Function.update_self]; exact lt_of_le_of_ne ((lam r₀).erase_le c₀) fun heq ↦
      YoungDiagram.notMem_erase ((congrArg (c₀ ∈ ·) heq).mpr hc₀.mem),
    by rw [eraseCorner, Function.update_self, hc₀.card_erase],
    fun j hj ↦ (Function.update_of_ne hj _ lam).symm⟩
  have hs := hadd.size_eq_succ; omega

private noncomputable def eraseCornerTableau (hsize : lam.size = n + 1)
    (hc₀ : (lam r₀).IsCorner c₀) (t : StandardMultiTableau lam)
    (ht : (t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n) : StandardMultiTableau (eraseCorner lam r₀ c₀) :=
  have hsize' : (eraseCorner lam r₀ c₀).size = n := size_eraseCorner hsize hc₀
  let f : (Σ r : Fin d, ↥(eraseCorner lam r₀ c₀ r).cells) → Fin (eraseCorner lam r₀ c₀).size :=
    fun y ↦ let hy := (mem_eraseCorner_iff hc₀).mp y.2.2
      ⟨(t ⟨y.1, ⟨y.2.1, hy.1⟩⟩).val, by
        have h1 := (t ⟨y.1, ⟨y.2.1, hy.1⟩⟩).isLt
        have hne : (t ⟨y.1, ⟨y.2.1, hy.1⟩⟩).val ≠ n := fun heq ↦
          hy.2 (sigma_cell_eq_iff.mp (t.equiv.injective (Fin.ext (heq.trans ht.symm))))
        omega⟩
  { equiv := Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun ⟨r₁, ⟨p₁, _⟩⟩ ⟨r₂, ⟨p₂, _⟩⟩ h ↦ by
        obtain ⟨rfl, rfl⟩ := sigma_cell_eq_iff.mp
          (t.equiv.injective (Fin.ext (congrArg (Fin.val (n := (eraseCorner lam r₀ c₀).size)) h)))
        rfl,
       by rw [Fintype.card_sigma, Fintype.card_fin]; simp only [Fintype.card_coe]
          exact MultiPartition.size_def _ ▸ rfl⟩
    row_strict' := fun h hc ↦ t.row_strict' h ((mem_eraseCorner_iff hc₀).mp hc).1
    col_strict' := fun h hc ↦ t.col_strict' h ((mem_eraseCorner_iff hc₀).mp hc).1 }

private lemma eraseCornerTableau_val (hsize : lam.size = n + 1) (hc₀ : (lam r₀).IsCorner c₀)
    (t : StandardMultiTableau lam) (ht : (t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n)
    (y : Σ r : Fin d, ↥(eraseCorner lam r₀ c₀ r).cells) :
    (eraseCornerTableau hsize hc₀ t ht y).val =
      (t ⟨y.1, ⟨y.2.1, ((mem_eraseCorner_iff hc₀).mp y.2.2).1⟩⟩).val := rfl

private theorem eraseCornerTableau_boxCoord (hsize : lam.size = n + 1) (hc₀ : (lam r₀).IsCorner c₀)
    (t : StandardMultiTableau lam) (ht : (t ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n) (m : ℕ)
    (hm : m < (eraseCorner lam r₀ c₀).size) :
    (eraseCornerTableau hsize hc₀ t ht).boxCoord ⟨m, hm⟩ =
      t.boxCoord ⟨m, by have := size_eraseCorner hsize hc₀; omega⟩ := by
  let w := eraseCornerTableau hsize hc₀ t ht
  rcases hy : w.cellAt ⟨m, hm⟩ with ⟨r, ⟨⟨i, j⟩, hmem⟩⟩
  have hw : w ⟨r, ⟨(i, j), hmem⟩⟩ = ⟨m, hm⟩ := by rw [← hy, apply_cellAt]
  have ht_eq : t ⟨r, ⟨(i, j), ((mem_eraseCorner_iff hc₀).mp hmem).1⟩⟩ =
      ⟨m, by have := size_eraseCorner hsize hc₀; omega⟩ :=
    Fin.ext ((eraseCornerTableau_val hsize hc₀ t ht ⟨r, ⟨(i, j), hmem⟩⟩).symm.trans
      (congrArg Fin.val hw))
  rw [boxCoord, hy, ← ht_eq, boxCoord_apply]

private theorem eraseCornerTableau_injective (hsize : lam.size = n + 1)
    (hc₀ : (lam r₀).IsCorner c₀) {a₁ a₂ : StandardMultiTableau lam}
    (ha₁ : (a₁ ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n) (ha₂ : (a₂ ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n)
    (heq : eraseCornerTableau hsize hc₀ a₁ ha₁ = eraseCornerTableau hsize hc₀ a₂ ha₂) :
    a₁ = a₂ := StandardMultiTableau.ext fun ⟨r, ⟨p, hp⟩⟩ ↦ Fin.ext <| by
  by_cases hx : r = r₀ ∧ p = c₀
  · obtain ⟨rfl, rfl⟩ := hx; exact ha₁.trans ha₂.symm
  · have hy : p ∈ eraseCorner lam r₀ c₀ r := (mem_eraseCorner_iff hc₀).mpr ⟨hp, hx⟩
    exact (eraseCornerTableau_val hsize hc₀ a₁ ha₁ ⟨r, ⟨p, hy⟩⟩).symm.trans <|
      (congrArg (fun w ↦ (w ⟨r, ⟨p, hy⟩⟩).val) heq).trans
        (eraseCornerTableau_val hsize hc₀ a₂ ha₂ ⟨r, ⟨p, hy⟩⟩)

private theorem exists_reflTransGen_of_eraseCornerTableau (hsize : lam.size = n + 1)
    (hc₀ : (lam r₀).IsCorner c₀) {w₁ w₂ : StandardMultiTableau (eraseCorner lam r₀ c₀)}
    (h : Relation.ReflTransGen (AdjSwapStep (eraseCorner lam r₀ c₀)) w₁ w₂)
    (a : StandardMultiTableau lam) (ha : (a ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n)
    (hw₁ : eraseCornerTableau hsize hc₀ a ha = w₁) :
    ∃ (b : StandardMultiTableau lam) (hb : (b ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n),
      Relation.ReflTransGen (AdjSwapStep lam) a b ∧ eraseCornerTableau hsize hc₀ b hb = w₂ := by
  have hsize' := size_eraseCorner hsize hc₀; induction h with
  | refl => exact ⟨a, ha, .refl, hw₁⟩
  | tail _ hs ih =>
    obtain ⟨a₁, ha₁, hrel₁, rfl⟩ := ih; rcases hs with ⟨k, hk, hadm, rfl⟩
    have hk_lam : k + 1 < lam.size := by omega
    have hadm_a : a₁.IsAdmissibleSwap k hk_lam := by
      by_contra hnot
      rw [not_isAdmissibleSwap_iff, ← eraseCornerTableau_boxCoord hsize hc₀ a₁ ha₁ k (by omega),
        ← eraseCornerTableau_boxCoord hsize hc₀ a₁ ha₁ (k + 1) hk,
        ← not_isAdmissibleSwap_iff] at hnot
      exact hnot hadm
    have ha₂ : ((a₁.swap hadm_a) ⟨r₀, ⟨c₀, hc₀.mem⟩⟩).val = n := by
      simp only [swap_apply, Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff]
      split_ifs <;> omega
    refine ⟨a₁.swap hadm_a, ha₂, hrel₁.tail ⟨k, hk_lam, hadm_a, rfl⟩,
      StandardMultiTableau.ext fun y ↦ Fin.ext ?_⟩
    rw [eraseCornerTableau_val, swap_apply, swap_apply]
    have hval := eraseCornerTableau_val hsize hc₀ a₁ ha₁ y
    simp only [Equiv.swap_apply_def, apply_ite Fin.val, Fin.ext_iff]; split_ifs <;> omega
end CornerErase

/-- **Corner-bubbling connectedness**: standard multi-tableaux of shape `lam` are swap-connected. -/
theorem admissibleSwap_connected (t u : StandardMultiTableau lam) :
    Relation.ReflTransGen (fun a b ↦
      ∃ (k : ℕ) (hk : k + 1 < lam.size) (hadm : a.IsAdmissibleSwap k hk), b = a.swap hadm) t u := by
  suffices h : ∀ (m : ℕ) (mu : MultiPartition d), mu.size = m →
      ∀ a b : StandardMultiTableau mu, Relation.ReflTransGen (AdjSwapStep mu) a b from
    h lam.size lam rfl t u
  intro m; induction m with
  | zero =>
    intro mu hmu a b; suffices heq : a = b by subst heq; exact .refl
    exact StandardMultiTableau.ext fun x ↦ Fin.elim0 (Fin.cast hmu (a x))
  | succ n ih =>
    intro mu hmu a b
    have hex_r : ∃ r₀ : Fin d, 0 < (mu r₀).card := by
      by_contra hall; push Not at hall
      have : mu.size = 0 :=
        MultiPartition.size_def mu ▸ Finset.sum_eq_zero fun r _ ↦ Nat.le_zero.mp (hall r)
      omega
    obtain ⟨r₀, hr₀⟩ := hex_r; obtain ⟨c₀, hc₀⟩ := YoungDiagram.exists_isCorner hr₀
    obtain ⟨a', ha_rel, ha_max⟩ := exists_reflTransGen_max_of_isCorner hmu hc₀ a
    obtain ⟨b', hb_rel, hb_max⟩ := exists_reflTransGen_max_of_isCorner hmu hc₀ b
    obtain ⟨a'', ha'', ha''_rel, ha''_eq⟩ := exists_reflTransGen_of_eraseCornerTableau hmu hc₀
      (ih (eraseCorner mu r₀ c₀) (size_eraseCorner hmu hc₀)
        (eraseCornerTableau hmu hc₀ a' ha_max) (eraseCornerTableau hmu hc₀ b' hb_max)) a' ha_max rfl
    obtain rfl : a'' = b' := eraseCornerTableau_injective hmu hc₀ ha'' hb_max ha''_eq
    exact (ha_rel.trans ha''_rel).trans (reflTransGen_swap_symm hb_rel)

end Swaps
end StandardMultiTableau
