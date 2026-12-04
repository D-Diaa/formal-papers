module

public import PaperLib.GroupTheory.Semigroup.TransformationFreeIdempotent
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Cycle Compression and Label-1 Triviality in $G(T_{\mathrm{lex}})$

This module establishes the elementary LR and UD singular-square point shifts in the opposite
full transformation monoid $((\mathrm{End}(\mathrm{Fin}\ n))^{\mathrm{op}})$, proves label-1
triviality (`Semigroup.tlexOf_eq_one_of_transLabel_eq_one`, `\label{la:GRtransl}` part 1),
introduces Coxeter and canonical cycle idempotents (`Semigroup.IsCoxeterIdem`,
`Semigroup.coxeterIdem`, `Semigroup.cycleIdem`), and proves gap compression onto canonical cycle
idempotents (`Semigroup.tlexOf_eq_cycleIdem`).

## Main declarations

- `Semigroup.tlexOf_eq_one_of_transLabel_eq_one`: label-1 triviality in `TLexGroup`
  (`la:GRtransl` part 1).
- `Semigroup.IsCoxeterIdem`, `Semigroup.isCoxeterIdem_def`, `Semigroup.isCoxeterIdem_iff`:
  Coxeter idempotents whose permutation label is an adjacent transposition.
- `Semigroup.coxeterIdem`, `Semigroup.transLabel_coxeterIdem`, `Semigroup.cycleIdem`,
  `Semigroup.tlexOf_eq_cycleIdem`: canonical cycle and Coxeter idempotents and gap compression.
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Elementary Singular-Square Moves and Label-1 Triviality -/

section ElementaryMoves

private lemma orderEmbOfFin_congr' {n r : ℕ} {s t : Finset (Fin n)} (hst : s = t)
    (hs : s.card = r) (ht : t.card = r) (i : Fin r) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst hst; rfl

private lemma sum_orderEmbOfFin' {n r : ℕ} (s : Finset (Fin n)) (hs : s.card = r) :
    ∑ x ∈ s, x.val = ∑ i : Fin r, (s.orderEmbOfFin hs i).val :=
  (Finset.sum_bij' (fun i _ ↦ s.orderEmbOfFin hs i)
    (fun x hx ↦ (s.orderIsoOfFin hs).symm ⟨x, hx⟩)
    (fun i _ ↦ Finset.orderEmbOfFin_mem s hs i) (fun _ _ ↦ Finset.mem_univ _)
    (fun i _ ↦ (s.orderIsoOfFin hs).symm_apply_apply i)
    (fun x hx ↦ congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩))
    (fun _ _ ↦ rfl)).symm

/-- An order embedding `φ : Fin r → Fin n` into a size-`r` finset `s` equals `s.orderEmbOfFin`. -/
theorem orderEmbOfFin_eq_of_strictMono {n r : ℕ} {s : Finset (Fin n)} (hs : s.card = r)
    {φ : Fin r → Fin n} (hmem : ∀ i, φ i ∈ s) (hmono : StrictMono φ) (i : Fin r) :
    s.orderEmbOfFin hs i = φ i := by
  let f : Fin r ↪o s := OrderEmbedding.ofStrictMono (fun j ↦ ⟨φ j, hmem j⟩) hmono
  have hbij : Function.Bijective f := by
    have hcard : Fintype.card (Fin r) = Fintype.card s := by
      rw [Fintype.card_fin, Fintype.card_coe, hs]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩
  let iso : Fin r ≃o s := RelIso.ofSurjective f hbij.2
  have h : s.orderIsoOfFin hs = iso := Subsingleton.elim _ _
  exact congrArg (fun e : Fin r ≃o s ↦ (e i).1) h

theorem card_filter_lt_orderEmb {n r : ℕ} {s : Finset (Fin n)} (hs : s.card = r)
    (m : Fin r) : (s.filter (· < s.orderEmbOfFin hs m)).card = m.1 := by
  have heq : s.filter (· < s.orderEmbOfFin hs m) =
      Finset.univ.image (fun t : Fin m.1 ↦ s.orderEmbOfFin hs ⟨t.1, by omega⟩) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, ?_⟩
    · let t := (s.orderIsoOfFin hs).symm ⟨x, hx⟩
      have ht : s.orderEmbOfFin hs t = x :=
        congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩)
      exact ⟨⟨t.1, (s.orderEmbOfFin hs).strictMono.lt_iff_lt.mp (ht.symm ▸ hlt)⟩, ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin hs).strictMono t.isLt⟩
  rw [heq, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦
    Fin.ext (Fin.mk.inj ((s.orderEmbOfFin hs).injective h))), Finset.card_fin]

theorem orderEmb_of_card_filter_lt {n r : ℕ} {s : Finset (Fin n)} (hs : s.card = r)
    {x : Fin n} (hx : x ∈ s) {m : Fin r} (hm : (s.filter (· < x)).card = m.1) :
    s.orderEmbOfFin hs m = x := by
  let t := (s.orderIsoOfFin hs).symm ⟨x, hx⟩
  have ht : s.orderEmbOfFin hs t = x :=
    congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨x, hx⟩)
  have hc := card_filter_lt_orderEmb hs t
  rw [ht, hm] at hc
  have hmt : m = t := Fin.ext hc
  rw [hmt, ht]

/-- Construct a `TransRankIdem n r` directly from an explicit idempotent map `f : Fin n → Fin n`. -/
def mkFunIdem {n r : ℕ} (f : Fin n → Fin n) (hf_idem : ∀ x, f (f x) = f x)
    (hf_card : (Finset.image f Finset.univ).card = r) : TransRankIdem n r :=
  ⟨MulOpposite.op (f : Function.End (Fin n)),
    MulOpposite.unop_injective (funext hf_idem), hf_card⟩

/-- Construct a `TransRankIdem n r` with prescribed image `C` from any map `f` stabilizing `C`. -/
def mkSubsetIdem {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r) (f : Fin n → Fin n)
    (hf_mem : ∀ x, f x ∈ C) (hf_fix : ∀ c ∈ C, f c = c) : TransRankIdem n r :=
  mkFunIdem f (fun x ↦ hf_fix (f x) (hf_mem x)) (by
    have himg : Finset.image f Finset.univ = C := by
      ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ hf_mem x, fun hc ↦ ⟨c, hf_fix c hc⟩⟩
    rw [himg, hC])

/-- Pointwise evaluation of `mkSubsetIdem C hC f hf_mem hf_fix`. -/
@[simp]
theorem mkSubsetIdem_unop {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r) (f : Fin n → Fin n)
    (hf_mem : ∀ x, f x ∈ C) (hf_fix : ∀ c ∈ C, f c = c) (x : Fin n) :
    (mkSubsetIdem C hC f hf_mem hf_fix).val.unop x = f x := rfl

/-- The image finset of `mkSubsetIdem C hC f hf_mem hf_fix` is `C`. -/
@[simp]
theorem mkSubsetIdem_imgFinset {n r : ℕ} (C : Finset (Fin n)) (hC : C.card = r)
    (f : Fin n → Fin n) (hf_mem : ∀ x, f x ∈ C) (hf_fix : ∀ c ∈ C, f c = c) :
    (mkSubsetIdem C hC f hf_mem hf_fix).imgFinset = C := by
  ext c; rw [TransRankIdem.mem_imgFinset_iff]
  exact ⟨fun hc ↦ hc ▸ hf_mem c, fun hc ↦ hf_fix c hc⟩

/-- Characterize `e.minFinset` via a cardinality-`r` finset `D` of block minima. -/
theorem minFinset_eq_of_card {n r : ℕ} (e : TransRankIdem n r) {D : Finset (Fin n)}
    (hD : D.card = r) (hmin : ∀ d ∈ D, ∀ y, e.val.unop y = e.val.unop d → d ≤ y) :
    e.minFinset = D :=
  (Finset.eq_of_subset_of_card_le
    (fun d hd ↦ e.mem_minFinset_iff.mpr (hmin d hd))
    (by rw [e.card_minFinset, hD])).symm

/-- Characterize `transLabel e` via monotone enumerations `dFun` of `e.minFinset` and `cFun` of
`e.imgFinset`. -/
theorem transLabel_eq_of_emb {n r : ℕ} (e : TransRankIdem n r) (τ : Equiv.Perm (Fin r))
    {dFun cFun : Fin r → Fin n}
    (hd_mem : ∀ k, dFun k ∈ e.minFinset) (hd_mono : StrictMono dFun)
    (hc_mem : ∀ k, cFun k ∈ e.imgFinset) (hc_mono : StrictMono cFun)
    (hmap : ∀ k, e.val.unop (dFun k) = cFun (τ k)) :
    transLabel e = τ := by
  refine Equiv.Perm.ext fun k ↦ (e.imgFinset.orderEmbOfFin e.card_imgFinset).injective ?_
  rw [transLabel_apply e k,
    orderEmbOfFin_eq_of_strictMono e.card_minFinset hd_mem hd_mono k,
    orderEmbOfFin_eq_of_strictMono e.card_imgFinset hc_mem hc_mono (τ k), hmap k]

private def lrPointShiftIdem {n r : ℕ} (e : TransRankIdem n r) {a b : Fin n}
    (ha : a ∈ e.imgFinset) (hb : b ∉ e.imgFinset) (heba : e.val.unop b = a) :
    TransRankIdem n r :=
  mkSubsetIdem (insert b (e.imgFinset.erase a))
    (by
      have hpos : 0 < e.imgFinset.card := Finset.card_pos.mpr ⟨a, ha⟩
      rw [e.card_imgFinset] at hpos
      rw [Finset.card_insert_of_notMem (fun h ↦ hb (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha, e.card_imgFinset]
      omega)
    (fun x ↦ if e.val.unop x = a then b else e.val.unop x)
    (fun x ↦ by
      split_ifs with h1
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨h1, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩))
    (fun c hc ↦ by
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact ite_eq_left_iff.mpr fun h ↦ absurd heba h
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hc'
        rw [e.mem_imgFinset_iff.mp hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hne])

private lemma lrPointShiftIdem_imgFinset {n r : ℕ} (e : TransRankIdem n r) {a b : Fin n}
    (ha : a ∈ e.imgFinset) (hb : b ∉ e.imgFinset) (heba : e.val.unop b = a) :
    (lrPointShiftIdem e ha hb heba).imgFinset = insert b (e.imgFinset.erase a) :=
  mkSubsetIdem_imgFinset ..

private lemma lrPointShiftIdem_kerSetoid {n r : ℕ} (e : TransRankIdem n r) {a b : Fin n}
    (ha : a ∈ e.imgFinset) (hb : b ∉ e.imgFinset) (heba : e.val.unop b = a) :
    (lrPointShiftIdem e ha hb heba).kerSetoid = e.kerSetoid := by
  ext x y; rw [TransRankIdem.kerSetoid_rel, TransRankIdem.kerSetoid_rel]
  change (if e.val.unop x = a then b else e.val.unop x) =
    (if e.val.unop y = a then b else e.val.unop y) ↔ e.val.unop x = e.val.unop y
  split_ifs with hx hy hy
  · exact ⟨fun _ ↦ hx.trans hy.symm, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)) hb,
      fun h ↦ absurd (h.symm.trans hx) hy⟩
  · exact ⟨fun h ↦ absurd (h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)) hb,
      fun h ↦ absurd (h.trans hy) hx⟩
  · exact Iff.rfl

private def udPointShiftIdem {n r : ℕ} (e : TransRankIdem n r) {a b : Fin n}
    (ha : a ∉ e.imgFinset) : TransRankIdem n r :=
  mkSubsetIdem e.imgFinset e.card_imgFinset (fun x ↦ e.val.unop (if x = a then b else x))
    (fun _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun c hc ↦ by
      have hca : c ≠ a := fun h ↦ ha (h ▸ hc)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hca), e.mem_imgFinset_iff.mp hc])

/-- Build an LR singular square from a single-point shift `u x := if x = a then b else x`. -/
theorem isSingularSquare_lr_pointShift {n r : ℕ} {e f g h : TransRankIdem n r}
    {a b : Fin n} (hab : a ≠ b)
    (hRef : e.kerSetoid = f.kerSetoid) (hRgh : g.kerSetoid = h.kerSetoid)
    (hLeg : e.imgFinset = g.imgFinset) (hLfh : f.imgFinset = h.imgFinset)
    (heab : e.val.unop b = e.val.unop a) (hgab : g.val.unop b = g.val.unop a)
    (hf : ∀ x, f.val.unop x = if e.val.unop x = a then b else e.val.unop x)
    (hh : ∀ x, h.val.unop x = if g.val.unop x = a then b else g.val.unop x) :
    IsSingularSquare e.val f.val g.val h.val := by
  let u : Function.End (Fin n) := fun x ↦ if x = a then b else x
  have hsq_id : IsIdempotentSquare e.val f.val g.val h.val :=
    ⟨e.isIdempotent, f.isIdempotent, g.isIdempotent, h.isIdempotent,
      greenR_of_ker_eq hRef, greenR_of_ker_eq hRgh,
      greenL_of_img_eq hLeg, greenL_of_img_eq hLfh⟩
  have hu_idem : IsIdempotentElem (MulOpposite.op u) := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change u (u x) = u x; dsimp only [u]
    by_cases hx : x = a <;> simp [hx, hab.symm]
  refine Or.inl ⟨MulOpposite.op u, hsq_id, hu_idem, ?_, ?_, ?_, ?_⟩
  · refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change e.val.unop (u x) = e.val.unop x; dsimp only [u]
    split_ifs with h1 <;> [exact h1 ▸ heab; rfl]
  · refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change g.val.unop (u x) = g.val.unop x; dsimp only [u]
    split_ifs with h1 <;> [exact h1 ▸ hgab; rfl]
  · exact MulOpposite.unop_injective (funext fun x ↦ (hf x).symm)
  · exact MulOpposite.unop_injective (funext fun x ↦ (hh x).symm)

/-- Build a UD singular square from a single-point shift `u x := if x = a then b else x`. -/
theorem isSingularSquare_ud_pointShift {n r : ℕ} {e f g h : TransRankIdem n r}
    {a b : Fin n} (hab : a ≠ b)
    (hRef : e.kerSetoid = f.kerSetoid) (hRgh : g.kerSetoid = h.kerSetoid)
    (hLeg : e.imgFinset = g.imgFinset) (hLfh : f.imgFinset = h.imgFinset)
    (hae : a ∉ e.imgFinset) (haf : a ∉ f.imgFinset)
    (hg : ∀ x, g.val.unop x = e.val.unop (if x = a then b else x))
    (hh : ∀ x, h.val.unop x = f.val.unop (if x = a then b else x)) :
    IsSingularSquare e.val f.val g.val h.val := by
  let u : Function.End (Fin n) := fun x ↦ if x = a then b else x
  have hsq_id : IsIdempotentSquare e.val f.val g.val h.val :=
    ⟨e.isIdempotent, f.isIdempotent, g.isIdempotent, h.isIdempotent,
      greenR_of_ker_eq hRef, greenR_of_ker_eq hRgh,
      greenL_of_img_eq hLeg, greenL_of_img_eq hLfh⟩
  have hu_idem : IsIdempotentElem (MulOpposite.op u) := by
    refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change u (u x) = u x; dsimp only [u]
    by_cases hx : x = a <;> simp [hx, hab.symm]
  refine Or.inr (Or.inr (Or.inl ⟨MulOpposite.op u, hsq_id, hu_idem, ?_, ?_, ?_, ?_⟩))
  · refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change u (e.val.unop x) = e.val.unop x; dsimp only [u]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h
      (fun h' ↦ hae (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  · refine MulOpposite.unop_injective (funext fun x ↦ ?_)
    change u (f.val.unop x) = f.val.unop x; dsimp only [u]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h
      (fun h' ↦ haf (h' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)))
  · exact MulOpposite.unop_injective (funext fun x ↦ (hg x).symm)
  · exact MulOpposite.unop_injective (funext fun x ↦ (hh x).symm)

/-- Elementary LR image shift along a gap-free interval `[b, a]`: if `a ∈ e.imgFinset`,
`b ∉ e.imgFinset`, `b < a`, `e.val.unop b = a`, and no element of `e.imgFinset` lies in `[b, a)`,
then replacing image representative `a` by `b` produces an idempotent `f` with the same kernel,
image `insert b (e.imgFinset.erase a)`, same `transLabel`, and `tlexOf hr e = tlexOf hr f`. -/
theorem exists_lr_convex_shift {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r)
    {a b : Fin n} (ha : a ∈ e.imgFinset) (hb : b ∉ e.imgFinset) (hba : b < a)
    (heba : e.val.unop b = a) (hgap : ∀ c ∈ e.imgFinset, b ≤ c → a ≤ c) :
    ∃ f : TransRankIdem n r,
      (∀ x, f.val.unop x = if e.val.unop x = a then b else e.val.unop x) ∧
      f.kerSetoid = e.kerSetoid ∧
      f.imgFinset = insert b (e.imgFinset.erase a) ∧
      transLabel f = transLabel e ∧
      tlexOf hr e = tlexOf hr f := by
  classical
  have hab : a ≠ b := ne_of_gt hba
  have hea : e.val.unop a = a := e.mem_imgFinset_iff.mp ha
  let f := lrPointShiftIdem e ha hb heba
  have hf_img : f.imgFinset = insert b (e.imgFinset.erase a) := lrPointShiftIdem_imgFinset ..
  have hf_ker : f.kerSetoid = e.kerSetoid := lrPointShiftIdem_kerSetoid e ha hb heba
  let g := tlexSubIdem e.imgFinset e.card_imgFinset hr
  have hg_img : g.imgFinset = e.imgFinset := tlexSubIdem_imgFinset e.imgFinset e.card_imgFinset hr
  have hga : g.val.unop a = a := g.mem_imgFinset_iff.mp (hg_img ▸ ha)
  have hgb : g.val.unop b = a := by
    rw [tlexSubIdem_unop]
    have hx : (e.imgFinset.filter fun c ↦ b ≤ c).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨ha, le_of_lt hba⟩⟩
    rw [tlexSubFun_eq_min' _ _ hx]
    refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨ha, le_of_lt hba⟩)) ?_
    obtain ⟨hc, hbc⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hx)
    exact hgap _ hc hbc
  let h := lrPointShiftIdem g (hg_img ▸ ha) (hg_img ▸ hb) hgb
  have hh_img : h.imgFinset = insert b (e.imgFinset.erase a) := by
    rw [lrPointShiftIdem_imgFinset, hg_img]
  have hh_ker : h.kerSetoid = g.kerSetoid :=
    lrPointShiftIdem_kerSetoid g (hg_img ▸ ha) (hg_img ▸ hb) hgb
  have hsq : IsSingularSquare e.val f.val g.val h.val :=
    isSingularSquare_lr_pointShift hab hf_ker.symm hh_ker.symm hg_img.symm
      (hf_img.trans hh_img.symm) (heba.trans hea.symm) (hgb.trans hga.symm)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hh_conv : IsConvexKer h := fun x y z hxy hyz hxz ↦ by
    rw [hh_ker] at hxz ⊢
    exact isConvexKer_tlexSubIdem e.imgFinset e.card_imgFinset hr x y z hxy hyz hxz
  have hlab_eq : transLabel f = transLabel e := by
    have hrel := transLabel_mul_inv_eq_of_isSingularSquare hsq
    rw [transLabel_tlexSubIdem, transLabel_eq_one_of_isConvexKer hh_conv, inv_one, mul_one] at hrel
    exact (eq_of_mul_inv_eq_one hrel).symm
  have htlex_eq : tlexOf hr e = tlexOf hr f :=
    tlexOf_eq_of_isSingularSquare hr hsq
      (tlexOf_tlexSubIdem hr e.imgFinset e.card_imgFinset)
      (tlexOf_eq_one_of_isConvexKer hr hh_conv)
  exact ⟨f, fun _ ↦ rfl, hf_ker, hf_img, hlab_eq, htlex_eq⟩

/-- **`la:GRtransl` (1)**: Every idempotent `e : TransRankIdem n r` with `transLabel e = 1`
satisfies `tlexOf hr e = 1` in `TLexGroup n r hr`. -/
theorem tlexOf_eq_one_of_transLabel_eq_one {n r : ℕ} (hr : 0 < r) {e : TransRankIdem n r}
    (hlab : transLabel e = 1) : tlexOf hr e = 1 := by
  classical
  induction hsum : ∑ c ∈ e.imgFinset, c.val using Nat.strong_induction_on generalizing e with
  | ind s ih =>
    by_cases heq : e = tlexPartIdem e
    · rw [heq]; exact tlexOf_tlexPartIdem hr e
    · let dEmb := e.minFinset.orderEmbOfFin e.card_minFinset
      let cEmb := e.imgFinset.orderEmbOfFin e.card_imgFinset
      have hdc_map : ∀ i : Fin r, e.val.unop (dEmb i) = cEmb i := fun i ↦ by
        have := transLabel_apply e i
        rw [hlab, Equiv.Perm.one_apply] at this
        exact this.symm
      have hdc_le : ∀ i : Fin r, dEmb i ≤ cEmb i := fun i ↦
        (e.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ i)) _
          (by rw [e.mem_imgFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ i), hdc_map i])
      let diffIdx : Finset (Fin r) := Finset.univ.filter fun i ↦ dEmb i < cEmb i
      have hdiff_ne : diffIdx.Nonempty := by
        by_contra h_emp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h_emp
        have heq_pt : ∀ i, dEmb i = cEmb i := fun i ↦
          le_antisymm (hdc_le i) (not_lt.mp fun hlt ↦ h_emp (Finset.mem_univ i) hlt)
        apply heq
        refine TransRankIdem.ext_ker_img (tlexPartIdem_kerSetoid e).symm ?_
        rw [tlexPartIdem_imgFinset]
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · set i := (e.imgFinset.orderIsoOfFin e.card_imgFinset).symm ⟨x, hx⟩
          have hi : cEmb i = x :=
            congrArg Subtype.val ((e.imgFinset.orderIsoOfFin e.card_imgFinset).apply_symm_apply _)
          rw [← hi, ← heq_pt i]; exact Finset.orderEmbOfFin_mem _ _ i
        · set i := (e.minFinset.orderIsoOfFin e.card_minFinset).symm ⟨x, hx⟩
          have hi : dEmb i = x :=
            congrArg Subtype.val ((e.minFinset.orderIsoOfFin e.card_minFinset).apply_symm_apply _)
          rw [← hi, heq_pt i]; exact Finset.orderEmbOfFin_mem _ _ i
      let k := diffIdx.min' hdiff_ne
      have hk_lt : dEmb k < cEmb k := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
      have h_before : ∀ j : Fin r, j < k → dEmb j = cEmb j := fun j hj ↦
        le_antisymm (hdc_le j) (not_lt.mp fun hlt ↦
          not_lt_of_ge (Finset.min'_le diffIdx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
            hj)
      have hgap : ∀ c ∈ e.imgFinset, dEmb k ≤ c → cEmb k ≤ c := fun c hc hbc ↦ by
        set j := (e.imgFinset.orderIsoOfFin e.card_imgFinset).symm ⟨c, hc⟩
        have hj : cEmb j = c :=
          congrArg Subtype.val ((e.imgFinset.orderIsoOfFin e.card_imgFinset).apply_symm_apply _)
        by_contra hlt
        have hjk : j < k := cEmb.strictMono.lt_iff_lt.mp (hj.symm ▸ not_le.mp hlt)
        exact absurd ((h_before j hjk).symm ▸ hj ▸ hbc) (not_le_of_gt (dEmb.strictMono hjk))
      have hdk_not_mem : dEmb k ∉ e.imgFinset := fun hmem ↦
        not_le_of_gt hk_lt (hgap (dEmb k) hmem le_rfl)
      obtain ⟨f, _, _, hf_img, hlab_f, htlex_ef⟩ :=
        exists_lr_convex_shift hr e (Finset.orderEmbOfFin_mem _ _ k) hdk_not_mem hk_lt
          (hdc_map k) hgap
      have hsum_f : ∑ c ∈ f.imgFinset, c.val < s := by
        rw [← hsum, hf_img, Finset.sum_insert (fun h ↦ hdk_not_mem (Finset.mem_of_mem_erase h))]
        have hck_sum := Finset.add_sum_erase e.imgFinset (fun c : Fin n ↦ c.val)
          (Finset.orderEmbOfFin_mem e.imgFinset e.card_imgFinset k)
        have hlt_val : (dEmb k).val < (e.imgFinset.orderEmbOfFin e.card_imgFinset k).val := hk_lt
        omega
      exact htlex_ef.trans (ih _ hsum_f (hlab_f.trans hlab) rfl)

/-- Elementary UD free-point move: moving a point `z ∉ e.imgFinset ∪ e.minFinset` into a block
whose minimum `m` satisfies `m < z` preserves `imgFinset`, `minFinset`, `transLabel`, and
`tlexOf`. -/
private lemma exists_ud_free_move {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r)
    {z y m : Fin n} (hz_img : z ∉ e.imgFinset) (hz_min : z ∉ e.minFinset) (hzy : z ≠ y)
    (hm_min : m ∈ e.minFinset) (hmy : e.kerSetoid m y) (hmz : m < z) :
    ∃ g : TransRankIdem n r,
      (∀ x, g.val.unop x = e.val.unop (if x = z then y else x)) ∧
      g.imgFinset = e.imgFinset ∧
      g.minFinset = e.minFinset ∧
      transLabel g = transLabel e ∧
      tlexOf hr e = tlexOf hr g := by
  classical
  let gFun : Fin n → Fin n := fun x ↦ e.val.unop (if x = z then y else x)
  have hne_z : ∀ x, e.val.unop x ≠ z := fun x h ↦
    hz_img (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hg_idem : ∀ x, gFun (gFun x) = gFun x := fun x ↦ by
    dsimp only [gFun]
    simp [hne_z, e.unop_unop]
  have hg_img : Finset.image gFun Finset.univ = e.imgFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, gFun]
    refine ⟨?_, fun hc ↦ ⟨c, ?_⟩⟩
    · rintro ⟨x, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · have hcz : c ≠ z := fun h ↦ hz_img (h ▸ hc)
      simp [hcz, e.mem_imgFinset_iff.mp hc]
  have hg_card : (Finset.image gFun Finset.univ).card = r := by rw [hg_img, e.card_imgFinset]
  let g := mkFunIdem gFun hg_idem hg_card
  have hg_min : g.minFinset = e.minFinset := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [g.card_minFinset, e.card_minFinset])).symm
    intro x hx
    rw [g.mem_minFinset_iff]
    intro w hw
    have hxz : x ≠ z := fun h ↦ hz_min (h ▸ hx)
    change gFun w = gFun x at hw
    dsimp only [gFun] at hw
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxz)] at hw
    by_cases hwz : w = z
    · subst hwz
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hw
      have hxm : e.val.unop x = e.val.unop m := hw.symm.trans ((e.kerSetoid_rel m y).mp hmy).symm
      have heq_xm : x = m := le_antisymm
        ((e.mem_minFinset_iff.mp hx) m hxm.symm) ((e.mem_minFinset_iff.mp hm_min) x hxm)
      exact le_of_lt (heq_xm ▸ hmz)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwz)] at hw
      exact (e.mem_minFinset_iff.mp hx) w hw
  let f := tlexPartIdem e
  have hzf : z ∉ f.imgFinset := by rwa [tlexPartIdem_imgFinset]
  let hFun : Fin n → Fin n := fun x ↦ f.val.unop (if x = z then y else x)
  have hne_zf : ∀ x, f.val.unop x ≠ z := fun x h ↦
    hzf (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hh_idem : ∀ x, hFun (hFun x) = hFun x := fun x ↦ by
    dsimp only [hFun]; simp [hne_zf, f.unop_unop]
  have hh_img : Finset.image hFun Finset.univ = f.imgFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hFun]
    refine ⟨?_, fun hc ↦ ⟨c, ?_⟩⟩
    · rintro ⟨x, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · have hcz : c ≠ z := fun h ↦ hzf (h ▸ hc)
      simp [hcz, f.mem_imgFinset_iff.mp hc]
  have hh_card : (Finset.image hFun Finset.univ).card = r := by rw [hh_img, f.card_imgFinset]
  let h := mkFunIdem hFun hh_idem hh_card
  have hh_ker : g.kerSetoid = h.kerSetoid := by
    ext x w
    rw [TransRankIdem.kerSetoid_rel, TransRankIdem.kerSetoid_rel]
    change e.val.unop (if x = z then y else x) = e.val.unop (if w = z then y else w) ↔
      f.val.unop (if x = z then y else x) = f.val.unop (if w = z then y else w)
    have hker := Setoid.ext_iff.mp (tlexPartIdem_kerSetoid e)
      (if x = z then y else x) (if w = z then y else w)
    exact hker.symm
  have hh_eq : h = tlexPartIdem g := by
    refine TransRankIdem.ext_ker_img (hh_ker.symm.trans (tlexPartIdem_kerSetoid g).symm) ?_
    rw [tlexPartIdem_imgFinset, hg_min]
    exact hh_img.trans (tlexPartIdem_imgFinset e)
  have hsq : IsSingularSquare e.val f.val g.val h.val :=
    isSingularSquare_ud_pointShift hzy (tlexPartIdem_kerSetoid e).symm hh_ker hg_img.symm
      hh_img.symm hz_img hzf (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hlab_eq : transLabel g = transLabel e := by
    have hrel := transLabel_mul_inv_eq_of_isSingularSquare hsq
    rw [transLabel_tlexPartIdem e, hh_eq, transLabel_tlexPartIdem g, inv_one, mul_one,
      mul_one] at hrel
    exact hrel.symm
  have htlex_eq : tlexOf hr e = tlexOf hr g := by
    have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
    rw [tlexOf_tlexPartIdem hr e, hh_eq, tlexOf_tlexPartIdem hr g, mul_one, mul_one] at hrel
    exact inv_injective hrel
  exact ⟨g, fun _ ↦ rfl, hg_img, hg_min, hlab_eq, htlex_eq⟩

/-- Elementary UD block-minimum shift along a gap-free interval `[z, d]`: if
`z ∉ e.imgFinset ∪ e.minFinset`, `d ∈ e.minFinset`, `z < d`, and no element of `e.minFinset` lies
in `[z, d)`, then moving `z` into the block of `d` produces `g` with the same `imgFinset`,
`g.minFinset = insert z (e.minFinset.erase d)`, same `transLabel`, and `tlexOf hr e = tlexOf hr g`.
-/
private lemma exists_ud_min_shift {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r)
    {z d : Fin n} (hz_img : z ∉ e.imgFinset) (hz_min : z ∉ e.minFinset)
    (hd : d ∈ e.minFinset) (hzd : z < d) (hgap : ∀ m ∈ e.minFinset, z ≤ m → d ≤ m) :
    ∃ g : TransRankIdem n r,
      (∀ x, g.val.unop x = e.val.unop (if x = z then d else x)) ∧
      g.imgFinset = e.imgFinset ∧
      g.minFinset = insert z (e.minFinset.erase d) ∧
      transLabel g = transLabel e ∧
      tlexOf hr e = tlexOf hr g := by
  classical
  have hne_z : ∀ x, e.val.unop x ≠ z := fun x h ↦
    hz_img (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
  let gFun : Fin n → Fin n := fun x ↦ e.val.unop (if x = z then d else x)
  have hg_idem : ∀ x, gFun (gFun x) = gFun x := fun x ↦ by
    dsimp only [gFun]; simp [hne_z, e.unop_unop]
  have hg_img : Finset.image gFun Finset.univ = e.imgFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, gFun]
    refine ⟨?_, fun hc ↦ ⟨c, ?_⟩⟩
    · rintro ⟨x, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · have hcz : c ≠ z := fun h ↦ hz_img (h ▸ hc)
      simp [hcz, e.mem_imgFinset_iff.mp hc]
  have hg_card : (Finset.image gFun Finset.univ).card = r := by rw [hg_img, e.card_imgFinset]
  let g := mkFunIdem gFun hg_idem hg_card
  have hcard_ins : (insert z (e.minFinset.erase d)).card = r := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hz_min (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hd, e.card_minFinset]
    omega
  have hg_min : g.minFinset = insert z (e.minFinset.erase d) := by
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [g.card_minFinset, hcard_ins])).symm
    intro x hx
    rw [g.mem_minFinset_iff]
    intro w hw
    change gFun w = gFun x at hw
    dsimp only [gFun] at hw
    rcases Finset.mem_insert.mp hx with rfl | hx_er
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hw
      by_cases hwz : w = x
      · exact le_of_eq hwz.symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwz)] at hw
        exact le_of_lt (lt_of_lt_of_le hzd ((e.mem_minFinset_iff.mp hd) w hw))
    · obtain ⟨hxd, hx_min⟩ := Finset.mem_erase.mp hx_er
      have hxz : x ≠ z := fun h ↦ hz_min (h ▸ hx_min)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxz)] at hw
      by_cases hwz : w = z
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hwz h)] at hw
        exact absurd (le_antisymm ((e.mem_minFinset_iff.mp hx_min) d hw)
          ((e.mem_minFinset_iff.mp hd) x hw.symm)) hxd
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwz)] at hw
        exact (e.mem_minFinset_iff.mp hx_min) w hw
  let f := tlexPartIdem e
  have hzf : z ∉ f.imgFinset := by rwa [tlexPartIdem_imgFinset]
  let hFun : Fin n → Fin n := fun x ↦ f.val.unop (if x = z then d else x)
  have hne_zf : ∀ x, f.val.unop x ≠ z := fun x h ↦
    hzf (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hh_idem : ∀ x, hFun (hFun x) = hFun x := fun x ↦ by
    dsimp only [hFun]; simp [hne_zf, f.unop_unop]
  have hh_img : Finset.image hFun Finset.univ = f.imgFinset := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, hFun]
    refine ⟨?_, fun hc ↦ ⟨c, ?_⟩⟩
    · rintro ⟨x, rfl⟩; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · have hcz : c ≠ z := fun h ↦ hzf (h ▸ hc)
      simp [hcz, f.mem_imgFinset_iff.mp hc]
  have hh_card : (Finset.image hFun Finset.univ).card = r := by rw [hh_img, f.card_imgFinset]
  let h := mkFunIdem hFun hh_idem hh_card
  have hh_img' : h.imgFinset = e.minFinset := hh_img.trans (tlexPartIdem_imgFinset e)
  have hh_ker : g.kerSetoid = h.kerSetoid := by
    ext x w
    rw [TransRankIdem.kerSetoid_rel, TransRankIdem.kerSetoid_rel]
    change e.val.unop (if x = z then d else x) = e.val.unop (if w = z then d else w) ↔
      f.val.unop (if x = z then d else x) = f.val.unop (if w = z then d else w)
    exact (Setoid.ext_iff.mp (tlexPartIdem_kerSetoid e)
      (if x = z then d else x) (if w = z then d else w)).symm
  have hh_min : h.minFinset = insert z (e.minFinset.erase d) :=
    (minFinset_eq_of_greenR (greenR_of_ker_eq hh_ker.symm)).trans hg_min
  have hh_lab : transLabel h = 1 := by
    let dEmb := e.minFinset.orderEmbOfFin e.card_minFinset
    set k := (e.minFinset.orderIsoOfFin e.card_minFinset).symm ⟨d, hd⟩
    have hk_eq : dEmb k = d :=
      congrArg Subtype.val ((e.minFinset.orderIsoOfFin e.card_minFinset).apply_symm_apply _)
    let mFun : Fin r → Fin n := fun i ↦ if i = k then z else dEmb i
    have hm_mem : ∀ i, mFun i ∈ h.minFinset := fun i ↦ by
      rw [hh_min]; dsimp only [mFun]
      split_ifs with hik
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun heq ↦ hik (dEmb.injective (heq.trans hk_eq.symm)),
            Finset.orderEmbOfFin_mem _ _ i⟩)
    have hm_mono : StrictMono mFun := by
      intro a b hab
      dsimp only [mFun]
      split_ifs with ha hb hb
      · exact absurd (ha.trans hb.symm) (ne_of_lt hab)
      · exact hzd.trans (hk_eq ▸ dEmb.strictMono (ha ▸ hab))
      · by_contra hle
        have hdm : d ≤ dEmb a := hgap _ (Finset.orderEmbOfFin_mem _ _ a) (not_lt.mp hle)
        exact not_lt_of_ge (hk_eq ▸ hdm) (dEmb.strictMono (hb ▸ hab))
      · exact dEmb.strictMono hab
    refine Equiv.Perm.ext fun i ↦ ?_
    apply (h.imgFinset.orderEmbOfFin h.card_imgFinset).injective
    rw [transLabel_apply h i, Equiv.Perm.one_apply,
      orderEmbOfFin_eq_of_strictMono h.card_minFinset hm_mem hm_mono i,
      orderEmbOfFin_congr' hh_img' h.card_imgFinset e.card_minFinset i]
    change f.val.unop (if mFun i = z then d else mFun i) = dEmb i
    have hfd : f.val.unop d = d := f.mem_imgFinset_iff.mp ((tlexPartIdem_imgFinset e).symm ▸ hd)
    dsimp only [mFun]
    split_ifs with hik h1 h2
    · rw [hik]; exact hfd.trans hk_eq.symm
    · exact absurd rfl h1
    · exact absurd (h2 ▸ Finset.orderEmbOfFin_mem _ _ i) hz_min
    · exact f.mem_imgFinset_iff.mp
        ((tlexPartIdem_imgFinset e).symm ▸ Finset.orderEmbOfFin_mem _ _ i)
  have hsq : IsSingularSquare e.val f.val g.val h.val :=
    isSingularSquare_ud_pointShift (ne_of_lt hzd) (tlexPartIdem_kerSetoid e).symm hh_ker
      hg_img.symm hh_img.symm hz_img hzf (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hlab_eq : transLabel g = transLabel e := by
    have hrel := transLabel_mul_inv_eq_of_isSingularSquare hsq
    rw [transLabel_tlexPartIdem e, hh_lab, inv_one, mul_one, mul_one] at hrel
    exact hrel.symm
  have htlex_eq : tlexOf hr e = tlexOf hr g := by
    have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
    rw [tlexOf_tlexPartIdem hr e, tlexOf_eq_one_of_transLabel_eq_one hr hh_lab,
      mul_one, mul_one] at hrel
    exact inv_injective hrel
  exact ⟨g, fun _ ↦ rfl, hg_img, hg_min, hlab_eq, htlex_eq⟩

end ElementaryMoves

/-! ### 2. Coxeter Idempotents, Canonical Cycles, and Gap Compression -/

section CycleCompression

/-- A rank-`r` idempotent `e : TransRankIdem n r` is a *Coxeter idempotent* if its permutation
label `transLabel e` is an adjacent transposition `TauCeti.BraidGroup.transposition i`
for some `i : Fin (r - 1)`. -/
def IsCoxeterIdem {n r : ℕ} (e : TransRankIdem n r) : Prop :=
  ∃ i : Fin (r - 1), transLabel e = TauCeti.BraidGroup.transposition i

lemma isCoxeterIdem_def {n r : ℕ} (e : TransRankIdem n r) :
    IsCoxeterIdem e = ∃ i : Fin (r - 1), transLabel e = TauCeti.BraidGroup.transposition i := rfl

@[simp, grind =]
theorem isCoxeterIdem_iff {n r : ℕ} {e : TransRankIdem n r} :
    IsCoxeterIdem e ↔ ∃ i : Fin (r - 1), transLabel e = TauCeti.BraidGroup.transposition i :=
  Iff.rfl

private lemma card_filter_lt_fin {n M : ℕ} (hMn : M ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ x.1 < M).card = M := by
  let φ : Fin M ↪ Fin n := ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.isLt hMn⟩,
    fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)⟩
  have hmap : Finset.univ.map φ = Finset.univ.filter fun x : Fin n ↦ x.1 < M := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, Fin.ext_iff, φ]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_fin]

/-- Cardinality of the initial segment `{x : Fin n | x.1 ≤ r}` when `r + 1 ≤ n`. -/
theorem card_filter_le_fin {n r : ℕ} (hrn : r + 1 ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).card = r + 1 := by
  have hset : (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r) =
      Finset.univ.filter fun x : Fin n ↦ x.1 < r + 1 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  rw [hset, card_filter_lt_fin hrn]

/-- The cycle permutation $\gamma_{a, j} \in S_r$ ($a < j < r$) sending `a ↦ j`,
`t ↦ t - 1` for `a < t ≤ j`, and fixing all other elements of `Fin r`. -/
def cyclePerm {r : ℕ} (a j : Fin r) (haj : a < j) : Equiv.Perm (Fin r) where
  toFun k :=
    if k = a then j
    else if a < k ∧ k ≤ j then ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
    else k
  invFun k :=
    if h : a ≤ k ∧ k < j then ⟨k.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ h.2) j.isLt⟩
    else if k = j then a
    else k
  left_inv k := by
    have haj' : a.1 < j.1 := haj
    dsimp only
    by_cases h1 : k = a
    · have hnot : ¬ (a ≤ j ∧ j < j) := fun h ↦ lt_irrefl j h.2
      simp only [h1, ↓reduceIte, hnot, ↓reduceDIte]
    · by_cases h2 : a < k ∧ k ≤ j
      · have hlt : a ≤ (⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin r) ∧
            (⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin r) < j := by
          simp only [Fin.le_def, Fin.lt_def]; omega
        simp only [h1, ↓reduceIte, h2, and_self, hlt, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · have hnot : ¬ (a ≤ k ∧ k < j) := fun ⟨hle, hlt⟩ ↦
          h2 ⟨lt_of_le_of_ne hle (Ne.symm h1), le_of_lt hlt⟩
        have hne : k ≠ j := fun h ↦ h2 ⟨h ▸ haj, h ▸ le_rfl⟩
        simp only [h1, ↓reduceIte, h2, hnot, ↓reduceDIte, hne]
  right_inv k := by
    have haj' : a.1 < j.1 := haj
    dsimp only
    by_cases h2 : a ≤ k ∧ k < j
    · have hne : (⟨k.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ h2.2) j.isLt⟩ : Fin r) ≠ a := by
        simp only [ne_eq, Fin.ext_iff]; omega
      have hlt : a < (⟨k.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ h2.2) j.isLt⟩ : Fin r) ∧
          (⟨k.1 + 1, lt_of_lt_of_le (Nat.succ_lt_succ h2.2) j.isLt⟩ : Fin r) ≤ j := by
        simp only [Fin.lt_def, Fin.le_def]; omega
      simp only [h2, and_self, ↓reduceDIte, hne, ↓reduceIte, hlt]
      exact Fin.ext (by dsimp)
    · by_cases h1 : k = j
      · have hnot : ¬ (a ≤ j ∧ j < j) := fun h ↦ lt_irrefl j h.2
        simp only [h1, hnot, ↓reduceDIte, ↓reduceIte]
      · have hne : k ≠ a := fun h ↦ h2 ⟨h ▸ le_rfl, h ▸ haj⟩
        have hnot : ¬ (a < k ∧ k ≤ j) := fun ⟨hlt, hle⟩ ↦
          h2 ⟨le_of_lt hlt, lt_of_le_of_ne hle h1⟩
        simp only [h2, ↓reduceDIte, h1, ↓reduceIte, hne, hnot]

/-- Evaluation formula for `cyclePerm`. -/
theorem cyclePerm_apply {r : ℕ} (a j : Fin r) (haj : a < j) (k : Fin r) :
    cyclePerm a j haj k =
      if k = a then j
      else if a < k ∧ k ≤ j then ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩
      else k := rfl

@[simp]
theorem cyclePerm_apply_self {r : ℕ} (a j : Fin r) (haj : a < j) :
    cyclePerm a j haj a = j := by
  rw [cyclePerm_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Evaluation of `cyclePerm a j haj` on `a < k ≤ j`. -/
theorem cyclePerm_apply_of_lt_le {r : ℕ} (a j : Fin r) (haj : a < j) {k : Fin r}
    (hak : a < k) (hkj : k ≤ j) :
    cyclePerm a j haj k = ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ := by
  rw [cyclePerm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hak),
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hak, hkj⟩ h]

/-- Evaluation of `cyclePerm a j haj` outside `[a, j]`. -/
theorem cyclePerm_apply_of_not {r : ℕ} (a j : Fin r) (haj : a < j) {k : Fin r}
    (hka : k ≠ a) (hnot : ¬ (a < k ∧ k ≤ j)) :
    cyclePerm a j haj k = k := by
  rw [cyclePerm_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hka,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- An adjacent cycle permutation `cyclePerm i (i + 1)` equals the adjacent transposition `s i`. -/
theorem cyclePerm_succ_eq_transposition {r : ℕ} (i : Fin (r - 1)) :
    cyclePerm ⟨i.1, by have := i.isLt; omega⟩ ⟨i.1 + 1, by have := i.isLt; omega⟩
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)) = TauCeti.BraidGroup.transposition i := by
  have hir : i.1 < r - 1 := i.isLt
  refine Equiv.Perm.ext fun k ↦ ?_
  rw [TauCeti.BraidGroup.transposition_eq_swap]
  dsimp only [cyclePerm, Equiv.coe_fn_mk]
  have hstr : TauCeti.BraidGroup.strand i = (⟨i.1, by omega⟩ : Fin r) := Fin.ext (by simp)
  have hsucc : TauCeti.BraidGroup.strandSucc i = (⟨i.1 + 1, by omega⟩ : Fin r) := Fin.ext (by simp)
  by_cases h1 : k = (⟨i.1, by omega⟩ : Fin r)
  · rw [h1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hstr, hsucc, Equiv.swap_apply_left]
  · by_cases h2 : k = (⟨i.1 + 1, by omega⟩ : Fin r)
    · have hcond : (⟨i.1, by omega⟩ : Fin r) < k ∧ k ≤ (⟨i.1 + 1, by omega⟩ : Fin r) := by
        rw [Fin.lt_def, Fin.le_def]
        dsimp only
        rw [congrArg Fin.val h2]
        dsimp
        omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), h2, hstr, hsucc, Equiv.swap_apply_right]
      exact Fin.ext (by simp)
    · have hnot : ¬ ((⟨i.1, by omega⟩ : Fin r) < k ∧ k ≤ (⟨i.1 + 1, by omega⟩ : Fin r)) := by
        rintro ⟨hlt, hle⟩
        have hlt' : i.1 < k.1 := hlt
        have hle' : k.1 ≤ i.1 + 1 := hle
        exact h2 (Fin.ext (by dsimp; omega))
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
      exact (Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (h.trans hstr))
        (fun h ↦ h2 (h.trans hsucc))).symm

/-- Canonical cycle idempotent on `{0, ..., r}` realizing `cyclePerm a j haj` for `r + 1 ≤ n`. -/
def cycleIdem {n r : ℕ} (hrn : r + 1 ≤ n) (a j : Fin r) (haj : a < j) :
    TransRankIdem n r :=
  let f : Fin n → Fin n := fun x ↦
    if x.1 = a.1 then ⟨j.1 + 1, by have := j.isLt; omega⟩
    else if x.1 ≤ r then x
    else ⟨r, by omega⟩
  have hf_idem : ∀ x, f (f x) = f x := fun x ↦ by
    have haj' : a.1 < j.1 := haj
    have hjr : j.1 < r := j.isLt
    dsimp only [f]
    by_cases h1 : x.1 = a.1
    · have hne : j.1 + 1 ≠ a.1 := by omega
      have hle : j.1 + 1 ≤ r := by omega
      simp [h1, hne, hle]
    · by_cases h2 : x.1 ≤ r
      · simp [h1, h2]
      · have hne : r ≠ a.1 := by have := a.isLt; omega
        simp [h1, h2, hne]
  have hf_img : Finset.image f Finset.univ =
      (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).erase ⟨a.1, by have := a.isLt; omega⟩ := by
    have haj' : a.1 < j.1 := haj
    have har : a.1 < r := a.isLt
    have hjr : j.1 < r := j.isLt
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_filter, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, rfl⟩
      by_cases h1 : x.1 = a.1
      · simp [h1, Fin.ext_iff]; omega
      · by_cases h2 : x.1 ≤ r
        · simp [h1, h2, Fin.ext_iff]
        · simp [h1, h2, Fin.ext_iff]; omega
    · rintro ⟨hne, hle⟩
      refine ⟨y, ?_⟩
      have hne' : y.1 ≠ a.1 := fun h ↦ hne (Fin.ext h)
      simp [hne', hle]
  have hf_card : (Finset.image f Finset.univ).card = r := by
    have har : a.1 < r := a.isLt
    have ha_mem : (⟨a.1, by omega⟩ : Fin n) ∈ Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    rw [hf_img, Finset.card_erase_of_mem ha_mem, card_filter_le_fin hrn]
    omega
  mkFunIdem f hf_idem hf_card

private lemma cycleIdem_imgFinset {n r : ℕ} (hrn : r + 1 ≤ n) (a j : Fin r) (haj : a < j) :
    (cycleIdem hrn a j haj).imgFinset =
      (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).erase ⟨a.1, by have := a.isLt; omega⟩ := by
  have haj' : a.1 < j.1 := haj
  have har : a.1 < r := a.isLt
  have hjr : j.1 < r := j.isLt
  ext y
  rw [TransRankIdem.mem_imgFinset_iff]
  change (if y.1 = a.1 then ⟨j.1 + 1, by omega⟩ else if y.1 ≤ r then y else ⟨r, by omega⟩) = y ↔ _
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : y.1 = a.1
  · simp [h1, Fin.ext_iff]; omega
  · by_cases h2 : y.1 ≤ r
    · simp [h1, h2, Fin.ext_iff]
    · simp [h1, h2, Fin.ext_iff]; omega

private lemma cycleIdem_minFinset {n r : ℕ} (hrn : r + 1 ≤ n) (a j : Fin r) (haj : a < j) :
    (cycleIdem hrn a j haj).minFinset =
      (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).erase ⟨j.1 + 1, by have := j.isLt; omega⟩ := by
  have haj' : a.1 < j.1 := haj
  have har : a.1 < r := a.isLt
  have hjr : j.1 < r := j.isLt
  have hflt : ((Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).erase ⟨j.1 + 1, by omega⟩).card =
      r := by
    have hj_mem : (⟨j.1 + 1, by omega⟩ : Fin n) ∈ Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    rw [Finset.card_erase_of_mem hj_mem, card_filter_le_fin hrn]
    omega
  refine (Finset.eq_of_subset_of_card_le ?_
    (by rw [(cycleIdem hrn a j haj).card_minFinset, hflt])).symm
  intro m hm
  obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hm
  have hne' : m.1 ≠ j.1 + 1 := fun h ↦ hne (Fin.ext h)
  rw [(cycleIdem hrn a j haj).mem_minFinset_iff]
  intro y hy
  change (if y.1 = a.1 then (⟨j.1 + 1, by omega⟩ : Fin n)
      else if y.1 ≤ r then y else ⟨r, by omega⟩) =
    (if m.1 = a.1 then ⟨j.1 + 1, by omega⟩ else if m.1 ≤ r then m else ⟨r, by omega⟩) at hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hle
  simp only [Fin.ext_iff, Fin.le_def] at hy ⊢
  by_cases hma : m.1 = a.1
  · by_cases hya : y.1 = a.1 <;> [omega; skip]
    by_cases hyr : y.1 ≤ r
    · simp [hma, hya, hyr] at hy; omega
    · simp [hma, hya, hyr] at hy; omega
  · by_cases hya : y.1 = a.1
    · simp [hma, hya, hle] at hy; omega
    · by_cases hyr : y.1 ≤ r
      · simp [hma, hya, hyr, hle] at hy; omega
      · simp [hma, hya, hyr, hle] at hy; omega

/-- Permutation label of `cycleIdem hrn a j haj` is `cyclePerm a j haj`. -/
@[simp]
theorem transLabel_cycleIdem {n r : ℕ} (hrn : r + 1 ≤ n) (a j : Fin r) (haj : a < j) :
    transLabel (cycleIdem hrn a j haj) = cyclePerm a j haj := by
  have haj' : a.1 < j.1 := haj
  have har : a.1 < r := a.isLt
  have hjr : j.1 < r := j.isLt
  let e := cycleIdem hrn a j haj
  let dFun : Fin r → Fin n := fun k ↦
    if k.1 ≤ j.1 then ⟨k.1, by have := k.isLt; omega⟩ else ⟨k.1 + 1, by have := k.isLt; omega⟩
  let cFun : Fin r → Fin n := fun k ↦
    if k.1 < a.1 then ⟨k.1, by have := k.isLt; omega⟩ else ⟨k.1 + 1, by have := k.isLt; omega⟩
  have hd_mem : ∀ k, dFun k ∈ e.minFinset := fun k ↦ by
    have hkr : k.1 < r := k.isLt
    rw [cycleIdem_minFinset]
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, dFun]
    split_ifs with hkj
    · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
    · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
  have hd_mono : StrictMono dFun := by
    intro x y hxy
    have hxy' : x.1 < y.1 := hxy
    dsimp only [dFun]; simp only [Fin.lt_def]; split_ifs <;> dsimp <;> omega
  have hc_mem : ∀ k, cFun k ∈ e.imgFinset := fun k ↦ by
    have hkr : k.1 < r := k.isLt
    rw [cycleIdem_imgFinset]
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, cFun]
    split_ifs with hka
    · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
    · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
  have hc_mono : StrictMono cFun := by
    intro x y hxy
    have hxy' : x.1 < y.1 := hxy
    dsimp only [cFun]; simp only [Fin.lt_def]; split_ifs <;> dsimp <;> omega
  refine Equiv.Perm.ext fun k ↦ ?_
  have hkr : k.1 < r := k.isLt
  apply (e.imgFinset.orderEmbOfFin e.card_imgFinset).injective
  rw [transLabel_apply e k, orderEmbOfFin_eq_of_strictMono e.card_minFinset hd_mem hd_mono k,
    orderEmbOfFin_eq_of_strictMono e.card_imgFinset hc_mem hc_mono]
  change (if (dFun k).1 = a.1 then (⟨j.1 + 1, by omega⟩ : Fin n)
    else if (dFun k).1 ≤ r then dFun k else ⟨r, by omega⟩) = cFun (cyclePerm a j haj k)
  dsimp only [dFun, cFun, cyclePerm, Equiv.coe_fn_mk]
  ext
  by_cases hka : k = a
  · subst hka
    simp [le_of_lt haj', not_lt.mpr (le_of_lt haj')]
  · have hka' : k.1 ≠ a.1 := fun h ↦ hka (Fin.ext h)
    by_cases hcond : a < k ∧ k ≤ j
    · have hcond' : a.1 < k.1 ∧ k.1 ≤ j.1 := hcond
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hka),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
      have hk_le : k.1 ≤ j.1 := hcond'.2
      have h1 : ¬ ((⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : Fin r).1 < a.1) := by
        dsimp; omega
      simp [hk_le, hka', h1]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hka),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      have hnot' : ¬ (a.1 < k.1 ∧ k.1 ≤ j.1) := hcond
      by_cases hkj : k.1 ≤ j.1
      · have hka_lt : k.1 < a.1 := by omega
        simp [hkj, hka_lt, hka']
      · have hka_gt : ¬ (k.1 < a.1) := by omega
        have hk_le : k.1 + 1 ≤ r := k.isLt
        have hk_add_ne : k.1 + 1 ≠ a.1 := by omega
        simp [hkj, hka_gt, hk_le, hk_add_ne]

/-- Canonical Coxeter idempotent on `{0, ..., r}` realizing `TauCeti.BraidGroup.transposition i`. -/
def coxeterIdem {n r : ℕ} (hrn : r + 1 ≤ n) (i : Fin (r - 1)) : TransRankIdem n r :=
  cycleIdem hrn ⟨i.1, by have := i.isLt; omega⟩ ⟨i.1 + 1, by have := i.isLt; omega⟩
    (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))

/-- Permutation label of `coxeterIdem hrn i` is `TauCeti.BraidGroup.transposition i`. -/
@[simp]
theorem transLabel_coxeterIdem {n r : ℕ} (hrn : r + 1 ≤ n) (i : Fin (r - 1)) :
    transLabel (coxeterIdem hrn i) = TauCeti.BraidGroup.transposition i :=
  (transLabel_cycleIdem hrn _ _ _).trans (cyclePerm_succ_eq_transposition i)

private lemma compress_step_of_mem_min {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r)
    {z w : Fin n} (hz_img : z ∉ e.imgFinset) (hz_min : z ∉ e.minFinset)
    (hw_min : w ∈ e.minFinset) (hzw : z < w)
    (hgap_min : ∀ m ∈ e.minFinset, z ≤ m → w ≤ m)
    (hgap_img : ∀ c ∈ e.imgFinset, z ≤ c → w ≤ c) :
    ∃ e₁ : TransRankIdem n r,
      tlexOf hr e = tlexOf hr e₁ ∧
      transLabel e₁ = transLabel e ∧
      e₁.minFinset ∪ e₁.imgFinset = insert z ((e.minFinset ∪ e.imgFinset).erase w) := by
  by_cases hw_img : w ∈ e.imgFinset
  · obtain ⟨g, hg_unop, hg_img, hg_min, hg_lab, hg_tlex⟩ :=
      exists_ud_min_shift hr e hz_img hz_min hw_min hzw hgap_min
    have hgz : g.val.unop z = w := by
      rw [hg_unop, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact e.mem_imgFinset_iff.mp hw_img
    obtain ⟨f, _, hf_ker, hf_img, hf_lab, hf_tlex⟩ :=
      exists_lr_convex_shift hr g (hg_img ▸ hw_img) (hg_img ▸ hz_img) hzw hgz (hg_img ▸ hgap_img)
    have hf_min : f.minFinset = g.minFinset := minFinset_eq_of_greenR (greenR_of_ker_eq hf_ker)
    refine ⟨f, hg_tlex.trans hf_tlex, hf_lab.trans hg_lab, ?_⟩
    rw [hf_min, hg_min, hf_img, hg_img]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
  · obtain ⟨g, _, hg_img, hg_min, hg_lab, hg_tlex⟩ :=
      exists_ud_min_shift hr e hz_img hz_min hw_min hzw hgap_min
    refine ⟨g, hg_tlex, hg_lab, ?_⟩
    rw [hg_min, hg_img]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ((rfl | ⟨hxw, hxm⟩) | hxi)
      · exact Or.inl rfl
      · exact Or.inr ⟨hxw, Or.inl hxm⟩
      · exact Or.inr ⟨fun h ↦ hw_img (h ▸ hxi), Or.inr hxi⟩
    · rintro (rfl | ⟨hxw, hxm | hxi⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨hxw, hxm⟩)
      · exact Or.inr hxi

private lemma compress_step_of_not_mem_min {n r : ℕ} (hr : 0 < r) (e : TransRankIdem n r)
    {z w : Fin n} (hz_img : z ∉ e.imgFinset) (hz_min : z ∉ e.minFinset)
    (hw_min : w ∉ e.minFinset) (hw_img : w ∈ e.imgFinset) (hzw : z < w)
    (hgap_min : ∀ m ∈ e.minFinset, z ≤ m → w ≤ m)
    (hgap_img : ∀ c ∈ e.imgFinset, z ≤ c → w ≤ c) :
    ∃ e₁ : TransRankIdem n r,
      tlexOf hr e = tlexOf hr e₁ ∧
      transLabel e₁ = transLabel e ∧
      e₁.minFinset ∪ e₁.imgFinset = insert z ((e.minFinset ∪ e.imgFinset).erase w) := by
  let m := e.blockMin hw_img
  have hm_min : m ∈ e.minFinset :=
    Finset.mem_image.mpr ⟨⟨w, hw_img⟩, Finset.mem_attach _ _, rfl⟩
  have hmw : e.kerSetoid m w :=
    (e.kerSetoid_rel _ _).mpr ((e.unop_blockMin hw_img).trans (e.mem_imgFinset_iff.mp hw_img).symm)
  have hmz : m < z := by
    by_contra hle
    have hwm := hgap_min m hm_min (not_lt.mp hle)
    have hm_le_w : m ≤ w := e.blockMin_le_of_unop_eq hw_img (e.mem_imgFinset_iff.mp hw_img)
    exact hw_min ((le_antisymm hm_le_w hwm) ▸ hm_min)
  obtain ⟨g, hg_unop, hg_img, hg_min, hg_lab, hg_tlex⟩ :=
    exists_ud_free_move hr e hz_img hz_min (ne_of_lt hzw) hm_min hmw hmz
  have hgz : g.val.unop z = w := by
    rw [hg_unop, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact e.mem_imgFinset_iff.mp hw_img
  obtain ⟨f, _, hf_ker, hf_img, hf_lab, hf_tlex⟩ :=
    exists_lr_convex_shift hr g (hg_img ▸ hw_img) (hg_img ▸ hz_img) hzw hgz (hg_img ▸ hgap_img)
  have hf_min : f.minFinset = e.minFinset :=
    (minFinset_eq_of_greenR (greenR_of_ker_eq hf_ker)).trans hg_min
  refine ⟨f, hg_tlex.trans hf_tlex, hf_lab.trans hg_lab, ?_⟩
  rw [hf_min, hf_img, hg_img]
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (hxm | rfl | ⟨hxw, hxi⟩)
    · exact Or.inr ⟨fun h ↦ hw_min (h ▸ hxm), Or.inl hxm⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxw, Or.inr hxi⟩
  · rintro (rfl | ⟨hxw, hxm | hxi⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hxm
    · exact Or.inr (Or.inr ⟨hxw, hxi⟩)

/-- Single compression step lowering `∑ x ∈ e.minFinset ∪ e.imgFinset, x.1` when
`e.minFinset ∪ e.imgFinset ≠ {x | x.1 < M}`. -/
private lemma exists_compress_step {n r M : ℕ} (hr : 0 < r) (e : TransRankIdem n r)
    (hcard : (e.minFinset ∪ e.imgFinset).card = M)
    (hne : e.minFinset ∪ e.imgFinset ≠ Finset.univ.filter fun x : Fin n ↦ x.1 < M) :
    ∃ e₁ : TransRankIdem n r,
      tlexOf hr e = tlexOf hr e₁ ∧
      transLabel e₁ = transLabel e ∧
      (e₁.minFinset ∪ e₁.imgFinset).card = M ∧
      ∑ x ∈ e₁.minFinset ∪ e₁.imgFinset, x.1 < ∑ x ∈ e.minFinset ∪ e.imgFinset, x.1 := by
  classical
  have hMn : M ≤ n := by
    calc M = (e.minFinset ∪ e.imgFinset).card := hcard.symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = n := Finset.card_fin n
  let I : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ x.1 < M
  have hI_card : I.card = M := card_filter_lt_fin hMn
  have hz_ex : ∃ z : Fin n, z.1 < M ∧ z ∉ e.minFinset ∪ e.imgFinset := by
    by_contra hall
    push Not at hall
    have hsub : I ⊆ e.minFinset ∪ e.imgFinset := fun x hx ↦ hall x (Finset.mem_filter.mp hx).2
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hI_card])).symm
  obtain ⟨z, hzM, hzU⟩ := hz_ex
  have hw_ex : ∃ u ∈ e.minFinset ∪ e.imgFinset, z < u := by
    by_contra hall
    push Not at hall
    have hsub : e.minFinset ∪ e.imgFinset ⊆ I := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_of_le_of_lt (hall x hx) hzM⟩
    exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hI_card, hcard]))
  let above := (e.minFinset ∪ e.imgFinset).filter fun u ↦ z < u
  have habove_ne : above.Nonempty := by
    obtain ⟨u, hu, hzu⟩ := hw_ex
    exact ⟨u, Finset.mem_filter.mpr ⟨hu, hzu⟩⟩
  let w := above.min' habove_ne
  have hw_mem : w ∈ e.minFinset ∪ e.imgFinset :=
    (Finset.mem_filter.mp (Finset.min'_mem _ habove_ne)).1
  have hzw : z < w := (Finset.mem_filter.mp (Finset.min'_mem _ habove_ne)).2
  have hgap_U : ∀ u ∈ e.minFinset ∪ e.imgFinset, z ≤ u → w ≤ u := fun u hu hzu ↦
    Finset.min'_le above u (Finset.mem_filter.mpr
      ⟨hu, lt_of_le_of_ne hzu fun heq ↦ hzU (heq ▸ hu)⟩)
  have hz_min : z ∉ e.minFinset := fun h ↦ hzU (Finset.mem_union_left _ h)
  have hz_img : z ∉ e.imgFinset := fun h ↦ hzU (Finset.mem_union_right _ h)
  have hgap_min : ∀ m ∈ e.minFinset, z ≤ m → w ≤ m := fun m hm ↦
    hgap_U m (Finset.mem_union_left _ hm)
  have hgap_img : ∀ c ∈ e.imgFinset, z ≤ c → w ≤ c := fun c hc ↦
    hgap_U c (Finset.mem_union_right _ hc)
  obtain ⟨e₁, htlex₁, hlab₁, hU₁⟩ : ∃ e₁ : TransRankIdem n r,
      tlexOf hr e = tlexOf hr e₁ ∧
      transLabel e₁ = transLabel e ∧
      e₁.minFinset ∪ e₁.imgFinset = insert z ((e.minFinset ∪ e.imgFinset).erase w) := by
    by_cases hw_min : w ∈ e.minFinset
    · exact compress_step_of_mem_min hr e hz_img hz_min hw_min hzw hgap_min hgap_img
    · exact compress_step_of_not_mem_min hr e hz_img hz_min hw_min
        ((Finset.mem_union.mp hw_mem).resolve_left hw_min) hzw hgap_min hgap_img
  have hcard₁ : (e₁.minFinset ∪ e₁.imgFinset).card = M := by
    rw [hU₁, Finset.card_insert_of_notMem (fun h ↦ hzU (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hw_mem, hcard]
    have hpos : 0 < (e.minFinset ∪ e.imgFinset).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
    omega
  have hsum₁ : ∑ x ∈ e₁.minFinset ∪ e₁.imgFinset, x.1 < ∑ x ∈ e.minFinset ∪ e.imgFinset, x.1 := by
    rw [hU₁, Finset.sum_insert (fun h ↦ hzU (Finset.mem_of_mem_erase h))]
    have hw_sum := Finset.add_sum_erase (e.minFinset ∪ e.imgFinset) (fun x : Fin n ↦ x.1) hw_mem
    have hlt : z.1 < w.1 := hzw
    omega
  exact ⟨e₁, htlex₁, hlab₁, hcard₁, hsum₁⟩

/-- Compressing `e.minFinset ∪ e.imgFinset` onto the initial segment `{0, ..., M - 1}` via
elementary LR and UD singular-square moves, preserving `transLabel` and `tlexOf`. -/
theorem exists_compress_initial {n r M : ℕ} (hr : 0 < r) (e : TransRankIdem n r)
    (hcard : (e.minFinset ∪ e.imgFinset).card = M) :
    ∃ e' : TransRankIdem n r,
      tlexOf hr e = tlexOf hr e' ∧
      transLabel e' = transLabel e ∧
      e'.minFinset ∪ e'.imgFinset = Finset.univ.filter fun x : Fin n ↦ x.1 < M := by
  induction hsum : ∑ x ∈ e.minFinset ∪ e.imgFinset, x.1 using Nat.strong_induction_on
      generalizing e with
  | ind s ih =>
    by_cases hUI : e.minFinset ∪ e.imgFinset = Finset.univ.filter fun x : Fin n ↦ x.1 < M
    · exact ⟨e, rfl, rfl, hUI⟩
    · obtain ⟨e₁, htlex₁, hlab₁, hcard₁, hsum₁⟩ := exists_compress_step hr e hcard hUI
      obtain ⟨e', htlex', hlab', hI'⟩ := ih _ (hsum ▸ hsum₁) e₁ hcard₁ rfl
      exact ⟨e', htlex₁.trans htlex', hlab'.trans hlab₁, hI'⟩

/-- Every rank-`r` idempotent `e` with `|e.minFinset ∪ e.imgFinset| = r + 1` and label
`cyclePerm a j haj` represents the same element in `TLexGroup n r hr` as `cycleIdem hrn a j haj`. -/
theorem tlexOf_eq_cycleIdem {n r : ℕ} (hr : 0 < r) (hrn : r + 1 ≤ n)
    {a j : Fin r} (haj : a < j) {e : TransRankIdem n r}
    (hcard : (e.minFinset ∪ e.imgFinset).card = r + 1)
    (hlab : transLabel e = cyclePerm a j haj) :
    tlexOf hr e = tlexOf hr (cycleIdem hrn a j haj) := by
  classical
  obtain ⟨e₁, htlex₁, hlab₁, hU₁⟩ := exists_compress_initial hr e hcard
  have hlab₁' : transLabel e₁ = cyclePerm a j haj := hlab₁.trans hlab
  have hU_eq : e₁.minFinset ∪ e₁.imgFinset = Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r := by
    rw [hU₁]; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff]
  have hUcard : (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).card = r + 1 :=
    card_filter_le_fin hrn
  have h_agree : ∀ x : Fin n, x.1 ≤ r →
      e₁.val.unop x = (cycleIdem hrn a j haj).val.unop x := by
    let dEmb := e₁.minFinset.orderEmbOfFin e₁.card_minFinset
    let cEmb := e₁.imgFinset.orderEmbOfFin e₁.card_imgFinset
    have haj' : a.1 < j.1 := haj
    have he_da : e₁.val.unop (dEmb a) = cEmb j := by
      have h := transLabel_apply e₁ a
      rw [hlab₁'] at h
      have hca : cyclePerm a j haj a = j := by
        dsimp only [cyclePerm, Equiv.coe_fn_mk]
        exact ite_eq_left_iff.mpr fun h' ↦ absurd rfl h'
      rw [hca] at h
      exact h.symm
    have he_dj : e₁.val.unop (dEmb j) = cEmb ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
      have h := transLabel_apply e₁ j
      rw [hlab₁'] at h
      have hne : j ≠ a := ne_of_gt haj
      have hcj : cyclePerm a j haj j = ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
        dsimp only [cyclePerm, Equiv.coe_fn_mk]
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne),
          ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨haj, le_rfl⟩ h')]
      rw [hcj] at h
      exact h.symm
    have hda_lt_cj : dEmb a < cEmb j := by
      have h1 : dEmb a < dEmb j := dEmb.strictMono haj
      have h2 : dEmb j ≤ cEmb ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ :=
        (e₁.mem_minFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ j)) _
          (by rw [e₁.mem_imgFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ _), he_dj])
      have h3 : cEmb ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ < cEmb j :=
        cEmb.strictMono (Fin.mk_lt_mk.mpr (by omega))
      exact lt_trans (lt_of_lt_of_le h1 h2) h3
    have hda_not_img : dEmb a ∉ e₁.imgFinset := fun hmem ↦
      ne_of_lt hda_lt_cj ((e₁.mem_imgFinset_iff.mp hmem).symm.trans he_da)
    have hcj_not_min : cEmb j ∉ e₁.minFinset := fun hmem ↦
      not_lt_of_ge ((e₁.mem_minFinset_iff.mp hmem) (dEmb a)
        (he_da.trans (e₁.mem_imgFinset_iff.mp (Finset.orderEmbOfFin_mem _ _ j)).symm)) hda_lt_cj
    have himg_eq : e₁.imgFinset =
        (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).erase (dEmb a) := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hx
        have hxU : x ∈ e₁.minFinset ∪ e₁.imgFinset := hU_eq ▸ hle
        by_contra hx_not_img
        have hcard_s : (insert (dEmb a) e₁.imgFinset).card = r + 1 := by
          rw [Finset.card_insert_of_notMem hda_not_img, e₁.card_imgFinset]
        have hsub : insert (dEmb a) e₁.imgFinset ⊆ e₁.minFinset ∪ e₁.imgFinset := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyi
          · exact Finset.mem_union_left _ (Finset.orderEmbOfFin_mem _ _ a)
          · exact Finset.mem_union_right _ hyi
        have heq_ins : insert (dEmb a) e₁.imgFinset = e₁.minFinset ∪ e₁.imgFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hU_eq, hUcard, hcard_s])
        exact hne ((Finset.mem_insert.mp (heq_ins ▸ hxU)).resolve_right hx_not_img)
      · rw [Finset.card_erase_of_mem (by
          rw [← hU_eq]; exact Finset.mem_union_left _ (Finset.orderEmbOfFin_mem _ _ a)),
          hUcard, e₁.card_imgFinset]
        exact le_rfl
    have hmin_eq : e₁.minFinset =
        (Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r).erase (cEmb j) := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        obtain ⟨hne, hle⟩ := Finset.mem_erase.mp hx
        have hxU : x ∈ e₁.minFinset ∪ e₁.imgFinset := hU_eq ▸ hle
        by_contra hx_not_min
        have hcard_s : (insert (cEmb j) e₁.minFinset).card = r + 1 := by
          rw [Finset.card_insert_of_notMem hcj_not_min, e₁.card_minFinset]
        have hsub : insert (cEmb j) e₁.minFinset ⊆ e₁.minFinset ∪ e₁.imgFinset := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hym
          · exact Finset.mem_union_right _ (Finset.orderEmbOfFin_mem _ _ j)
          · exact Finset.mem_union_left _ hym
        have heq_ins : insert (cEmb j) e₁.minFinset = e₁.minFinset ∪ e₁.imgFinset :=
          Finset.eq_of_subset_of_card_le hsub (by rw [hU_eq, hUcard, hcard_s])
        exact hne ((Finset.mem_insert.mp (heq_ins ▸ hxU)).resolve_right hx_not_min)
      · rw [Finset.card_erase_of_mem (by
          rw [← hU_eq]; exact Finset.mem_union_right _ (Finset.orderEmbOfFin_mem _ _ j)),
          hUcard, e₁.card_minFinset]
        exact le_rfl
    have hda_le : (dEmb a).1 ≤ r := by
      have hm : dEmb a ∈ Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r :=
        hU_eq ▸ Finset.mem_union_left _ (Finset.orderEmbOfFin_mem _ _ a)
      exact (Finset.mem_filter.mp hm).2
    have hcj_le : (cEmb j).1 ≤ r := by
      have hm : cEmb j ∈ Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r :=
        hU_eq ▸ Finset.mem_union_right _ (Finset.orderEmbOfFin_mem _ _ j)
      exact (Finset.mem_filter.mp hm).2
    have hda_val : (dEmb a).1 = a.1 := by
      let dFun : Fin r → Fin n := fun k ↦
        if k.1 < (cEmb j).1 then ⟨k.1, by have := k.isLt; omega⟩
        else ⟨k.1 + 1, by have := k.isLt; omega⟩
      have hd_mem : ∀ k, dFun k ∈ e₁.minFinset := fun k ↦ by
        have hkr : k.1 < r := k.isLt
        rw [hmin_eq]; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          dFun]
        split_ifs with hkc
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
      have hd_mono : StrictMono dFun := by
        intro x y hxy
        have hxy' : x.1 < y.1 := hxy
        dsimp only [dFun]; simp only [Fin.lt_def]; split_ifs <;> dsimp <;> omega
      have h1 : dEmb a = dFun a := orderEmbOfFin_eq_of_strictMono e₁.card_minFinset hd_mem hd_mono a
      have hlt : (dEmb a).1 < (cEmb j).1 := hda_lt_cj
      rw [h1] at hlt ⊢
      dsimp only [dFun] at hlt ⊢
      split_ifs at hlt ⊢ with hlt_cj
      · rfl
      · dsimp at hlt; omega
    have hcj_val : (cEmb j).1 = j.1 + 1 := by
      let cFun : Fin r → Fin n := fun k ↦
        if k.1 < (dEmb a).1 then ⟨k.1, by have := k.isLt; omega⟩
        else ⟨k.1 + 1, by have := k.isLt; omega⟩
      have hc_mem : ∀ k, cFun k ∈ e₁.imgFinset := fun k ↦ by
        have hkr : k.1 < r := k.isLt
        rw [himg_eq]; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          cFun]
        split_ifs with hkd
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
        · exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, by dsimp; omega⟩
      have hc_mono : StrictMono cFun := by
        intro x y hxy
        have hxy' : x.1 < y.1 := hxy
        dsimp only [cFun]; simp only [Fin.lt_def]; split_ifs <;> dsimp <;> omega
      have h1 : cEmb j = cFun j :=
        orderEmbOfFin_eq_of_strictMono e₁.card_imgFinset hc_mem hc_mono j
      rw [h1]; dsimp only [cFun]; rw [hda_val]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_ge (le_of_lt haj')))]
    intro x hx
    change e₁.val.unop x =
      if x.1 = a.1 then ⟨j.1 + 1, by omega⟩ else if x.1 ≤ r then x else ⟨r, by omega⟩
    by_cases hxa : x.1 = a.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxa h)]
      have hx_eq : x = dEmb a := Fin.ext (hxa.trans hda_val.symm)
      rw [hx_eq, he_da]
      exact Fin.ext hcj_val
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxa), ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
      apply e₁.mem_imgFinset_iff.mp
      rw [himg_eq]
      exact Finset.mem_erase.mpr ⟨fun h ↦ hxa ((congrArg Fin.val h).trans hda_val),
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hclean : ∀ e₂ : TransRankIdem n r,
      (∀ x : Fin n, x.1 ≤ r → e₂.val.unop x = (cycleIdem hrn a j haj).val.unop x) →
      e₂.minFinset ∪ e₂.imgFinset = Finset.univ.filter (fun x : Fin n ↦ x.1 < r + 1) →
      tlexOf hr e₂ = tlexOf hr (cycleIdem hrn a j haj) := by
    intro e₂ h₂ hU₂
    induction hbad : (Finset.univ.filter fun x : Fin n ↦
        r < x.1 ∧ e₂.val.unop x ≠ ⟨r, by omega⟩).card
        using Nat.strong_induction_on generalizing e₂ with
    | ind k ih =>
      let bad := Finset.univ.filter fun x : Fin n ↦ r < x.1 ∧ e₂.val.unop x ≠ ⟨r, by omega⟩
      by_cases hbad_emp : bad = ∅
      · have heq : e₂ = cycleIdem hrn a j haj := by
          refine TransRankIdem.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))
          by_cases hxr : x.1 ≤ r
          · exact h₂ x hxr
          · have hgt : r < x.1 := not_le.mp hxr
            have hnot : x ∉ bad := hbad_emp ▸ Finset.notMem_empty x
            have hval : e₂.val.unop x = ⟨r, by omega⟩ := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgt, hne⟩)
            rw [hval]
            change (⟨r, by omega⟩ : Fin n) =
              if x.1 = a.1 then ⟨j.1 + 1, by omega⟩ else if x.1 ≤ r then x else ⟨r, by omega⟩
            have hxa : x.1 ≠ a.1 := by omega
            simp [hxa, hxr]
        rw [heq]
      · obtain ⟨z, hz_bad⟩ := Finset.nonempty_iff_ne_empty.mpr hbad_emp
        obtain ⟨_, hzr, hz_ne⟩ := Finset.mem_filter.mp hz_bad
        have hzU : z ∉ e₂.minFinset ∪ e₂.imgFinset := by
          rw [hU₂]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hz_min : z ∉ e₂.minFinset := fun h ↦ hzU (Finset.mem_union_left _ h)
        have hz_img : z ∉ e₂.imgFinset := fun h ↦ hzU (Finset.mem_union_right _ h)
        let rFin : Fin n := ⟨r, by omega⟩
        have hr_img : rFin ∈ e₂.imgFinset := by
          rw [e₂.mem_imgFinset_iff, h₂ rFin le_rfl]
          change (if r = a.1 then (⟨j.1 + 1, by omega⟩ : Fin n)
            else if r ≤ r then rFin else rFin) = rFin
          have hra : r ≠ a.1 := by omega
          simp [hra]
        let m := e₂.blockMin hr_img
        have hm_min : m ∈ e₂.minFinset :=
          Finset.mem_image.mpr ⟨⟨rFin, hr_img⟩, Finset.mem_attach _ _, rfl⟩
        have hm_lt : m < z := by
          have hm_le : m ≤ rFin := e₂.blockMin_le_of_unop_eq hr_img (e₂.mem_imgFinset_iff.mp hr_img)
          exact lt_of_le_of_lt hm_le (Fin.mk_lt_mk.mpr hzr)
        have hmr : e₂.kerSetoid m rFin :=
          (e₂.kerSetoid_rel _ _).mpr
            ((e₂.unop_blockMin hr_img).trans (e₂.mem_imgFinset_iff.mp hr_img).symm)
        obtain ⟨g, hg_unop, hg_img, hg_min, _, hg_tlex⟩ :=
          exists_ud_free_move hr e₂ hz_img hz_min (Fin.ne_of_gt (Fin.mk_lt_mk.mpr hzr))
            hm_min hmr hm_lt
        have hg₂ : ∀ x : Fin n, x.1 ≤ r →
            g.val.unop x = (cycleIdem hrn a j haj).val.unop x := fun x hx ↦ by
          rw [hg_unop, ite_eq_right_iff.mpr (fun h ↦ by subst h; omega)]
          exact h₂ x hx
        have hgU : g.minFinset ∪ g.imgFinset =
            Finset.univ.filter (fun x : Fin n ↦ x.1 < r + 1) := by
          rw [hg_min, hg_img, hU₂]
        have hbad_sub : (Finset.univ.filter fun x : Fin n ↦
            r < x.1 ∧ g.val.unop x ≠ ⟨r, by omega⟩) ⊆ bad.erase z := by
          intro x hx
          obtain ⟨_, hxr, hgx⟩ := Finset.mem_filter.mp hx
          have hxz : x ≠ z := fun h ↦ by
            subst h
            rw [hg_unop, ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')] at hgx
            exact hgx (e₂.mem_imgFinset_iff.mp hr_img)
          refine Finset.mem_erase.mpr ⟨hxz, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxr, ?_⟩⟩
          rwa [hg_unop, ite_eq_right_iff.mpr (fun h ↦ absurd h hxz)] at hgx
        have hcard_lt : (Finset.univ.filter fun x : Fin n ↦
            r < x.1 ∧ g.val.unop x ≠ ⟨r, by omega⟩).card < k := by
          rw [← hbad]
          exact lt_of_le_of_lt (Finset.card_le_card hbad_sub)
            (Finset.card_erase_lt_of_mem hz_bad)
        exact hg_tlex.trans (ih _ hcard_lt g hg₂ hgU rfl)
  exact htlex₁.trans (hclean e₁ h_agree hU₁)

/-- If `(e.minFinset ∪ e.imgFinset).card = r + 1`, then `transLabel e` is either `1` or a
canonical forward cycle `cyclePerm a j haj`. -/
theorem transLabel_of_card_union_eq_succ {n r : ℕ} {e : TransRankIdem n r}
    (hcard : (e.minFinset ∪ e.imgFinset).card = r + 1) :
    transLabel e = 1 ∨ ∃ (a j : Fin r) (haj : a < j), transLabel e = cyclePerm a j haj := by
  classical
  have hU := Finset.card_union_add_card_inter e.minFinset e.imgFinset
  rw [e.card_minFinset, e.card_imgFinset, hcard] at hU
  have hsd1 : (e.minFinset \ e.imgFinset).card = 1 := by
    have := Finset.card_sdiff_add_card_inter e.minFinset e.imgFinset
    rw [e.card_minFinset] at this; omega
  have hsd2 : (e.imgFinset \ e.minFinset).card = 1 := by
    have := Finset.card_sdiff_add_card_inter e.imgFinset e.minFinset
    rw [e.card_imgFinset, Finset.inter_comm] at this; omega
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsd1
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsd2
  have hd_mem : d ∈ e.minFinset \ e.imgFinset := hd_eq ▸ Finset.mem_singleton_self d
  have hc_mem : c ∈ e.imgFinset \ e.minFinset := hc_eq ▸ Finset.mem_singleton_self c
  have hd_min : d ∈ e.minFinset := (Finset.mem_sdiff.mp hd_mem).1
  have hd_nimg : d ∉ e.imgFinset := (Finset.mem_sdiff.mp hd_mem).2
  have hc_img : c ∈ e.imgFinset := (Finset.mem_sdiff.mp hc_mem).1
  have hc_nmin : c ∉ e.minFinset := (Finset.mem_sdiff.mp hc_mem).2
  have hm_sub : ∀ x ∈ e.minFinset, x ≠ d → x ∈ e.imgFinset := fun x hx hxd ↦
    by_contra fun hn ↦ hxd (Finset.mem_singleton.mp (hd_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hn⟩))
  have hi_sub : ∀ x ∈ e.imgFinset, x ≠ c → x ∈ e.minFinset := fun x hx hxc ↦
    by_contra fun hn ↦ hxc (Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hn⟩))
  have hed : e.val.unop d = c := by
    have him : e.val.unop d ∈ e.imgFinset := Finset.mem_image_of_mem _ (Finset.mem_univ d)
    by_contra hne
    have h1 := (e.mem_minFinset_iff.mp hd_min) (e.val.unop d) (e.unop_unop d)
    have h2 := (e.mem_minFinset_iff.mp (hi_sub _ him hne)) d (e.unop_unop d).symm
    exact hd_nimg ((le_antisymm h1 h2) ▸ him)
  have hdc : d < c := lt_of_le_of_ne
    ((e.mem_minFinset_iff.mp hd_min) c ((e.mem_imgFinset_iff.mp hc_img).trans hed.symm))
    fun h ↦ hd_nimg (h ▸ hc_img)
  let dEmb := e.minFinset.orderEmbOfFin e.card_minFinset
  let cEmb := e.imgFinset.orderEmbOfFin e.card_imgFinset
  let a : Fin r := (e.minFinset.orderIsoOfFin e.card_minFinset).symm ⟨d, hd_min⟩
  let j : Fin r := (e.imgFinset.orderIsoOfFin e.card_imgFinset).symm ⟨c, hc_img⟩
  have ha_eq : dEmb a = d := congrArg Subtype.val
    ((e.minFinset.orderIsoOfFin e.card_minFinset).apply_symm_apply ⟨d, hd_min⟩)
  have hj_eq : cEmb j = c := congrArg Subtype.val
    ((e.imgFinset.orderIsoOfFin e.card_imgFinset).apply_symm_apply ⟨c, hc_img⟩)
  have haj_le : a.1 ≤ j.1 := by
    have hsub : e.minFinset.filter (· < d) ⊆ e.imgFinset.filter (· < c) := fun x hx ↦ by
      obtain ⟨hxm, hxd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm_sub x hxm (ne_of_lt hxd), lt_trans hxd hdc⟩
    have h1 := card_filter_lt_orderEmb e.card_minFinset a
    have h2 := card_filter_lt_orderEmb e.card_imgFinset j
    rw [ha_eq] at h1; rw [hj_eq] at h2; exact h1 ▸ h2 ▸ Finset.card_le_card hsub
  have hc_lt_count : ∀ {k : Fin r}, k < a → (e.imgFinset.filter (· < dEmb k)).card = k.1 := by
    intro k hka
    have heq : e.imgFinset.filter (· < dEmb k) = e.minFinset.filter (· < dEmb k) := by
      ext x; simp only [Finset.mem_filter]
      have hdk : dEmb k < d := ha_eq ▸ dEmb.strictMono hka
      exact ⟨fun ⟨hx, hlt⟩ ↦
          ⟨hi_sub x hx (ne_of_lt (lt_trans hlt (lt_trans hdk hdc))), hlt⟩,
        fun ⟨hx, hlt⟩ ↦ ⟨hm_sub x hx (ne_of_lt (lt_trans hlt hdk)), hlt⟩⟩
    rw [heq, card_filter_lt_orderEmb]
  have hc_mid_count : ∀ {k : Fin r}, a < k → dEmb k < c →
      (e.imgFinset.filter (· < dEmb k)).card = k.1 - 1 := by
    intro k hak hdkc
    have heq : e.imgFinset.filter (· < dEmb k) = (e.minFinset.filter (· < dEmb k)).erase d := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨fun h ↦ hd_nimg (h ▸ hx),
          hi_sub x hx (ne_of_lt (lt_trans hlt hdkc)), hlt⟩,
        fun ⟨hxd, hx, hlt⟩ ↦ ⟨hm_sub x hx hxd, hlt⟩⟩
    have hd_flt : d ∈ e.minFinset.filter (· < dEmb k) :=
      Finset.mem_filter.mpr ⟨hd_min, ha_eq ▸ dEmb.strictMono hak⟩
    rw [heq, Finset.card_erase_of_mem hd_flt, card_filter_lt_orderEmb]
  have hc_hi_count : ∀ {k : Fin r}, a < k → c < dEmb k →
      (e.imgFinset.filter (· < dEmb k)).card = k.1 := by
    intro k hak hcdk
    have heq : e.imgFinset.filter (· < dEmb k) =
        insert c ((e.minFinset.filter (· < dEmb k)).erase d) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hx, hlt⟩ ↦ ?_, fun h ↦ by
        rcases h with rfl | ⟨hxd, hx, hlt⟩
        · exact ⟨hc_img, hcdk⟩
        · exact ⟨hm_sub x hx hxd, hlt⟩⟩
      by_cases hxc : x = c; · exact Or.inl hxc
      · exact Or.inr ⟨fun h ↦ hd_nimg (h ▸ hx), hi_sub x hx hxc, hlt⟩
    have hc_nflt : c ∉ (e.minFinset.filter (· < dEmb k)).erase d := fun hc' ↦
      hc_nmin (Finset.mem_filter.mp (Finset.mem_of_mem_erase hc')).1
    have hd_flt : d ∈ e.minFinset.filter (· < dEmb k) :=
      Finset.mem_filter.mpr ⟨hd_min, ha_eq ▸ dEmb.strictMono hak⟩
    rw [heq, Finset.card_insert_of_notMem hc_nflt, Finset.card_erase_of_mem hd_flt,
      card_filter_lt_orderEmb]
    have : a.1 < k.1 := hak; omega
  have hlt_c_iff : ∀ {k : Fin r}, a < k → (dEmb k < c ↔ k.1 ≤ j.1) := by
    intro k hak
    have hdk_img : dEmb k ∈ e.imgFinset := hm_sub _ (Finset.orderEmbOfFin_mem _ _ k)
      fun h ↦ ne_of_gt hak (dEmb.injective (h.trans ha_eq.symm))
    have hne_c : dEmb k ≠ c := fun h ↦ hc_nmin (h ▸ Finset.orderEmbOfFin_mem _ _ k)
    refine ⟨fun hlt ↦ ?_, fun hle ↦ lt_of_not_ge fun hge ↦ ?_⟩
    · have hsub : e.imgFinset.filter (· < dEmb k) ⊂ e.imgFinset.filter (· < c) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨h1, lt_trans h2 hlt⟩, fun h ↦ by
          have hm : dEmb k ∈ e.imgFinset.filter (· < dEmb k) := by
            rw [h]; exact Finset.mem_filter.mpr ⟨hdk_img, hlt⟩
          exact absurd (Finset.mem_filter.mp hm).2 (lt_irrefl _)⟩
      have hcard' := Finset.card_lt_card hsub; rw [hc_mid_count hak hlt] at hcard'
      have hjc := card_filter_lt_orderEmb e.card_imgFinset j; rw [hj_eq] at hjc; omega
    · have hcdk : c < dEmb k := lt_of_le_of_ne hge hne_c.symm
      have hsub : e.imgFinset.filter (· < c) ⊂ e.imgFinset.filter (· < dEmb k) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨h1, lt_trans h2 hcdk⟩, fun h ↦ by
          have hm : c ∈ e.imgFinset.filter (· < c) := by
            rw [h]; exact Finset.mem_filter.mpr ⟨hc_img, hcdk⟩
          exact absurd (Finset.mem_filter.mp hm).2 (lt_irrefl _)⟩
      have hcard' := Finset.card_lt_card hsub; rw [hc_hi_count hak hcdk] at hcard'
      have hjc := card_filter_lt_orderEmb e.card_imgFinset j; rw [hj_eq] at hjc; omega
  by_cases haj_eq : a = j
  · refine Or.inl (Equiv.Perm.ext fun k ↦ cEmb.injective ?_)
    rw [transLabel_apply, Equiv.Perm.one_apply]
    by_cases hka : k = a; · subst hka; rw [ha_eq, hed, haj_eq, hj_eq]
    · have hdm : dEmb k ∈ e.imgFinset := hm_sub _ (Finset.orderEmbOfFin_mem _ _ k)
        fun h ↦ hka (dEmb.injective (h.trans ha_eq.symm))
      rw [e.mem_imgFinset_iff.mp hdm]
      rcases lt_or_gt_of_ne hka with hlt | hgt
      · exact (orderEmb_of_card_filter_lt e.card_imgFinset hdm (hc_lt_count hlt)).symm
      · have hcdk : c < dEmb k := lt_of_le_of_ne (not_lt.mp fun hlt ↦ by
          have := (hlt_c_iff hgt).mp hlt; have : a.1 < k.1 := hgt; rw [haj_eq] at this; omega)
          fun h ↦ hc_nmin (h.symm ▸ Finset.orderEmbOfFin_mem _ _ k)
        exact (orderEmb_of_card_filter_lt e.card_imgFinset hdm (hc_hi_count hgt hcdk)).symm
  · have haj : a < j := lt_of_le_of_ne (Fin.le_def.mpr haj_le) haj_eq
    refine Or.inr ⟨a, j, haj, Equiv.Perm.ext fun k ↦ cEmb.injective ?_⟩
    rw [transLabel_apply, cyclePerm_apply]
    by_cases hka : k = a
    · subst hka; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ha_eq, hed, hj_eq]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hka)]
      have hdm : dEmb k ∈ e.imgFinset := hm_sub _ (Finset.orderEmbOfFin_mem _ _ k)
        fun h ↦ hka (dEmb.injective (h.trans ha_eq.symm))
      rw [e.mem_imgFinset_iff.mp hdm]
      by_cases hcond : a < k ∧ k ≤ j
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        exact (orderEmb_of_card_filter_lt e.card_imgFinset hdm
          (hc_mid_count hcond.1 ((hlt_c_iff hcond.1).mpr hcond.2))).symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        rcases lt_or_gt_of_ne hka with hlt | hgt
        · exact (orderEmb_of_card_filter_lt e.card_imgFinset hdm (hc_lt_count hlt)).symm
        · have hjk : j < k := lt_of_not_ge fun hle ↦ hcond ⟨hgt, hle⟩
          have hcdk : c < dEmb k := lt_of_le_of_ne (not_lt.mp fun hlt ↦ by
            have := (hlt_c_iff hgt).mp hlt; have : j.1 < k.1 := hjk; omega)
            fun h ↦ hc_nmin (h.symm ▸ Finset.orderEmbOfFin_mem _ _ k)
          exact (orderEmb_of_card_filter_lt e.card_imgFinset hdm (hc_hi_count hgt hcdk)).symm

end CycleCompression

end Semigroup
