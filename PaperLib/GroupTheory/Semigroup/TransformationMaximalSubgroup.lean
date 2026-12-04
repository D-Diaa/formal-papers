module

public import PaperLib.GroupTheory.Semigroup.TransformationCycleCompression

/-!
# Maximal Subgroup Isomorphism $G(T_{\mathrm{lex}}) \simeq^* S_r$ and Label Reductions

This module completes the Gray–Ruškuc analysis of the spanning-tree presentation
`TLexGroup n r hr` for the maximal subgroup of rank-$r$ idempotents in the free
idempotent-generated semigroup of the opposite full transformation monoid
$((\mathrm{End}(\mathrm{Fin}\ n))^{\mathrm{op}})$. Using explicit LR singular-square moves, the
Coxeter presentation `TauCeti.permCoxeterSystem`, and cycle compression from
`PaperLib.GroupTheory.Semigroup.TransformationCycleCompression`, we establish the group isomorphism
`TLexGroup n r hr ≃* Equiv.Perm (Fin r)` for $1 \le r \le n - 2$ together with the associated
label-reduction consequences.

## Main definitions

- `PaperLib.Semigroup.permToTlex`: Coxeter lift `Equiv.Perm (Fin r) →* TLexGroup n r hr` sending
  each adjacent transposition to its canonical Coxeter idempotent generator.
- `PaperLib.Semigroup.tlexGroupMulEquivPerm`: canonical group isomorphism
  `TLexGroup n r hr ≃* Equiv.Perm (Fin r)` for `1 ≤ r` and `r + 2 ≤ n`.

## Main results

- `PaperLib.Semigroup.tlexOf_coxeterIdem_sq`, `PaperLib.Semigroup.tlexOf_coxeterIdem_comm`,
  `PaperLib.Semigroup.tlexOf_coxeterIdem_braid`: Coxeter involution, distant commutation, and braid
  relations for the adjacent transposition idempotents in `TLexGroup n r hr`.
- `PaperLib.Semigroup.permToTlex_transposition`,
  `PaperLib.Semigroup.tlexToPerm_comp_permToTlex`,
  `PaperLib.Semigroup.permToTlex_comp_tlexToPerm`: evaluation and mutual-inverse identities for
  `permToTlex` and `tlexToPerm`.
- `PaperLib.Semigroup.tlexOf_eq_of_transLabel_eq`,
  `PaperLib.Semigroup.tlexOf_sq_eq_one_of_isCoxeterIdem`,
  `PaperLib.Semigroup.exists_prod_coxeter_tlexOf`: label equality, involution of arbitrary Coxeter
  idempotents, and nonempty Coxeter-word factorization in `TLexGroup n r hr`.

## References

- R. D. Gray and N. Ruškuc, *On maximal subgroups of free idempotent generated semigroups*,
  Israel J. Math. 189 (2012), 147–176, DOI: 10.1007/s11856-011-0154-x.
- O. Ganyushkin and V. Mazorchuk, *Classical Finite Transformation Semigroups: An Introduction*,
  Algebra and Applications 9, Springer (2009), DOI: 10.1007/978-1-84800-281-4.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995),
  DOI: 10.1093/oso/9780198511946.001.0001.
-/

public section

namespace PaperLib.Semigroup

open _root_.Semigroup

/-! ### 1. Initial-Segment Two-Omission Builders -/

section InitIdem

private lemma orderEmbOfFin_congr' {n r : ℕ} {s t : Finset (Fin n)} (hst : s = t)
    (hs : s.card = r) (ht : t.card = r) (i : Fin r) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht i := by
  subst hst; rfl

private lemma card_filter_lt_fin' {n M : ℕ} (hMn : M ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ x.1 < M).card = M := by
  let φ : Fin M ↪ Fin n := ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.isLt hMn⟩,
    fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)⟩
  have hm : Finset.univ.map φ = Finset.univ.filter fun x : Fin n ↦ x.1 < M := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter,
      Fin.ext_iff, φ]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩⟩
  rw [← hm, Finset.card_map, Finset.card_fin]

private def initSeg (n M : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.1 ≤ M

private lemma mem_initSeg_iff {n M : ℕ} {x : Fin n} : x ∈ initSeg n M ↔ x.1 ≤ M := by
  simp [initSeg]

private def omitTwoSet (n r u v : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.1 ≤ r + 1 ∧ x.1 ≠ u ∧ x.1 ≠ v

private lemma mem_omitTwoSet_iff {n r u v : ℕ} {x : Fin n} :
    x ∈ omitTwoSet n r u v ↔ x.1 ≤ r + 1 ∧ x.1 ≠ u ∧ x.1 ≠ v := by
  simp [omitTwoSet]

private lemma card_omitTwoSet {n r : ℕ} (hrn : r + 2 ≤ n) {u v : ℕ}
    (huv : u ≠ v) (hu : u ≤ r + 1) (hv : v ≤ r + 1) :
    (omitTwoSet n r u v).card = r := by
  have heq : omitTwoSet n r u v =
      ((initSeg n (r + 1)).erase ⟨u, by omega⟩).erase ⟨v, by omega⟩ := by
    ext x
    simp only [mem_omitTwoSet_iff, Finset.mem_erase, mem_initSeg_iff, ne_eq, Fin.ext_iff]
    tauto
  have hu_mem : (⟨u, by omega⟩ : Fin n) ∈ initSeg n (r + 1) := mem_initSeg_iff.mpr hu
  have hv_mem : (⟨v, by omega⟩ : Fin n) ∈ (initSeg n (r + 1)).erase ⟨u, by omega⟩ :=
    Finset.mem_erase.mpr ⟨fun h ↦ huv.symm (congrArg Fin.val h), mem_initSeg_iff.mpr hv⟩
  rw [heq, Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem]
  have hcard : (initSeg n (r + 1)).card = r + 2 := card_filter_le_fin hrn
  omega

private lemma card_union_omitTwoSet {n r : ℕ} (hrn : r + 2 ≤ n)
    {a₁ a₂ b₁ b₂ x : ℕ} (hx_le : x ≤ r + 1)
    (hxa : x = a₁ ∨ x = a₂) (hxb : x = b₁ ∨ x = b₂)
    (hdisj : ∀ y : ℕ, (y = a₁ ∨ y = a₂) → (y = b₁ ∨ y = b₂) → y = x) :
    (omitTwoSet n r a₁ a₂ ∪ omitTwoSet n r b₁ b₂).card = r + 1 := by
  have hx_mem : (⟨x, by omega⟩ : Fin n) ∈ initSeg n (r + 1) := mem_initSeg_iff.mpr hx_le
  have hunion : omitTwoSet n r a₁ a₂ ∪ omitTwoSet n r b₁ b₂ =
      (initSeg n (r + 1)).erase ⟨x, by omega⟩ := by
    ext y
    simp only [Finset.mem_union, mem_omitTwoSet_iff, Finset.mem_erase, mem_initSeg_iff,
      ne_eq, Fin.ext_iff]
    constructor
    · rintro (⟨hy, ha1, ha2⟩ | ⟨hy, hb1, hb2⟩)
      · exact ⟨fun _ ↦ by rcases hxa with rfl | rfl <;> contradiction, hy⟩
      · exact ⟨fun _ ↦ by rcases hxb with rfl | rfl <;> contradiction, hy⟩
    · rintro ⟨hyx, hy⟩
      by_cases hya : y.1 = a₁ ∨ y.1 = a₂
      · refine Or.inr ⟨hy, fun h ↦ hyx (hdisj y.1 hya (Or.inl h)),
          fun h ↦ hyx (hdisj y.1 hya (Or.inr h))⟩
      · push Not at hya
        exact Or.inl ⟨hy, hya.1, hya.2⟩
  rw [hunion, Finset.card_erase_of_mem hx_mem]
  have hcard : (initSeg n (r + 1)).card = r + 2 := card_filter_le_fin hrn
  omega

private def omitTwoVal (u v k : ℕ) : ℕ :=
  if k < u then k else if k + 1 < v then k + 1 else k + 2

private lemma omitTwoVal_strictMono {u v a b : ℕ} (hab : a < b) :
    omitTwoVal u v a < omitTwoVal u v b := by
  dsimp only [omitTwoVal]; split_ifs <;> omega

private lemma omitTwoVal_lt {r u v k : ℕ} (hk : k < r) : omitTwoVal u v k ≤ r + 1 := by
  dsimp only [omitTwoVal]; split_ifs <;> omega

private lemma omitTwoVal_ne {u v k : ℕ} (huv : u < v) :
    omitTwoVal u v k ≠ u ∧ omitTwoVal u v k ≠ v := by
  dsimp only [omitTwoVal]; split_ifs <;> omega

private lemma otvLt (u v : ℕ) {k : ℕ} (h : k < u) : omitTwoVal u v k = k := ite_eq_left h

private lemma otvMid (u v : ℕ) {k : ℕ} (h1 : u ≤ k) (h2 : k + 1 < v) :
    omitTwoVal u v k = k + 1 :=
  (ite_eq_right (not_lt_of_ge h1)).trans (ite_eq_left h2)

private lemma otvGe (u v : ℕ) {k : ℕ} (h1 : u ≤ k) (h2 : v ≤ k + 1) :
    omitTwoVal u v k = k + 2 :=
  (ite_eq_right (not_lt_of_ge h1)).trans (ite_eq_right (not_lt_of_ge h2))

private def omitTwoEmb {n r : ℕ} (hrn : r + 2 ≤ n) (u v : ℕ) (k : Fin r) : Fin n :=
  ⟨omitTwoVal u v k.1, by have := omitTwoVal_lt (u := u) (v := v) k.isLt; omega⟩

private abbrev NatIdemCond (r c₁ c₂ : ℕ) (φ : ℕ → ℕ) : Prop :=
  ∀ x ≤ r + 1,
    φ x ≤ r + 1 ∧ φ x ≠ c₁ ∧ φ x ≠ c₂ ∧ (x ≠ c₁ → x ≠ c₂ → φ x = x)

private def mkNatIdem {n r : ℕ} (hrn : r + 2 ≤ n) (c₁ c₂ : ℕ)
    (hc : c₁ ≠ c₂) (hc₁ : c₁ ≤ r + 1) (hc₂ : c₂ ≤ r + 1)
    (φ : ℕ → ℕ) (hφ : NatIdemCond r c₁ c₂ φ) : TransRankIdem n r :=
  mkSubsetIdem (omitTwoSet n r c₁ c₂) (card_omitTwoSet hrn hc hc₁ hc₂)
    (fun x ↦ if hx : x.1 ≤ r + 1
      then ⟨φ x.1, by have := (hφ x.1 hx).1; omega⟩
      else ⟨φ (r + 1), by have := (hφ (r + 1) le_rfl).1; omega⟩)
    (fun x ↦ by
      rw [mem_omitTwoSet_iff]
      split_ifs with hx
      · exact ⟨(hφ x.1 hx).1, (hφ x.1 hx).2.1, (hφ x.1 hx).2.2.1⟩
      · exact ⟨(hφ (r + 1) le_rfl).1, (hφ (r + 1) le_rfl).2.1, (hφ (r + 1) le_rfl).2.2.1⟩)
    (fun c hc' ↦ by
      rw [mem_omitTwoSet_iff] at hc'
      split_ifs with h
      · exact Fin.ext ((hφ c.1 hc'.1).2.2.2 hc'.2.1 hc'.2.2)
      · exact absurd hc'.1 h)

private lemma mkNatIdem_val {n r : ℕ} (hrn : r + 2 ≤ n) {c₁ c₂ : ℕ}
    (hc : c₁ ≠ c₂) (hc₁ : c₁ ≤ r + 1) (hc₂ : c₂ ≤ r + 1) {φ : ℕ → ℕ}
    (hφ : NatIdemCond r c₁ c₂ φ) (x : Fin n) :
    ((mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ φ hφ).val.unop x).1 =
      if x.1 ≤ r + 1 then φ x.1 else φ (r + 1) := by
  dsimp only [mkNatIdem]; rw [mkSubsetIdem_unop]; split_ifs <;> rfl

private lemma mkNatIdem_imgFinset {n r : ℕ} (hrn : r + 2 ≤ n) {c₁ c₂ : ℕ}
    (hc : c₁ ≠ c₂) (hc₁ : c₁ ≤ r + 1) (hc₂ : c₂ ≤ r + 1) {φ : ℕ → ℕ}
    (hφ : NatIdemCond r c₁ c₂ φ) :
    (mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ φ hφ).imgFinset = omitTwoSet n r c₁ c₂ := by
  dsimp only [mkNatIdem]; exact mkSubsetIdem_imgFinset ..

private lemma mkNatIdem_minFinset {n r : ℕ} (hrn : r + 2 ≤ n) {c₁ c₂ d₁ d₂ : ℕ}
    (hc : c₁ ≠ c₂) (hc₁ : c₁ ≤ r + 1) (hc₂ : c₂ ≤ r + 1)
    (hd : d₁ ≠ d₂) (hd₁ : d₁ ≤ r + 1) (hd₂ : d₂ ≤ r + 1) {φ : ℕ → ℕ}
    (hφ : NatIdemCond r c₁ c₂ φ)
    (hmin : ∀ d ≤ r + 1, d ≠ d₁ → d ≠ d₂ →
      ∀ y ≤ r + 1, φ y = φ d → d ≤ y) :
    (mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ φ hφ).minFinset = omitTwoSet n r d₁ d₂ := by
  refine minFinset_eq_of_card _ (card_omitTwoSet hrn hd hd₁ hd₂) fun d hd_mem y hy ↦ ?_
  rw [mem_omitTwoSet_iff] at hd_mem
  have hy' := congrArg Fin.val hy
  rw [mkNatIdem_val, mkNatIdem_val, ite_eq_left_iff.mpr (fun h ↦ absurd hd_mem.1 h)] at hy'
  rw [Fin.le_def]
  by_cases hyr : y.1 ≤ r + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyr h)] at hy'
    exact hmin d.1 hd_mem.1 hd_mem.2.1 hd_mem.2.2 y.1 hyr hy'
  · omega

private lemma mkNatIdem_transLabel {n r : ℕ} (hrn : r + 2 ≤ n)
    {e : TransRankIdem n r} {d₁ d₂ c₁ c₂ : ℕ} (hd : d₁ < d₂) (hc : c₁ < c₂)
    (hmin : e.minFinset = omitTwoSet n r d₁ d₂)
    (himg : e.imgFinset = omitTwoSet n r c₁ c₂) (τ : Equiv.Perm (Fin r))
    (hmap : ∀ k : Fin r,
      (e.val.unop (omitTwoEmb hrn d₁ d₂ k)).1 = omitTwoVal c₁ c₂ (τ k).1) :
    transLabel e = τ :=
  transLabel_eq_of_emb (dFun := omitTwoEmb hrn d₁ d₂) (cFun := omitTwoEmb hrn c₁ c₂) e τ
    (fun k ↦ by
      rw [hmin, mem_omitTwoSet_iff]
      exact ⟨omitTwoVal_lt k.isLt, (omitTwoVal_ne hd).1, (omitTwoVal_ne hd).2⟩)
    (fun _ _ hab ↦ Fin.lt_def.mpr (omitTwoVal_strictMono hab))
    (fun k ↦ by
      rw [himg, mem_omitTwoSet_iff]
      exact ⟨omitTwoVal_lt k.isLt, (omitTwoVal_ne hc).1, (omitTwoVal_ne hc).2⟩)
    (fun _ _ hab ↦ Fin.lt_def.mpr (omitTwoVal_strictMono hab))
    (fun k ↦ Fin.ext (hmap k))

private lemma mkNatIdem_ker_eq {n r : ℕ} (hrn : r + 2 ≤ n) {c₁ c₂ d₁ d₂ : ℕ}
    (hc : c₁ ≠ c₂) (hc₁ : c₁ ≤ r + 1) (hc₂ : c₂ ≤ r + 1)
    (hd : d₁ ≠ d₂) (hd₁ : d₁ ≤ r + 1) (hd₂ : d₂ ≤ r + 1)
    {φ₁ φ₂ : ℕ → ℕ} (h₁ : NatIdemCond r c₁ c₂ φ₁)
    (h₂ : NatIdemCond r d₁ d₂ φ₂)
    (hiff : ∀ x ≤ r + 1, ∀ y ≤ r + 1, φ₁ x = φ₁ y ↔ φ₂ x = φ₂ y) :
    (mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ φ₁ h₁).kerSetoid =
      (mkNatIdem hrn d₁ d₂ hd hd₁ hd₂ φ₂ h₂).kerSetoid := by
  ext x y
  rw [TransRankIdem.kerSetoid_rel, TransRankIdem.kerSetoid_rel, Fin.ext_iff, Fin.ext_iff,
    mkNatIdem_val, mkNatIdem_val, mkNatIdem_val, mkNatIdem_val]
  split_ifs with hx hy hy
  · exact hiff x.1 hx y.1 hy
  · exact hiff x.1 hx (r + 1) le_rfl
  · exact hiff (r + 1) le_rfl y.1 hy
  · exact hiff (r + 1) le_rfl (r + 1) le_rfl

private lemma isSingularSquare_mkNatIdem {n r : ℕ} (hrn : r + 2 ≤ n)
    (c₁ c₂ d₁ d₂ : ℕ) (hc : c₁ ≠ c₂) (hc₁ : c₁ ≤ r + 1) (hc₂ : c₂ ≤ r + 1)
    (hd : d₁ ≠ d₂) (hd₁ : d₁ ≤ r + 1) (hd₂ : d₂ ≤ r + 1)
    {eφ fφ gφ hφ : ℕ → ℕ} (he : NatIdemCond r c₁ c₂ eφ)
    (hf : NatIdemCond r d₁ d₂ fφ) (hg : NatIdemCond r c₁ c₂ gφ)
    (hh : NatIdemCond r d₁ d₂ hφ)
    (a b : ℕ) (ha : a ≤ r + 1) (hb : b ≤ r + 1) (hab : a ≠ b)
    (he_ker : ∀ x ≤ r + 1, ∀ y ≤ r + 1, eφ x = eφ y ↔ fφ x = fφ y)
    (hg_ker : ∀ x ≤ r + 1, ∀ y ≤ r + 1, gφ x = gφ y ↔ hφ x = hφ y)
    (heab : eφ b = eφ a) (hgab : gφ b = gφ a)
    (hf_eq : ∀ x ≤ r + 1, fφ x = if eφ x = a then b else eφ x)
    (hh_eq : ∀ x ≤ r + 1, hφ x = if gφ x = a then b else gφ x) :
    IsSingularSquare
      (mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ eφ he).val
      (mkNatIdem hrn d₁ d₂ hd hd₁ hd₂ fφ hf).val
      (mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ gφ hg).val
      (mkNatIdem hrn d₁ d₂ hd hd₁ hd₂ hφ hh).val := by
  have haux : ∀ {uφ vφ : ℕ → ℕ} (hu : NatIdemCond r c₁ c₂ uφ)
      (hv : NatIdemCond r d₁ d₂ vφ)
      (huv : ∀ x ≤ r + 1, vφ x = if uφ x = a then b else uφ x) (x : Fin n),
      (mkNatIdem hrn d₁ d₂ hd hd₁ hd₂ vφ hv).val.unop x =
        if (mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ uφ hu).val.unop x = ⟨a, by omega⟩
        then ⟨b, by omega⟩
        else (mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ uφ hu).val.unop x := by
    intro uφ vφ hu hv huv x
    refine Fin.ext ?_
    simp only [apply_ite Fin.val, mkNatIdem_val, Fin.ext_iff]
    split_ifs with h1 h2 h2
    · exact (huv x.1 h1).trans (ite_eq_left_iff.mpr fun h ↦ absurd h2 h)
    · exact (huv x.1 h1).trans (ite_eq_right_iff.mpr fun h ↦ absurd h h2)
    · exact (huv (r + 1) le_rfl).trans (ite_eq_left_iff.mpr fun h ↦ absurd h2 h)
    · exact (huv (r + 1) le_rfl).trans (ite_eq_right_iff.mpr fun h ↦ absurd h h2)
  refine isSingularSquare_lr_pointShift (a := ⟨a, by omega⟩) (b := ⟨b, by omega⟩)
    (fun h ↦ hab (congrArg Fin.val h))
    (mkNatIdem_ker_eq hrn hc hc₁ hc₂ hd hd₁ hd₂ he hf he_ker)
    (mkNatIdem_ker_eq hrn hc hc₁ hc₂ hd hd₁ hd₂ hg hh hg_ker)
    (by rw [mkNatIdem_imgFinset, mkNatIdem_imgFinset])
    (by rw [mkNatIdem_imgFinset, mkNatIdem_imgFinset])
    (Fin.ext (by
      rw [mkNatIdem_val, mkNatIdem_val, ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
      exact heab))
    (Fin.ext (by
      rw [mkNatIdem_val, mkNatIdem_val, ite_eq_left_iff.mpr (fun h ↦ absurd hb h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
      exact hgab))
    (haux he hf hf_eq) (haux hg hh hh_eq)

private lemma mkNatIdem_omitTwoEmb {n r : ℕ} (hrn : r + 2 ≤ n) (c₁ c₂ d₁ d₂ : ℕ)
    (hc : c₁ ≠ c₂) (hc₁ : c₁ ≤ r + 1) (hc₂ : c₂ ≤ r + 1) {φ : ℕ → ℕ}
    (hφ : NatIdemCond r c₁ c₂ φ) (k : Fin r) :
    ((mkNatIdem hrn c₁ c₂ hc hc₁ hc₂ φ hφ).val.unop (omitTwoEmb hrn d₁ d₂ k)).1 =
      φ (omitTwoVal d₁ d₂ k.1) :=
  (mkNatIdem_val hrn hc hc₁ hc₂ hφ _).trans
    (ite_eq_left_iff.mpr fun h ↦ absurd (omitTwoVal_lt k.isLt) h)

private lemma tlexOf_mkNatIdem_one {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (c₁ c₂ d₁ d₂ : ℕ) {φ : ℕ → ℕ} (hφ : NatIdemCond r c₁ c₂ φ)
    (hc : c₁ < c₂) (hc₂ : c₂ ≤ r + 1) (hd : d₁ < d₂) (hd₂ : d₂ ≤ r + 1)
    (hφ_min : ∀ d ≤ r + 1, d ≠ d₁ → d ≠ d₂ →
      ∀ y ≤ r + 1, φ y = φ d → d ≤ y)
    (hmap : ∀ k < r, φ (omitTwoVal d₁ d₂ k) = omitTwoVal c₁ c₂ k) :
    tlexOf hr (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ) = 1 := by
  have hmin := mkNatIdem_minFinset hrn (ne_of_lt hc) (by omega) hc₂ (ne_of_lt hd) (by omega) hd₂
    hφ hφ_min
  exact tlexOf_eq_one_of_transLabel_eq_one hr
    (mkNatIdem_transLabel hrn hd hc hmin (mkNatIdem_imgFinset ..) 1 fun k ↦
      (mkNatIdem_omitTwoEmb hrn c₁ c₂ d₁ d₂ (ne_of_lt hc) (by omega) hc₂ hφ k).trans
        (hmap k.1 k.isLt))

private lemma tlexOf_mkNatIdem_coxeter {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (c₁ c₂ d₁ d₂ x : ℕ) {φ : ℕ → ℕ} (hφ : NatIdemCond r c₁ c₂ φ)
    (hc : c₁ < c₂) (hc₂ : c₂ ≤ r + 1) (hd : d₁ < d₂) (hd₂ : d₂ ≤ r + 1)
    (hφ_min : ∀ d ≤ r + 1, d ≠ d₁ → d ≠ d₂ →
      ∀ y ≤ r + 1, φ y = φ d → d ≤ y)
    (hx : x ≤ r + 1) (hxd : x = d₁ ∨ x = d₂) (hxc : x = c₁ ∨ x = c₂)
    (hdisj : ∀ y, (y = d₁ ∨ y = d₂) → (y = c₁ ∨ y = c₂) → y = x)
    (i : Fin (r - 1))
    (hmap : ∀ k < r, φ (omitTwoVal d₁ d₂ k) = omitTwoVal c₁ c₂
      (if k = i.1 then i.1 + 1 else if k = i.1 + 1 then i.1 else k)) :
    tlexOf hr (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ) =
      tlexOf hr (coxeterIdem (by omega : r + 1 ≤ n) i) := by
  have hmin := mkNatIdem_minFinset hrn (ne_of_lt hc) (by omega) hc₂ (ne_of_lt hd) (by omega) hd₂
    hφ hφ_min
  have hcard : ((mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ).minFinset ∪
      (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ).imgFinset).card = r + 1 := by
    rw [hmin, mkNatIdem_imgFinset]; exact card_union_omitTwoSet hrn hx hxd hxc hdisj
  have hlab : transLabel (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ) =
      TauCeti.BraidGroup.transposition i := by
    refine mkNatIdem_transLabel hrn hd hc hmin (mkNatIdem_imgFinset ..) _ fun k ↦ ?_
    rw [mkNatIdem_omitTwoEmb, hmap k.1 k.isLt, TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.swap_apply_def]
    simp only [apply_ite Fin.val, Fin.ext_iff,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
  exact tlexOf_eq_cycleIdem hr (by omega) _ hcard
    (hlab.trans (cyclePerm_succ_eq_transposition i).symm)

private lemma tlexOf_mkNatIdem_cycle {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (c₁ c₂ d₁ d₂ x : ℕ) {φ : ℕ → ℕ} (hφ : NatIdemCond r c₁ c₂ φ)
    (hc : c₁ < c₂) (hc₂ : c₂ ≤ r + 1) (hd : d₁ < d₂) (hd₂ : d₂ ≤ r + 1)
    (hφ_min : ∀ d ≤ r + 1, d ≠ d₁ → d ≠ d₂ →
      ∀ y ≤ r + 1, φ y = φ d → d ≤ y)
    (hx : x ≤ r + 1) (hxd : x = d₁ ∨ x = d₂) (hxc : x = c₁ ∨ x = c₂)
    (hdisj : ∀ y, (y = d₁ ∨ y = d₂) → (y = c₁ ∨ y = c₂) → y = x)
    (a j : Fin r) (haj : a < j)
    (hmap : ∀ k < r, φ (omitTwoVal d₁ d₂ k) = omitTwoVal c₁ c₂
      (if k = a.1 then j.1 else if a.1 < k ∧ k ≤ j.1 then k - 1 else k)) :
    tlexOf hr (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ) =
      tlexOf hr (cycleIdem (by omega : r + 1 ≤ n) a j haj) := by
  have hmin := mkNatIdem_minFinset hrn (ne_of_lt hc) (by omega) hc₂ (ne_of_lt hd) (by omega) hd₂
    hφ hφ_min
  have hcard : ((mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ).minFinset ∪
      (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ).imgFinset).card = r + 1 := by
    rw [hmin, mkNatIdem_imgFinset]; exact card_union_omitTwoSet hrn hx hxd hxc hdisj
  have hlab : transLabel (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ) =
      cyclePerm a j haj := by
    refine mkNatIdem_transLabel hrn hd hc hmin (mkNatIdem_imgFinset ..) _ fun k ↦ ?_
    rw [mkNatIdem_omitTwoEmb, hmap k.1 k.isLt, cyclePerm_apply]
    simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def]; split_ifs <;> rfl
  exact tlexOf_eq_cycleIdem hr (by omega) _ hcard hlab

private lemma tlexOf_mkNatIdem_lrShift_coxeter {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (c₁ c₂ d₁ d₂ c₁' c₂' x a_pt b_pt : ℕ) {φ : ℕ → ℕ}
    (hφ : NatIdemCond r c₁ c₂ φ)
    (hc : c₁ < c₂) (hc₂ : c₂ ≤ r + 1) (hd : d₁ < d₂) (hd₂ : d₂ ≤ r + 1)
    (hφ_min : ∀ d ≤ r + 1, d ≠ d₁ → d ≠ d₂ →
      ∀ y ≤ r + 1, φ y = φ d → d ≤ y)
    (ha_le : a_pt ≤ r + 1) (ha_ne1 : a_pt ≠ c₁) (ha_ne2 : a_pt ≠ c₂)
    (hb_omit : b_pt = c₁ ∨ b_pt = c₂) (hb_le : b_pt ≤ r + 1)
    (hba : b_pt < a_pt) (hφb : φ b_pt = a_pt)
    (hgap : ∀ z ≤ r + 1, z ≠ c₁ → z ≠ c₂ → b_pt ≤ z → a_pt ≤ z)
    (himg' : ∀ z ≤ r + 1,
      (z = b_pt ∨ (z ≠ a_pt ∧ z ≠ c₁ ∧ z ≠ c₂)) ↔ (z ≠ c₁' ∧ z ≠ c₂'))
    (hx : x ≤ r + 1) (hxd : x = d₁ ∨ x = d₂) (hxc' : x = c₁' ∨ x = c₂')
    (hdisj : ∀ y, (y = d₁ ∨ y = d₂) → (y = c₁' ∨ y = c₂') → y = x)
    (i : Fin (r - 1))
    (hmap : ∀ k < r, φ (omitTwoVal d₁ d₂ k) = omitTwoVal c₁ c₂
      (if k = i.1 then i.1 + 1 else if k = i.1 + 1 then i.1 else k)) :
    tlexOf hr (mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ) =
      tlexOf hr (coxeterIdem (by omega : r + 1 ≤ n) i) := by
  let e := mkNatIdem hrn c₁ c₂ (ne_of_lt hc) (by omega) hc₂ φ hφ
  have hmin := mkNatIdem_minFinset hrn (ne_of_lt hc) (by omega) hc₂ (ne_of_lt hd) (by omega) hd₂
    hφ hφ_min
  have hlab : transLabel e = TauCeti.BraidGroup.transposition i := by
    refine mkNatIdem_transLabel hrn hd hc hmin (mkNatIdem_imgFinset ..) _ fun k ↦ ?_
    rw [mkNatIdem_omitTwoEmb, hmap k.1 k.isLt, TauCeti.BraidGroup.transposition_eq_swap,
      Equiv.swap_apply_def]
    simp only [apply_ite Fin.val, Fin.ext_iff,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
  let aFin : Fin n := ⟨a_pt, by omega⟩
  let bFin : Fin n := ⟨b_pt, by omega⟩
  obtain ⟨e', _, he'_ker, he'_img, he'_lab, he'_tlex⟩ := exists_lr_convex_shift hr e
    (a := aFin) (b := bFin)
    (by rw [mkNatIdem_imgFinset, mem_omitTwoSet_iff]; exact ⟨ha_le, ha_ne1, ha_ne2⟩)
    (by rw [mkNatIdem_imgFinset, mem_omitTwoSet_iff]; rcases hb_omit with h | h <;> simp [bFin, h])
    (Fin.mk_lt_mk.mpr hba)
    (Fin.ext (by
      rw [mkNatIdem_val, ite_eq_left_iff.mpr (fun hc' ↦
        absurd (show bFin.1 ≤ r + 1 by dsimp only [bFin]; exact hb_le) hc')]
      exact hφb))
    (fun z hz hbz ↦ by
      rw [mkNatIdem_imgFinset, mem_omitTwoSet_iff] at hz
      exact Fin.le_def.mpr (hgap z.1 hz.1 hz.2.1 hz.2.2 hbz))
  have he'_min : e'.minFinset = omitTwoSet n r d₁ d₂ :=
    (minFinset_eq_of_greenR (greenR_of_ker_eq he'_ker)).trans hmin
  have he'_img_eq : e'.imgFinset = omitTwoSet n r c₁' c₂' := by
    rw [he'_img, mkNatIdem_imgFinset]; ext z
    simp only [Finset.mem_insert, Finset.mem_erase, mem_omitTwoSet_iff, Fin.ext_iff]
    dsimp [aFin, bFin]
    refine ⟨?_, fun ⟨hz, h'⟩ ↦ ?_⟩
    · rintro (rfl | ⟨hne, hz, hc1, hc2⟩)
      · exact ⟨hb_le, (himg' _ hb_le).mp (Or.inl rfl)⟩
      · exact ⟨hz, (himg' z.1 hz).mp (Or.inr ⟨fun h ↦ hne (Fin.ext h), hc1, hc2⟩)⟩
    · rcases (himg' z.1 hz).mpr h' with hz_eq | ⟨hne, hc1, hc2⟩
      · exact Or.inl hz_eq
      · exact Or.inr ⟨fun h ↦ hne (congrArg Fin.val h), hz, hc1, hc2⟩
  have hcard : (e'.minFinset ∪ e'.imgFinset).card = r + 1 := by
    rw [he'_min, he'_img_eq]; exact card_union_omitTwoSet hrn hx hxd hxc' hdisj
  have hxy : (⟨i.1, by have := i.isLt; omega⟩ : Fin r) <
      ⟨i.1 + 1, by have := i.isLt; omega⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
  have ht := tlexOf_eq_cycleIdem hr (by omega : r + 1 ≤ n) hxy
    hcard ((he'_lab.trans hlab).trans (cyclePerm_succ_eq_transposition i).symm)
  change tlexOf hr e = tlexOf hr (coxeterIdem (by omega : r + 1 ≤ n) i)
  exact he'_tlex.trans ht

end InitIdem

/-! ### 2. Coxeter Relations in `TLexGroup` -/

section CoxeterRelations

private lemma cycleIdem_succ_eq_coxeterIdem {n r : ℕ} (hrn : r + 1 ≤ n) (i : Fin (r - 1))
    {x y : Fin r} (hxy : x < y) (hx : x.1 = i.1) (hy : y.1 = i.1 + 1) :
    cycleIdem hrn x y hxy = coxeterIdem hrn i := by
  revert hxy
  rcases x with ⟨xv, hxlt⟩; rcases y with ⟨yv, hylt⟩
  dsimp only at hx hy; subst hx hy; intro hxy; rfl

/-- Coxeter involution relation `s_i * s_i = 1` in `TLexGroup n r hr` for `r + 2 ≤ n`. -/
theorem tlexOf_coxeterIdem_sq {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (i : Fin (r - 1)) :
    tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) i) *
      tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) i) = 1 := by
  let hrn1 : r + 1 ≤ n := Nat.le_of_succ_le hrn
  have hir : i.1 < r - 1 := i.isLt
  let eφ : ℕ → ℕ := fun x ↦ if x = i.1 ∨ x = i.1 + 1 then i.1 + 3 else x
  let fφ : ℕ → ℕ := fun x ↦ if x = i.1 ∨ x = i.1 + 3 then i.1 + 1 else x
  let gφ : ℕ → ℕ := fun x ↦ if x = i.1 then i.1 + 2 else if x = i.1 + 1 then i.1 + 3 else x
  let hφ : ℕ → ℕ := fun x ↦ if x = i.1 then i.1 + 2 else if x = i.1 + 3 then i.1 + 1 else x
  have he : NatIdemCond r i.1 (i.1 + 1) eφ := fun x hx ↦ by dsimp [eφ]; split_ifs <;> omega
  have hf : NatIdemCond r i.1 (i.1 + 3) fφ := fun x hx ↦ by dsimp [fφ]; split_ifs <;> omega
  have hg : NatIdemCond r i.1 (i.1 + 1) gφ := fun x hx ↦ by dsimp [gφ]; split_ifs <;> omega
  have hh : NatIdemCond r i.1 (i.1 + 3) hφ := fun x hx ↦ by dsimp [hφ]; split_ifs <;> omega
  have hsq := isSingularSquare_mkNatIdem hrn i.1 (i.1 + 1) i.1 (i.1 + 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he hf hg hh
    (i.1 + 3) (i.1 + 1) (by omega) (by omega) (by omega)
    (fun x _ y _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ y _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
    (by dsimp [eφ]; simp) (by dsimp [gφ]; simp)
    (fun x _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
  have hf_eq := tlexOf_mkNatIdem_one hr hrn i.1 (i.1 + 3) (i.1 + 1) (i.1 + 3) hf
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [fφ] at hy; split_ifs at hy <;> omega)
    (fun k hk ↦ by dsimp [fφ, omitTwoVal]; split_ifs <;> omega)
  have hg_eq := tlexOf_mkNatIdem_one hr hrn i.1 (i.1 + 1) (i.1 + 2) (i.1 + 3) hg
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [gφ] at hy; split_ifs at hy <;> omega)
    (fun k hk ↦ by dsimp [gφ, omitTwoVal]; split_ifs <;> omega)
  have he_eq := tlexOf_mkNatIdem_coxeter hr hrn i.1 (i.1 + 1) (i.1 + 1) (i.1 + 3) (i.1 + 1) he
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [eφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inl rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) i
    (fun k hk ↦ by dsimp [eφ, omitTwoVal]; split_ifs <;> omega)
  have hh_eq := tlexOf_mkNatIdem_coxeter hr hrn i.1 (i.1 + 3) (i.1 + 2) (i.1 + 3) (i.1 + 3) hh
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [hφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inr rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) i
    (fun k hk ↦ by dsimp [hφ, omitTwoVal]; split_ifs <;> omega)
  have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
  rw [hf_eq, hg_eq, he_eq, hh_eq, mul_one, inv_one, one_mul] at hrel
  simpa [mul_inv_cancel] using (congrArg (fun x ↦ tlexOf hr (coxeterIdem hrn1 i) * x) hrel).symm

private def commTarget {n r : ℕ} (hrn : r + 2 ≤ n) (i j : Fin (r - 1))
    (hij : i.1 + 2 ≤ j.1) : TransRankIdem n r :=
  let a := i.1; let b := j.1 + 1
  have hir := i.isLt; have hjr := j.isLt
  mkNatIdem hrn a b (by omega) (by omega) (by omega)
    (fun x ↦ if x = a then a + 2 else if x = b then b + 2 else x)
    fun x hx ↦ by dsimp only; split_ifs <;> omega

private lemma tlexOf_coxeterIdem_comm_sq1 {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {i j : Fin (r - 1)} (hij : i.1 + 2 ≤ j.1) :
    let hrn1 : r + 1 ≤ n := by omega
    tlexOf hr (coxeterIdem hrn1 j) * tlexOf hr (coxeterIdem hrn1 i) =
      tlexOf hr (commTarget hrn i j hij) := by
  intro hrn1
  have hir := i.isLt; have hjr := j.isLt
  let a := i.1; let b := j.1 + 1
  let hφ : ℕ → ℕ := fun x ↦ if x = a then a + 2 else if x = b then b + 2 else x
  let gφ : ℕ → ℕ := fun x ↦ if x = a + 2 then a else if x = b then b + 2 else x
  let eφ : ℕ → ℕ := fun x ↦ if x = a + 2 then a else if x = b then b + 1 else x
  let fφ : ℕ → ℕ := fun x ↦ if x = a ∨ x = a + 2 then a + 2 else if x = b then b + 1 else x
  have hh : NatIdemCond r a b hφ := fun x hx ↦ by dsimp [hφ]; split_ifs <;> omega
  have hg : NatIdemCond r (a + 2) b gφ := fun x hx ↦ by dsimp [gφ]; split_ifs <;> omega
  have he : NatIdemCond r (a + 2) b eφ := fun x hx ↦ by dsimp [eφ]; split_ifs <;> omega
  have hf : NatIdemCond r a b fφ := fun x hx ↦ by dsimp [fφ]; split_ifs <;> omega
  have hsq := isSingularSquare_mkNatIdem hrn (a + 2) b a b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he hf hg hh
    a (a + 2) (by omega) (by omega) (by omega)
    (fun x _ y _ ↦ by
      dsimp only [eφ, fφ]; by_cases hx1 : x = a <;> by_cases hy1 : y = a <;> split_ifs <;> omega)
    (fun x _ y _ ↦ by
      dsimp only [gφ, hφ]; by_cases hx1 : x = a <;> by_cases hy1 : y = a <;> split_ifs <;> omega)
    (by dsimp [eφ]; split_ifs <;> omega) (by dsimp [gφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
  have he_eq := tlexOf_mkNatIdem_one hr hrn (a + 2) b (a + 2) (b + 1) he
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [eφ] at hy; split_ifs at hy <;> omega)
    (fun k hk ↦ by
      rcases lt_trichotomy k j.1 with hk1 | rfl | hk1
      · by_cases hk2 : k < a + 2
        · rw [otvLt (a + 2) (b + 1) hk2, otvLt (a + 2) b hk2]; dsimp [eφ]; split_ifs <;> omega
        · rw [otvMid (a + 2) (b + 1) (by omega) (by omega), otvMid (a + 2) b (by omega) (by omega)]
          dsimp [eφ]; split_ifs <;> omega
      · rw [otvMid (a + 2) (b + 1) (by omega) (by omega), otvGe (a + 2) b (by omega) (by omega)]
        dsimp [eφ]; split_ifs <;> omega
      · rw [otvGe (a + 2) (b + 1) (by omega) (by omega), otvGe (a + 2) b (by omega) (by omega)]
        dsimp [eφ]; split_ifs <;> omega)
  have hf_eq := tlexOf_mkNatIdem_lrShift_coxeter hr hrn a b (a + 2) (b + 1) a (b + 1)
    (b + 1) (b + 1) b hf (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [fφ] at hy; split_ifs at hy <;> omega)
    (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (by omega)
    (by dsimp [fφ]; split_ifs <;> omega) (fun z _ h1 h2 hz ↦ by omega) (fun z _ ↦ by omega)
    (by omega) (Or.inr rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) i
    (fun k hk ↦ by
      rcases lt_trichotomy k a with hk1 | rfl | hk1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          otvLt (a + 2) (b + 1) (by omega), otvLt a b hk1]; dsimp [fφ]; split_ifs <;> omega
      · rw [ite_eq_left rfl, otvLt (a + 2) (b + 1) (by omega), otvMid a b (by omega) (by omega)]
        dsimp [fφ]; split_ifs <;> omega
      · by_cases hk2 : k = a + 1
        · subst hk2; rw [ite_eq_right (by omega), ite_eq_left rfl,
            otvLt (a + 2) (b + 1) (by omega), otvMid a b le_rfl (by omega)]
          dsimp [fφ]; split_ifs <;> omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rcases lt_trichotomy k j.1 with hk3 | rfl | hk3
          · rw [otvMid (a + 2) (b + 1) (by omega) (by omega), otvMid a b (by omega) (by omega)]
            dsimp [fφ]; split_ifs <;> omega
          · rw [otvMid (a + 2) (b + 1) (by omega) (by omega), otvGe a b (by omega) (by omega)]
            dsimp [fφ]; split_ifs <;> omega
          · rw [otvGe (a + 2) (b + 1) (by omega) (by omega), otvGe a b (by omega) (by omega)]
            dsimp [fφ]; split_ifs <;> omega)
  have hg_eq := tlexOf_mkNatIdem_coxeter hr hrn (a + 2) b (a + 2) (b + 2) (a + 2) hg
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [gφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inl rfl) (Or.inl rfl) (fun y hy1 hy2 ↦ by omega) j
    (fun k hk ↦ by
      rcases lt_trichotomy k j.1 with hk1 | rfl | hk1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases hk2 : k < a + 2
        · rw [otvLt (a + 2) (b + 2) hk2, otvLt (a + 2) b hk2]; dsimp [gφ]; split_ifs <;> omega
        · rw [otvMid (a + 2) (b + 2) (by omega) (by omega), otvMid (a + 2) b (by omega) (by omega)]
          dsimp [gφ]; split_ifs <;> omega
      · rw [ite_eq_left rfl,
          otvMid (a + 2) (b + 2) (by omega) (by omega), otvGe (a + 2) b (by omega) (by omega)]
        dsimp [gφ]; split_ifs <;> omega
      · by_cases hk2 : k = j.1 + 1
        · subst hk2; rw [ite_eq_right (by omega), ite_eq_left rfl,
            otvMid (a + 2) (b + 2) (by omega) (by omega), otvGe (a + 2) b (by omega) (by omega)]
          dsimp [gφ]; split_ifs <;> omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            otvGe (a + 2) (b + 2) (by omega) (by omega), otvGe (a + 2) b (by omega) (by omega)]
          dsimp [gφ]; split_ifs <;> omega)
  have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
  have hcomm : mkNatIdem hrn a b (by omega) (by omega) (by omega) hφ hh =
      commTarget hrn i j hij :=
    TransRankIdem.ext (MulOpposite.unop_injective (funext fun x ↦ Fin.ext (by
      simp only [commTarget, mkNatIdem_val]; rfl)))
  rw [he_eq, hf_eq, hg_eq, hcomm, inv_one, one_mul] at hrel
  exact (congrArg (fun x ↦ tlexOf hr (coxeterIdem hrn1 j) * x) hrel).trans
    (mul_inv_cancel_left _ _)

private lemma tlexOf_coxeterIdem_comm_sq2 {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {i j : Fin (r - 1)} (hij : i.1 + 2 ≤ j.1) :
    let hrn1 : r + 1 ≤ n := by omega
    tlexOf hr (coxeterIdem hrn1 i) * tlexOf hr (coxeterIdem hrn1 j) =
      tlexOf hr (commTarget hrn i j hij) := by
  intro hrn1
  have hir := i.isLt; have hjr := j.isLt
  let a := i.1; let b := j.1 + 1
  let hφ : ℕ → ℕ := fun x ↦ if x = a then a + 2 else if x = b then b + 2 else x
  let gφ : ℕ → ℕ := fun x ↦ if x = a then a + 2 else if x = b + 2 then b else x
  let eφ : ℕ → ℕ := fun x ↦ if x = a then a + 1 else if x = b + 2 then b else x
  let fφ : ℕ → ℕ := fun x ↦ if x = a then a + 1 else if x = b ∨ x = b + 2 then b + 2 else x
  have hh : NatIdemCond r a b hφ := fun x hx ↦ by dsimp [hφ]; split_ifs <;> omega
  have hg : NatIdemCond r a (b + 2) gφ := fun x hx ↦ by dsimp [gφ]; split_ifs <;> omega
  have he : NatIdemCond r a (b + 2) eφ := fun x hx ↦ by dsimp [eφ]; split_ifs <;> omega
  have hf : NatIdemCond r a b fφ := fun x hx ↦ by dsimp [fφ]; split_ifs <;> omega
  have hsq := isSingularSquare_mkNatIdem hrn a (b + 2) a b
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he hf hg hh
    b (b + 2) (by omega) (by omega) (by omega)
    (fun x _ y _ ↦ by
      dsimp only [eφ, fφ]; by_cases hx1 : x = a <;> by_cases hy1 : y = a <;> split_ifs <;> omega)
    (fun x _ y _ ↦ by
      dsimp only [gφ, hφ]; by_cases hx1 : x = a <;> by_cases hy1 : y = a <;> split_ifs <;> omega)
    (by dsimp [eφ]; split_ifs <;> omega) (by dsimp [gφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
  have he_eq := tlexOf_mkNatIdem_one hr hrn a (b + 2) (a + 1) (b + 2) he
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [eφ] at hy; split_ifs at hy <;> omega)
    (fun k hk ↦ by
      rcases lt_trichotomy k a with hk1 | rfl | hk1
      · rw [otvLt (a + 1) (b + 2) (by omega), otvLt a (b + 2) hk1]; dsimp [eφ]; split_ifs <;> omega
      · rw [otvLt (a + 1) (b + 2) (by omega), otvMid a (b + 2) le_rfl (by omega)]
        dsimp [eφ]; split_ifs <;> omega
      · by_cases hk2 : k + 1 < b + 2
        · rw [otvMid (a + 1) (b + 2) (by omega) hk2, otvMid a (b + 2) (by omega) hk2]
          dsimp [eφ]; split_ifs <;> omega
        · rw [otvGe (a + 1) (b + 2) (by omega) (by omega), otvGe a (b + 2) (by omega) (by omega)]
          dsimp [eφ]; split_ifs <;> omega)
  have hf_eq := tlexOf_mkNatIdem_lrShift_coxeter hr hrn a b (a + 1) (b + 2) (a + 1) b
    (a + 1) (a + 1) a hf (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [fφ] at hy; split_ifs at hy <;> omega)
    (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) (by omega)
    (by dsimp [fφ]; split_ifs <;> omega) (fun z _ h1 h2 hz ↦ by omega) (fun z _ ↦ by omega)
    (by omega) (Or.inl rfl) (Or.inl rfl) (fun y hy1 hy2 ↦ by omega) j
    (fun k hk ↦ by
      rcases lt_trichotomy k a with hk1 | rfl | hk1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          otvLt (a + 1) (b + 2) (by omega), otvLt a b hk1]; dsimp [fφ]; split_ifs <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          otvLt (a + 1) (b + 2) (by omega), otvMid a b le_rfl (by omega)]
        dsimp [fφ]; split_ifs <;> omega
      · rcases lt_trichotomy k j.1 with hk2 | rfl | hk2
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            otvMid (a + 1) (b + 2) (by omega) (by omega), otvMid a b (by omega) (by omega)]
          dsimp [fφ]; split_ifs <;> omega
        · rw [ite_eq_left rfl,
            otvMid (a + 1) (b + 2) (by omega) (by omega), otvGe a b (by omega) (by omega)]
          dsimp [fφ]; split_ifs <;> omega
        · by_cases hk3 : k = j.1 + 1
          · subst hk3; rw [ite_eq_right (by omega), ite_eq_left rfl,
              otvMid (a + 1) (b + 2) (by omega) (by omega), otvGe a b (by omega) (by omega)]
            dsimp [fφ]; split_ifs <;> omega
          · rw [ite_eq_right (by omega), ite_eq_right (by omega),
              otvGe (a + 1) (b + 2) (by omega) (by omega), otvGe a b (by omega) (by omega)]
            dsimp [fφ]; split_ifs <;> omega)
  have hg_eq := tlexOf_mkNatIdem_coxeter hr hrn a (b + 2) (a + 2) (b + 2) (b + 2) hg
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [gφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inr rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) i
    (fun k hk ↦ by
      rcases lt_trichotomy k a with hk1 | rfl | hk1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          otvLt (a + 2) (b + 2) (by omega), otvLt a (b + 2) hk1]; dsimp [gφ]; split_ifs <;> omega
      · rw [ite_eq_left rfl,
          otvLt (a + 2) (b + 2) (by omega), otvMid a (b + 2) (by omega) (by omega)]
        dsimp [gφ]; split_ifs <;> omega
      · by_cases hk2 : k = a + 1
        · subst hk2; rw [ite_eq_right (by omega), ite_eq_left rfl,
            otvLt (a + 2) (b + 2) (by omega), otvMid a (b + 2) le_rfl (by omega)]
          dsimp [gφ]; split_ifs <;> omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases hk3 : k + 1 < b + 2
          · rw [otvMid (a + 2) (b + 2) (by omega) hk3, otvMid a (b + 2) (by omega) hk3]
            dsimp [gφ]; split_ifs <;> omega
          · rw [otvGe (a + 2) (b + 2) (by omega) (by omega), otvGe a (b + 2) (by omega) (by omega)]
            dsimp [gφ]; split_ifs <;> omega)
  have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
  have hcomm : mkNatIdem hrn a b (by omega) (by omega) (by omega) hφ hh =
      commTarget hrn i j hij :=
    TransRankIdem.ext (MulOpposite.unop_injective (funext fun x ↦ Fin.ext (by
      simp only [commTarget, mkNatIdem_val]; rfl)))
  rw [he_eq, hf_eq, hg_eq, hcomm, inv_one, one_mul] at hrel
  exact (congrArg (fun x ↦ tlexOf hr (coxeterIdem hrn1 i) * x) hrel).trans
    (mul_inv_cancel_left _ _)

/-- Distant Coxeter generators `s_i, s_j` (`i + 2 ≤ j`) commute in `TLexGroup n r hr`
for `r + 2 ≤ n`. -/
theorem tlexOf_coxeterIdem_comm {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {i j : Fin (r - 1)} (hij : i.1 + 2 ≤ j.1) :
    tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) i) *
      tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) j) =
    tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) j) *
      tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) i) :=
  (tlexOf_coxeterIdem_comm_sq2 hr hrn hij).trans (tlexOf_coxeterIdem_comm_sq1 hr hrn hij).symm

private lemma tlexOf_cycleIdem_step {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {a j : Fin r} (haj' : a.1 + 1 < j.1) :
    let hrn1 : r + 1 ≤ n := by omega
    let j' : Fin r := ⟨j.1 - 1, by omega⟩
    let j1 : Fin (r - 1) := ⟨j.1 - 1, by omega⟩
    tlexOf hr (cycleIdem hrn1 a j (Fin.mk_lt_mk.mpr (by omega))) =
      tlexOf hr (cycleIdem hrn1 a j' (Fin.mk_lt_mk.mpr (by omega))) *
        tlexOf hr (coxeterIdem hrn1 j1) := by
  intro hrn1 j' j1
  have har : a.1 < r := a.isLt
  have hjr : j.1 < r := j.isLt
  let eφ : ℕ → ℕ := fun x ↦ if x = a.1 ∨ x = j.1 + 2 then j.1 else x
  let fφ : ℕ → ℕ := fun x ↦ if x = a.1 ∨ x = j.1 ∨ x = j.1 + 2 then j.1 + 2 else x
  let gφ : ℕ → ℕ := fun x ↦ if x = a.1 then a.1 + 1 else if x = j.1 + 2 then j.1 else x
  let hφ : ℕ → ℕ := fun x ↦
    if x = a.1 then a.1 + 1 else if x = j.1 ∨ x = j.1 + 2 then j.1 + 2 else x
  have he : NatIdemCond r a.1 (j.1 + 2) eφ := fun x hx ↦ by dsimp [eφ]; split_ifs <;> omega
  have hf : NatIdemCond r a.1 j.1 fφ := fun x hx ↦ by dsimp [fφ]; split_ifs <;> omega
  have hg : NatIdemCond r a.1 (j.1 + 2) gφ := fun x hx ↦ by dsimp [gφ]; split_ifs <;> omega
  have hh : NatIdemCond r a.1 j.1 hφ := fun x hx ↦ by dsimp [hφ]; split_ifs <;> omega
  have hsq := isSingularSquare_mkNatIdem hrn a.1 (j.1 + 2) a.1 j.1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he hf hg hh
    j.1 (j.1 + 2) (by omega) (by omega) (by omega)
    (fun x _ y _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ y _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
    (by dsimp [eφ]; simp) (by dsimp [gφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
  have hg_eq := tlexOf_mkNatIdem_one hr hrn a.1 (j.1 + 2) (a.1 + 1) (j.1 + 2) hg
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [gφ] at hy; split_ifs at hy <;> omega)
    (fun k hk ↦ by dsimp [gφ, omitTwoVal]; split_ifs <;> omega)
  have he_eq := tlexOf_mkNatIdem_cycle hr hrn a.1 (j.1 + 2) j.1 (j.1 + 2) (j.1 + 2) he
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [eφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inr rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) a j'
    (Fin.mk_lt_mk.mpr (by omega))
    (fun k hk ↦ by dsimp [eφ, omitTwoVal, j']; split_ifs <;> omega)
  have hf_eq := tlexOf_mkNatIdem_cycle hr hrn a.1 j.1 j.1 (j.1 + 2) j.1 hf
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [fφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inl rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) a j
    (Fin.mk_lt_mk.mpr (by omega))
    (fun k hk ↦ by dsimp [fφ, omitTwoVal]; split_ifs <;> omega)
  have hh_eq := tlexOf_mkNatIdem_lrShift_coxeter hr hrn a.1 j.1 (a.1 + 1) (j.1 + 2) (a.1 + 1) j.1
    (a.1 + 1) (a.1 + 1) a.1 hh (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [hφ] at hy; split_ifs at hy <;> omega)
    (by omega) (by omega) (by omega) (Or.inl rfl) (by omega) (Nat.lt_succ_self a.1)
    (by dsimp [hφ]; split_ifs <;> omega)
    (fun z _ h1 h2 hz ↦ by omega) (fun z _ ↦ by omega)
    (by omega) (Or.inl rfl) (Or.inl rfl) (fun y hy1 hy2 ↦ by omega) j1
    (fun k hk ↦ by dsimp [hφ, omitTwoVal, j1]; split_ifs <;> omega)
  have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
  rw [hg_eq, he_eq, hf_eq, hh_eq, inv_one, one_mul] at hrel
  exact (mul_inv_cancel_left
    (tlexOf hr (cycleIdem hrn1 a j' (Fin.mk_lt_mk.mpr (by omega))))
    (tlexOf hr (cycleIdem hrn1 a j (Fin.mk_lt_mk.mpr (by omega))))).symm.trans
    (congrArg (fun x ↦ tlexOf hr (cycleIdem hrn1 a j' (Fin.mk_lt_mk.mpr (by omega))) * x) hrel)

private def braidMidIdem {n r : ℕ} (hrn : r + 2 ≤ n) {a : Fin (r - 1)} (ha : a.1 + 1 < r - 1) :
    TransRankIdem n r :=
  mkNatIdem hrn a.1 (a.1 + 1) (by omega) (by omega) (by omega)
    (fun x ↦ if x = a.1 then a.1 + 3 else if x = a.1 + 1 then a.1 + 4 else x)
    fun x hx ↦ by dsimp only; split_ifs <;> omega

private lemma tlexOf_braid_sq1 {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {a : Fin (r - 1)} (ha : a.1 + 1 < r - 1) :
    let hrn1 : r + 1 ≤ n := by omega
    let a₀ : Fin r := ⟨a.1, by omega⟩
    let a₂ : Fin r := ⟨a.1 + 2, by omega⟩
    let c := tlexOf hr (cycleIdem hrn1 a₀ a₂ (Fin.mk_lt_mk.mpr (by omega)))
    tlexOf hr (braidMidIdem hrn ha) = c * c := by
  intro hrn1 a₀ a₂ c
  have har : a.1 + 2 < r := by omega
  let eφ : ℕ → ℕ := fun x ↦ if x = a.1 then a.1 + 3 else if x = a.1 + 4 then a.1 + 1 else x
  let fφ : ℕ → ℕ := fun x ↦ if x = a.1 then a.1 + 3 else if x = a.1 + 1 then a.1 + 4 else x
  let gφ : ℕ → ℕ := fun x ↦ if x = a.1 ∨ x = a.1 + 4 then a.1 + 1 else x
  let hφ : ℕ → ℕ := fun x ↦ if x = a.1 ∨ x = a.1 + 1 ∨ x = a.1 + 4 then a.1 + 4 else x
  have he : NatIdemCond r a.1 (a.1 + 4) eφ := fun x hx ↦ by dsimp [eφ]; split_ifs <;> omega
  have hf : NatIdemCond r a.1 (a.1 + 1) fφ := fun x hx ↦ by dsimp [fφ]; split_ifs <;> omega
  have hg : NatIdemCond r a.1 (a.1 + 4) gφ := fun x hx ↦ by dsimp [gφ]; split_ifs <;> omega
  have hh : NatIdemCond r a.1 (a.1 + 1) hφ := fun x hx ↦ by dsimp [hφ]; split_ifs <;> omega
  have hsq := isSingularSquare_mkNatIdem hrn a.1 (a.1 + 4) a.1 (a.1 + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he hf hg hh
    (a.1 + 1) (a.1 + 4) (by omega) (by omega) (by omega)
    (fun x _ y _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ y _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
    (by dsimp [eφ]; split_ifs <;> omega) (by dsimp [gφ]; simp)
    (fun x _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
  have he_eq := tlexOf_mkNatIdem_cycle hr hrn a.1 (a.1 + 4) (a.1 + 3) (a.1 + 4) (a.1 + 4) he
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [eφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inr rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega)
    a₀ a₂ (Fin.mk_lt_mk.mpr (by omega))
    (fun k hk ↦ by dsimp [eφ, omitTwoVal, a₀, a₂]; split_ifs <;> omega)
  have hh_eq := tlexOf_mkNatIdem_cycle hr hrn a.1 (a.1 + 1) (a.1 + 1) (a.1 + 4) (a.1 + 1) hh
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [hφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inl rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega)
    a₀ a₂ (Fin.mk_lt_mk.mpr (by omega))
    (fun k hk ↦ by dsimp [hφ, omitTwoVal, a₀, a₂]; split_ifs <;> omega)
  have hg_eq := tlexOf_mkNatIdem_one hr hrn a.1 (a.1 + 4) (a.1 + 1) (a.1 + 4) hg
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [gφ] at hy; split_ifs at hy <;> omega)
    (fun k hk ↦ by dsimp [gφ, omitTwoVal]; split_ifs <;> omega)
  have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
  rw [hg_eq, he_eq, hh_eq, inv_one, one_mul] at hrel
  have hmid : mkNatIdem hrn a.1 (a.1 + 1) (by omega) (by omega) (by omega) fφ hf =
      braidMidIdem hrn ha := rfl
  rw [hmid] at hrel; exact inv_mul_eq_iff_eq_mul.mp hrel

private lemma tlexOf_braid_sq2 {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {a : Fin (r - 1)} (ha : a.1 + 1 < r - 1) :
    let hrn1 : r + 1 ≤ n := by omega
    tlexOf hr (braidMidIdem hrn ha) =
      tlexOf hr (coxeterIdem hrn1 ⟨a.1 + 1, ha⟩) * tlexOf hr (coxeterIdem hrn1 a) := by
  intro hrn1
  let eφ : ℕ → ℕ := fun x ↦ if x = a.1 + 3 then a.1 else if x = a.1 + 1 then a.1 + 4 else x
  let fφ : ℕ → ℕ := fun x ↦ if x = a.1 then a.1 + 3 else if x = a.1 + 1 then a.1 + 4 else x
  let gφ : ℕ → ℕ := fun x ↦ if x = a.1 + 1 then a.1 + 2 else if x = a.1 + 3 then a.1 else x
  let hφ : ℕ → ℕ := fun x ↦
    if x = a.1 ∨ x = a.1 + 3 then a.1 + 3 else if x = a.1 + 1 then a.1 + 2 else x
  have he : NatIdemCond r (a.1 + 1) (a.1 + 3) eφ := fun x hx ↦ by dsimp [eφ]; split_ifs <;> omega
  have hf : NatIdemCond r a.1 (a.1 + 1) fφ := fun x hx ↦ by dsimp [fφ]; split_ifs <;> omega
  have hg : NatIdemCond r (a.1 + 1) (a.1 + 3) gφ := fun x hx ↦ by dsimp [gφ]; split_ifs <;> omega
  have hh : NatIdemCond r a.1 (a.1 + 1) hφ := fun x hx ↦ by dsimp [hφ]; split_ifs <;> omega
  have hsq := isSingularSquare_mkNatIdem hrn (a.1 + 1) (a.1 + 3) a.1 (a.1 + 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) he hf hg hh
    a.1 (a.1 + 3) (by omega) (by omega) (by omega)
    (fun x _ y _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ y _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
    (by dsimp [eφ]; split_ifs <;> omega) (by dsimp [gφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [eφ, fφ]; split_ifs <;> omega)
    (fun x _ ↦ by dsimp [gφ, hφ]; split_ifs <;> omega)
  have he_eq := tlexOf_mkNatIdem_coxeter hr hrn (a.1 + 1) (a.1 + 3) (a.1 + 3) (a.1 + 4) (a.1 + 3) he
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [eφ] at hy; split_ifs at hy <;> omega)
    (by omega) (Or.inl rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) ⟨a.1 + 1, ha⟩
    (fun k hk ↦ by dsimp [eφ, omitTwoVal]; split_ifs <;> omega)
  have hg_eq := tlexOf_mkNatIdem_one hr hrn (a.1 + 1) (a.1 + 3) (a.1 + 2) (a.1 + 3) hg
    (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [gφ] at hy; split_ifs at hy <;> omega)
    (fun k hk ↦ by dsimp [gφ, omitTwoVal]; split_ifs <;> omega)
  have hh_eq := tlexOf_mkNatIdem_lrShift_coxeter hr hrn a.1 (a.1 + 1) (a.1 + 2) (a.1 + 3) a.1
    (a.1 + 2) (a.1 + 2) (a.1 + 2) (a.1 + 1) hh (by omega) (by omega) (by omega) (by omega)
    (fun d _ h1 h2 y _ hy ↦ by dsimp [hφ] at hy; split_ifs at hy <;> omega)
    (by omega) (by omega) (by omega) (Or.inr rfl) (by omega) (Nat.lt_succ_self (a.1 + 1))
    (by dsimp [hφ]; split_ifs <;> omega) (fun z _ h1 h2 hz ↦ by omega) (fun z _ ↦ by omega)
    (by omega) (Or.inl rfl) (Or.inr rfl) (fun y hy1 hy2 ↦ by omega) a
    (fun k hk ↦ by dsimp [hφ, omitTwoVal]; split_ifs <;> omega)
  have hrel := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
  rw [hg_eq, he_eq, hh_eq, inv_one, one_mul] at hrel
  have hmid : mkNatIdem hrn a.1 (a.1 + 1) (by omega) (by omega) (by omega) fφ hf =
      braidMidIdem hrn ha := rfl
  rw [hmid] at hrel; exact inv_mul_eq_iff_eq_mul.mp hrel

/-- Coxeter braid relation `(s_a * s_{a+1}) ^ 3 = 1` in `TLexGroup n r hr` for `r + 2 ≤ n`. -/
theorem tlexOf_coxeterIdem_braid {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {a : Fin (r - 1)} (ha : a.1 + 1 < r - 1) :
    (tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) a) *
      tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) ⟨a.1 + 1, ha⟩)) ^ 3 = 1 := by
  let hrn1 : r + 1 ≤ n := Nat.le_of_succ_le hrn
  let s₀ := tlexOf hr (coxeterIdem hrn1 a)
  let s₁ := tlexOf hr (coxeterIdem hrn1 ⟨a.1 + 1, ha⟩)
  change (s₀ * s₁) ^ 3 = 1
  let a₁ : Fin (r - 1) := ⟨a.1 + 1, ha⟩
  let a₀ : Fin r := ⟨a.1, by omega⟩
  let a₂ : Fin r := ⟨a.1 + 2, by omega⟩
  have hc3 : tlexOf hr (cycleIdem hrn1 a₀ a₂ (Fin.mk_lt_mk.mpr (by omega))) = s₀ * s₁ := by
    have hstep := tlexOf_cycleIdem_step hr hrn (a := a₀) (j := a₂) (by dsimp [a₀, a₂]; omega)
    have heq1 : (⟨a₂.1 - 1, by dsimp [a₂]; omega⟩ : Fin (r - 1)) = a₁ := Fin.ext rfl
    have hcyc := cycleIdem_succ_eq_coxeterIdem hrn1 a (x := a₀)
      (y := ⟨a₂.1 - 1, by dsimp [a₂]; omega⟩)
      (Fin.mk_lt_mk.mpr (by dsimp [a₀, a₂]; omega)) rfl rfl
    dsimp only at hstep; rw [hcyc, heq1] at hstep; exact hstep
  have hsq_eq : (s₀ * s₁) * (s₀ * s₁) = s₁ * s₀ := by
    calc (s₀ * s₁) * (s₀ * s₁)
        = tlexOf hr (braidMidIdem hrn ha) := by rw [tlexOf_braid_sq1 hr hrn ha, hc3]
      _ = s₁ * s₀ := tlexOf_braid_sq2 hr hrn ha
  have hs0_sq : s₀ * s₀ = 1 := tlexOf_coxeterIdem_sq hr hrn a
  have hs1_sq : s₁ * s₁ = 1 := tlexOf_coxeterIdem_sq hr hrn a₁
  calc (s₀ * s₁) ^ 3
      = ((s₀ * s₁) * (s₀ * s₁)) * (s₀ * s₁) := by rw [pow_succ, pow_two, mul_assoc]
    _ = (s₁ * s₀) * (s₀ * s₁) := by rw [hsq_eq]
    _ = s₁ * (s₀ * s₀) * s₁ := by simp only [mul_assoc]
    _ = 1 := by rw [hs0_sq, mul_one, hs1_sq]

/-- Canonical Coxeter lift `Equiv.Perm (Fin r) →* TLexGroup n r hr` sending each adjacent
transposition `TauCeti.BraidGroup.transposition i` to `tlexOf hr (coxeterIdem _ i)`. -/
noncomputable def permToTlex {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n) :
    Equiv.Perm (Fin r) →* TLexGroup n r hr :=
  let hrn1 : r + 1 ≤ n := Nat.le_of_succ_le hrn
  (TauCeti.permCoxeterSystem r).lift
    ⟨fun i ↦ tlexOf hr (coxeterIdem hrn1 i), fun i j ↦ by
      rcases eq_or_ne i j with rfl | hij
      · rw [CoxeterMatrix.diagonal, pow_one]
        exact tlexOf_coxeterIdem_sq hr hrn i
      · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
        · rw [TauCeti.coxeterMatrixA_eq_three hadj]
          rcases hadj with h | h
          · have ha : i.1 + 1 < r - 1 := by omega
            rw [show j = ⟨i.1 + 1, ha⟩ from Fin.ext h.symm]
            exact tlexOf_coxeterIdem_braid hr hrn ha
          · have ha : j.1 + 1 < r - 1 := by omega
            rw [show i = ⟨j.1 + 1, ha⟩ from Fin.ext h.symm]
            have hbr := tlexOf_coxeterIdem_braid hr hrn ha
            have hx := tlexOf_coxeterIdem_sq hr hrn j
            have hy := tlexOf_coxeterIdem_sq hr hrn ⟨j.1 + 1, ha⟩
            have hinv_xy : (tlexOf hr (coxeterIdem hrn1 j) *
                tlexOf hr (coxeterIdem hrn1 ⟨j.1 + 1, ha⟩))⁻¹ =
                tlexOf hr (coxeterIdem hrn1 ⟨j.1 + 1, ha⟩) *
                  tlexOf hr (coxeterIdem hrn1 j) := by
              rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy]
            rw [← hinv_xy, inv_pow, hbr, inv_one]
        · have h2 : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 := by omega
          rw [TauCeti.coxeterMatrixA_eq_two h2, pow_two]
          rcases h2 with h | h
          · have hc := tlexOf_coxeterIdem_comm hr hrn h
            rw [mul_assoc, ← mul_assoc (tlexOf hr (coxeterIdem hrn1 j)), ← hc,
              mul_assoc (tlexOf hr (coxeterIdem hrn1 i)), tlexOf_coxeterIdem_sq hr hrn j,
              mul_one, tlexOf_coxeterIdem_sq hr hrn i]
          · have hc := tlexOf_coxeterIdem_comm hr hrn h
            rw [mul_assoc, ← mul_assoc (tlexOf hr (coxeterIdem hrn1 j)), hc,
              mul_assoc (tlexOf hr (coxeterIdem hrn1 i)), tlexOf_coxeterIdem_sq hr hrn j,
              mul_one, tlexOf_coxeterIdem_sq hr hrn i]⟩

/-- Evaluation of `permToTlex` on adjacent transpositions. -/
@[simp]
theorem permToTlex_transposition {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (i : Fin (r - 1)) :
    permToTlex hr hrn (TauCeti.BraidGroup.transposition i) =
      tlexOf hr (coxeterIdem (Nat.le_of_succ_le hrn) i) := by
  rw [← TauCeti.permCoxeterSystem_simple i, permToTlex]
  exact CoxeterSystem.lift_apply_simple _ _ i

end CoxeterRelations

/-! ### 3. Isomorphism $G(T_{\mathrm{lex}}) \simeq^* S_r$ -/

section Isomorphism

/-- Composing `permToTlex` with `tlexToPerm` yields the identity on `Equiv.Perm (Fin r)`. -/
theorem tlexToPerm_comp_permToTlex {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n) :
    (tlexToPerm n r hr).comp (permToTlex hr hrn) = MonoidHom.id _ := by
  refine (TauCeti.permCoxeterSystem r).ext_simple fun i ↦ ?_
  rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
    permToTlex_transposition, tlexToPerm_tlexOf, transLabel_coxeterIdem]
  exact inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)

private lemma cyclePerm_eq_transposition_mul {r : ℕ} {a j : Fin r} (haj' : a.1 + 1 < j.1) :
    let j' : Fin r := ⟨j.1 - 1, by omega⟩
    let j1 : Fin (r - 1) := ⟨j.1 - 1, by omega⟩
    cyclePerm a j (Fin.mk_lt_mk.mpr (by omega)) =
      TauCeti.BraidGroup.transposition j1 *
        cyclePerm a j' (Fin.mk_lt_mk.mpr (by omega)) := by
  intro j' j1
  refine Equiv.Perm.ext fun k ↦ Fin.ext ?_
  rw [Equiv.Perm.mul_apply, TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_def,
    cyclePerm_apply, cyclePerm_apply]
  have hstr : (TauCeti.BraidGroup.strand j1).1 = j.1 - 1 := by simp [j1]
  have hsucc : (TauCeti.BraidGroup.strandSucc j1).1 = j.1 := by simp [j1]; omega
  have hkr := k.isLt; have hjr := j.isLt
  simp only [apply_ite Fin.val, Fin.ext_iff, Fin.lt_def, Fin.le_def, hstr, hsucc]
  dsimp only [j']; split_ifs <;> omega

private lemma cyclePerm_succ_eq_transposition' {r : ℕ} (i : Fin (r - 1))
    {x y : Fin r} (hxy : x < y) (hx : x.1 = i.1) (hy : y.1 = i.1 + 1) :
    cyclePerm x y hxy = TauCeti.BraidGroup.transposition i := by
  revert hxy
  rcases x with ⟨xv, hxlt⟩; rcases y with ⟨yv, hylt⟩
  dsimp only at hx hy; subst hx hy; intro hxy
  exact cyclePerm_succ_eq_transposition i

private lemma tlexOf_cycleIdem_eq_permToTlex {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (a j : Fin r) (haj : a < j) :
    tlexOf hr (cycleIdem (by omega : r + 1 ≤ n) a j haj) =
      permToTlex hr hrn (cyclePerm a j haj)⁻¹ := by
  induction hd : j.1 - a.1 using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    by_cases h1 : j.1 = a.1 + 1
    · have har : a.1 < r - 1 := by omega
      let i : Fin (r - 1) := ⟨a.1, har⟩
      rw [cycleIdem_succ_eq_coxeterIdem _ i haj rfl h1,
        cyclePerm_succ_eq_transposition' i haj rfl h1,
        inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i),
        permToTlex_transposition]
    · have haj' : a.1 + 1 < j.1 := by have : a.1 < j.1 := haj; omega
      let j' : Fin r := ⟨j.1 - 1, by omega⟩
      let j1 : Fin (r - 1) := ⟨j.1 - 1, by omega⟩
      have haj1 : a < j' := Fin.mk_lt_mk.mpr (by omega)
      have hstep := tlexOf_cycleIdem_step hr hrn haj'
      have ih_j' := ih (j'.1 - a.1) (by dsimp only [j']; omega) j' haj1 rfl
      rw [hstep, ih_j', ← permToTlex_transposition hr hrn j1, ← map_mul]
      congr 1
      rw [cyclePerm_eq_transposition_mul haj', mul_inv_rev,
        inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self j1)]

private lemma tlexOf_eq_permToTlex {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (e : TransRankIdem n r) :
    tlexOf hr e = permToTlex hr hrn (transLabel e)⁻¹ := by
  classical
  induction hM : (e.minFinset ∪ e.imgFinset).card using Nat.strong_induction_on generalizing e with
  | ind M ih =>
    by_cases hle : M ≤ r
    · have himg_eq : e.imgFinset = e.minFinset ∪ e.imgFinset :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right
          (by rw [hM, e.card_imgFinset]; exact hle)
      have hmin_eq : e.minFinset = e.imgFinset := Finset.eq_of_subset_of_card_le
        (himg_eq ▸ Finset.subset_union_left) (by rw [e.card_minFinset, e.card_imgFinset])
      have hlab : transLabel e = 1 := Equiv.Perm.ext fun k ↦
        (e.imgFinset.orderEmbOfFin e.card_imgFinset).injective (by
          rw [transLabel_apply, Equiv.Perm.one_apply,
            e.mem_imgFinset_iff.mp (hmin_eq ▸ Finset.orderEmbOfFin_mem _ _ k)]
          exact orderEmbOfFin_congr' hmin_eq e.card_minFinset e.card_imgFinset k)
      rw [tlexOf_eq_one_of_transLabel_eq_one hr hlab, hlab, inv_one, map_one]
    · by_cases heq : M = r + 1
      · rcases transLabel_of_card_union_eq_succ (hM.trans heq) with h1 | ⟨a, j, haj, hcyc⟩
        · rw [tlexOf_eq_one_of_transLabel_eq_one hr h1, h1, inv_one, map_one]
        · rw [tlexOf_eq_cycleIdem hr (by omega : r + 1 ≤ n) haj (hM.trans heq) hcyc,
            hcyc, tlexOf_cycleIdem_eq_permToTlex hr hrn a j haj]
      · have hr2M : r + 2 ≤ M := by omega
        obtain ⟨e', htlex', hlab', hU'⟩ := exists_compress_initial hr e hM
        have hMn : M ≤ n := by
          simpa [hM] using Finset.card_le_univ (e.minFinset ∪ e.imgFinset)
        have hUc : (e'.minFinset ∪ e'.imgFinset).card = M := by
          rw [hU']; exact card_filter_lt_fin' hMn
        have hS_ne : (e'.minFinset \ e'.imgFinset).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          have hc : (e'.minFinset ∪ e'.imgFinset).card = r := by
            rw [Finset.union_eq_right.mpr hem, e'.card_imgFinset]
          omega
        let d := (e'.minFinset \ e'.imgFinset).min' hS_ne
        have hd_mem := Finset.min'_mem _ hS_ne
        have hd_min : d ∈ e'.minFinset := (Finset.mem_sdiff.mp hd_mem).1
        have hd_nimg : d ∉ e'.imgFinset := (Finset.mem_sdiff.mp hd_mem).2
        let c := e'.val.unop d
        have hc_img : c ∈ e'.imgFinset := Finset.mem_image_of_mem _ (Finset.mem_univ d)
        have hc_nmin : c ∉ e'.minFinset := fun hcm ↦ by
          have h1 := (e'.mem_minFinset_iff.mp hd_min) c (e'.unop_unop d)
          have h2 := (e'.mem_minFinset_iff.mp hcm) d (e'.unop_unop d).symm
          exact hd_nimg ((le_antisymm h1 h2) ▸ hc_img)
        have hdc : d < c := lt_of_le_of_ne
          ((e'.mem_minFinset_iff.mp hd_min) c (e'.unop_unop d)) fun h ↦ hd_nimg (h ▸ hc_img)
        have hlt_d_img : ∀ x : Fin n, x < d → x ∈ e'.imgFinset := fun x hxd ↦ by
          have hd_mem' : d ∈ Finset.univ.filter (fun y : Fin n ↦ y.1 < M) :=
            hU' ▸ Finset.mem_union_left e'.imgFinset hd_min
          have hd_ltM : d.1 < M := (Finset.mem_filter.mp hd_mem').2
          have hxU : x ∈ e'.minFinset ∪ e'.imgFinset :=
            hU' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, lt_trans (Fin.lt_def.mp hxd) hd_ltM⟩
          by_contra hx_nimg
          exact absurd hxd (not_lt_of_ge (Finset.min'_le _ x (Finset.mem_sdiff.mpr
            ⟨(Finset.mem_union.mp hxU).resolve_right hx_nimg, hx_nimg⟩)))
        have hf_card : (insert d (e'.imgFinset.erase c)).card = r := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hd_nimg (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hc_img, e'.card_imgFinset]; omega
        let shift : ∀ p : TransRankIdem n r, p.imgFinset = e'.imgFinset →
            p.val.unop d = c → TransRankIdem n r := fun p hp_img _ ↦
          mkSubsetIdem (insert d (e'.imgFinset.erase c)) hf_card
            (fun x ↦ if p.val.unop x = c then d else p.val.unop x)
            (fun x ↦ by
              split_ifs with h1; · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                  ⟨h1, hp_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩))
            (fun y hy ↦ by
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact ite_eq_left_iff.mpr fun h ↦ absurd ‹p.val.unop d = c› h
              · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hy'
                rw [p.mem_imgFinset_iff.mp (hp_img ▸ hmem),
                  ite_eq_right_iff.mpr fun h ↦ absurd h hne])
        have shift_ker : ∀ p (hp_img : p.imgFinset = e'.imgFinset) (hpd : p.val.unop d = c),
            (shift p hp_img hpd).kerSetoid = p.kerSetoid := fun p hp_img hpd ↦ by
          ext x y
          change (if p.val.unop x = c then d else p.val.unop x) =
            (if p.val.unop y = c then d else p.val.unop y) ↔ p.val.unop x = p.val.unop y
          have hpd_ne : ∀ z, p.val.unop z ≠ d := fun z hz ↦
            hd_nimg (hz ▸ hp_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ z))
          split_ifs with hx hy hy
          · exact ⟨fun _ ↦ hx.trans hy.symm, fun _ ↦ rfl⟩
          · exact ⟨fun h' ↦ absurd h'.symm (hpd_ne y), fun h' ↦ absurd (h'.symm.trans hx) hy⟩
          · exact ⟨fun h' ↦ absurd h' (hpd_ne x), fun h' ↦ absurd (h'.trans hy) hx⟩
          · exact Iff.rfl
        let f := shift e' rfl rfl
        have hf_ker : f.kerSetoid = e'.kerSetoid := shift_ker e' rfl rfl
        have hf_min : f.minFinset = e'.minFinset := minFinset_eq_of_greenR (greenR_of_ker_eq hf_ker)
        have hf_img : f.imgFinset = insert d (e'.imgFinset.erase c) := mkSubsetIdem_imgFinset ..
        have hf_M : (f.minFinset ∪ f.imgFinset).card < M := by
          have hU_f : f.minFinset ∪ f.imgFinset = (e'.minFinset ∪ e'.imgFinset).erase c := by
            rw [hf_min, hf_img]; ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            refine ⟨?_, fun ⟨hne, h⟩ ↦ h.elim Or.inl (fun hxi ↦ Or.inr (Or.inr ⟨hne, hxi⟩))⟩
            rintro (hx | rfl | ⟨hne, hxi⟩)
            · exact ⟨fun h ↦ hc_nmin (h ▸ hx), Or.inl hx⟩
            · exact ⟨ne_of_lt hdc, Or.inl hd_min⟩
            · exact ⟨hne, Or.inr hxi⟩
          rw [hU_f, Finset.card_erase_of_mem (Finset.mem_union_right _ hc_img), hUc]; omega
        let g := mkSubsetIdem e'.imgFinset e'.card_imgFinset
          (fun x ↦ if x ∈ e'.imgFinset then x else c) (fun x ↦ by split_ifs <;> assumption)
          (fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h)
        have hg_img : g.imgFinset = e'.imgFinset := mkSubsetIdem_imgFinset ..
        have hgd : g.val.unop d = c := by
          rw [mkSubsetIdem_unop, ite_eq_right_iff.mpr fun h ↦ absurd h hd_nimg]
        have hg_min : g.minFinset = insert d (e'.imgFinset.erase c) := by
          refine minFinset_eq_of_card g hf_card fun m hm y hy ↦ ?_
          rw [mkSubsetIdem_unop, mkSubsetIdem_unop] at hy
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd_nimg)] at hy
            by_cases hyi : y ∈ e'.imgFinset
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hyi h)] at hy; exact le_of_lt (hy ▸ hdc)
            · exact not_lt.mp fun hyd ↦ hyi (hlt_d_img y hyd)
          · obtain ⟨hmc, hmi⟩ := Finset.mem_erase.mp hm'
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmi h)] at hy
            split_ifs at hy with hyi
            · exact le_of_eq hy.symm
            · exact absurd hy.symm hmc
        have hg_M : (g.minFinset ∪ g.imgFinset).card < M := by
          have hun : g.minFinset ∪ g.imgFinset = insert d e'.imgFinset := by
            rw [hg_min, hg_img]; ext x
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]; tauto
          rw [hun, Finset.card_insert_of_notMem hd_nimg, e'.card_imgFinset]
          exact lt_of_lt_of_le (Nat.lt_succ_self (r + 1)) hr2M
        let h := shift g hg_img hgd
        have hh_ker : h.kerSetoid = g.kerSetoid := shift_ker g hg_img hgd
        have hh_min : h.minFinset = h.imgFinset := by
          rw [minFinset_eq_of_greenR (greenR_of_ker_eq hh_ker), hg_min, mkSubsetIdem_imgFinset]
        have hh_lab : transLabel h = 1 := Equiv.Perm.ext fun k ↦
          (h.imgFinset.orderEmbOfFin h.card_imgFinset).injective (by
            rw [transLabel_apply, Equiv.Perm.one_apply,
              h.mem_imgFinset_iff.mp (hh_min ▸ Finset.orderEmbOfFin_mem _ _ k)]
            exact orderEmbOfFin_congr' hh_min h.card_minFinset h.card_imgFinset k)
        have hgc : g.val.unop c = c := by
          rw [mkSubsetIdem_unop, ite_eq_left_iff.mpr fun h' ↦ absurd hc_img h']
        have hsq : IsSingularSquare e'.val f.val g.val h.val :=
          isSingularSquare_lr_pointShift (ne_of_gt hdc) hf_ker.symm hh_ker.symm hg_img.symm
            (hf_img.trans (mkSubsetIdem_imgFinset ..).symm)
            (e'.mem_imgFinset_iff.mp hc_img).symm (hgd.trans hgc.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
        have htlex_sq := tlexOf_inv_mul_eq_of_isSingularSquare hr hsq
        rw [tlexOf_eq_one_of_transLabel_eq_one hr hh_lab, mul_one] at htlex_sq
        have he'_tlex : tlexOf hr e' = tlexOf hr f * tlexOf hr g :=
          eq_mul_of_mul_inv_eq ((mul_inv_cancel_left (tlexOf hr e') (tlexOf hr f)).symm.trans
            (congrArg (tlexOf hr e' * ·) htlex_sq)).symm
        have hlab_sq := transLabel_mul_inv_eq_of_isSingularSquare hsq
        rw [hh_lab, inv_one, mul_one] at hlab_sq
        have hlab_inv : (transLabel e')⁻¹ = (transLabel f)⁻¹ * (transLabel g)⁻¹ := by
          rw [← hlab_sq, mul_inv_rev, inv_inv, inv_mul_cancel_left]
        rw [htlex', he'_tlex, ih _ hf_M f rfl, ih _ hg_M g rfl, ← map_mul, ← hlab_inv, hlab']

/-- Composing `tlexToPerm` with `permToTlex` yields the identity on `TLexGroup n r hr`. -/
theorem permToTlex_comp_tlexToPerm {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n) :
    (permToTlex hr hrn).comp (tlexToPerm n r hr) = MonoidHom.id _ := by
  refine PresentedGroup.ext (α := TransRankIdem n r) (rels := tlexRels n r hr) fun e ↦ ?_
  change permToTlex hr hrn (tlexToPerm n r hr (tlexOf hr e)) = tlexOf hr e
  rw [tlexToPerm_tlexOf]; exact (tlexOf_eq_permToTlex hr hrn e).symm

/-- For `1 ≤ r` and `r + 2 ≤ n`, the spanning-tree group presentation `TLexGroup n r hr` is
isomorphic to `Equiv.Perm (Fin r)` via `tlexOf hr e ↦ (transLabel e)⁻¹`. -/
noncomputable def tlexGroupMulEquivPerm (n r : ℕ) (hr : 0 < r) (hrn : r + 2 ≤ n) :
    TLexGroup n r hr ≃* Equiv.Perm (Fin r) :=
  MonoidHom.toMulEquiv (tlexToPerm n r hr) (permToTlex hr hrn)
    (permToTlex_comp_tlexToPerm hr hrn) (tlexToPerm_comp_permToTlex hr hrn)

/-- Forward evaluation of `tlexGroupMulEquivPerm` agrees with `tlexToPerm`. -/
@[simp] theorem tlexGroupMulEquivPerm_apply {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (x : TLexGroup n r hr) : tlexGroupMulEquivPerm n r hr hrn x = tlexToPerm n r hr x := by
  rfl

/-- Inverse evaluation of `tlexGroupMulEquivPerm` agrees with `permToTlex`. -/
@[simp] theorem tlexGroupMulEquivPerm_symm_apply {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    (σ : Equiv.Perm (Fin r)) :
    (tlexGroupMulEquivPerm n r hr hrn).symm σ = permToTlex hr hrn σ := by
  rfl

end Isomorphism

/-! ### 4. Label-Reduction Lemmas -/

section LabelReductions

/-- Rank-`r` idempotents with equal permutation labels represent the same element in
`TLexGroup n r hr`. -/
theorem tlexOf_eq_of_transLabel_eq {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {e f : TransRankIdem n r} (h : transLabel e = transLabel f) :
    tlexOf hr e = tlexOf hr f := by
  apply (tlexGroupMulEquivPerm n r hr hrn).injective; simp [h]

/-- Every Coxeter idempotent generator has square `1` in `TLexGroup n r hr`. -/
theorem tlexOf_sq_eq_one_of_isCoxeterIdem {n r : ℕ} (hr : 0 < r) (hrn : r + 2 ≤ n)
    {e : TransRankIdem n r} (he : IsCoxeterIdem e) :
    tlexOf hr e * tlexOf hr e = 1 := by
  obtain ⟨i, hi⟩ := isCoxeterIdem_iff.mp he
  have hinv := inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
  apply (tlexGroupMulEquivPerm n r hr hrn).injective
  simp [hi, hinv, TauCeti.BraidGroup.transposition_mul_self]

/-- For `2 ≤ r` and `r + 2 ≤ n`, every generator `tlexOf hr e` is a nonempty product of Coxeter
idempotent generators `tlexOf hr eᵢ`. -/
theorem exists_prod_coxeter_tlexOf {n r : ℕ} (hr : 0 < r) (hr2 : 2 ≤ r) (hrn : r + 2 ≤ n)
    (e : TransRankIdem n r) :
    ∃ l : List (TransRankIdem n r),
      l ≠ [] ∧ (∀ g ∈ l, IsCoxeterIdem g) ∧ tlexOf hr e = (l.map (tlexOf hr)).prod := by
  obtain ⟨w, hw⟩ := (TauCeti.permCoxeterSystem r).wordProd_surjective (transLabel e)⁻¹
  let i₀ : Fin (r - 1) := ⟨0, by omega⟩
  let w' : List (Fin (r - 1)) := if w = [] then [i₀, i₀] else w
  have hw'_ne : w' ≠ [] := by dsimp [w']; split_ifs with h <;> simp [h]
  have hw'_prod : (TauCeti.permCoxeterSystem r).wordProd w' = (transLabel e)⁻¹ := by
    dsimp [w']; split_ifs with h
    · rw [h, TauCeti.permCoxeterSystem_wordProd, List.map_nil, List.prod_nil] at hw
      rw [← hw, TauCeti.permCoxeterSystem_wordProd, List.map_cons, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one,
        TauCeti.BraidGroup.transposition_mul_self]
    · exact hw
  let l : List (TransRankIdem n r) := w'.map (coxeterIdem (by omega : r + 1 ≤ n))
  refine ⟨l, fun h ↦ hw'_ne (List.map_eq_nil_iff.mp h), fun g hg ↦ ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact ⟨i, transLabel_coxeterIdem _ i⟩
  · apply (tlexGroupMulEquivPerm n r hr hrn).injective
    simp only [l, map_list_prod, List.map_map, Function.comp_def, tlexGroupMulEquivPerm_apply,
      tlexToPerm_tlexOf, transLabel_coxeterIdem]
    have hinv : ∀ i : Fin (r - 1), (TauCeti.BraidGroup.transposition i)⁻¹ =
        TauCeti.BraidGroup.transposition i :=
      fun i ↦ inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self i)
    simp_rw [hinv]; rw [← TauCeti.permCoxeterSystem_wordProd, hw'_prod]

end LabelReductions

/-! ### 5. Nontriviality and Boundary Sharpness Examples -/

section Examples

-- Positive and negative witness for `Fin 4` at rank `2` (`2 + 2 ≤ 4`): the Coxeter idempotent
-- generates a nontrivial involution in `TLexGroup 4 2 _`, whereas a canonical tree idempotent is
-- non-Coxeter and equals `1`.
example :
    Nontrivial (TLexGroup 4 2 Nat.zero_lt_two) ∧
      ∃ ePos eNeg : TransRankIdem 4 2,
        IsCoxeterIdem ePos ∧ tlexOf Nat.zero_lt_two ePos ≠ 1 ∧
        tlexOf Nat.zero_lt_two ePos * tlexOf Nat.zero_lt_two ePos = 1 ∧
        ¬ IsCoxeterIdem eNeg ∧ tlexOf Nat.zero_lt_two eNeg = 1 := by
  let hr : 0 < 2 := Nat.zero_lt_two
  let ePos := coxeterIdem (n := 4) (r := 2) (by omega) 0
  let eNeg := tlexSubIdem ({0, 1} : Finset (Fin 4)) (by decide) hr
  have h0 : (0 : Fin 2) = TauCeti.BraidGroup.strand (n := 2) 0 :=
    Fin.ext (TauCeti.BraidGroup.val_strand (n := 2) 0).symm
  have hpos_ne : tlexOf hr ePos ≠ 1 := fun h ↦ by
    have h1 := congrArg (fun x ↦ (tlexToPerm 4 2 hr x) 0) h
    simp only [ePos, tlexToPerm_tlexOf, transLabel_coxeterIdem, map_one,
      Equiv.Perm.one_apply] at h1
    rw [inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self (n := 2) 0),
      h0, TauCeti.BraidGroup.transposition_apply_strand] at h1
    have hv := congrArg Fin.val h1
    rw [TauCeti.BraidGroup.val_strandSucc, TauCeti.BraidGroup.val_strand] at hv
    exact absurd hv (by decide)
  have hneg_ncox : ¬ IsCoxeterIdem eNeg := fun ⟨i, hi⟩ ↦ by
    have hiz : i = 0 := Fin.ext (by omega)
    subst hiz
    have h1 : transLabel eNeg = 1 := transLabel_tlexSubIdem _ _ hr
    have h2 := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) (h1.symm.trans hi)
    rw [Equiv.Perm.one_apply, h0, TauCeti.BraidGroup.transposition_apply_strand] at h2
    have hv := congrArg Fin.val h2
    rw [TauCeti.BraidGroup.val_strandSucc, TauCeti.BraidGroup.val_strand] at hv
    exact absurd hv (by decide)
  exact ⟨⟨⟨tlexOf hr ePos, 1, hpos_ne⟩⟩, ePos, eNeg, ⟨0, transLabel_coxeterIdem _ 0⟩,
    hpos_ne, tlexOf_coxeterIdem_sq hr (by omega) 0, hneg_ncox, tlexOf_tlexSubIdem hr _ _⟩

-- Non-abelian witness for `Fin 5` at rank `3` (`3 + 2 ≤ 5`): adjacent Coxeter generators satisfy
-- `s₀ * s₁ ≠ s₁ * s₀` and `(s₀ * s₁) ^ 3 = 1` in `TLexGroup 5 3 _`.
example :
    Nontrivial (TLexGroup 5 3 (Nat.zero_lt_succ 2)) ∧
      ∃ s₀ s₁ : TLexGroup 5 3 (Nat.zero_lt_succ 2),
        s₀ * s₁ ≠ s₁ * s₀ ∧ (s₀ * s₁) ^ 3 = 1 := by
  let hr : 0 < 3 := Nat.zero_lt_succ 2
  let s₀ := tlexOf hr (coxeterIdem (n := 5) (r := 3) (by omega) 0)
  let s₁ := tlexOf hr (coxeterIdem (n := 5) (r := 3) (by omega) 1)
  have hne : s₀ * s₁ ≠ s₁ * s₀ := fun h ↦ by
    have h1 := congrArg (fun x ↦ ((tlexToPerm 5 3 hr x) 0).1) h
    let σ₀ := TauCeti.BraidGroup.transposition (n := 3) 0
    let σ₁ := TauCeti.BraidGroup.transposition (n := 3) 1
    have hinv₀ : σ₀⁻¹ = σ₀ :=
      inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self 0)
    have hinv₁ : σ₁⁻¹ = σ₁ :=
      inv_eq_of_mul_eq_one_right (TauCeti.BraidGroup.transposition_mul_self 1)
    simp only [s₀, s₁, map_mul, tlexToPerm_tlexOf, transLabel_coxeterIdem] at h1
    change ((σ₀⁻¹ * σ₁⁻¹) 0).1 = ((σ₁⁻¹ * σ₀⁻¹) 0).1 at h1
    rw [hinv₀, hinv₁, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h1
    have hσ₁0 : σ₁ 0 = 0 := by
      dsimp only [σ₁]; rw [TauCeti.BraidGroup.transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun hz ↦ by
          have hv := congrArg Fin.val hz
          rw [TauCeti.BraidGroup.val_strand] at hv; exact absurd hv (by decide))
        (fun hz ↦ by
          have hv := congrArg Fin.val hz
          rw [TauCeti.BraidGroup.val_strandSucc] at hv; exact absurd hv (by decide))
    have hσ₀0 : σ₀ 0 = TauCeti.BraidGroup.strandSucc (n := 3) 0 := by
      have : (0 : Fin 3) = TauCeti.BraidGroup.strand 0 :=
        Fin.ext (TauCeti.BraidGroup.val_strand (n := 3) 0).symm
      rw [this]; exact TauCeti.BraidGroup.transposition_apply_strand 0
    have hσ₁1 : σ₁ (TauCeti.BraidGroup.strandSucc (n := 3) 0) =
        TauCeti.BraidGroup.strandSucc (n := 3) 1 := by
      have : TauCeti.BraidGroup.strandSucc (n := 3) 0 = TauCeti.BraidGroup.strand 1 :=
        Fin.ext (by rw [TauCeti.BraidGroup.val_strandSucc, TauCeti.BraidGroup.val_strand]; decide)
      rw [this]; exact TauCeti.BraidGroup.transposition_apply_strand 1
    rw [hσ₁0, hσ₀0, hσ₁1, TauCeti.BraidGroup.val_strandSucc,
      TauCeti.BraidGroup.val_strandSucc] at h1
    exact absurd h1 (by decide)
  exact ⟨⟨⟨s₀ * s₁, s₁ * s₀, hne⟩⟩, s₀, s₁, hne,
    tlexOf_coxeterIdem_braid hr (by omega) (a := (0 : Fin 2)) (by decide)⟩

private lemma idempotentSquare_fin3_rank2_deg {e f g h : TransRankIdem 3 2}
    (hsq : IsIdempotentSquare e.val f.val g.val h.val) :
    (e = f ∧ g = h) ∨ (e = g ∧ f = h) := by
  have hRef : e.kerSetoid = f.kerSetoid := endOp_greenR_iff_ker_eq.mp hsq.2.2.2.2.1
  have hRgh : g.kerSetoid = h.kerSetoid := endOp_greenR_iff_ker_eq.mp hsq.2.2.2.2.2.1
  have himg_eq : ∀ {p q : TransRankIdem 3 2},
      GreenL p.val q.val → p.imgFinset = q.imgFinset := fun {p q} hL ↦ by
    have hrange := Set.ext_iff.mp (endOp_greenL_iff_range_eq.mp hL)
    ext x; rw [TransRankIdem.imgFinset_def, TransRankIdem.imgFinset_def]
    change x ∈ Finset.image (fun y ↦ p.val.unop y) Finset.univ ↔
      x ∈ Finset.image (fun y ↦ q.val.unop y) Finset.univ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact hrange x
  have hLeg := himg_eq hsq.2.2.2.2.2.2.1; have hLfh := himg_eq hsq.2.2.2.2.2.2.2
  by_cases himg : e.imgFinset = f.imgFinset
  · exact Or.inl ⟨TransRankIdem.ext_ker_img hRef himg,
      TransRankIdem.ext_ker_img hRgh (hLeg.symm.trans (himg.trans hLfh))⟩
  · obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      himg (Finset.eq_of_subset_of_card_le hsub (by rw [e.card_imgFinset, f.card_imgFinset]))
    obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr fun hsub ↦
      himg (Finset.eq_of_subset_of_card_le hsub (by rw [f.card_imgFinset, e.card_imgFinset])).symm
    obtain ⟨hae, haf⟩ := Finset.mem_sdiff.mp ha; obtain ⟨hbf, hbe⟩ := Finset.mem_sdiff.mp hb
    have hcomp : ∀ (p : TransRankIdem 3 2) {u : Fin 3}, u ∉ p.imgFinset →
        ∀ {x : Fin 3}, x ≠ u → x ∈ p.imgFinset := fun p {u} hu {x} hxu ↦ by
      by_contra hxp
      have hxu' : u ∉ insert x p.imgFinset := fun hi ↦
        (Finset.mem_insert.mp hi).elim (fun h ↦ hxu h.symm) hu
      have hc := Finset.card_le_card (Finset.subset_univ (insert u (insert x p.imgFinset)))
      rw [Finset.card_insert_of_notMem hxu', Finset.card_insert_of_notMem hxp,
        p.card_imgFinset, Finset.card_fin] at hc; omega
    have hcross : ∀ (p q : TransRankIdem 3 2) (u v : Fin 3),
        p.kerSetoid = q.kerSetoid → u ∈ p.imgFinset → v ∈ q.imgFinset →
        v ∉ p.imgFinset → u ∉ q.imgFinset → p.val.unop v = u := by
      intro p q u v hker hup hvq hvp huq
      have him : p.val.unop v ∈ p.imgFinset := Finset.mem_image_of_mem _ (Finset.mem_univ v)
      by_contra hne
      have hqrel : q.kerSetoid v (p.val.unop v) :=
        hker ▸ (p.kerSetoid_rel _ _).mpr (p.unop_unop v).symm
      have heq := ((q.kerSetoid_rel _ _).mp hqrel).trans (q.mem_imgFinset_iff.mp (hcomp q huq hne))
      exact hvp (((q.mem_imgFinset_iff.mp hvq).symm.trans heq) ▸ him)
    have heb := hcross e f a b hRef hae hbf hbe haf
    have hgb := hcross g h a b hRgh (hLeg ▸ hae) (hLfh ▸ hbf) (hLeg ▸ hbe) (hLfh ▸ haf)
    have hfa := hcross f e b a hRef.symm hbf hae haf hbe
    have hha := hcross h g b a hRgh.symm (hLfh ▸ hbf) (hLeg ▸ hae) (hLfh ▸ haf) (hLeg ▸ hbe)
    refine Or.inr ⟨TransRankIdem.ext (MulOpposite.unop_injective (funext fun x ↦ ?_)),
        TransRankIdem.ext (MulOpposite.unop_injective (funext fun x ↦ ?_))⟩
    · by_cases hxb : x = b; · rw [hxb, heb, hgb]
      · exact (e.mem_imgFinset_iff.mp (hcomp e hbe hxb)).trans
          (g.mem_imgFinset_iff.mp (hLeg ▸ hcomp e hbe hxb)).symm
    · by_cases hxa : x = a; · rw [hxa, hfa, hha]
      · exact (f.mem_imgFinset_iff.mp (hcomp f haf hxa)).trans
          (h.mem_imgFinset_iff.mp (hLfh ▸ hcomp f haf hxa)).symm

-- Boundary sharpness example for `n = 3, r = 2` (where `r + 2 ≤ n` fails): the Coxeter idempotent
-- `e₀ = coxeterIdem (by omega) 0` satisfies `IsCoxeterIdem e₀`, yet `tlexOf _ e₀` has infinite
-- order in `TLexGroup 3 2 _`, so both `tlexOf_sq_eq_one_of_isCoxeterIdem` and
-- `TLexGroup 3 2 _ ≃* Equiv.Perm (Fin 2)` fail at `n = 3, r = 2`.
example :
    Nontrivial (TLexGroup 3 2 Nat.zero_lt_two) ∧
      ∃ e₀ : TransRankIdem 3 2, IsCoxeterIdem e₀ ∧
        tlexOf Nat.zero_lt_two e₀ * tlexOf Nat.zero_lt_two e₀ ≠ 1 ∧
        ¬ Function.Injective (tlexToPerm 3 2 Nat.zero_lt_two) := by
  classical
  let hr : 0 < 2 := Nat.zero_lt_two
  let e₀ := coxeterIdem (n := 3) (r := 2) (by omega) 0
  have he₀_nedge : e₀ ∉ tlexEdges 3 2 hr := by
    rintro (hpart | hsub)
    · have him : e₀.imgFinset = e₀.minFinset := hpart ▸ tlexPartIdem_imgFinset e₀
      have hval := e₀.mem_imgFinset_iff.mp (him ▸ e₀.mem_minFinset_iff.mpr fun y _ ↦ Fin.zero_le y)
      exact absurd hval (by decide)
    · have hconv := isConvexKer_tlexSubIdem e₀.imgFinset e₀.card_imgFinset hr
      rw [← hsub] at hconv
      have h01 := hconv 0 1 2 (by decide) (by decide) (by rw [TransRankIdem.kerSetoid_rel]; rfl)
      rw [TransRankIdem.kerSetoid_rel] at h01; exact absurd h01 (by decide)
  let φ : TLexGroup 3 2 hr →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun e : TransRankIdem 3 2 ↦
      if e = e₀ then Multiplicative.ofAdd (1 : ℤ) else 1) fun w hw ↦ by
    rcases hw with ⟨e, he, rfl⟩ | ⟨e, f, g, h, hsq, rfl⟩
    · simp only [FreeGroup.lift_apply_of]
      exact ite_eq_right_iff.mpr fun h' ↦ absurd (h' ▸ he) he₀_nedge
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rcases hsq with ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, hu⟩ | ⟨_, hu⟩ <;>
        rcases idempotentSquare_fin3_rank2_deg hu.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        split_ifs <;> simp
  have hsq_ne : tlexOf hr e₀ * tlexOf hr e₀ ≠ 1 := fun h ↦ by
    have h1 := congrArg φ h
    have hφ : φ (tlexOf hr e₀) = Multiplicative.ofAdd (1 : ℤ) := by
      change PresentedGroup.toGroup _ (PresentedGroup.of e₀) = _
      rw [PresentedGroup.toGroup.of, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h']
    rw [map_mul, map_one, hφ, ← ofAdd_add] at h1; simp at h1
  have hninj : ¬ Function.Injective (tlexToPerm 3 2 hr) := fun hinj ↦ hsq_ne (hinj (by
    rw [map_mul, tlexToPerm_tlexOf, transLabel_coxeterIdem, map_one, ← mul_inv_rev,
      TauCeti.BraidGroup.transposition_mul_self, inv_one]))
  exact ⟨⟨⟨tlexOf hr e₀ * tlexOf hr e₀, 1, hsq_ne⟩⟩, e₀,
    ⟨0, transLabel_coxeterIdem _ 0⟩, hsq_ne, hninj⟩

end Examples

end PaperLib.Semigroup
