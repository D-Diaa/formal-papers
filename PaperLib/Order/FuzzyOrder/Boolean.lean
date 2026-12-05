/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.FuzzyOrder.Continuous
public import PaperLib.Topology.Order.ScottLawson

/-!
# Boolean Correspondence for Fuzzy Ordered Sets and Quantitative Domains

This module establishes the Boolean correspondence between quantitative domain theory over a
continuous triangular norm $T$ and classical domain theory via the Boolean enrichment
`PaperLib.Order.BooleanFuzzy P`: forward-Cauchy ideals correspond to characteristic lower sets of
nonempty directed lower sets, Yoneda completeness corresponds to directed completeness
(`Order.IsDirectedComplete`), the way-below degree recovers the classical way-below relation
$x \ll y$ (`Order.WayBelow`), continuous quantitative domains correspond to continuous posets
(`Order.IsContinuousPreorder`), Yoneda continuity corresponds to Scott continuity
(`ScottContinuous`), and continuous function spaces correspond to pointwise posets of
Scott-continuous maps.

## Main declarations

- `PaperLib.Order.FuzzyOrderIso`: bundled fuzzy-order isomorphism preserving fuzzy relation
  degrees identically.
- `PaperLib.Order.BooleanFuzzy.charLowerSet`, `PaperLib.Order.BooleanFuzzy.map`:
  $\{0, 1\}$-valued characteristic fuzzy lower sets of lower sets and lifts of monotone maps to
  `BooleanFuzzy`.
- `PaperLib.Order.isCanonicalIdeal_booleanFuzzy_iff`,
  `PaperLib.Order.isFuzzyIdeal_booleanFuzzy_iff`: characterization of ideals on `BooleanFuzzy P`
  as characteristic lower sets of nonempty directed lower sets.
- `PaperLib.Order.isYonedaComplete_booleanFuzzy_iff`: equivalence between Yoneda completeness of
  `BooleanFuzzy P` and directed completeness (`Order.IsDirectedComplete P`).
- `PaperLib.Order.wayBelowDeg_booleanFuzzy_eq_zero_or_one`,
  `PaperLib.Order.wayBelowDeg_booleanFuzzy_eq_one_iff`,
  `PaperLib.Order.isContinuousFuzzyOrder_booleanFuzzy_iff`: $\{0, 1\}$-valuedness of
  `wayBelowDeg` on `BooleanFuzzy P`, coincidence
  `wayBelowDeg T (of x) (of y) = 1 ↔ Order.WayBelow x y`, and equivalence between continuous
  quantitative domains and continuous posets.
- `PaperLib.Order.isYonedaContinuous_booleanFuzzy_iff`,
  `PaperLib.Order.fuzzyContHomBooleanFuzzyIso`: equivalence between Yoneda continuity and Scott
  continuity, and fuzzy-order isomorphism between
  `FuzzyContHom T (BooleanFuzzy D) (BooleanFuzzy E)` and
  `BooleanFuzzy {f : D → E // ScottContinuous f}`.

## References

- Hongliang Lai and Dexue Zhang, *Complete and directed complete Ω-categories*, Theoretical
  Computer Science (2007), `doi:10.1016/j.tcs.2007.09.012`.
- Qi-Ye Zhang and Lei Fan, *Continuity in quantitative domains*, Fuzzy Sets and Systems (2005),
  `doi:10.1016/j.fss.2005.01.007`.
- Gerhard Gierz, Karl Heinrich Hofmann, Klaus Keimel, Jimmie D. Lawson, Michael W. Mislove, and
  Dana S. Scott, *A Compendium of Continuous Lattices*, Springer-Verlag, Berlin, 1980,
  `doi:10.1007/978-3-642-67678-9`.
-/

public section

open unitInterval

universe u

namespace PaperLib.Order

section BooleanCorrespondence

/-- Bundled fuzzy-order isomorphism $X \simeq_T Y$ preserving all fuzzy order degrees. -/
structure FuzzyOrderIso (X Y : Type*) [FuzzyRel X] [FuzzyRel Y] extends X ≃ Y where
  /-- Fuzzy relation degrees are preserved identically. -/
  map_hom' : ∀ x x' : X, FuzzyRel.hom (toEquiv x) (toEquiv x') = FuzzyRel.hom x x'

namespace FuzzyOrderIso

section
variable {X Y : Type*} [FuzzyRel X] [FuzzyRel Y]

/-- `EquivLike` instance for `FuzzyOrderIso`. -/
instance instEquivLike : EquivLike (FuzzyOrderIso X Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[simp, grind =] lemma coe_toEquiv (e : FuzzyOrderIso X Y) : (e.toEquiv : X → Y) = e := rfl

@[simp, grind =] lemma apply_symm_apply (e : FuzzyOrderIso X Y) (y : Y) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

@[simp, grind =] lemma symm_apply_apply (e : FuzzyOrderIso X Y) (x : X) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

@[simp, grind =] lemma map_hom (e : FuzzyOrderIso X Y) (x x' : X) :
    FuzzyRel.hom (e x) (e x') = FuzzyRel.hom x x' := e.map_hom' x x'

/-- Underlying `FuzzyOrderHom` of a `FuzzyOrderIso`. -/
@[expose] def toOrderHom (e : FuzzyOrderIso X Y) : FuzzyOrderHom X Y :=
  ⟨e, fun x x' ↦ (e.map_hom x x').ge⟩

/-- Inverse `FuzzyOrderIso`. -/
@[expose] def symm (e : FuzzyOrderIso X Y) : FuzzyOrderIso Y X where
  toEquiv := e.toEquiv.symm
  map_hom' y y' := by
    have h := (e.map_hom (e.toEquiv.symm y) (e.toEquiv.symm y')).symm
    rwa [← coe_toEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

end

end FuzzyOrderIso

namespace BooleanFuzzy

/-- $\{0, 1\}$-valued characteristic $T$-fuzzy lower set of a lower set $D \subseteq P$. -/
@[expose] noncomputable def charLowerSet (T : TNorm) {P : Type*} [PartialOrder P] (D : Set P)
    (hD : IsLowerSet D) : FuzzyLowerSet T (BooleanFuzzy P) where
  toFun x := by classical exact if x.val ∈ D then 1 else 0
  mul_hom_le' x y := by
    classical by_cases hxy : x.val ≤ y.val <;> by_cases hy : y.val ∈ D
    · simp only [BooleanFuzzy.hom_eq_one_iff.mpr hxy, hy, ↓reduceIte, T.one_left]
      split_ifs with hx <;> [exact le_rfl; exact absurd (hD hxy hy) hx]
    · simp only [hy, ↓reduceIte, T.zero_right]; exact bot_le
    · simp only [BooleanFuzzy.hom_eq_zero_iff.mpr hxy, T.zero_left]; exact bot_le
    · simp only [hy, ↓reduceIte, T.zero_right]; exact bot_le

@[simp, grind =] lemma charLowerSet_apply (T : TNorm) {P : Type*} [PartialOrder P] (D : Set P)
    (hD : IsLowerSet D) (x : BooleanFuzzy P) [Decidable (x.val ∈ D)] :
    charLowerSet T D hD x = if x.val ∈ D then 1 else 0 := by
  dsimp only [charLowerSet, FuzzyLowerSet.coe_mk]; congr 1

private lemma charLowerSet_eq_one_iff (T : TNorm) {P : Type*} [PartialOrder P] (D : Set P)
    (hD : IsLowerSet D) (x : P) :
    charLowerSet T D hD (BooleanFuzzy.of x) = 1 ↔ x ∈ D := by
  classical simp only [charLowerSet_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

private lemma charLowerSet_eq_zero_iff (T : TNorm) {P : Type*} [PartialOrder P] (D : Set P)
    (hD : IsLowerSet D) (x : P) :
    charLowerSet T D hD (BooleanFuzzy.of x) = 0 ↔ x ∉ D := by
  classical simp only [charLowerSet_apply, ite_eq_right_iff, one_ne_zero, imp_false]

/-- Lift a monotone map $f : D \to E$ to `BooleanFuzzy D → BooleanFuzzy E`. -/
@[expose] def map {D E : Type*} [Preorder D] [Preorder E] (f : D → E) (hf : Monotone f) :
    FuzzyOrderHom (BooleanFuzzy D) (BooleanFuzzy E) where
  toFun x := BooleanFuzzy.of (f x.val)
  hom_le_hom' x y := by
    classical by_cases hxy : x.val ≤ y.val
    · rw [BooleanFuzzy.hom_eq_one_iff.mpr hxy, BooleanFuzzy.hom_eq_one_iff.mpr (hf hxy)]
    · rw [BooleanFuzzy.hom_eq_zero_iff.mpr hxy]; exact bot_le

@[simp, grind =] lemma map_apply {D E : Type*} [Preorder D] [Preorder E] (f : D → E)
    (hf : Monotone f) (x : BooleanFuzzy D) : map f hf x = BooleanFuzzy.of (f x.val) := rfl

end BooleanFuzzy

section
variable {T : TNorm} (hT : PaperLib.TNorm.IsContinuous T)
include hT

private lemma exists_tail_le_of_generated_one {P ι : Type*} [PartialOrder P] [Preorder ι]
    {y : ι → BooleanFuzzy P} {x : P}
    (h1 : generatedLowerSet T hT y (BooleanFuzzy.of x) = 1) :
    ∃ i : ι, ∀ j : ι, i ≤ j → x ≤ (y j).val := by
  rw [generatedLowerSet_apply] at h1; by_contra hnot; push Not at hnot
  exact zero_ne_one ((le_antisymm (iSup_le fun i ↦ let ⟨j, hij, hj⟩ := hnot i
    (iInf₂_le j hij).trans (le_of_eq (BooleanFuzzy.hom_eq_zero_iff.mpr hj))) bot_le).symm.trans
    h1)

private lemma charLowerSet_subdeg_eq_one {P : Type*} [PartialOrder P] {D : Set P}
    (hD : IsLowerSet D) (ψ : FuzzyLowerSet T (BooleanFuzzy P))
    (hsub : ∀ d ∈ D, ψ (BooleanFuzzy.of d) = 1) :
    FuzzyLowerSet.subdeg (BooleanFuzzy.charLowerSet T D hD) ψ = 1 := by
  rw [FuzzyLowerSet.subdeg_eq_one_iff hT]; intro x; by_cases hx : x.val ∈ D
  · rw [(BooleanFuzzy.charLowerSet_eq_one_iff T D hD x.val).mpr hx, hsub x.val hx]
  · rw [(BooleanFuzzy.charLowerSet_eq_zero_iff T D hD x.val).mpr hx]; exact bot_le

private lemma charLowerSet_subdeg_principal_zero {P : Type*} [PartialOrder P] {D : Set P}
    (hD : IsLowerSet D) {z : P} (hd : ∃ d ∈ D, ¬ d ≤ z) :
    FuzzyLowerSet.subdeg (BooleanFuzzy.charLowerSet T D hD)
      (FuzzyLowerSet.principal T (BooleanFuzzy.of z)) = 0 := by
  obtain ⟨d, hdD, hdz⟩ := hd; refine le_antisymm ?_ bot_le
  have hle := iInf_le (fun x ↦ T.resid (BooleanFuzzy.charLowerSet T D hD x)
    (FuzzyLowerSet.principal T (BooleanFuzzy.of z) x)) (BooleanFuzzy.of d)
  rwa [(BooleanFuzzy.charLowerSet_eq_one_iff T D hD d).mpr hdD, FuzzyLowerSet.principal_apply,
    BooleanFuzzy.hom_eq_zero_iff.mpr hdz, hT.one_resid] at hle

/-- A fuzzy lower set $\varphi$ on `BooleanFuzzy P` is a canonical ideal if and only if it is
the $\{0, 1\}$-valued characteristic lower set of a nonempty directed lower set $D \subseteq P$. -/
theorem isCanonicalIdeal_booleanFuzzy_iff {P : Type*} [PartialOrder P]
    (φ : FuzzyLowerSet T (BooleanFuzzy P)) :
    IsCanonicalIdeal T φ ↔ ∃ (D : Set P) (_ : D.Nonempty) (_ : DirectedOn (· ≤ ·) D)
      (hD_low : IsLowerSet D), φ = BooleanFuzzy.charLowerSet T D hD_low := by
  constructor
  · intro hφ
    obtain ⟨ι, _, hDir, _, y, hy_fc, hy_gen⟩ := exists_forwardCauchy_of_isCanonicalIdeal hT hφ
    have h01 : ∀ x : P, φ (BooleanFuzzy.of x) = 0 ∨ φ (BooleanFuzzy.of x) = 1 := fun x ↦ by
      rw [hy_gen, generatedLowerSet_apply]
      by_cases h1 : ∃ i : ι, ∀ j : ι, i ≤ j → x ≤ (y j).val
      · obtain ⟨i, hi⟩ := h1; exact Or.inr (le_antisymm (iSup_le fun k ↦
          iInf_le_of_le k (iInf_le_of_le le_rfl le_one')) (le_iSup_of_le i (le_iInf fun j ↦
          le_iInf fun hij ↦ by rw [BooleanFuzzy.hom_eq_one_iff.mpr (hi j hij)])))
      · push Not at h1; exact Or.inl (le_antisymm (iSup_le fun i ↦ let ⟨j, hij, hj⟩ := h1 i
          (iInf₂_le j hij).trans (le_of_eq (BooleanFuzzy.hom_eq_zero_iff.mpr hj))) bot_le)
    let D : Set P := {x : P | 0 < φ (BooleanFuzzy.of x)}
    have hD_low : IsLowerSet D := fun x y' hxy hx ↦ lt_of_lt_of_le zero_lt_one (by
      simpa only [BooleanFuzzy.hom_eq_one_iff.mpr hxy, (h01 x).resolve_left (ne_of_gt hx),
        T.one_left] using φ.mul_hom_le (BooleanFuzzy.of y') (BooleanFuzzy.of x))
    have hD_ne : D.Nonempty := by
      by_contra hnone; rw [Set.not_nonempty_iff_eq_empty] at hnone
      exact zero_ne_one ((le_antisymm (iSup_le fun x ↦ le_of_eq (by
        by_contra hne; have hm : x.val ∈ D := lt_of_le_of_ne bot_le (Ne.symm hne)
        rwa [hnone] at hm))
        bot_le).symm.trans (FuzzyIdeal.iSup_eq_one hT ⟨φ, hφ⟩))
    have hD_dir : DirectedOn (· ≤ ·) D := fun x₁ hx₁ x₂ hx₂ ↦ by
      obtain ⟨i₀, hi₀⟩ := (isForwardCauchy_iff_forall_lt y).mp hy_fc 0 zero_lt_one
      obtain ⟨i₁, hi₁⟩ := exists_tail_le_of_generated_one hT
        (hy_gen ▸ (h01 x₁).resolve_left (ne_of_gt hx₁))
      obtain ⟨i₂, hi₂⟩ := exists_tail_le_of_generated_one hT
        (hy_gen ▸ (h01 x₂).resolve_left (ne_of_gt hx₂))
      obtain ⟨i₀₁, hi₀₀₁, hi₁₀₁⟩ := hDir.directed i₀ i₁
      obtain ⟨i, hi₀₁i, hi₂i⟩ := hDir.directed i₀₁ i₂
      refine ⟨(y i).val,
        show 0 < φ (BooleanFuzzy.of (y i).val) from lt_of_lt_of_le zero_lt_one ?_,
        hi₁ i (hi₁₀₁.trans hi₀₁i), hi₂ i hi₂i⟩
      rw [hy_gen, generatedLowerSet_apply]
      refine le_iSup_of_le i (le_iInf fun j ↦ le_iInf fun hij ↦ ?_)
      have hpos := hi₀ i j (hi₀₀₁.trans hi₀₁i) hij
      exact le_of_eq (BooleanFuzzy.hom_eq_one_iff.mpr (by
        by_contra hn; rw [BooleanFuzzy.hom_eq_zero_iff.mpr hn] at hpos
        exact lt_irrefl 0 hpos)).symm
    refine ⟨D, hD_ne, hD_dir, hD_low, FuzzyLowerSet.ext_coe fun x ↦ ?_⟩
    rcases h01 x.val with h0 | h1
    · exact h0.trans ((BooleanFuzzy.charLowerSet_eq_zero_iff T D hD_low x.val).mpr fun hx ↦ by
        change 0 < φ (BooleanFuzzy.of x.val) at hx; rw [h0] at hx; exact lt_irrefl 0 hx).symm
    · exact h1.trans ((BooleanFuzzy.charLowerSet_eq_one_iff T D hD_low x.val).mpr
        (show 0 < φ (BooleanFuzzy.of x.val) from h1 ▸ zero_lt_one)).symm
  · rintro ⟨D, hD_ne, hD_dir, hD_low, rfl⟩
    let ι := {x : P // x ∈ D}; have : Nonempty ι := hD_ne.to_subtype
    have : IsDirected ι (· ≤ ·) := ⟨fun a b ↦
      let ⟨c, hc, hac, hbc⟩ := hD_dir a.1 a.2 b.1 b.2; ⟨⟨c, hc⟩, hac, hbc⟩⟩
    let x : ι → BooleanFuzzy P := fun d ↦ BooleanFuzzy.of d.1
    have hx_fc : IsForwardCauchy x := (isForwardCauchy_iff_forall_lt x).mpr fun _ _ ↦
      let ⟨d₀⟩ := ‹Nonempty ι›; ⟨d₀, fun j k _ hjk ↦ by
        change _ < FuzzyRel.hom (BooleanFuzzy.of j.1) (BooleanFuzzy.of k.1)
        rwa [BooleanFuzzy.hom_eq_one_iff.mpr (Subtype.coe_le_coe.mpr hjk)]⟩
    rw [show BooleanFuzzy.charLowerSet T D hD_low = generatedLowerSet T hT x from
      FuzzyLowerSet.ext_coe fun z ↦ by
        rw [generatedLowerSet_apply]; by_cases hz : z.val ∈ D
        · rw [(BooleanFuzzy.charLowerSet_eq_one_iff T D hD_low z.val).mpr hz]
          exact le_antisymm (le_iSup_of_le ⟨z.val, hz⟩ (le_iInf fun _ ↦ le_iInf fun hj ↦
            le_of_eq (BooleanFuzzy.hom_eq_one_iff.mpr hj).symm))
            (iSup_le fun i ↦ iInf_le_of_le i (iInf_le_of_le le_rfl le_one'))
        · rw [(BooleanFuzzy.charLowerSet_eq_zero_iff T D hD_low z.val).mpr hz]
          exact le_antisymm bot_le (iSup_le fun i ↦ (iInf₂_le i le_rfl).trans
            (le_of_eq (BooleanFuzzy.hom_eq_zero_iff.mpr fun hle ↦ hz (hD_low hle i.2))))]
    exact isCanonicalIdeal_generatedLowerSet hT hx_fc

/-- `IsFuzzyIdeal` characterization of `isCanonicalIdeal_booleanFuzzy_iff` in the same
universe. -/
theorem isFuzzyIdeal_booleanFuzzy_iff {P : Type u} [PartialOrder P]
    (φ : FuzzyLowerSet T (BooleanFuzzy P)) :
    IsFuzzyIdeal T hT φ ↔ ∃ (D : Set P) (_ : D.Nonempty) (_ : DirectedOn (· ≤ ·) D)
      (hD_low : IsLowerSet D), φ = BooleanFuzzy.charLowerSet T D hD_low :=
  (isFuzzyIdeal_iff_isCanonicalIdeal hT φ).trans (isCanonicalIdeal_booleanFuzzy_iff hT φ)

omit hT in
private lemma directed_downClosure {P : Type*} [Preorder P] {D : Set P} (hD_ne : D.Nonempty)
    (hD_dir : DirectedOn (· ≤ ·) D) : let D' : Set P := {x : P | ∃ d ∈ D, x ≤ d}
    D'.Nonempty ∧ DirectedOn (· ≤ ·) D' ∧ IsLowerSet D' :=
  ⟨let ⟨d, hd⟩ := hD_ne; ⟨d, d, hd, le_rfl⟩,
   fun _ ⟨dx, hdx, hxx⟩ _ ⟨dy, hdy, hyy⟩ ↦
    let ⟨d, hd, hxd, hyd⟩ := hD_dir dx hdx dy hdy
    ⟨d, ⟨d, hd, le_rfl⟩, hxx.trans hxd, hyy.trans hyd⟩,
   fun _ _ hxy ⟨d, hd, hyd⟩ ↦ ⟨d, hd, hxy.trans hyd⟩⟩

private lemma isFuzzySup_charLowerSet_iff {P : Type*} [PartialOrder P] {D : Set P}
    (hD : IsLowerSet D) (c : P) :
    IsFuzzySup T (BooleanFuzzy.charLowerSet T D hD) (BooleanFuzzy.of c) ↔ IsLUB D c := by
  refine ⟨fun hc ↦ ⟨fun d hd ↦ ?_, fun b hb ↦ BooleanFuzzy.hom_eq_one_iff.mp
    ((charLowerSet_subdeg_eq_one hT hD (FuzzyLowerSet.principal T (BooleanFuzzy.of b))
      fun d hd ↦ BooleanFuzzy.hom_eq_one_iff.mpr (hb hd)) ▸ hc (BooleanFuzzy.of b))⟩,
    fun hLUB z ↦ ?_⟩
  · have hle := hc.le_hom hT (BooleanFuzzy.of d)
    rw [(BooleanFuzzy.charLowerSet_eq_one_iff T D hD d).mpr hd] at hle
    exact BooleanFuzzy.hom_eq_one_iff.mp (le_antisymm le_one' hle)
  · by_cases hcz : c ≤ z.val
    · rw [BooleanFuzzy.hom_eq_one_iff.mpr hcz]
      exact (charLowerSet_subdeg_eq_one hT hD (FuzzyLowerSet.principal T z) fun d hd ↦
        BooleanFuzzy.hom_eq_one_iff.mpr ((hLUB.1 hd).trans hcz)).symm
    · rw [BooleanFuzzy.hom_eq_zero_iff.mpr hcz]
      exact (charLowerSet_subdeg_principal_zero hT hD
        (by by_contra h; push Not at h; exact hcz (hLUB.2 h))).symm

/-- `BooleanFuzzy P` is Yoneda complete iff $P$ is directed-complete
(`Order.IsDirectedComplete P`). -/
theorem isYonedaComplete_booleanFuzzy_iff (P : Type*) [PartialOrder P] :
    IsYonedaComplete T (BooleanFuzzy P) ↔ _root_.Order.IsDirectedComplete P := by
  rw [isYonedaComplete_iff, _root_.Order.isDirectedComplete_iff]; constructor
  · intro h D hD_ne hD_dir
    obtain ⟨hD'_ne, hD'_dir, hD'_low⟩ := directed_downClosure hD_ne hD_dir
    obtain ⟨c, hc⟩ := h (FuzzyIdeal.mk _
      ((isCanonicalIdeal_booleanFuzzy_iff hT _).mpr ⟨_, hD'_ne, hD'_dir, hD'_low, rfl⟩))
    have hLUB' := (isFuzzySup_charLowerSet_iff hT hD'_low c.val).mp hc
    exact ⟨c.val, fun d hd ↦ hLUB'.1 ⟨d, hd, le_rfl⟩,
      fun b hb ↦ hLUB'.2 fun _ ⟨d, hd, hxd⟩ ↦ hxd.trans (hb hd)⟩
  · intro h φ
    obtain ⟨D, hD_ne, hD_dir, hD_low, hφ⟩ :=
      (isCanonicalIdeal_booleanFuzzy_iff hT φ.toLowerSet).mp φ.isCanonical
    obtain ⟨c, hc⟩ := h hD_ne hD_dir
    exact ⟨BooleanFuzzy.of c, hφ ▸ (isFuzzySup_charLowerSet_iff hT hD_low c).mpr hc⟩

/-- In `BooleanFuzzy P`, every way-below degree `wayBelowDeg T x y` is Boolean ($0$ or $1$). -/
theorem wayBelowDeg_booleanFuzzy_eq_zero_or_one {P : Type*} [PartialOrder P]
    [IsYonedaComplete T (BooleanFuzzy P)] (x y : BooleanFuzzy P) :
    wayBelowDeg T x y = 0 ∨ wayBelowDeg T x y = 1 := by
  rw [wayBelowDeg_def]
  by_cases h1 : ∀ φ : FuzzyIdeal T (BooleanFuzzy P),
      FuzzyRel.hom y (idealSup T φ) = 1 → φ x = 1
  · right; refine le_antisymm le_one' (le_iInf fun φ ↦ ?_)
    by_cases hy : FuzzyRel.hom y (idealSup T φ) = 1
    · rw [hy, h1 φ hy, hT.resid_self]
    · rw [BooleanFuzzy.hom_eq_zero_iff.mpr fun hle ↦ hy (BooleanFuzzy.hom_eq_one_iff.mpr hle),
        hT.zero_resid]
  · left; push Not at h1; obtain ⟨φ, hy1, hxne⟩ := h1
    obtain ⟨D, _, _, hD_low, hφ⟩ :=
      (isCanonicalIdeal_booleanFuzzy_iff hT φ.toLowerSet).mp φ.isCanonical
    have hx0 : φ x = 0 := by
      rw [← FuzzyIdeal.toLowerSet_apply φ x, hφ] at hxne ⊢
      exact (BooleanFuzzy.charLowerSet_eq_zero_iff T D hD_low x.val).mpr fun hx ↦
        hxne ((BooleanFuzzy.charLowerSet_eq_one_iff T D hD_low x.val).mpr hx)
    exact le_antisymm ((iInf_le _ φ).trans (by rw [hy1, hx0, hT.one_resid])) bot_le

/-- In `BooleanFuzzy P`, `wayBelowDeg T (of x) (of y) = 1` if and only if $x \ll y$ in $P$. -/
theorem wayBelowDeg_booleanFuzzy_eq_one_iff {P : Type*} [PartialOrder P]
    [IsYonedaComplete T (BooleanFuzzy P)] (x y : P) :
    wayBelowDeg T (BooleanFuzzy.of x) (BooleanFuzzy.of y) = 1 ↔ _root_.Order.WayBelow x y := by
  constructor
  · intro h1 D u hD_ne hD_dir hD_lub hyu
    obtain ⟨hD'_ne, hD'_dir, hD'_low⟩ := directed_downClosure hD_ne hD_dir
    let φ : FuzzyIdeal T (BooleanFuzzy P) := FuzzyIdeal.mk _
      ((isCanonicalIdeal_booleanFuzzy_iff hT _).mpr ⟨_, hD'_ne, hD'_dir, hD'_low, rfl⟩)
    have hsup : idealSup T φ = BooleanFuzzy.of u := idealSup_eq_of_isFuzzySup
      ((isFuzzySup_charLowerSet_iff hT hD'_low u).mpr
        ⟨fun _ ⟨d, hd, hzd⟩ ↦ hzd.trans (hD_lub.1 hd),
         fun b hb ↦ hD_lub.2 fun d hd ↦ hb ⟨d, hd, le_rfl⟩⟩)
    have hle := h1.ge.trans (iInf_le (fun ψ : FuzzyIdeal T (BooleanFuzzy P) ↦
      T.resid (FuzzyRel.hom (BooleanFuzzy.of y) (idealSup T ψ)) (ψ (BooleanFuzzy.of x))) φ)
    rw [hsup, BooleanFuzzy.hom_eq_one_iff.mpr hyu, hT.one_resid] at hle
    exact (BooleanFuzzy.charLowerSet_eq_one_iff T _ hD'_low x).mp (le_antisymm le_one' hle)
  · intro hwb; rw [wayBelowDeg_def]; refine le_antisymm le_one' (le_iInf fun φ ↦ ?_)
    obtain ⟨D, hD_ne, hD_dir, hD_low, hφ⟩ :=
      (isCanonicalIdeal_booleanFuzzy_iff hT φ.toLowerSet).mp φ.isCanonical
    have hLUB : IsLUB D (idealSup T φ).val := (isFuzzySup_charLowerSet_iff hT hD_low _).mp
      (by simpa only [← hφ, FuzzyIdeal.toLowerSet_apply] using isFuzzySup_idealSup T φ)
    by_cases hy : y ≤ (idealSup T φ).val
    · obtain ⟨d, hd, hxd⟩ := hwb (idealSup T φ).val hD_ne hD_dir hLUB hy
      rw [BooleanFuzzy.hom_eq_one_iff.mpr hy, show φ (BooleanFuzzy.of x) = 1 from by
        rw [← FuzzyIdeal.toLowerSet_apply φ _, hφ]
        exact (BooleanFuzzy.charLowerSet_eq_one_iff T D hD_low x).mpr (hD_low hxd hd),
        hT.resid_self]
    · rw [BooleanFuzzy.hom_eq_zero_iff.mpr hy, hT.zero_resid]

/-- `BooleanFuzzy P` is a continuous quantitative domain iff $P$ is a continuous poset. -/
theorem isContinuousFuzzyOrder_booleanFuzzy_iff (P : Type*) [PartialOrder P]
    [IsYonedaComplete T (BooleanFuzzy P)] :
    IsContinuousFuzzyOrder T hT (BooleanFuzzy P) ↔ _root_.Order.IsContinuousPreorder P := by
  rw [isContinuousFuzzyOrder_iff, _root_.Order.isContinuousPreorder_iff]
  have hS : ∀ y : P, IsLowerSet {x : P | _root_.Order.WayBelow x y} :=
    fun _ _ _ h₁ (h₂ : _root_.Order.WayBelow _ _) ↦ _root_.Order.WayBelow.mono h₁ h₂ le_rfl
  constructor
  · intro h; have hdec (y : P) := (isCanonicalIdeal_booleanFuzzy_iff hT _).mp
      ((isFuzzyIdeal_iff_isCanonicalIdeal hT _).mp (h (BooleanFuzzy.of y)).1)
    have hD : ∀ y : P, (hdec y).choose = {x : P | _root_.Order.WayBelow x y} := fun y ↦ by
      ext x; obtain ⟨_, _, hD_low, heq⟩ := (hdec y).choose_spec
      exact (BooleanFuzzy.charLowerSet_eq_one_iff T _ hD_low x).symm.trans (by
        rw [← heq, wayBelowLowerSet_apply, wayBelowDeg_booleanFuzzy_eq_one_iff hT x y]; rfl)
    refine ⟨fun y ↦ hD y ▸ (hdec y).choose_spec.1,
      fun y ↦ hD y ▸ (hdec y).choose_spec.2.1, fun y ↦ ?_⟩
    obtain ⟨_, _, hD_low, heq⟩ := (hdec y).choose_spec
    exact hD y ▸ (isFuzzySup_charLowerSet_iff hT hD_low y).mp (heq ▸ (h (BooleanFuzzy.of y)).2)
  · rintro ⟨hne, hdir, hlub⟩ y
    rw [show wayBelowLowerSet T hT (BooleanFuzzy.of y.val) =
        BooleanFuzzy.charLowerSet T {x : P | _root_.Order.WayBelow x y.val} (hS y.val) from
      FuzzyLowerSet.ext_coe fun x ↦ by
        rw [wayBelowLowerSet_apply]
        rcases wayBelowDeg_booleanFuzzy_eq_zero_or_one hT x (BooleanFuzzy.of y.val) with h0 | h1
        · rw [h0, ((BooleanFuzzy.charLowerSet_eq_zero_iff T _ (hS y.val) x.val).mpr fun hwb ↦
            zero_ne_one
              (h0.symm.trans ((wayBelowDeg_booleanFuzzy_eq_one_iff hT _ _).mpr hwb))).symm]
        · rw [h1, ((BooleanFuzzy.charLowerSet_eq_one_iff T _ (hS y.val) x.val).mpr
            ((wayBelowDeg_booleanFuzzy_eq_one_iff hT _ _).mp h1)).symm]]
    exact ⟨(isFuzzyIdeal_iff_isCanonicalIdeal hT _).mpr
        ((isCanonicalIdeal_booleanFuzzy_iff hT _).mpr ⟨_, hne y.val, hdir y.val, _, rfl⟩),
      (isFuzzySup_charLowerSet_iff hT _ y.val).mpr (hlub y.val)⟩

/-- `BooleanFuzzy.map f hf` is Yoneda continuous if and only if $f$ is Scott continuous. -/
theorem isYonedaContinuous_booleanFuzzy_iff {D E : Type*} [PartialOrder D] [PartialOrder E]
    (f : D → E) (hf : Monotone f) :
    IsYonedaContinuous T (BooleanFuzzy.map f hf) ↔ ScottContinuous f := by
  constructor
  · intro hcont S hS_ne hS_dir a ha
    obtain ⟨hS'_ne, hS'_dir, hS'_low⟩ := directed_downClosure hS_ne hS_dir
    have hcan : IsCanonicalIdeal T (BooleanFuzzy.charLowerSet T _ hS'_low) :=
      (isCanonicalIdeal_booleanFuzzy_iff hT _).mpr ⟨_, hS'_ne, hS'_dir, hS'_low, rfl⟩
    have hsup : IsFuzzySup T (BooleanFuzzy.charLowerSet T _ hS'_low) (BooleanFuzzy.of a) :=
      (isFuzzySup_charLowerSet_iff hT hS'_low a).mpr
        ⟨fun _ ⟨s, hs, hxs⟩ ↦ hxs.trans (ha.1 hs),
         fun b hb ↦ ha.2 fun s hs ↦ hb ⟨s, hs, le_rfl⟩⟩
    refine ⟨by rintro _ ⟨s, hs, rfl⟩; exact hf (ha.1 hs),
      fun b hb ↦ BooleanFuzzy.hom_eq_one_iff.mp ?_⟩
    have hcb := hcont (FuzzyIdeal.mk _ hcan) (BooleanFuzzy.of a) hsup (BooleanFuzzy.of b)
    rwa [FuzzyIdeal.toLowerSet_mk, charLowerSet_subdeg_eq_one hT hS'_low
      ((BooleanFuzzy.map f hf).inverseImage T (FuzzyLowerSet.principal T (BooleanFuzzy.of b)))
      fun _ ⟨s, hs, hxs⟩ ↦
        BooleanFuzzy.hom_eq_one_iff.mpr ((hf hxs).trans (hb ⟨s, hs, rfl⟩)),
      BooleanFuzzy.map_apply] at hcb
  · intro hscott φ c hc z
    obtain ⟨S, hS_ne, hS_dir, hS_low, hφ⟩ :=
      (isCanonicalIdeal_booleanFuzzy_iff hT φ.toLowerSet).mp φ.isCanonical
    have hfc_lub : IsLUB (f '' S) (f c.val) := hscott hS_ne hS_dir
      ((isFuzzySup_charLowerSet_iff hT hS_low c.val).mp
        (by simpa only [← hφ, FuzzyIdeal.toLowerSet_apply] using hc))
    by_cases hfz : f c.val ≤ z.val
    · rw [BooleanFuzzy.map_apply, BooleanFuzzy.hom_eq_one_iff.mpr hfz]
      exact (hφ ▸ charLowerSet_subdeg_eq_one hT hS_low
        ((BooleanFuzzy.map f hf).inverseImage T (FuzzyLowerSet.principal T z))
        fun x hx ↦ BooleanFuzzy.hom_eq_one_iff.mpr ((hfc_lub.1 ⟨x, hx, rfl⟩).trans hfz)).symm
    · rw [BooleanFuzzy.map_apply, BooleanFuzzy.hom_eq_zero_iff.mpr hfz]
      obtain ⟨s, hs, hfsz⟩ : ∃ s ∈ S, ¬ f s ≤ z.val := by
        by_contra hall; push Not at hall
        exact hfz (hfc_lub.2 fun _ ⟨s, hs, heq⟩ ↦ heq ▸ hall s hs)
      have hle := iInf_le (fun x ↦ T.resid (φ.toLowerSet x)
        ((BooleanFuzzy.map f hf).inverseImage T (FuzzyLowerSet.principal T z) x))
        (BooleanFuzzy.of s)
      rw [hφ, (BooleanFuzzy.charLowerSet_eq_one_iff T S hS_low s).mpr hs,
        FuzzyOrderHom.inverseImage_apply, FuzzyLowerSet.principal_apply, BooleanFuzzy.map_apply,
        BooleanFuzzy.hom_eq_zero_iff.mpr hfsz, hT.one_resid] at hle
      exact le_antisymm bot_le (by simpa only [FuzzyLowerSet.subdeg_def, hφ] using hle)

end

/-- Fuzzy-order isomorphism between `FuzzyContHom T (BooleanFuzzy D) (BooleanFuzzy E)` and
`BooleanFuzzy {f : D → E // ScottContinuous f}`. -/
@[expose] noncomputable def fuzzyContHomBooleanFuzzyIso (T : TNorm)
  (hT : PaperLib.TNorm.IsContinuous T)
    (D E : Type*) [PartialOrder D] [PartialOrder E] :
    FuzzyOrderIso (FuzzyContHom T (BooleanFuzzy D) (BooleanFuzzy E))
      (BooleanFuzzy {f : D → E // ScottContinuous f}) where
  toFun g := BooleanFuzzy.of ⟨fun x ↦ (g (BooleanFuzzy.of x)).val,
    (isYonedaContinuous_booleanFuzzy_iff hT (fun x ↦ (g (BooleanFuzzy.of x)).val) fun x y hxy ↦
      BooleanFuzzy.hom_eq_one_iff.mp (le_antisymm le_one'
        ((BooleanFuzzy.hom_eq_one_iff.mpr hxy) ▸
          g.hom_le_hom (BooleanFuzzy.of x) (BooleanFuzzy.of y)))).mp g.isContinuous⟩
  invFun f := FuzzyContHom.mk (BooleanFuzzy.map f.val.1 f.val.2.monotone)
    ((isYonedaContinuous_booleanFuzzy_iff hT f.val.1 f.val.2.monotone).mpr f.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_hom' g₁ g₂ := by
    classical
    by_cases hle : ∀ x : D, (g₁ (BooleanFuzzy.of x)).val ≤ (g₂ (BooleanFuzzy.of x)).val
    · rw [fuzzyContHom_hom_apply, BooleanFuzzy.hom_eq_one_iff.mpr (fun x ↦ hle x)]
      exact le_antisymm (le_iInf fun x : BooleanFuzzy D ↦
        le_of_eq (BooleanFuzzy.hom_eq_one_iff.mpr (hle x.val)).symm) le_one'
    · rw [fuzzyContHom_hom_apply, BooleanFuzzy.hom_eq_zero_iff.mpr hle]
      push Not at hle; obtain ⟨x, hx⟩ := hle
      exact le_antisymm bot_le
        ((iInf_le (fun y : BooleanFuzzy D ↦ FuzzyRel.hom (g₁ y) (g₂ y))
          (BooleanFuzzy.of x)).trans (le_of_eq (BooleanFuzzy.hom_eq_zero_iff.mpr hx)))

end BooleanCorrespondence

end PaperLib.Order
