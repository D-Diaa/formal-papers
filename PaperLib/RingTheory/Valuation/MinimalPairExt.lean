module

public import PaperLib.RingTheory.Valuation.ResidueTranscendental
public import Mathlib.FieldTheory.AlgebraicClosure

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.IntermediateField
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Minimal Pairs of Definition for Residue-Transcendental Valuations

This module develops minimal pairs of definition `(α, γ)` for residue-transcendental valuations
on simple transcendental field extensions, together with existence, divisible-hull lifting,
base-field and AP88 radius-ball invariance, small-degree polynomial evaluation invariance
(Dutta's Lemma 6.1), and the APZ center-residue inclusion `k(α)v ≤ k(X)v`:

- `AddValuation.IsMinimalPair`: algebraic centers `α ∈ algebraicClosure k Ω` maximizing
  `w (X - α)` with minimal degree `[k(α) : k]`, accompanied by `_def`, `_iff`, and field accessors.
- `AddValuation.exists_isMinimalPair` and
  `AddValuation.exists_divisibleHull_extension_and_isMinimalPair`: existence of minimal pairs
  over algebraically closed fields and lifting of arbitrary residue-transcendental valuations via
  divisible hulls.
- `AddValuation.IsMinimalPair.of_isAlgebraic_mem`,
  `AddValuation.IsMinimalPair.of_isAlgebraic_of_coe_eq`,
  `AddValuation.IsMinimalPair.of_sub_le`, and
  `AddValuation.IsMinimalPair.of_sub_le_of_mem_bot`: invariance under algebraic base extensions and
  the Alexandru–Popescu (AP88) radius-ball equivalence.
- `AddValuation.IsMinimalPair.map_aeval_eq_of_natDegree_lt`,
  `AddValuation.IsMinimalPair.div_residue_mem_of_natDegree_lt`,
  `AddValuation.IsMinimalPair.exists_poly_map_aeval_eq`, and
  `AddValuation.IsMinimalPair.residueIntermediateField_adjoin_center_le`: valuation invariance for
  polynomials of degree `< [k(α) : k]`, Dutta's Lemma 6.1, and the residue subfield inclusion
  `k(α)v ≤ k(X)v`.

## Main declarations

- `AddValuation.IsMinimalPair`, `AddValuation.isMinimalPair_def`,
  `AddValuation.isMinimalPair_iff`, `AddValuation.IsMinimalPair.val_sub_eq`,
  `AddValuation.IsMinimalPair.le_val`, `AddValuation.IsMinimalPair.finrank_le`,
  `AddValuation.IsMinimalPair.val_le_self`: minimal pair predicate and accessors.
- `AddValuation.exists_transcendental_mem_residueIntermediateField_adjoin_simple`,
  `AddValuation.exists_isMinimalPair`,
  `AddValuation.exists_divisibleHull_extension_and_isMinimalPair`: residue transcendence witness,
  existence, and divisible-hull prolongation.
- `AddValuation.IsMinimalPair.of_isAlgebraic_mem`,
  `AddValuation.IsMinimalPair.of_isAlgebraic_of_coe_eq`,
  `AddValuation.IsMinimalPair.of_sub_le`,
  `AddValuation.IsMinimalPair.of_sub_le_of_mem_bot`: algebraic base shift and AP88 equivalence.
- `AddValuation.IsMinimalPair.map_aeval_eq_of_natDegree_lt`,
  `AddValuation.IsMinimalPair.div_residue_mem_of_natDegree_lt`,
  `AddValuation.IsMinimalPair.exists_poly_map_aeval_eq`,
  `AddValuation.IsMinimalPair.residueIntermediateField_adjoin_center_le`: small-degree polynomial
  evaluation and center-residue inclusion.
-/

public section

open IsLocalRing Polynomial
open scoped Cardinal IntermediateField

namespace AddValuation

/-! ### 1. Minimal Pairs and Basic Ultrametric Helpers -/

section MinimalPairDef

/-- A pair `(α, γ)` with `α ∈ algebraicClosure k Ω` and `γ : Γ` is a *minimal pair of
definition* for `(w, X)` over `k` if `w (X - α) = γ`, `w (X - d) ≤ γ` for all
`d ∈ algebraicClosure k Ω`, and `[k(α) : k] ≤ [k(β) : k]` for every `β ∈ algebraicClosure k Ω`
attaining `w (X - β) = γ`. -/
def IsMinimalPair (k : Type*) {Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) (X : Ω)
    (α : _root_.algebraicClosure k Ω) (γ : Γ) : Prop :=
  w (X - (α : Ω)) = (γ : WithTop Γ) ∧
    (∀ d : _root_.algebraicClosure k Ω, w (X - (d : Ω)) ≤ (γ : WithTop Γ)) ∧
    (∀ β : _root_.algebraicClosure k Ω,
      w (X - (β : Ω)) = (γ : WithTop Γ) →
        Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) ≤
          Module.finrank k (k⟮(β : Ω)⟯ : IntermediateField k Ω))

theorem isMinimalPair_def (k : Type*) {Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) (X : Ω)
    (α : _root_.algebraicClosure k Ω) (γ : Γ) :
    w.IsMinimalPair k X α γ =
      (w (X - (α : Ω)) = (γ : WithTop Γ) ∧
        (∀ d : _root_.algebraicClosure k Ω, w (X - (d : Ω)) ≤ (γ : WithTop Γ)) ∧
        (∀ β : _root_.algebraicClosure k Ω,
          w (X - (β : Ω)) = (γ : WithTop Γ) →
            Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) ≤
              Module.finrank k (k⟮(β : Ω)⟯ : IntermediateField k Ω))) := by
  rfl

@[simp, grind =]
theorem isMinimalPair_iff (k : Type*) {Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) (X : Ω)
    (α : _root_.algebraicClosure k Ω) (γ : Γ) :
    w.IsMinimalPair k X α γ ↔
      w (X - (α : Ω)) = (γ : WithTop Γ) ∧
        (∀ d : _root_.algebraicClosure k Ω, w (X - (d : Ω)) ≤ (γ : WithTop Γ)) ∧
        (∀ β : _root_.algebraicClosure k Ω,
          w (X - (β : Ω)) = (γ : WithTop Γ) →
            Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) ≤
              Module.finrank k (k⟮(β : Ω)⟯ : IntermediateField k Ω)) :=
  Iff.rfl

end MinimalPairDef

namespace IsMinimalPair

section Accessors

variable {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}

theorem val_sub_eq (h : w.IsMinimalPair k X α γ) :
    w (X - (α : Ω)) = (γ : WithTop Γ) := h.1

theorem le_val (h : w.IsMinimalPair k X α γ) (d : _root_.algebraicClosure k Ω) :
    w (X - (d : Ω)) ≤ (γ : WithTop Γ) := h.2.1 d

theorem finrank_le (h : w.IsMinimalPair k X α γ) {β : _root_.algebraicClosure k Ω}
    (hβ : w (X - (β : Ω)) = (γ : WithTop Γ)) :
    Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) ≤
      Module.finrank k (k⟮(β : Ω)⟯ : IntermediateField k Ω) :=
  h.2.2 β hβ

theorem val_le_self (h : w.IsMinimalPair k X α γ) : w X ≤ (γ : WithTop Γ) := by
  simpa using h.le_val 0

end Accessors

end IsMinimalPair

section Helpers

private lemma map_multiset_prod_map {α R Γ₀ : Type*} [CommRing R]
    [LinearOrderedAddCommMonoidWithTop Γ₀] (w : AddValuation R Γ₀) (m : Multiset α)
    (f : α → R) : w (m.map f).prod = (m.map (fun x ↦ w (f x))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [w.map_mul, ih]

private lemma coe_sub_coe_ne_top_of_lt {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] {a b : WithTop Γ} (ha : a ≠ ⊤) (h : a < b) : 0 < b - a := by
  lift a to Γ using ha
  cases b with
  | top => simp
  | coe β =>
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero, WithTop.coe_lt_coe,
      sub_pos]
    exact WithTop.coe_lt_coe.mp h

private lemma residue_multiset_prod_eq_one {Ω Γ : Type*} [Field Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) {ι : Type*} (m : Multiset ι) (f : ι → Ω)
    (hmem : ∀ x ∈ m, f x ∈ w.valuationSubring)
    (hres : ∀ x (hx : x ∈ m), IsLocalRing.residue w.valuationSubring ⟨f x, hmem x hx⟩ = 1) :
    ∃ hprod : (m.map f).prod ∈ w.valuationSubring,
      IsLocalRing.residue w.valuationSubring ⟨(m.map f).prod, hprod⟩ = 1 := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨w.valuationSubring.one_mem, _root_.map_one (IsLocalRing.residue _)⟩
  | cons a s ih =>
    have ha := hmem a (Multiset.mem_cons_self a s)
    obtain ⟨hs, hrs⟩ := ih (fun x hx ↦ hmem x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ hres x (Multiset.mem_cons_of_mem hx))
    have hcons : (Multiset.map f (a ::ₘ s)).prod ∈ w.valuationSubring := by
      rw [Multiset.map_cons, Multiset.prod_cons]; exact mul_mem ha hs
    refine ⟨hcons, ?_⟩
    have hmul : (⟨(Multiset.map f (a ::ₘ s)).prod, hcons⟩ : w.valuationSubring) =
        ⟨f a, ha⟩ * ⟨(s.map f).prod, hs⟩ := Subtype.ext (by simp)
    rw [hmul, _root_.map_mul, hres a (Multiset.mem_cons_self a s), hrs, mul_one]

private lemma residue_sub_div_sub_eq_one {Ω Γ : Type*} [Field Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) {X d β : Ω} (hdβ : d - β ≠ 0) (hlt : w (X - β) < w (X - d))
    (hXβ : X - β ≠ 0) :
    ∃ hmem : (X - β) / (d - β) ∈ w.valuationSubring,
      IsLocalRing.residue w.valuationSubring ⟨(X - β) / (d - β), hmem⟩ = 1 := by
  have hd_sub_val : w (d - β) = w (X - β) := by
    rw [show d - β = (X - β) - (X - d) by ring]; exact w.map_sub_eq_of_lt_left hlt
  have hpos : 0 < w ((X - d) / (d - β)) := by
    rw [w.map_div, hd_sub_val]; exact coe_sub_coe_ne_top_of_lt (w.ne_top_iff.mpr hXβ) hlt
  have hdiv_eq : (X - β) / (d - β) = 1 + (X - d) / (d - β) := by field_simp [hdβ]; ring
  have hmem : (X - β) / (d - β) ∈ w.valuationSubring := by
    rw [w.mem_valuationSubring_iff, hdiv_eq]; exact w.map_le_add (by rw [w.map_one]) hpos.le
  refine ⟨hmem, ?_⟩
  rw [← sub_eq_zero, show (1 : w.ResidueField) = IsLocalRing.residue w.valuationSubring 1 from
    (_root_.map_one _).symm, ← _root_.map_sub, w.residue_eq_zero_iff]
  change 0 < w ((X - β) / (d - β) - 1)
  rwa [hdiv_eq, add_sub_cancel_left]

private lemma multiset_prod_sub_eq_mul_div {Ω ι : Type*} [Field Ω] (m : Multiset ι) (f g : ι → Ω)
    (hg : ∀ x ∈ m, g x ≠ 0) :
    (m.map f).prod = (m.map g).prod * (m.map fun x ↦ f x / g x).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, ih fun x hx ↦ hg x (Multiset.mem_cons_of_mem hx),
      mul_mul_mul_comm, mul_div_cancel₀ (f a) (hg a (Multiset.mem_cons_self a s))]

private def ringEquivOfValuationSubringEq {R : Type*} [Field R] {V₁ V₂ : ValuationSubring R}
    (h : V₁ = V₂) : V₁ ≃+* V₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩; invFun y := ⟨y.1, h ▸ y.2⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl; map_add' _ _ := Subtype.ext rfl

private lemma polynomial_map_ne_zero {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) {p : R[X]} (hp : p ≠ 0) : p.map e.toRingHom ≠ 0 := fun h0 ↦ hp <| by
  have h1 := congrArg (Polynomial.map e.symm.toRingHom) h0
  rwa [Polynomial.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
    RingHom.ext fun x ↦ e.symm_apply_apply x, Polynomial.map_id, Polynomial.map_zero] at h1

private lemma aeval_eq_prod_roots_of_splits {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (Kbar : IntermediateField k Ω) (f : k[X])
    (hs : (f.map (algebraMap k Kbar)).Splits) (x : Ω) :
    Polynomial.aeval x f = ((f.map (algebraMap k Kbar)).leadingCoeff : Ω) *
      ((f.map (algebraMap k Kbar)).roots.map fun β : Kbar ↦ x - (β : Ω)).prod := by
  have h1 : Polynomial.aeval x f = Polynomial.aeval x (f.map (algebraMap k Kbar)) := by
    simp [Polynomial.aeval_map_algebraMap]
  rw [h1]
  conv_lhs => rw [hs.eq_prod_roots]
  rw [Polynomial.aeval_mul, Polynomial.aeval_C]
  congr 1
  change Polynomial.aeval x
    ((f.map (algebraMap k Kbar)).roots.map fun β ↦ Polynomial.X - Polynomial.C β).prod = _
  induction (f.map (algebraMap k Kbar)).roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private lemma coe_eval_eq_prod_roots {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (Kbar : IntermediateField k Ω) (fK : Polynomial Kbar) (hs : fK.Splits) (d : Kbar) :
    ((fK.eval d : Kbar) : Ω) =
      (fK.leadingCoeff : Ω) * (fK.roots.map fun β : Kbar ↦ (d : Ω) - (β : Ω)).prod := by
  have h1 : fK.eval d = fK.leadingCoeff * (fK.roots.map fun β ↦ d - β).prod := by
    conv_lhs => rw [hs.eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    induction fK.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [h1]
  change Kbar.val (fK.leadingCoeff * (fK.roots.map fun β ↦ d - β).prod) = _
  rw [_root_.map_mul]
  congr 1
  induction fK.roots using Multiset.induction_on with
  | empty => simp
  | cons a s _ => simp

private lemma aeval_coe_eq_eval_map {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (Kbar : IntermediateField k Ω) (f : k[X]) (β : Kbar) :
    Polynomial.aeval (β : Ω) f = (((f.map (algebraMap k Kbar)).eval β : Kbar) : Ω) := by
  change Polynomial.aeval (Kbar.val β) f = Kbar.val ((f.map (algebraMap k Kbar)).eval β)
  rw [Polynomial.aeval_algHom_apply Kbar.val β f]
  exact congrArg Kbar.val (by simp [Polynomial.aeval_def, Polynomial.eval_map])

private lemma aeval_ratFunc_eq {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {X : Ω} (hXF : Transcendental F X) (x : (F⟮X⟯ : IntermediateField F Ω)) :
    let q : RatFunc F := (RatFunc.algEquivOfTranscendental X hXF).symm x
    (x : Ω) = Polynomial.aeval X q.num / Polynomial.aeval X q.denom ∧
      (x ≠ 0 → q.num ≠ 0) := by
  intro q
  have hx_eq : (x : Ω) = Polynomial.aeval X q.num / Polynomial.aeval X q.denom := by
    have h1 : ((RatFunc.algEquivOfTranscendental X hXF q : (F⟮X⟯ : IntermediateField F Ω)) : Ω) =
        (x : Ω) :=
      congrArg Subtype.val ((RatFunc.algEquivOfTranscendental X hXF).apply_symm_apply x)
    exact h1 ▸ RatFunc.algEquivOfTranscendental_apply X hXF q
  exact ⟨hx_eq, fun hx0 h0 ↦ hx0 <| Subtype.ext <| by
    rw [hx_eq, h0, _root_.map_zero, zero_div, ZeroMemClass.coe_zero]⟩

end Helpers

/-! ### 2. Existence and Divisible-Hull Lifting -/

section ExistenceAndLifting

/-- Any residue-transcendental valuation on `k⟮X⟯ / k` admits a residue element inside
`w.residueIntermediateField k⟮X⟯` that is transcendental over the base residue subfield `kv`. -/
theorem exists_transcendental_mem_residueIntermediateField_adjoin_simple
    {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) {X : Ω}
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k) :
    ∃ r : w.ResidueField,
      r ∈ w.residueIntermediateField (k⟮X⟯ : IntermediateField k Ω) ∧
        Transcendental ↥(w.residueSubfield (algebraMap k Ω)) r := by
  classical
  let B := w.valuationSubring
  let BkX := B.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom
  let A_kX := BkX.comap (algebraMap k ↥(k⟮X⟯ : IntermediateField k Ω))
  have hresB : BkX.IsResidueTranscendental k := by
    rwa [isResidueTranscendental_def, valuationSubring_comap] at hres
  obtain ⟨s, hs⟩ := _root_.exists_isTranscendenceBasis (IsLocalRing.ResidueField A_kX)
    (IsLocalRing.ResidueField BkX)
  obtain ⟨⟨r, hr⟩⟩ := Cardinal.mk_ne_zero_iff.mp ((hs.cardinalMk_eq_trdeg.trans hresB.2).symm ▸
    one_ne_zero)
  obtain ⟨u, hu_res⟩ := IsLocalRing.residue_surjective (R := BkX) r
  have hu_mem : (u.1 : Ω) ∈ B := ValuationSubring.mem_comap.mp u.2
  let ur : w.ResidueField := IsLocalRing.residue B ⟨u.1, hu_mem⟩
  let eA : IsLocalRing.ResidueField A_kX ≃+* ↥(B.residueSubfield (algebraMap k Ω)) :=
    (IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq
      (show A_kX = B.comap (algebraMap k Ω) from rfl))).trans
        (B.residueFieldEquivResidueSubfield (algebraMap k Ω))
  let φ := B.residueEmbed (k⟮X⟯ : IntermediateField k Ω).val.toRingHom
  have hφ_u : φ r = ur :=
    hu_res ▸ B.residueEmbed_residue (k⟮X⟯ : IntermediateField k Ω).val.toRingHom u
  have hur_trans : Transcendental ↥(B.residueSubfield (algebraMap k Ω)) ur := by
    rintro ⟨P, hP0, hPur⟩
    have heval : φ (Polynomial.aeval r (P.map eA.symm.toRingHom)) = Polynomial.aeval ur P := by
      change φ ((P.map eA.symm.toRingHom).eval₂ (algebraMap _ _) r) =
        P.eval₂ (B.residueSubfield (algebraMap k Ω)).subtype ur
      rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hφ_u]
      congr 1; ext c
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (eA.symm c)
      have hc : eA (IsLocalRing.residue A_kX a) = c := by rw [ha, eA.apply_symm_apply]
      rw [← hc]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        eA.symm_apply_apply]
      rw [IsLocalRing.ResidueField.algebraMap_residue, B.residueEmbed_residue]
      change IsLocalRing.residue B ⟨algebraMap k Ω a.1, _⟩ =
        (eA (IsLocalRing.residue A_kX a) : w.ResidueField)
      have heA_a : (eA (IsLocalRing.residue A_kX a) : w.ResidueField) =
          B.residueEmbed (algebraMap k Ω)
            (IsLocalRing.ResidueField.mapEquiv
              (ringEquivOfValuationSubringEq (show A_kX = B.comap (algebraMap k Ω) from rfl))
              (IsLocalRing.residue A_kX a)) :=
        B.coe_residueFieldEquivResidueSubfield_apply (algebraMap k Ω) _
      rw [heA_a, IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue,
        B.residueEmbed_residue]
      exact congrArg (IsLocalRing.residue B) (Subtype.ext rfl)
    exact hs.1.transcendental ⟨r, hr⟩ ⟨P.map eA.symm.toRingHom, polynomial_map_ne_zero eA.symm hP0,
      B.residueEmbed_injective _ (by rw [_root_.map_zero, ← hPur, ← heval])⟩
  exact ⟨ur, (B.mem_residueIntermediateField_iff _).mpr ⟨u.1, hu_mem, rfl⟩, hur_trans⟩

private lemma not_mem_residueIntermediateField_algebraicClosure
    {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) {X : Ω}
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k) :
    ∃ u : Ω, ∃ hu : u ∈ w.valuationSubring, u ∈ (k⟮X⟯ : IntermediateField k Ω) ∧
      IsLocalRing.residue w.valuationSubring ⟨u, hu⟩ ≠ 0 ∧
      IsLocalRing.residue w.valuationSubring ⟨u, hu⟩ ∉
        w.residueIntermediateField (_root_.algebraicClosure k Ω) := by
  classical
  obtain ⟨ur, hur_mem, hur_trans⟩ :=
    exists_transcendental_mem_residueIntermediateField_adjoin_simple w hres
  obtain ⟨⟨u, hu_kX⟩, hu_mem, hur_eq⟩ :=
    (w.valuationSubring.mem_residueIntermediateField_iff _).mp hur_mem
  let Kbar := _root_.algebraicClosure k Ω
  let BKbar := w.valuationSubring.comap Kbar.val.toRingHom
  have halg_Kbar : Algebra.IsAlgebraic ↥(w.residueSubfield (algebraMap k Ω))
      ↥(w.residueIntermediateField Kbar) := by
    have halg_res := _root_.trdeg_eq_zero_iff.mp <| le_antisymm
      ((_root_.trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic k Ω)) ▸
        BKbar.trdeg_residueField_le (K := k)) zero_le
    let e0 : IsLocalRing.ResidueField (BKbar.comap (algebraMap k Kbar)) ≃+*
        ↥(w.residueSubfield (algebraMap k Ω)) :=
      (IsLocalRing.ResidueField.mapEquiv (ringEquivOfValuationSubringEq
        (show BKbar.comap (algebraMap k Kbar) =
          w.valuationSubring.comap (algebraMap k Ω) from rfl))).trans
          (w.valuationSubring.residueFieldEquivResidueSubfield (algebraMap k Ω))
    let e1 : IsLocalRing.ResidueField BKbar ≃+* ↥(w.residueIntermediateField Kbar) :=
      w.valuationSubring.residueFieldEquivResidueSubfield Kbar.val.toRingHom
    have hcomm : (algebraMap ↥(w.residueSubfield (algebraMap k Ω))
        ↥(w.residueIntermediateField Kbar)).comp e0.toRingHom =
        e1.toRingHom.comp (algebraMap _ _) := by
      ext y; obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y; rfl
    rw [Algebra.isAlgebraic_def]
    intro z
    obtain ⟨p, hp0, hpz⟩ := (Algebra.isAlgebraic_def.mp halg_res) (e1.symm z)
    refine ⟨p.map e0.toRingHom, polynomial_map_ne_zero e0 hp0, ?_⟩
    have h0 := congrArg e1.toRingHom hpz
    rw [_root_.map_zero] at h0
    change e1.toRingHom (p.eval₂ (algebraMap _ _) (e1.symm z)) = 0 at h0
    rw [Polynomial.hom_eval₂, ← hcomm, ← Polynomial.eval₂_map, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, e1.apply_symm_apply] at h0
    exact h0
  refine ⟨u, hu_mem, hu_kX, fun h0 ↦ hur_trans ?_, fun hmem ↦ ?_⟩
  · rw [← hur_eq, h0]; exact isAlgebraic_zero
  · rw [hur_eq] at hmem
    exact hur_trans ((Algebra.IsAlgebraic.isAlgebraic
      (R := ↥(w.residueSubfield (algebraMap k Ω)))
      (⟨ur, hmem⟩ : ↥(w.residueIntermediateField Kbar))).algHom
      (w.residueIntermediateField Kbar).val)

/-- **Existence of minimal pairs**: over an algebraically closed field `Ω`, every
residue-transcendental valuation `(w, k⟮X⟯ / k)` admits a minimal pair of definition `(α, γ)`. -/
theorem exists_isMinimalPair (k : Type*) {Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : AddValuation Ω (WithTop Γ)) {X : Ω} (hX : Transcendental k X)
    (hres : (w.comap (k⟮X⟯ : IntermediateField k Ω).val.toRingHom).IsResidueTranscendental k) :
    ∃ (α : _root_.algebraicClosure k Ω) (γ : Γ), w.IsMinimalPair k X α γ := by
  classical
  obtain ⟨u, hu_mem, hu_kX, hur_ne, hur_not⟩ :=
    not_mem_residueIntermediateField_algebraicClosure w hres
  have hwu : w u = 0 := (w.residue_ne_zero_iff ⟨u, hu_mem⟩).mp hur_ne
  let q : RatFunc k := (RatFunc.algEquivOfTranscendental X hX).symm ⟨u, hu_kX⟩
  obtain ⟨hu_eq_raw, _⟩ := aeval_ratFunc_eq hX ⟨u, hu_kX⟩
  have hu_eq : u = Polynomial.aeval X q.num / Polynomial.aeval X q.denom := hu_eq_raw
  let f : k[X] := q.num; let g : k[X] := q.denom
  let Kbar := _root_.algebraicClosure k Ω
  have : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed k
  let fK := f.map (algebraMap k Kbar); let gK := g.map (algebraMap k Kbar)
  have hfK_split := IsAlgClosed.splits fK; have hgK_split := IsAlgClosed.splits gK
  let S : Finset Kbar := fK.roots.toFinset ∪ gK.roots.toFinset
  have hmax : ∃ β₀ : Kbar, ∀ d : Kbar, w (X - (d : Ω)) ≤ w (X - (β₀ : Ω)) := by
    by_contra hno; push Not at hno
    obtain ⟨d, hd⟩ : ∃ d : Kbar, ∀ β ∈ S, w (X - (β : Ω)) < w (X - (d : Ω)) := by
      by_cases hS : S.Nonempty
      · obtain ⟨β₀, _, hβ₀_max⟩ := Finset.exists_max_image S (fun β ↦ w (X - (β : Ω))) hS
        obtain ⟨d, hd⟩ := hno β₀; exact ⟨d, fun β hβ ↦ (hβ₀_max β hβ).trans_lt hd⟩
      · exact ⟨0, fun β hβ ↦ absurd ⟨β, hβ⟩ hS⟩
    have hd_ne : ∀ β ∈ S, (d : Ω) ≠ (β : Ω) := fun β hβ heq ↦ lt_irrefl _ (heq ▸ hd β hβ)
    have hratio_res : ∀ β ∈ S,
        ∃ hmem : (X - (β : Ω)) / ((d : Ω) - (β : Ω)) ∈ w.valuationSubring,
          IsLocalRing.residue w.valuationSubring ⟨(X - (β : Ω)) / ((d : Ω) - (β : Ω)), hmem⟩ = 1 :=
      fun β hβ ↦ residue_sub_div_sub_eq_one w (sub_ne_zero.mpr (hd_ne β hβ)) (hd β hβ)
        (fun h0 ↦ hX (sub_eq_zero.mp h0 ▸ mem_algebraicClosure_iff.mp β.2))
    let r_f : Ω := (fK.roots.map fun β : Kbar ↦ (X - (β : Ω)) / ((d : Ω) - (β : Ω))).prod
    let r_g : Ω := (gK.roots.map fun β : Kbar ↦ (X - (β : Ω)) / ((d : Ω) - (β : Ω))).prod
    obtain ⟨hr_f, hres_rf⟩ := residue_multiset_prod_eq_one w fK.roots _
      (fun β hβ ↦ (hratio_res β (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hβ))).1)
      (fun β hβ ↦ (hratio_res β (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hβ))).2)
    obtain ⟨hr_g, hres_rg⟩ := residue_multiset_prod_eq_one w gK.roots _
      (fun β hβ ↦ (hratio_res β (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hβ))).1)
      (fun β hβ ↦ (hratio_res β (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hβ))).2)
    have hr_g_ne : r_g ≠ 0 := fun h0 ↦ one_ne_zero <| by
      have h1 := congrArg (IsLocalRing.residue w.valuationSubring)
        (Subtype.ext h0 : (⟨r_g, hr_g⟩ : w.valuationSubring) = 0)
      rwa [_root_.map_zero, hres_rg] at h1
    have hgd_ne : gK.eval d ≠ 0 := by
      rw [ne_eq, ← Polynomial.IsRoot.def,
        ← Polynomial.mem_roots (Polynomial.map_ne_zero q.denom_ne_zero)]
      exact fun h ↦ hd_ne d (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h)) rfl
    have hc_eq : u * r_g = ((fK.eval d / gK.eval d : Kbar) : Ω) * r_f := by
      have hpf : Polynomial.aeval X f = ((fK.eval d : Kbar) : Ω) * r_f := by
        rw [aeval_eq_prod_roots_of_splits Kbar f hfK_split X,
          coe_eval_eq_prod_roots Kbar fK hfK_split d,
          multiset_prod_sub_eq_mul_div fK.roots (fun β ↦ X - (β : Ω))
            (fun β ↦ (d : Ω) - (β : Ω))
            (fun β hβ ↦ sub_ne_zero.mpr (hd_ne β (Finset.mem_union_left _
              (Multiset.mem_toFinset.mpr hβ)))), mul_assoc]
      have hpg : Polynomial.aeval X g = ((gK.eval d : Kbar) : Ω) * r_g := by
        rw [aeval_eq_prod_roots_of_splits Kbar g hgK_split X,
          coe_eval_eq_prod_roots Kbar gK hgK_split d,
          multiset_prod_sub_eq_mul_div gK.roots (fun β ↦ X - (β : Ω))
            (fun β ↦ (d : Ω) - (β : Ω))
            (fun β hβ ↦ sub_ne_zero.mpr (hd_ne β (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr hβ)))), mul_assoc]
      have hgd_Ω := (map_ne_zero_iff Kbar.val Kbar.val.injective).mpr hgd_ne
      rw [hu_eq, hpf, hpg]
      change ((fK.eval d : Kbar) : Ω) * r_f / (((gK.eval d : Kbar) : Ω) * r_g) * r_g =
        ((fK.eval d : Kbar) : Ω) / ((gK.eval d : Kbar) : Ω) * r_f
      field_simp [hgd_Ω, hr_g_ne]
    have hwc : w ((fK.eval d / gK.eval d : Kbar) : Ω) = 0 := by
      have h := congrArg w hc_eq
      rw [w.map_mul, w.map_mul, hwu, (w.residue_ne_zero_iff ⟨r_g, hr_g⟩).mp (hres_rg ▸ one_ne_zero),
        (w.residue_ne_zero_iff ⟨r_f, hr_f⟩).mp (hres_rf ▸ one_ne_zero), zero_add, add_zero] at h
      exact h.symm
    have hc_mem : ((fK.eval d / gK.eval d : Kbar) : Ω) ∈ w.valuationSubring :=
      (w.mem_valuationSubring_iff).mpr hwc.ge
    have hres_eq := congrArg (IsLocalRing.residue w.valuationSubring)
      (Subtype.ext hc_eq : (⟨u, hu_mem⟩ : w.valuationSubring) * ⟨r_g, hr_g⟩ =
        ⟨((fK.eval d / gK.eval d : Kbar) : Ω), hc_mem⟩ * ⟨r_f, hr_f⟩)
    rw [_root_.map_mul, _root_.map_mul, hres_rg, hres_rf, mul_one, mul_one] at hres_eq
    exact hur_not ((w.valuationSubring.mem_residueIntermediateField_iff Kbar).mpr
      ⟨fK.eval d / gK.eval d, hc_mem, hres_eq.symm⟩)
  obtain ⟨β₀, hβ₀⟩ := hmax
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (w.ne_top_iff.mpr fun h0 ↦ by
    have hXβ : X = (β₀ : Ω) := sub_eq_zero.mp h0
    rw [hXβ] at hX
    exact hX (mem_algebraicClosure_iff.mp β₀.2))
  let P : ℕ → Prop := fun n ↦ ∃ α : Kbar, w (X - (α : Ω)) = (γ : WithTop Γ) ∧
    Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) = n
  have hexP : ∃ n : ℕ, P n := ⟨_, β₀, hγ.symm, rfl⟩
  obtain ⟨α, hα_val, hα_deg⟩ := Nat.find_spec hexP
  exact ⟨α, γ, hα_val, fun d ↦ (hβ₀ d).trans_eq hγ.symm,
    fun β hβ ↦ hα_deg ▸ Nat.find_min' hexP ⟨β, hβ, rfl⟩⟩

/-- Divisible-hull lifting of `exists_isMinimalPair` to `AlgebraicClosure K`. -/
theorem exists_divisibleHull_extension_and_isMinimalPair (k : Type*) {K Γ : Type*}
    [Field k] [Field K] [Algebra k K] [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (v : AddValuation K (WithTop Γ)) {X : K} (hX : Transcendental k X)
    (hres : (v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom).IsResidueTranscendental k) :
    ∃ (w : AddValuation (AlgebraicClosure K) (WithTop (DivisibleHull Γ)))
      (α : _root_.algebraicClosure k (AlgebraicClosure K)) (γ : DivisibleHull Γ),
      w.comap (algebraMap K (AlgebraicClosure K)) = v.toDivisibleHull ∧
        w.IsMinimalPair k (algebraMap K (AlgebraicClosure K) X) α γ := by
  let Ω := AlgebraicClosure K
  obtain ⟨w, hw⟩ := exists_comap_eq_of_isAlgebraic v.toDivisibleHull (L := Ω)
  let X' : Ω := algebraMap K Ω X
  have hX' := (transcendental_algebraMap_iff (algebraMap K Ω).injective).mpr hX
  let ι : K →ₐ[k] Ω := IsScalarTower.toAlgHom k K Ω
  have himg : (k⟮X⟯ : IntermediateField k K).map ι = k⟮X'⟯ := by
    simpa [X', ι] using IntermediateField.adjoin_map k {X} ι
  let e : ↥(k⟮X⟯ : IntermediateField k K) ≃ₐ[k] ↥(k⟮X'⟯ : IntermediateField k Ω) :=
    ((k⟮X⟯ : IntermediateField k K).equivMap ι).trans (IntermediateField.equivOfEq himg)
  have hcomap_e : (w.comap (k⟮X'⟯ : IntermediateField k Ω).val.toRingHom).comap e.toRingHom =
      (v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom).toDivisibleHull := by
    ext x; change w (algebraMap K Ω (x : K)) = _
    rw [← comap_apply, hw, toDivisibleHull_comap]; rfl
  have hres_hull : ((v.comap (k⟮X⟯ : IntermediateField k K).val.toRingHom).toDivisibleHull
      ).IsResidueTranscendental k := by
    rwa [isResidueTranscendental_def, valuationSubring_toDivisibleHull,
      ← isResidueTranscendental_def]
  have hres' := (isResidueTranscendental_iff_of_algEquiv e hcomap_e).mp hres_hull
  obtain ⟨α, γ, hmin⟩ := exists_isMinimalPair k w hX' hres'
  exact ⟨w, α, γ, hw, hmin⟩

end ExistenceAndLifting

/-! ### 3. Algebraic Base Shift and AP88 Equivalence -/

namespace IsMinimalPair

section BaseShiftAndAP88

variable {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}

/-- Shifting a minimal pair to an algebraic intermediate base field `F` containing `α`. -/
theorem of_isAlgebraic_mem (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω)
    [Algebra.IsAlgebraic k F] (hα : (α : Ω) ∈ F) :
    w.IsMinimalPair F X (algebraMap F (_root_.algebraicClosure F Ω) ⟨(α : Ω), hα⟩) γ := by
  refine ⟨hmin.val_sub_eq, fun d ↦ ?_, fun β _ ↦ ?_⟩
  · have hd_k : (d : Ω) ∈ _root_.algebraicClosure k Ω := by
      rw [algebraicClosure.eq_restrictScalars_of_isAlgebraic k F Ω]; exact d.2
    exact hmin.le_val ⟨(d : Ω), hd_k⟩
  · have hbot : (F⟮(algebraMap F (_root_.algebraicClosure F Ω) ⟨(α : Ω), hα⟩ : Ω)⟯ :
        IntermediateField F Ω) = ⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr ⟨⟨(α : Ω), hα⟩, rfl⟩
    rw [hbot, IntermediateField.finrank_bot]
    have : FiniteDimensional F (F⟮(β : Ω)⟯ : IntermediateField F Ω) :=
      IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp β.2)
    exact Module.finrank_pos

/-- Variant of `of_isAlgebraic_mem` for any `αF : algebraicClosure F Ω` with
`(αF : Ω) = (α : Ω)`. -/
theorem of_isAlgebraic_of_coe_eq (hmin : w.IsMinimalPair k X α γ) (F : IntermediateField k Ω)
    [Algebra.IsAlgebraic k F] (hα : (α : Ω) ∈ F) {αF : _root_.algebraicClosure F Ω}
    (hαF : (αF : Ω) = (α : Ω)) :
    w.IsMinimalPair F X αF γ := by
  rw [show αF = algebraMap F (_root_.algebraicClosure F Ω) ⟨(α : Ω), hα⟩ from Subtype.ext hαF]
  exact hmin.of_isAlgebraic_mem F hα

/-- **AP88 equivalence**: any `β ∈ algebraicClosure k Ω` within distance `≥ γ` of `α` and degree
`[k(β) : k] ≤ [k(α) : k]` also forms a minimal pair `(β, γ)` for `(w, X)`. -/
theorem of_sub_le (hmin : w.IsMinimalPair k X α γ) (β : _root_.algebraicClosure k Ω)
    (hsub : (γ : WithTop Γ) ≤ w ((β : Ω) - (α : Ω)))
    (hdeg : Module.finrank k (k⟮(β : Ω)⟯ : IntermediateField k Ω) ≤
      Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω)) :
    w.IsMinimalPair k X β γ := by
  have hval : w (X - (β : Ω)) = (γ : WithTop Γ) := by
    refine le_antisymm (hmin.le_val β) ?_
    rw [show X - (β : Ω) = (X - (α : Ω)) - ((β : Ω) - (α : Ω)) by ring]
    exact (le_min hmin.val_sub_eq.ge hsub).trans
      (w.map_le_sub (min_le_left _ _) (min_le_right _ _))
  exact ⟨hval, fun d ↦ hmin.le_val d, fun δ hδ ↦ hdeg.trans (hmin.finrank_le hδ)⟩

/-- Base-field specialization of `of_sub_le` when `(β : Ω) ∈ ⊥`. -/
theorem of_sub_le_of_mem_bot (hmin : w.IsMinimalPair k X α γ) (β : _root_.algebraicClosure k Ω)
    (hsub : (γ : WithTop Γ) ≤ w ((β : Ω) - (α : Ω)))
    (hβ : (β : Ω) ∈ (⊥ : IntermediateField k Ω)) :
    w.IsMinimalPair k X β γ := by
  refine hmin.of_sub_le β hsub ?_
  rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr hβ, IntermediateField.finrank_bot]
  have : FiniteDimensional k (k⟮(α : Ω)⟯ : IntermediateField k Ω) :=
    IntermediateField.adjoin.finiteDimensional (mem_algebraicClosure_iff'.mp α.2)
  exact Module.finrank_pos

end BaseShiftAndAP88

/-! ### 4. Small-Degree Polynomials, Dutta's Lemma 6.1, and Center-Residue Inclusion -/

section SmallDegreePolynomials

variable {k Ω Γ : Type*} [Field k] [Field Ω] [Algebra k Ω]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {w : AddValuation Ω (WithTop Γ)} {X : Ω} {α : _root_.algebraicClosure k Ω} {γ : Γ}

private lemma val_sub_lt_of_mem_roots_map (hmin : w.IsMinimalPair k X α γ) {f : k[X]}
    (hf_deg : f.natDegree < Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω))
    (hf0 : f ≠ 0) {β : _root_.algebraicClosure k Ω}
    (hβ : β ∈ (f.map (algebraMap k (_root_.algebraicClosure k Ω))).roots) :
    w (X - (β : Ω)) < (γ : WithTop Γ) := by
  have hr := (Polynomial.mem_roots (Polynomial.map_ne_zero hf0 :
    f.map (algebraMap k (_root_.algebraicClosure k Ω)) ≠ 0)).mp hβ
  have hroot : Polynomial.aeval (β : Ω) f = 0 := by
    rw [aeval_coe_eq_eval_map _ f β, Polynomial.IsRoot.def.mp hr, ZeroMemClass.coe_zero]
  refine lt_of_le_of_ne (hmin.le_val β) fun heq ↦ ?_
  have hdvd : minpoly k (β : Ω) ∣ f := minpoly.dvd k (β : Ω) hroot
  have hdeg_le : Module.finrank k (k⟮(β : Ω)⟯ : IntermediateField k Ω) ≤ f.natDegree := by
    rw [IntermediateField.adjoin.finrank (mem_algebraicClosure_iff'.mp β.2)]
    exact Polynomial.natDegree_le_of_dvd hdvd hf0
  have hle := hmin.finrank_le heq
  omega

/-- **Small-degree polynomial evaluation invariance**: for `f : k[X]` of degree strictly less than
`[k(α) : k]`, `w (f(X)) = w (f(α))`. -/
theorem map_aeval_eq_of_natDegree_lt [IsAlgClosed Ω] (hmin : w.IsMinimalPair k X α γ) {f : k[X]}
    (hf : f.natDegree < Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω)) :
    w (Polynomial.aeval X f) = w (Polynomial.aeval (α : Ω) f) := by
  by_cases hf0 : f = 0; · subst hf0; simp
  let Kbar := _root_.algebraicClosure k Ω
  have : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed k
  have hfK_split := IsAlgClosed.splits (f.map (algebraMap k Kbar))
  rw [aeval_eq_prod_roots_of_splits Kbar f hfK_split X,
    aeval_eq_prod_roots_of_splits Kbar f hfK_split (α : Ω),
    w.map_mul, w.map_mul, map_multiset_prod_map, map_multiset_prod_map]
  congr 1
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun β hβ ↦ ?_)
  have hlt := val_sub_lt_of_mem_roots_map hmin hf hf0 hβ
  rw [show (α : Ω) - (β : Ω) = (X - (β : Ω)) - (X - (α : Ω)) by ring]
  exact (w.map_sub_eq_of_lt_left (hlt.trans_eq hmin.val_sub_eq.symm)).symm

private lemma div_aeval_alpha_mem_and_residue_one [IsAlgClosed Ω]
    (hmin : w.IsMinimalPair k X α γ) {f : k[X]} (hf0 : f ≠ 0)
    (hf : f.natDegree < Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω))
    (haev_ne : Polynomial.aeval (α : Ω) f ≠ 0) :
    ∃ hmem : Polynomial.aeval X f / Polynomial.aeval (α : Ω) f ∈ w.valuationSubring,
      IsLocalRing.residue w.valuationSubring
        ⟨Polynomial.aeval X f / Polynomial.aeval (α : Ω) f, hmem⟩ = 1 := by
  let Kbar := _root_.algebraicClosure k Ω
  have : IsAlgClosed Kbar := IsAlgClosure.isAlgClosed k
  let fK := f.map (algebraMap k Kbar)
  have hfK_split := IsAlgClosed.splits fK
  have hfactor : ∀ β ∈ fK.roots,
      ∃ hmem : (X - (β : Ω)) / ((α : Ω) - (β : Ω)) ∈ w.valuationSubring,
        IsLocalRing.residue w.valuationSubring
          ⟨(X - (β : Ω)) / ((α : Ω) - (β : Ω)), hmem⟩ = 1 := fun β hβ ↦ by
    have hlt := val_sub_lt_of_mem_roots_map hmin hf hf0 hβ
    have hαβ_ne : (α : Ω) - (β : Ω) ≠ 0 :=
      fun h0 ↦ hlt.ne (sub_eq_zero.mp h0 ▸ hmin.val_sub_eq)
    have hXβ_ne : X - (β : Ω) ≠ 0 := fun h0 ↦ by
      have hαβ_eq : w ((α : Ω) - (β : Ω)) = w (X - (β : Ω)) := by
        rw [show (α : Ω) - (β : Ω) = (X - (β : Ω)) - (X - (α : Ω)) by ring]
        exact w.map_sub_eq_of_lt_left (hlt.trans_eq hmin.val_sub_eq.symm)
      rw [h0, w.map_zero] at hαβ_eq; exact w.ne_top_iff.mpr hαβ_ne hαβ_eq
    exact residue_sub_div_sub_eq_one w hαβ_ne (hlt.trans_eq hmin.val_sub_eq.symm) hXβ_ne
  obtain ⟨hprod_mem, hprod_res⟩ := residue_multiset_prod_eq_one w fK.roots _
    (fun β hβ ↦ (hfactor β hβ).1) (fun β hβ ↦ (hfactor β hβ).2)
  have hquot_eq : Polynomial.aeval X f / Polynomial.aeval (α : Ω) f =
      (fK.roots.map fun β : Kbar ↦ (X - (β : Ω)) / ((α : Ω) - (β : Ω))).prod := by
    have hlc0 : (fK.leadingCoeff : Ω) ≠ 0 := (map_ne_zero_iff _ Kbar.val.injective).mpr
      (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.map_ne_zero hf0))
    have hprod_α0 : (fK.roots.map fun β : Kbar ↦ (α : Ω) - (β : Ω)).prod ≠ 0 := fun h0 ↦
      haev_ne (by rw [aeval_eq_prod_roots_of_splits Kbar f hfK_split (α : Ω), h0, mul_zero])
    rw [aeval_eq_prod_roots_of_splits Kbar f hfK_split X,
      aeval_eq_prod_roots_of_splits Kbar f hfK_split (α : Ω), mul_div_mul_left _ _ hlc0,
      multiset_prod_sub_eq_mul_div fK.roots (fun β ↦ X - (β : Ω)) (fun β ↦ (α : Ω) - (β : Ω))
        (fun β hβ h0 ↦ hprod_α0 (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨β, hβ, h0⟩))),
      mul_div_cancel_left₀ _ hprod_α0]
  refine ⟨hquot_eq ▸ hprod_mem, ?_⟩
  have hsub : (⟨Polynomial.aeval X f / Polynomial.aeval (α : Ω) f, hquot_eq ▸ hprod_mem⟩ :
      w.valuationSubring) =
      ⟨(fK.roots.map fun β : Kbar ↦ (X - (β : Ω)) / ((α : Ω) - (β : Ω))).prod, hprod_mem⟩ :=
    Subtype.ext hquot_eq
  rw [hsub]
  exact hprod_res

/-- **Dutta's Lemma 6.1**: for `f : k[X]` nonzero of degree `< [k(α) : k]` and `t : k⟮α⟯` nonzero
with `w (f(X)) = w t`, `f(X) / t ∈ O_w` and its residue belongs to
`w.residueIntermediateField k⟮α⟯`. -/
theorem div_residue_mem_of_natDegree_lt [IsAlgClosed Ω] (hmin : w.IsMinimalPair k X α γ)
    {f : k[X]} (hf0 : f ≠ 0)
    (hf : f.natDegree < Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω))
    (t : (k⟮(α : Ω)⟯ : IntermediateField k Ω)) (ht0 : t ≠ 0)
    (hval : w (Polynomial.aeval X f) = w (t : Ω)) :
    ∃ hmem : Polynomial.aeval X f / (t : Ω) ∈ w.valuationSubring,
      IsLocalRing.residue w.valuationSubring ⟨Polynomial.aeval X f / (t : Ω), hmem⟩ ∈
        w.residueIntermediateField (k⟮(α : Ω)⟯ : IntermediateField k Ω) := by
  have haev_val : w (Polynomial.aeval (α : Ω) f) = w (t : Ω) :=
    (hmin.map_aeval_eq_of_natDegree_lt hf).symm.trans hval
  have ht_Ω : (t : Ω) ≠ 0 := Subtype.coe_ne_coe.mpr ht0
  have haev_ne : Polynomial.aeval (α : Ω) f ≠ 0 := fun h0 ↦
    w.ne_top_iff.mpr ht_Ω (by rw [h0, w.map_zero] at haev_val; exact haev_val.symm)
  obtain ⟨hr_mem, hr_res⟩ := div_aeval_alpha_mem_and_residue_one hmin hf0 hf haev_ne
  have haev_mem : Polynomial.aeval (α : Ω) f ∈ (k⟮(α : Ω)⟯ : IntermediateField k Ω) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self k _))
      (Polynomial.aeval_mem_adjoin_singleton k (α : Ω))
  let q : (k⟮(α : Ω)⟯ : IntermediateField k Ω) := ⟨Polynomial.aeval (α : Ω) f, haev_mem⟩ / t
  have hq_val : w (q : Ω) = 0 := by
    change w (Polynomial.aeval (α : Ω) f / (t : Ω)) = 0
    rw [w.map_div, haev_val, ← w.map_div, div_self ht_Ω, w.map_one]
  have hq_mem : (q : Ω) ∈ w.valuationSubring := (w.mem_valuationSubring_iff).mpr hq_val.ge
  have hprod_eq : Polynomial.aeval X f / (t : Ω) =
      (Polynomial.aeval X f / Polynomial.aeval (α : Ω) f) * (q : Ω) := by
    change _ = _ * (Polynomial.aeval (α : Ω) f / (t : Ω)); field_simp [haev_ne, ht_Ω]
  have hmem : Polynomial.aeval X f / (t : Ω) ∈ w.valuationSubring :=
    hprod_eq ▸ mul_mem hr_mem hq_mem
  refine ⟨hmem, ?_⟩
  have heq : (⟨Polynomial.aeval X f / (t : Ω), hmem⟩ : w.valuationSubring) =
      ⟨Polynomial.aeval X f / Polynomial.aeval (α : Ω) f, hr_mem⟩ * ⟨(q : Ω), hq_mem⟩ :=
    Subtype.ext hprod_eq
  rw [heq, _root_.map_mul, hr_res, one_mul]
  exact (w.valuationSubring.mem_residueIntermediateField_iff _).mpr ⟨q, hq_mem, rfl⟩

omit [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
private lemma exists_poly_aeval_eq_of_mem_adjoin
    {α : _root_.algebraicClosure k Ω} (t : (k⟮(α : Ω)⟯ : IntermediateField k Ω)) :
    ∃ f : k[X], f.natDegree < Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) ∧
      Polynomial.aeval (α : Ω) f = (t : Ω) := by
  let pb := IntermediateField.adjoin.powerBasis (mem_algebraicClosure_iff'.mp α.2)
  have : Nontrivial (k⟮(α : Ω)⟯ : IntermediateField k Ω) := inferInstance
  obtain ⟨f, hf_deg, hf_eq⟩ := pb.exists_eq_aeval t
  refine ⟨f, pb.finrank ▸ hf_deg, ?_⟩
  have hcoe : (t : Ω) = (k⟮(α : Ω)⟯ : IntermediateField k Ω).val (Polynomial.aeval pb.gen f) :=
    congrArg (fun x : k⟮(α : Ω)⟯ ↦ (x : Ω)) hf_eq
  have hgen : (k⟮(α : Ω)⟯ : IntermediateField k Ω).val pb.gen = (α : Ω) := by simp [pb]
  rw [← Polynomial.aeval_algHom_apply, hgen] at hcoe
  exact hcoe.symm

/-- Every nonzero `t : k⟮α⟯` is represented in valuation by some `f : k[X]` of degree
`< [k(α) : k]`. -/
theorem exists_poly_map_aeval_eq [IsAlgClosed Ω] (hmin : w.IsMinimalPair k X α γ)
    (t : (k⟮(α : Ω)⟯ : IntermediateField k Ω)) (ht0 : t ≠ 0) :
    ∃ f : k[X], f ≠ 0 ∧ f.natDegree < Module.finrank k (k⟮(α : Ω)⟯ : IntermediateField k Ω) ∧
      w (Polynomial.aeval X f) = w (t : Ω) := by
  obtain ⟨f, hf_deg, hf_eq⟩ := exists_poly_aeval_eq_of_mem_adjoin t
  have hf0 : f ≠ 0 := fun h0 ↦ ht0 <| Subtype.ext <| by
    rw [← hf_eq, h0, _root_.map_zero, ZeroMemClass.coe_zero]
  exact ⟨f, hf0, hf_deg, (hmin.map_aeval_eq_of_natDegree_lt hf_deg).trans (congrArg w hf_eq)⟩

/-- **Center-residue inclusion (`[APZ1, Theorem 2.1]`)**: for any minimal pair `(α, γ)` of `(w, X)`
over `k`, the residue field of `k⟮α⟯` is contained in the residue field of `k⟮X⟯`. -/
theorem residueIntermediateField_adjoin_center_le [IsAlgClosed Ω]
    (hmin : w.IsMinimalPair k X α γ) :
    w.residueIntermediateField (k⟮(α : Ω)⟯ : IntermediateField k Ω) ≤
      w.residueIntermediateField (k⟮X⟯ : IntermediateField k Ω) := by
  intro r hr
  obtain ⟨t, ht_mem, rfl⟩ := (w.valuationSubring.mem_residueIntermediateField_iff _).mp hr
  by_cases ht0 : t = 0
  · have hzero : (⟨(t : Ω), ht_mem⟩ : w.valuationSubring) = 0 :=
      Subtype.ext (by simp [ht0])
    rw [hzero, _root_.map_zero]
    exact zero_mem _
  by_cases ht_pos : 0 < w (t : Ω)
  · rw [(w.residue_eq_zero_iff ⟨(t : Ω), ht_mem⟩).mpr ht_pos]
    exact zero_mem _
  have ht_val : w (t : Ω) = 0 := le_antisymm (not_lt.mp ht_pos) ht_mem
  obtain ⟨f, hf_deg, hf_eq⟩ := exists_poly_aeval_eq_of_mem_adjoin t
  have ht_Ω : (t : Ω) ≠ 0 := Subtype.coe_ne_coe.mpr ht0
  have haev_ne : Polynomial.aeval (α : Ω) f ≠ 0 := hf_eq.symm ▸ ht_Ω
  have hf0 : f ≠ 0 := fun h0 ↦ haev_ne (by rw [h0, _root_.map_zero])
  obtain ⟨hquot_mem, hquot_res⟩ := div_aeval_alpha_mem_and_residue_one hmin hf0 hf_deg haev_ne
  have hprod_eq : Polynomial.aeval X f =
      (Polynomial.aeval X f / Polynomial.aeval (α : Ω) f) * (t : Ω) := by
    rw [hf_eq, div_mul_cancel₀ _ ht_Ω]
  have hfx_mem : Polynomial.aeval X f ∈ w.valuationSubring :=
    hprod_eq ▸ mul_mem hquot_mem ht_mem
  have hfx_kX : Polynomial.aeval X f ∈ (k⟮X⟯ : IntermediateField k Ω) :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self k X))
      (Polynomial.aeval_mem_adjoin_singleton k X)
  have hsub_eq : (⟨Polynomial.aeval X f, hfx_mem⟩ : w.valuationSubring) =
      ⟨Polynomial.aeval X f / Polynomial.aeval (α : Ω) f, hquot_mem⟩ * ⟨(t : Ω), ht_mem⟩ :=
    Subtype.ext hprod_eq
  refine (w.valuationSubring.mem_residueIntermediateField_iff _).mpr
    ⟨⟨Polynomial.aeval X f, hfx_kX⟩, hfx_mem, ?_⟩
  change IsLocalRing.residue w.valuationSubring ⟨Polynomial.aeval X f, hfx_mem⟩ = _
  rw [hsub_eq, _root_.map_mul, hquot_res, one_mul]

end SmallDegreePolynomials

end IsMinimalPair

end AddValuation
