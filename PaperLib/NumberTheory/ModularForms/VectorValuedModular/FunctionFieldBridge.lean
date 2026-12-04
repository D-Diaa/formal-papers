module

public import PaperLib.NumberTheory.ModularForms.VectorValuedModular.CuspSeparation
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
public import TauCeti.FieldTheory.FunctionField.Different.Tame
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Differential.Cotrace
public import TauCeti.FieldTheory.FunctionField.Differential.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Degree
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.FieldTheory.FunctionField.Different.Hurwitz
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Place.Approximation
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

/-!
# Point–Place Bijection and Canonical Divisor for Modular Curves `X(H)`

For any finite-index subgroup `H ≤ SL(2, ℤ)` (congruence or noncongruence), this module establishes
the exact dictionary between the analytic Riemann surface `X(H)` and the algebraic function field
`M(X(H))` over `ℂ`:

* `ModularForm.spherePlace`: canonical bijection `OnePoint ℂ ≃ Place ℂ (RatFunc ℂ)` with exact
  order compatibility (`ModularForm.order_ratFuncEquiv_eq_spherePlace_ord`).
* `ModularForm.pointPlaceEquiv`: bijection `X(H) ≃ Place ℂ (MeromorphicFunction X(H))`.
* `ModularForm.pointPlaceEquiv_ord`: algebraic orders at `pointPlaceEquiv H x` equal analytic
  meromorphic orders at `x`.
* `ModularForm.pointPlaceEquiv_ramificationIdx`: ramification indices over `RatFunc ℂ` equal
  analytic local multiplicities of `jMapToSphere H`.
* `ModularForm.canonicalDivisor`, `ModularForm.isRiemannRochDivisor_canonicalDivisor`,
  `ModularForm.coeff_canonicalDivisor_ofQuotient`, `ModularForm.coeff_canonicalDivisor_ofCusp`:
  canonical Riemann–Roch divisor with explicit interior and cusp coefficients.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 2.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix MatrixGroups ModularForm ModularGroup OnePoint
  Polynomial Real Set Subgroup Subgroup.CompactifiedQuotient Topology UpperHalfPlane
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction

open scoped Manifold MatrixGroups ModularForm

open ModularForm

namespace PaperLib.VectorValuedModular

private instance compactSpace_compactifiedQuotient_map_sl2zToPSL2R'
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    CompactSpace (H.map sl2zToPSL2R).CompactifiedQuotient :=
  (H.isCofinite_map_sl2zToPSL2R).compactSpace_compactifiedQuotient

/-! ### 4. Bijection Between Points of `X(H)` and Places of `M(X(H))` -/

/-- The canonical bijection `OnePoint ℂ ≃ Place ℂ (RatFunc ℂ)` sending `∞ ↦ Place.infty ℂ` and
`a ↦ adicOfIrreducible (X - a)`. -/
def spherePlace : OnePoint ℂ ≃ Place ℂ (RatFunc ℂ) :=
  (Equiv.optionCongr (Equiv.refl ℂ)).trans <|
    (Place.ratFuncDegreeOneEquiv ℂ).trans
      { toFun := Subtype.val
        invFun := fun P ↦ ⟨P, Place.degree_eq_one_of_isAlgClosed_of_isFunctionField P
          (IsFunctionField.ratFunc ℂ)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }

@[simp]
theorem spherePlace_infty : spherePlace (∞ : OnePoint ℂ) = Place.infty ℂ := by
  change ((Place.ratFuncDegreeOneEquiv ℂ) none).1 = Place.infty ℂ
  exact Place.ratFuncDegreeOneEquiv_none ℂ

@[simp]
theorem spherePlace_coe (a : ℂ) :
    spherePlace (a : OnePoint ℂ) = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := by
  change ((Place.ratFuncDegreeOneEquiv ℂ) (Option.some a)).1 = _
  exact Place.ratFuncDegreeOneEquiv_some ℂ a

private lemma order_ratFuncEquiv_X_sub_C (y : OnePoint ℂ) (a : ℂ) :
    MeromorphicFunction.order y
      (MeromorphicFunction.ratFuncEquiv
        (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a))) =
      ((spherePlace y).ord (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) :
        WithTop ℤ) := by
  have heq : MeromorphicFunction.ratFuncEquiv
      (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a)) =
      MeromorphicFunction.coordinate - algebraMap ℂ _ a := by
    rw [map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      MeromorphicFunction.ratFuncEquiv_X]
    congr 1
    exact AlgEquiv.commutes MeromorphicFunction.ratFuncEquiv a
  rw [heq]
  cases y with
  | infty =>
    rw [spherePlace_infty, Place.ord_infty, RatFunc.intDegree_polynomial,
      Polynomial.natDegree_X_sub_C]
    have hlt : MeromorphicFunction.order (∞ : OnePoint ℂ) MeromorphicFunction.coordinate <
        MeromorphicFunction.order (∞ : OnePoint ℂ) (algebraMap ℂ _ a) := by
      rw [MeromorphicFunction.order_coordinate_infty]
      rcases eq_or_ne a 0 with rfl | ha
      · rw [map_zero, AddValuation.map_zero]
        exact WithTop.coe_lt_top (-1)
      · rw [MeromorphicFunction.order_algebraMap ha]
        exact WithTop.coe_lt_coe.mpr (by norm_num)
    rw [sub_eq_add_neg, (MeromorphicFunction.order _).map_add_of_distinct_val
      (by simpa using hlt.ne), (MeromorphicFunction.order _).map_neg, min_eq_left hlt.le,
      MeromorphicFunction.order_coordinate_infty]
    rfl
  | coe z =>
    rw [spherePlace_coe,
      Place.ord_adicOfIrreducible_algebraMap_irreducible (Polynomial.irreducible_X_sub_C z)
        (Polynomial.irreducible_X_sub_C a)]
    by_cases hza : z = a
    · subst hza
      have hass : Associated (Polynomial.X - Polynomial.C z) (Polynomial.X - Polynomial.C z) :=
        Associated.refl _
      simp only [hass, ↓reduceIte]
      rw [MeromorphicFunction.order_apply, RiemannSurface.meromorphicOrderAt_def]
      have hchart : (MeromorphicFunction.coordinate - algebraMap ℂ _ z).finitePart ∘
          (chartAt ℂ (z : OnePoint ℂ)).symm = fun w : ℂ ↦ w - z := by
        funext w
        simp [MeromorphicFunction.finitePart_def, OnePoint.chartAt_coe,
          MeromorphicFunction.sub_apply_of_eq_coe (MeromorphicFunction.coordinate_apply _)
            (congrFun (MeromorphicFunction.coe_algebraMap z) _)]
      rw [hchart, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      simp
    · have hnotass : ¬ Associated (Polynomial.X - Polynomial.C z) (Polynomial.X - Polynomial.C a) :=
        fun h ↦ hza <| by
          have := Polynomial.eq_of_monic_of_associated (Polynomial.monic_X_sub_C z)
            (Polynomial.monic_X_sub_C a) h
          have := congrArg (fun p : ℂ[X] ↦ p.coeff 0) this
          simpa using this
      simp only [hnotass, ↓reduceIte]
      have hne0 : (MeromorphicFunction.coordinate - algebraMap ℂ _ a) (z : OnePoint ℂ) ≠
          ((0 : ℂ) : OnePoint ℂ) := by
        rw [MeromorphicFunction.sub_apply_of_eq_coe (MeromorphicFunction.coordinate_apply _)
          (congrFun (MeromorphicFunction.coe_algebraMap a) _)]
        simp [sub_eq_zero, hza]
      have hneinf : (MeromorphicFunction.coordinate - algebraMap ℂ _ a) (z : OnePoint ℂ) ≠ ∞ := by
        rw [MeromorphicFunction.sub_apply_of_eq_coe (MeromorphicFunction.coordinate_apply _)
          (congrFun (MeromorphicFunction.coe_algebraMap a) _)]
        exact OnePoint.coe_ne_infty _
      exact (MeromorphicFunction.order_eq_zero_iff).mpr ⟨hne0, hneinf⟩

/-- Analytic order of `ratFuncEquiv g` at `y : OnePoint ℂ` matches algebraic order at
`spherePlace y` for every nonzero `g : RatFunc ℂ`. -/
theorem order_ratFuncEquiv_eq_spherePlace_ord (y : OnePoint ℂ) {g : RatFunc ℂ} (hg : g ≠ 0) :
    MeromorphicFunction.order y (MeromorphicFunction.ratFuncEquiv g) =
      (((spherePlace y).ord g : ℤ) : WithTop ℤ) := by
  -- First prove for nonzero polynomials `p : ℂ[X]` using splitting over algebraically closed `ℂ`.
  have hpoly : ∀ p : ℂ[X], p ≠ 0 →
      MeromorphicFunction.order y (MeromorphicFunction.ratFuncEquiv (algebraMap ℂ[X] _ p)) =
        (((spherePlace y).ord (algebraMap ℂ[X] _ p) : ℤ) : WithTop ℤ) := by
    intro p hp
    have hsplit : p = Polynomial.C p.leadingCoeff *
        (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (IsAlgClosed.splits p).natDegree_eq_card_roots.symm).symm
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    have hC_ne : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C p.leadingCoeff) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
        (Polynomial.C_ne_zero.mpr hlc)
    have hprod_ne : algebraMap ℂ[X] (RatFunc ℂ)
        (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr <|
        Multiset.prod_ne_zero fun h ↦ by
          obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp h
          exact Polynomial.X_sub_C_ne_zero a ha
    conv_lhs => rw [hsplit]
    conv_rhs => rw [hsplit]
    rw [map_mul, map_mul, (MeromorphicFunction.order y).map_mul,
      (spherePlace y).ord_mul hC_ne hprod_ne, WithTop.coe_add]
    have hC1 : MeromorphicFunction.order y
        (MeromorphicFunction.ratFuncEquiv
          (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C p.leadingCoeff))) = 0 := by
      have : MeromorphicFunction.ratFuncEquiv
          (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C p.leadingCoeff)) =
          algebraMap ℂ _ p.leadingCoeff := by
        rw [RatFunc.algebraMap_C]
        exact AlgEquiv.commutes MeromorphicFunction.ratFuncEquiv p.leadingCoeff
      rw [this, MeromorphicFunction.order_algebraMap hlc]
    have hC2 : (spherePlace y).ord
        (algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C p.leadingCoeff)) = 0 := by
      rw [RatFunc.algebraMap_C]
      exact (spherePlace y).ord_algebraMap p.leadingCoeff
    rw [hC1, hC2, zero_add, WithTop.coe_zero, zero_add]
    clear hsplit hp hlc hC_ne hprod_ne hC1 hC2
    induction p.roots using Multiset.induction with
    | empty =>
      simp only [Multiset.map_zero, Multiset.prod_zero, map_one, AddValuation.map_one,
        Place.ord_one, WithTop.coe_zero]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul,
        (MeromorphicFunction.order y).map_mul, (spherePlace y).ord_mul
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
          (Polynomial.X_sub_C_ne_zero a))
        ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
          (Multiset.prod_ne_zero fun h ↦ by
            obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h
            exact Polynomial.X_sub_C_ne_zero b hb)),
        WithTop.coe_add, order_ratFuncEquiv_X_sub_C, ih]
  -- Reduce `g = g.num / g.denom` to polynomials.
  rw [← RatFunc.num_div_denom g]
  have hnum : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hden : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hnum' : algebraMap ℂ[X] (RatFunc ℂ) g.num ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hnum
  have hden' : algebraMap ℂ[X] (RatFunc ℂ) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr hden
  rw [map_div₀, (MeromorphicFunction.order y).map_div, (spherePlace y).ord_div hnum' hden',
    hpoly g.num hnum, hpoly g.denom hden]
  rfl

theorem mem_integers_spherePlace_iff (y : OnePoint ℂ) (g : RatFunc ℂ) :
    g ∈ (spherePlace y).integers ↔ MeromorphicFunction.ratFuncEquiv g y ≠ ∞ := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [(spherePlace y).integers.zero_mem]
  · rw [Place.mem_integers_iff_ord_nonneg, ← MeromorphicFunction.order_nonneg_iff,
      order_ratFuncEquiv_eq_spherePlace_ord y hg, WithTop.coe_nonneg]

/-- The valuation subring of `M(X(H))` consisting of functions without a pole at `x : X(H)`. -/
def pointValuationSubring (H : Subgroup SL(2, ℤ))
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    ValuationSubring (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) where
  carrier := {f | f x ≠ ∞}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, ← MeromorphicFunction.order_nonneg_iff] at ha hb ⊢
    rw [(MeromorphicFunction.order x).map_mul]
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, ← MeromorphicFunction.order_nonneg_iff] at ha hb ⊢
    exact (le_min ha hb).trans ((MeromorphicFunction.order x).map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by
    rw [Set.mem_ofPred_eq, ← MeromorphicFunction.order_nonneg_iff] at ha ⊢
    rwa [(MeromorphicFunction.order x).map_neg]
  mem_or_inv_mem' f := by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← MeromorphicFunction.order_nonneg_iff,
      ← MeromorphicFunction.order_nonneg_iff]
    rcases eq_or_ne f 0 with rfl | hf
    · left; simp
    · rcases le_total (0 : WithTop ℤ) (MeromorphicFunction.order x f) with h | h
      · exact Or.inl h
      · right
        have hne_top : MeromorphicFunction.order x f ≠ ⊤ :=
          ne_top_of_le_ne_top (by simp) h
        lift MeromorphicFunction.order x f to ℤ using hne_top with n hn
        have hinv : MeromorphicFunction.order x f⁻¹ = ((-n : ℤ) : WithTop ℤ) := by
          have := (MeromorphicFunction.order x).map_mul f f⁻¹
          rw [mul_inv_cancel₀ hf, AddValuation.map_one, ← hn] at this
          cases h' : MeromorphicFunction.order x f⁻¹ with
          | top => rw [h', WithTop.add_top] at this; exact absurd this (by simp)
          | coe m =>
            rw [h', ← WithTop.coe_add] at this
            have hnm : n + m = 0 := WithTop.coe_injective this.symm
            congr 1; omega
        rw [hinv, WithTop.coe_nonneg]
        have hn0 : n ≤ 0 := WithTop.coe_le_coe.mp h
        omega

private lemma pointValuationSubring_ne_top (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    pointValuationSubring H x ≠ ⊤ := by
  have ⟨x', hne⟩ : ∃ x' : (H.map sl2zToPSL2R).CompactifiedQuotient, x ≠ x' := by
    cases x with
    | ofQuotient _ => exact ⟨ofCusp (H.cuspOrbitOfSL2Z 1), by simp⟩
    | ofCusp _ => exact ⟨ofQuotient (Quotient.mk _ testPointTwoI), by simp⟩
  obtain ⟨f, hfne⟩ := exists_meromorphicFunction_ne H hne
  intro htop
  cases hfx : f x with
  | infty =>
    have : f ∈ pointValuationSubring H x := htop.symm ▸ trivial
    exact this hfx
  | coe c =>
    let g := (f - algebraMap ℂ _ c)⁻¹
    have hg_ne : f - algebraMap ℂ _ c ≠ 0 := by
      intro h0
      have h1 := congrArg (· x') h0
      have h2 : f x' = (c : OnePoint ℂ) := by
        cases hfx' : f x' with
        | infty =>
          have : (f - algebraMap ℂ _ c) x' = ∞ := by
            rw [← MeromorphicFunction.order_neg_iff]
            have hlt : MeromorphicFunction.order x' f <
                MeromorphicFunction.order x' (algebraMap ℂ _ c) := by
              have hneg := (MeromorphicFunction.order_neg_iff).mpr hfx'
              rcases eq_or_ne c 0 with rfl | hc
              · simp [lt_top_iff_ne_top, hneg.ne_top]
              · rw [MeromorphicFunction.order_algebraMap hc]; exact hneg
            rw [sub_eq_add_neg, (MeromorphicFunction.order x').map_add_of_distinct_val
              (by simpa using hlt.ne), (MeromorphicFunction.order x').map_neg,
              min_eq_left hlt.le]
            exact (MeromorphicFunction.order_neg_iff).mpr hfx'
          rw [this] at h1
          exact absurd h1 (by simp)
        | coe c' =>
          have hsub : (f - algebraMap ℂ _ c) x' = ((c' - c : ℂ) : OnePoint ℂ) :=
            MeromorphicFunction.sub_apply_of_eq_coe hfx'
              (congrFun (MeromorphicFunction.coe_algebraMap c) x')
          rw [hsub] at h1
          have hcc : c' - c = 0 := OnePoint.coe_injective (by simpa using h1)
          rw [sub_eq_zero.mp hcc]
      exact hfne (hfx.trans h2.symm)
    have hval0 : (f - algebraMap ℂ _ c) x = ((0 : ℂ) : OnePoint ℂ) := by
      rw [MeromorphicFunction.sub_apply_of_eq_coe hfx
        (congrFun (MeromorphicFunction.coe_algebraMap c) x), sub_self]
    have hg_inf : g x = ∞ := by
      rw [← MeromorphicFunction.order_neg_iff]
      have hpos : 0 < MeromorphicFunction.order x (f - algebraMap ℂ _ c) :=
        (MeromorphicFunction.order_pos_iff).mpr hval0
      have hne_top : MeromorphicFunction.order x (f - algebraMap ℂ _ c) ≠ ⊤ := fun htop' ↦
        hg_ne (((MeromorphicFunction.order x).zero_iff).mp htop')
      lift MeromorphicFunction.order x (f - algebraMap ℂ _ c) to ℤ using hne_top with n hn
      have hmul := (MeromorphicFunction.order x).map_mul (f - algebraMap ℂ _ c) g
      rw [mul_inv_cancel₀ hg_ne, AddValuation.map_one, ← hn] at hmul
      cases hm : MeromorphicFunction.order x g with
      | top => rw [hm, WithTop.add_top] at hmul; exact absurd hmul (by simp)
      | coe m =>
        rw [hm, ← WithTop.coe_add] at hmul
        have hnm : n + m = 0 := WithTop.coe_injective hmul.symm
        have hn_pos : 0 < n := WithTop.coe_pos.mp hpos
        exact WithTop.coe_lt_zero.mpr (by omega)
    have : g ∈ pointValuationSubring H x := htop.symm ▸ trivial
    exact this hg_inf

/-- Map each point `x ∈ X(H)` to the corresponding place of `M(X(H))`. -/
def pointToPlace (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    Place ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  Place.ofValuationSubring (isFunctionField_meromorphicFunction H)
    (fun c ↦ by
      change (algebraMap ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) c) x ≠ ∞
      rw [congrFun (MeromorphicFunction.coe_algebraMap c) x]
      exact OnePoint.coe_ne_infty c)
    (pointValuationSubring_ne_top H x)

theorem mem_integers_pointToPlace_iff (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient)
    (f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :
    f ∈ (pointToPlace H x).integers ↔ f x ≠ ∞ := by
  rw [pointToPlace, Place.integers_ofValuationSubring]
  rfl

theorem pointToPlace_restrict (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    (pointToPlace H x).restrict ℂ (RatFunc ℂ) = spherePlace (jMapToSphere H x) := by
  symm
  refine Place.eq_of_integers_le fun g hg ↦ ?_
  rw [Place.mem_integers_restrict_iff, mem_integers_pointToPlace_iff, algebraMap_ratFunc_eq,
    ratFuncAlgHom_eq_comap_jMapToSphere]
  simpa [AlgHom.toRingHom_eq_coe, MeromorphicFunction.comapₐ_apply,
    MeromorphicFunction.comap_apply] using (mem_integers_spherePlace_iff _ _).mp hg

theorem pointToPlace_injective (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Function.Injective (pointToPlace H) := by
  intro x₁ x₂ heq
  by_contra hne
  obtain ⟨f, hfne⟩ := exists_meromorphicFunction_ne H hne
  have hint_eq : ∀ g : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient,
      g x₁ ≠ ∞ ↔ g x₂ ≠ ∞ := fun g ↦ by
    rw [← mem_integers_pointToPlace_iff H x₁, ← mem_integers_pointToPlace_iff H x₂, heq]
  cases hf1 : f x₁ with
  | infty =>
    have hf2 : f x₂ ≠ ∞ := fun h ↦ hfne (hf1.trans h.symm)
    exact ((hint_eq f).mpr hf2) hf1
  | coe c =>
    let g := (f - algebraMap ℂ _ c)⁻¹
    have hg_ne : f - algebraMap ℂ _ c ≠ 0 := by
      intro h0
      have h2 := congrArg (· x₂) h0
      cases hf2 : f x₂ with
      | infty => exact (hint_eq f).mp (by rw [hf1]; exact OnePoint.coe_ne_infty c) hf2
      | coe c₂ =>
        have hsub : (f - algebraMap ℂ _ c) x₂ = ((c₂ - c : ℂ) : OnePoint ℂ) :=
          MeromorphicFunction.sub_apply_of_eq_coe hf2
            (congrFun (MeromorphicFunction.coe_algebraMap c) x₂)
        rw [hsub] at h2
        have hcc : c₂ = c := sub_eq_zero.mp (OnePoint.coe_injective (by simpa using h2))
        exact hfne (hf1.trans (by rw [hf2, hcc]))
    have hg1_inf : g x₁ = ∞ := by
      rw [← MeromorphicFunction.order_neg_iff]
      have hpos : 0 < MeromorphicFunction.order x₁ (f - algebraMap ℂ _ c) := by
        rw [MeromorphicFunction.order_pos_iff,
          MeromorphicFunction.sub_apply_of_eq_coe hf1
            (congrFun (MeromorphicFunction.coe_algebraMap c) x₁), sub_self]
      have hne_top : MeromorphicFunction.order x₁ (f - algebraMap ℂ _ c) ≠ ⊤ := fun h ↦
        hg_ne (((MeromorphicFunction.order x₁).zero_iff).mp h)
      lift MeromorphicFunction.order x₁ (f - algebraMap ℂ _ c) to ℤ using hne_top with n hn
      have hmul := (MeromorphicFunction.order x₁).map_mul (f - algebraMap ℂ _ c) g
      rw [mul_inv_cancel₀ hg_ne, AddValuation.map_one, ← hn] at hmul
      cases hm : MeromorphicFunction.order x₁ g with
      | top => rw [hm, WithTop.add_top] at hmul; exact absurd hmul (by simp)
      | coe m =>
        rw [hm, ← WithTop.coe_add] at hmul
        have hnm : n + m = 0 := WithTop.coe_injective hmul.symm
        have hn_pos : 0 < n := WithTop.coe_pos.mp hpos
        exact WithTop.coe_lt_zero.mpr (by omega)
    have hg2_ne_inf : g x₂ ≠ ∞ := by
      have hf2_ne_inf : f x₂ ≠ ∞ := (hint_eq f).mp (by rw [hf1]; exact OnePoint.coe_ne_infty c)
      cases hf2 : f x₂ with
      | infty => exact absurd hf2 hf2_ne_inf
      | coe c₂ =>
        have hc2 : c₂ ≠ c := fun h ↦ hfne (hf1.trans (by rw [hf2, h]))
        have hsub : (f - algebraMap ℂ _ c) x₂ = ((c₂ - c : ℂ) : OnePoint ℂ) :=
          MeromorphicFunction.sub_apply_of_eq_coe hf2
            (congrFun (MeromorphicFunction.coe_algebraMap c) x₂)
        have hord0 : MeromorphicFunction.order x₂ (f - algebraMap ℂ _ c) = 0 :=
          (MeromorphicFunction.order_eq_zero_iff).mpr ⟨by rw [hsub]; simp [sub_eq_zero, hc2],
            by rw [hsub]; exact OnePoint.coe_ne_infty _⟩
        rw [← MeromorphicFunction.order_nonneg_iff]
        have hmul := (MeromorphicFunction.order x₂).map_mul (f - algebraMap ℂ _ c) g
        rw [mul_inv_cancel₀ hg_ne, AddValuation.map_one, hord0, zero_add] at hmul
        rw [← hmul]
    exact ((hint_eq g).mpr hg2_ne_inf) hg1_inf

/-- Every meromorphic function finite on the `jMapToSphere H`-fiber over `y₀` is integral over
`(spherePlace y₀).integers`. -/
private theorem isIntegral_spherePlace_integers_of_forall_ne_infty (H : Subgroup SL(2, ℤ))
    [H.FiniteIndex] {y₀ : OnePoint ℂ}
    (f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
    (hf : ∀ x ∈ jMapToSphere H ⁻¹' {y₀}, f x ≠ ∞) :
    ∃ q : (RatFunc ℂ)[X], q.Monic ∧ Polynomial.aeval f q = 0 ∧
      ∀ i, q.coeff i ∈ (spherePlace y₀).integers := by
  let β := jMapToSphere H
  set n := RiemannSurface.degree β
  set Q : OnePoint ℂ → ℂ[X] := fun y ↦
    (((fiberMultiset β y).map f.finitePart).map fun v ↦ Polynomial.X - Polynomial.C v).prod
  have hcard (y : OnePoint ℂ) : Multiset.card ((fiberMultiset β y).map f.finitePart) = n := by
    rw [Multiset.card_map, β.card_fiberMultiset]
  have hQ (i : ℕ) (hi : i ≤ n) : (fun y ↦ (Q y).coeff i) = fun y ↦
      (-1) ^ (n - i) * ((fiberMultiset β y).map f.finitePart).esymm (n - i) := by
    funext y
    simp only [Q]
    rw [Multiset.prod_X_sub_C_coeff _ (hcard y ▸ hi), hcard]
  have hmero (i : Fin n) (y : OnePoint ℂ) :
      RiemannSurface.MeromorphicAt (fun y ↦ (Q y).coeff i) y := by
    rw [hQ i i.2.le]
    exact (meromorphicAt_const _ y).mul (meromorphicAt_esymm_map_finitePart_fiberMultiset β f _ y)
  have hcont (i : Fin n) : ContinuousAt (fun y ↦ (Q y).coeff i) y₀ := by
    rw [hQ i i.2.le]
    have hana := analyticAt_esymm_map_fiberMultiset β.holomorphic β.not_eventuallyConst
      (IsManifold.chart_mem_maximalAtlas y₀) (mem_chart_source ℂ y₀) (fun x hx ↦ by
        filter_upwards [f.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hf x hx))]
          with x' hx'
        exact mdifferentiableAt_finitePart hx') (n - i)
    refine continuousAt_const.mul ((hana.continuousAt.comp
      ((chartAt ℂ y₀).continuousAt (mem_chart_source ℂ y₀))).congr ?_)
    filter_upwards [(chartAt ℂ y₀).open_source.mem_nhds (mem_chart_source ℂ y₀)] with y hy
    simp only [Function.comp_apply, (chartAt ℂ y₀).left_inv hy]
  set A : Fin n → MeromorphicFunction (OnePoint ℂ) := fun i ↦ ofMeromorphic (hmero i)
  set p : (MeromorphicFunction (OnePoint ℂ))[X] := TauCeti.Polynomial.monicOfCoeff A
  have hpf : p.eval₂ (comapₐ β β.holomorphic β.nonconstant).toRingHom f = 0 := by
    refine eq_of_forall_apply_eq (p := fun x ↦ ∀ x' ∈ β ⁻¹' {β x}, f x' ≠ ∞) (fun x₀ ↦ ?_)
      fun x hx ↦ ?_
    · have hB : (β ⁻¹' (β '' {x | f x = ∞})).Finite :=
        (f.finite_setOf_eq_infty.image β).preimage' fun y _ ↦ β.finite_fiber y
      filter_upwards [mem_codiscrete_iff_forall_mem_nhdsNE.1 hB.compl_mem_codiscrete x₀]
        with x hx x' hx' hfx'
      exact hx ⟨x', hfx', hx'⟩
    · have hcontx (i : Fin n) : ContinuousAt (fun y ↦ (Q y).coeff i) (β x) := by
        rw [hQ i i.2.le]
        have hana := analyticAt_esymm_map_fiberMultiset β.holomorphic β.not_eventuallyConst
          (IsManifold.chart_mem_maximalAtlas (β x)) (mem_chart_source ℂ (β x))
          (fun x' hx' ↦ by
            filter_upwards [f.continuous.continuousAt.eventually (isOpen_ne.mem_nhds (hx x' hx'))]
              with x'' hx''
            exact mdifferentiableAt_finitePart hx'') (n - i)
        refine continuousAt_const.mul ((hana.continuousAt.comp
          ((chartAt ℂ (β x)).continuousAt (mem_chart_source ℂ (β x)))).congr ?_)
        filter_upwards [(chartAt ℂ (β x)).open_source.mem_nhds (mem_chart_source ℂ (β x))]
          with y hy
        simp only [Function.comp_apply, (chartAt ℂ (β x)).left_inv hy]
      have hcoeff (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
          (comapₐ β β.holomorphic β.nonconstant).toRingHom (p.coeff i) x =
            ↑((Q (β x)).coeff i) := by
        have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comapₐ_apply, comap_apply]
        rcases hi'.lt_or_eq with hin | rfl
        · have hA := TauCeti.Polynomial.coeff_monicOfCoeff A ⟨i, hin⟩
          rw [Fin.val_mk] at hA
          rw [hA]
          exact ofMeromorphic_apply_of_continuousAt _ (hcontx ⟨i, hin⟩)
        · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self, MeromorphicFunction.coe_one,
            congrFun (hQ n le_rfl) (β x), Nat.sub_self, pow_zero, Multiset.esymm_zero, one_mul]
      rw [eval₂_eq_sum_range, TauCeti.Polynomial.natDegree_monicOfCoeff,
        MeromorphicFunction.coe_zero,
        sum_apply_of_eq_coe fun i hi ↦ mul_apply_of_eq_coe (hcoeff i hi)
          (pow_apply_of_eq_coe (coe_finitePart (hx x rfl)).symm i)]
      rw [← eval_eq_sum_range' (by
          simp only [Q]
          rw [natDegree_multiset_prod_X_sub_C_eq_card, hcard]
          omega),
        eval_multiset_prod, Multiset.map_map]
      refine congrArg _ (Multiset.prod_eq_zero
        (Multiset.mem_map.2 ⟨f.finitePart x, ?_, by simp⟩))
      exact Multiset.mem_map_of_mem _ ((mem_fiberMultiset (β.finite_fiber (β x))).2
        ⟨rfl, localMultiplicity_pos β x⟩)
  let q : (RatFunc ℂ)[X] := p.map MeromorphicFunction.ratFuncEquiv.symm.toRingEquiv.toRingHom
  refine ⟨q, (TauCeti.Polynomial.monic_monicOfCoeff A).map _, ?_, ?_⟩
  · have hcomp : (algebraMap (RatFunc ℂ)
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)).comp
        MeromorphicFunction.ratFuncEquiv.symm.toRingEquiv.toRingHom =
        (comapₐ β β.holomorphic β.nonconstant).toRingHom := by
      ext g : 1
      change algebraMap (RatFunc ℂ) _ (MeromorphicFunction.ratFuncEquiv.symm g) =
        comapₐ β β.holomorphic β.nonconstant g
      rw [algebraMap_ratFunc_eq, ratFuncAlgHom_eq_comap_jMapToSphere]
      simp [β]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, hpf]
  · intro i
    rw [mem_integers_spherePlace_iff]
    have hcoeff_q : MeromorphicFunction.ratFuncEquiv (q.coeff i) = p.coeff i := by
      simp [q]
    rw [hcoeff_q]
    rcases lt_or_ge i n with hin | hge
    · have hA := TauCeti.Polynomial.coeff_monicOfCoeff A ⟨i, hin⟩
      rw [Fin.val_mk] at hA
      rw [hA, ofMeromorphic_apply_of_continuousAt _ (hcont ⟨i, hin⟩)]
      exact OnePoint.coe_ne_infty _
    · rcases eq_or_lt_of_le hge with rfl | hgt
      · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self]
        simp
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          ((TauCeti.Polynomial.natDegree_monicOfCoeff A).symm ▸ hgt)]
        simp

theorem pointToPlace_surjective (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Function.Surjective (pointToPlace H) := by
  classical
  intro P
  let P₀ := P.restrict ℂ (RatFunc ℂ)
  let y₀ := spherePlace.symm P₀
  by_contra hnot
  push Not at hnot
  let fib : Finset (H.map sl2zToPSL2R).CompactifiedQuotient :=
    ((jMapToSphere H).finite_fiber y₀).toFinset
  let S : Finset (Place ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)) :=
    insert P (fib.image (pointToPlace H))
  let r : Place ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) → ℤ :=
    fun Q ↦ if Q = P then -1 else 0
  obtain ⟨f, hf_ord⟩ := Place.exists_forall_mem_ord_eq S r
  have hf_P : P.ord f = -1 := by
    have := hf_ord P (Finset.mem_insert_self P _)
    simpa [r] using this
  have hf_fib : ∀ x ∈ jMapToSphere H ⁻¹' {y₀}, f x ≠ ∞ := by
    intro x hx
    rw [← mem_integers_pointToPlace_iff H x, Place.mem_integers_iff_ord_nonneg]
    have hmem : pointToPlace H x ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (((jMapToSphere H).finite_fiber y₀).mem_toFinset.mpr hx))
    have h := hf_ord (pointToPlace H x) hmem
    simp only [r, hnot x, ↓reduceIte] at h
    omega
  obtain ⟨q, hq_monic, hq_eval, hq_coeff⟩ :=
    isIntegral_spherePlace_integers_of_forall_ne_infty H f hf_fib
  have hP₀_eq : spherePlace y₀ = P₀ := spherePlace.apply_symm_apply P₀
  have hcoeff_mem : ∀ i, q.coeff i ∈ P₀.integers := fun i ↦ by
    rw [← hP₀_eq]
    exact hq_coeff i
  let qR : (P₀.integers)[X] := ∑ i ∈ Finset.range (q.natDegree + 1),
    Polynomial.monomial i ⟨q.coeff i, hcoeff_mem i⟩
  have hqR_map : qR.map (algebraMap P₀.integers (RatFunc ℂ)) = q := by
    ext i
    rw [Polynomial.coeff_map]
    simp only [qR]
    rw [show (∑ j ∈ Finset.range (q.natDegree + 1),
        Polynomial.monomial j (⟨q.coeff j, hcoeff_mem j⟩ : P₀.integers)).coeff i =
        ∑ j ∈ Finset.range (q.natDegree + 1),
          (Polynomial.monomial j (⟨q.coeff j, hcoeff_mem j⟩ : P₀.integers)).coeff i from
      map_sum (Polynomial.lcoeff P₀.integers i) _ _]
    rw [map_sum]
    by_cases hi : i ∈ Finset.range (q.natDegree + 1)
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hbi.symm, map_zero]
      · intro h; exact absurd hi h
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hbi : b ≠ i := fun h ↦ hi (h ▸ hb)
        rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hbi.symm, map_zero]]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range, not_lt] at hi; omega)).symm
  have hqR_monic : qR.Monic := by
    have hdeg : qR.natDegree = q.natDegree := by
      have := congrArg Polynomial.natDegree hqR_map
      rwa [Polynomial.natDegree_map_eq_of_injective Subtype.val_injective] at this
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    have h1 := congrArg (fun p : (RatFunc ℂ)[X] ↦ p.coeff q.natDegree) hqR_map
    rw [Polynomial.coeff_map] at h1
    exact h1.trans hq_monic.leadingCoeff
  let _ : Algebra P₀.integers (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
    Algebra.compHom _ (algebraMap P₀.integers (RatFunc ℂ))
  have _ : IsScalarTower P₀.integers (RatFunc ℂ)
      (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
    IsScalarTower.of_compHom P₀.integers (RatFunc ℂ) _
  have hf_int : IsIntegral P₀.integers f := by
    refine ⟨qR, hqR_monic, ?_⟩
    rw [IsScalarTower.algebraMap_eq P₀.integers (RatFunc ℂ) _,
      ← Polynomial.eval₂_map, hqR_map, ← Polynomial.aeval_def, hq_eval]
  have hf_mem_P : f ∈ P.integers :=
    P.mem_integers_of_isIntegral (R := P₀.integers)
      (fun r ↦ by
        rw [IsScalarTower.algebraMap_apply P₀.integers (RatFunc ℂ) _]
        exact (Place.mem_integers_restrict_iff ℂ (RatFunc ℂ) P r.1).mp r.2)
      hf_int
  have h0 : 0 ≤ P.ord f := P.mem_integers_iff_ord_nonneg.mp hf_mem_P
  omega

/-- **Exact bijection between points of `X(H)` and places of `M(X(H))`**. -/
def pointPlaceEquiv (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    (H.map sl2zToPSL2R).CompactifiedQuotient ≃
      Place ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  Equiv.ofBijective (pointToPlace H) ⟨pointToPlace_injective H, pointToPlace_surjective H⟩

@[simp]
theorem pointPlaceEquiv_apply (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    pointPlaceEquiv H x = pointToPlace H x :=
  Equiv.ofBijective_apply (pointToPlace H) _ x

theorem pointPlaceEquiv_restrict (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    (pointPlaceEquiv H x).restrict ℂ (RatFunc ℂ) = spherePlace (jMapToSphere H x) := by
  rw [pointPlaceEquiv_apply]
  exact pointToPlace_restrict H x

theorem pointPlaceEquiv_degree (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    (pointPlaceEquiv H x).degree = 1 :=
  Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ (isFunctionField_meromorphicFunction H)

theorem pointPlaceEquiv_relativeDegree (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    Place.relativeDegree ℂ (RatFunc ℂ) (pointPlaceEquiv H x) = 1 := by
  have h := Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict (k := ℂ) (k' := ℂ)
    (F := RatFunc ℂ) (pointPlaceEquiv H x)
  rw [Module.finrank_self, one_mul, pointPlaceEquiv_degree H x,
    Place.degree_eq_one_of_isAlgClosed_of_isFunctionField _ (IsFunctionField.ratFunc ℂ),
    mul_one] at h
  exact h.symm

/-- Simultaneous proof that for every `x : X(H)`:
1. `((pointPlaceEquiv H x).ord f : WithTop ℤ) = MeromorphicFunction.order x f` for all `f ≠ 0`;
2. `Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x)` equals
   `localMultiplicity (jMapToSphere H) x`. -/
private theorem pointPlaceEquiv_ord_and_ramificationIdx (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x₀ : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    (∀ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient, f ≠ 0 →
      (((pointPlaceEquiv H x₀).ord f : ℤ) : WithTop ℤ) = MeromorphicFunction.order x₀ f) ∧
    Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x₀) =
      localMultiplicity (jMapToSphere H) x₀ := by
  classical
  let β := jMapToSphere H
  have hscale (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
      ∃ m : ℕ, 1 ≤ m ∧
        (∀ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient, f ≠ 0 →
          MeromorphicFunction.order x f =
            (((m : ℤ) * (pointPlaceEquiv H x).ord f : ℤ) : WithTop ℤ)) ∧
        localMultiplicity β x =
          Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) * m := by
    obtain ⟨t, ht, _⟩ := (pointPlaceEquiv H x).exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
    have ht_ne : t ≠ 0 := by
      intro h; rw [h, Place.ord_zero] at ht; exact zero_ne_one ht
    have ht_pos : 0 < MeromorphicFunction.order x t := by
      have ht_int : t ∈ (pointToPlace H x).integers := by
        rw [← pointPlaceEquiv_apply]
        exact (pointPlaceEquiv H x).mem_integers_iff_ord_nonneg.mpr (by omega)
      have hge : 0 ≤ MeromorphicFunction.order x t :=
        (MeromorphicFunction.order_nonneg_iff).mpr ((mem_integers_pointToPlace_iff H x t).mp ht_int)
      have hinv_neg : MeromorphicFunction.order x t⁻¹ < 0 := by
        rw [MeromorphicFunction.order_neg_iff]
        by_contra hne
        have hmem := (mem_integers_pointToPlace_iff H x t⁻¹).mpr hne
        rw [← pointPlaceEquiv_apply] at hmem
        have hord := (pointPlaceEquiv H x).mem_integers_iff_ord_nonneg.mp hmem
        rw [Place.ord_inv, ht] at hord
        omega
      refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
      have hmul := (MeromorphicFunction.order x).map_mul t t⁻¹
      rw [mul_inv_cancel₀ ht_ne, AddValuation.map_one, ← h0, zero_add] at hmul
      rw [← hmul] at hinv_neg
      exact lt_irrefl 0 hinv_neg
    have ht_ne_top : MeromorphicFunction.order x t ≠ ⊤ := fun h ↦
      ht_ne (((MeromorphicFunction.order x).zero_iff).mp h)
    lift MeromorphicFunction.order x t to ℤ using ht_ne_top with mZ hmZ
    have hmZ_pos : 0 < mZ := WithTop.coe_pos.mp ht_pos
    let m : ℕ := mZ.toNat
    have hm_coe : (m : ℤ) = mZ := Int.toNat_of_nonneg hmZ_pos.le
    have hm_pos : 1 ≤ m := by omega
    have hord_f : ∀ f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient, f ≠ 0 →
        MeromorphicFunction.order x f =
          (((m : ℤ) * (pointPlaceEquiv H x).ord f : ℤ) : WithTop ℤ) := by
      intro f hf
      set k := (pointPlaceEquiv H x).ord f
      let u := f * (t ^ k)⁻¹
      have hu_ne : u ≠ 0 := mul_ne_zero hf (inv_ne_zero (zpow_ne_zero k ht_ne))
      have hu_ord : (pointPlaceEquiv H x).ord u = 0 := by
        rw [Place.ord_mul _ hf (inv_ne_zero (zpow_ne_zero k ht_ne)), Place.ord_inv,
          Place.ord_zpow, ht, mul_one, add_neg_cancel]
      have hu_zero : MeromorphicFunction.order x u = 0 := by
        have hu_int : u ∈ (pointToPlace H x).integers := by
          rw [← pointPlaceEquiv_apply]
          exact (pointPlaceEquiv H x).mem_integers_iff_ord_nonneg.mpr (by omega)
        have hu_inv_int : u⁻¹ ∈ (pointToPlace H x).integers := by
          rw [← pointPlaceEquiv_apply]
          exact (pointPlaceEquiv H x).mem_integers_iff_ord_nonneg.mpr
            (by rw [Place.ord_inv, hu_ord]; omega)
        have hge : 0 ≤ MeromorphicFunction.order x u :=
          (MeromorphicFunction.order_nonneg_iff).mpr
            ((mem_integers_pointToPlace_iff H x u).mp hu_int)
        have hinv_ge : 0 ≤ MeromorphicFunction.order x u⁻¹ :=
          (MeromorphicFunction.order_nonneg_iff).mpr
            ((mem_integers_pointToPlace_iff H x u⁻¹).mp hu_inv_int)
        have hmul := (MeromorphicFunction.order x).map_mul u u⁻¹
        rw [mul_inv_cancel₀ hu_ne, AddValuation.map_one] at hmul
        cases hu' : MeromorphicFunction.order x u with
        | top => rw [hu'] at hmul; exact absurd hmul (by simp)
        | coe a =>
          cases huinv' : MeromorphicFunction.order x u⁻¹ with
          | top => rw [huinv', WithTop.add_top] at hmul; exact absurd hmul (by simp)
          | coe b =>
            rw [hu', huinv', ← WithTop.coe_add] at hmul
            have hab : a + b = 0 := WithTop.coe_injective hmul.symm
            have ha : 0 ≤ a := WithTop.coe_nonneg.mp (hu' ▸ hge)
            have hb : 0 ≤ b := WithTop.coe_nonneg.mp (huinv' ▸ hinv_ge)
            congr 1; omega
      have htk : MeromorphicFunction.order x (t ^ k) = (((m : ℤ) * k : ℤ) : WithTop ℤ) := by
        have hnat : ∀ n : ℕ, MeromorphicFunction.order x (t ^ n) =
            (((m : ℤ) * (n : ℤ) : ℤ) : WithTop ℤ) := by
          intro n
          rw [(MeromorphicFunction.order x).map_pow, ← hmZ, ← hm_coe, ← WithTop.coe_nsmul]
          congr 1; simp [mul_comm]
        cases k with
        | ofNat n => simpa using hnat n
        | negSucc n =>
          have hmul := (MeromorphicFunction.order x).map_mul (t ^ (n + 1)) (t ^ Int.negSucc n)
          rw [← zpow_natCast, ← zpow_add₀ ht_ne, show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by
            omega, zpow_zero, AddValuation.map_one, zpow_natCast, hnat (n + 1)] at hmul
          cases hneg : MeromorphicFunction.order x (t ^ Int.negSucc n) with
          | top => rw [hneg, WithTop.add_top] at hmul; exact absurd hmul (by simp)
          | coe c =>
            rw [hneg, ← WithTop.coe_add] at hmul
            have hc : (m : ℤ) * ((n + 1 : ℕ) : ℤ) + c = 0 := WithTop.coe_injective hmul.symm
            have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := by omega
            congr 1; rw [hns]; linarith
      have hf_eq : f = u * t ^ k := by simp [u, zpow_ne_zero k ht_ne]
      rw [hf_eq, (MeromorphicFunction.order x).map_mul, hu_zero, zero_add, htk]
    obtain ⟨u₀, hu₀, _⟩ := (spherePlace (β x)).exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
    have hu₀_ne : u₀ ≠ 0 := by
      intro h; rw [h, Place.ord_zero] at hu₀; exact zero_ne_one hu₀
    have halg_ne : algebraMap (RatFunc ℂ)
        (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) u₀ ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (RatFunc ℂ) _).injective).mpr hu₀_ne
    have hlhs : MeromorphicFunction.order x
        (algebraMap (RatFunc ℂ) _ u₀) = ((localMultiplicity β x : ℤ) : WithTop ℤ) := by
      have hcomap : algebraMap (RatFunc ℂ)
          (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) u₀ =
          MeromorphicFunction.comap β β.holomorphic β.nonconstant
            (MeromorphicFunction.ratFuncEquiv u₀) := by
        rw [algebraMap_ratFunc_eq, ratFuncAlgHom_eq_comap_jMapToSphere]
        simp [β]
      rw [hcomap, MeromorphicFunction.order_apply,
        MeromorphicFunction.meromorphicOrderAt_finitePart_comap,
        ← MeromorphicFunction.order_apply,
        order_ratFuncEquiv_eq_spherePlace_ord (β x) hu₀_ne, hu₀]
      simp
    have hrhs : MeromorphicFunction.order x (algebraMap (RatFunc ℂ) _ u₀) =
        (((Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) * m : ℕ) : ℤ) : WithTop ℤ) := by
      rw [hord_f _ halg_ne, Place.ord_algebraMap_restrict (k := ℂ) (F := RatFunc ℂ),
        pointPlaceEquiv_restrict H x, hu₀, mul_one]
      push_cast
      rw [mul_comm]
    have hmult : localMultiplicity β x =
        Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) * m := by
      have := WithTop.coe_injective (hlhs.symm.trans hrhs)
      exact_mod_cast this
    exact ⟨m, hm_pos, hord_f, hmult⟩
  let y₀ := β x₀
  let P₀ := spherePlace y₀
  let fib : Finset (H.map sl2zToPSL2R).CompactifiedQuotient := (β.finite_fiber y₀).toFinset
  choose m hm_pos hm_ord hm_mult using hscale
  have hsum_mult : ∑ x ∈ fib, localMultiplicity β x = RiemannSurface.degree β := by
    simpa [fib] using (RiemannSurface.degree_eq_fiber_sum β y₀).symm
  have hfib_iff : ∀ P : Place ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient),
      P ∈ fib.image (pointPlaceEquiv H) ↔ P.restrict ℂ (RatFunc ℂ) = P₀ := by
    intro P
    simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      fib]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [pointPlaceEquiv_restrict H x, hx]
    · intro hP
      refine ⟨(pointPlaceEquiv H).symm P, ?_, (pointPlaceEquiv H).apply_symm_apply P⟩
      apply spherePlace.injective
      rw [← pointPlaceEquiv_restrict H ((pointPlaceEquiv H).symm P),
        (pointPlaceEquiv H).apply_symm_apply P, hP]
  have hsum_ram : ∑ x ∈ fib, Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) =
      RiemannSurface.degree β := by
    have h1 : ∑ x ∈ fib, Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) =
        ∑ P ∈ fib.image (pointPlaceEquiv H),
          Place.ramificationIdx (RatFunc ℂ) P * Place.relativeDegree ℂ (RatFunc ℂ) P := by
      rw [Finset.sum_image (fun a _ b _ h ↦ (pointPlaceEquiv H).injective h)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pointPlaceEquiv_relativeDegree H x, mul_one]
    rw [h1, Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable ℂ (RatFunc ℂ)
      P₀ hfib_iff, finrank_ratFunc_eq_index_withCenter H]
    exact (degree_jMapToSphere H).symm
  have hterm_eq : ∀ x ∈ fib,
      Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) * m x =
        Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) := by
    have hsum_eq : ∑ x ∈ fib, Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) * m x =
        ∑ x ∈ fib, Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) := by
      rw [← Finset.sum_congr rfl (fun x _ ↦ hm_mult x), hsum_mult, hsum_ram]
    have hle : ∀ x ∈ fib, Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) ≤
        Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) * m x := fun x _ ↦
      Nat.le_mul_of_pos_right _ (hm_pos x)
    intro x hx
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq.symm x hx |>.symm
  have hx₀_mem : x₀ ∈ fib := (β.finite_fiber y₀).mem_toFinset.mpr rfl
  have he_pos : 0 < Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x₀) :=
    Place.ramificationIdx_pos (RatFunc ℂ) _
  have hm₀ : m x₀ = 1 := by
    have h := hterm_eq x₀ hx₀_mem
    exact Nat.eq_of_mul_eq_mul_left he_pos (h.trans (mul_one _).symm)
  refine ⟨fun f hf ↦ ?_, ?_⟩
  · rw [hm_ord x₀ f hf, hm₀, Nat.cast_one, one_mul]
  · rw [hm_mult x₀, hm₀, mul_one]

/-- **Exact order match**: for every `x : X(H)` and nonzero `f : M(X(H))`, the algebraic order
at `pointPlaceEquiv H x` equals the analytic meromorphic order at `x`. -/
theorem pointPlaceEquiv_ord (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient)
    {f : MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient} (hf : f ≠ 0) :
    (((pointPlaceEquiv H x).ord f : ℤ) : WithTop ℤ) = MeromorphicFunction.order x f :=
  (pointPlaceEquiv_ord_and_ramificationIdx H x).1 f hf

/-- **Exact ramification match**: for every `x : X(H)`, the ramification index of
`pointPlaceEquiv H x` over `RatFunc ℂ` equals the analytic local multiplicity of `jMapToSphere H`
at `x`. -/
theorem pointPlaceEquiv_ramificationIdx (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    Place.ramificationIdx (RatFunc ℂ) (pointPlaceEquiv H x) =
      localMultiplicity (jMapToSphere H) x :=
  (pointPlaceEquiv_ord_and_ramificationIdx H x).2

/-! ### 5. Canonical Divisor and Its Exact Coefficients -/

/-- The canonical divisor of `M(X(H))` obtained by taking the cotrace of the standard Weil
differential of `RatFunc ℂ`. -/
def canonicalDivisor (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Divisor ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) :=
  let hRat := IsFunctionField.ratFunc ℂ
  let hF := isFunctionField_meromorphicFunction H
  let hexF := isIntegrallyClosedIn_meromorphicFunction H
  let ω₀ : ↥(weilDifferentialSpace ℂ (RatFunc ℂ)) :=
    ⟨ratFuncWeilDifferential ℂ, ratFuncWeilDifferential_mem ℂ⟩
  weilDifferentialDivisor hF hexF
    (weilDifferentialCotrace ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
      hRat hF ω₀).2
    (by
      intro h0
      have hω0 : ω₀ = 0 := by
        have hinj := weilDifferentialCotrace_injective (k' := ℂ)
          (F' := MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) hRat hF
        have hzero :
            weilDifferentialCotrace ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
              hRat hF ω₀ = 0 := Subtype.ext h0
        exact hinj (hzero.trans (map_zero _).symm)
      exact ratFuncWeilDifferential_ne_zero ℂ (congrArg Subtype.val hω0))

/-- `canonicalDivisor H` is a Riemann–Roch divisor for `M(X(H))`. -/
theorem isRiemannRochDivisor_canonicalDivisor (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    (canonicalDivisor H).IsRiemannRochDivisor
      (genus ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)) :=
  isRiemannRochDivisor_weilDifferentialDivisor
    (isFunctionField_meromorphicFunction H) (isIntegrallyClosedIn_meromorphicFunction H) _ _

/-- Formula for `canonicalDivisor H` as `conorm (-2 · ∞) + different`. -/
theorem canonicalDivisor_eq (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    canonicalDivisor H =
      Divisor.conorm ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        ((-2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℂ)) +
      Divisor.different ℂ (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)
        (IsFunctionField.ratFunc ℂ) := by
  let hRat := IsFunctionField.ratFunc ℂ
  let hF := isFunctionField_meromorphicFunction H
  let hexRat : IsIntegrallyClosedIn ℂ (RatFunc ℂ) := isIntegrallyClosedIn_ratFunc
  let hexF := isIntegrallyClosedIn_meromorphicFunction H
  let ω₀ : ↥(weilDifferentialSpace ℂ (RatFunc ℂ)) :=
    ⟨ratFuncWeilDifferential ℂ, ratFuncWeilDifferential_mem ℂ⟩
  have hω₀ : ω₀ ≠ 0 := fun h ↦ ratFuncWeilDifferential_ne_zero ℂ (congrArg Subtype.val h)
  have hcot := weilDifferentialDivisor_weilDifferentialCotrace (k' := ℂ)
    (F' := MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient) hRat hF hexRat hexF ω₀ hω₀
  have hrat : weilDifferentialDivisor hRat hexRat ω₀.2
      (by simpa [ω₀] using ratFuncWeilDifferential_ne_zero ℂ) =
      (-2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℂ) :=
    weilDifferentialDivisor_ratFuncWeilDifferential ℂ
  rw [canonicalDivisor, hcot, hrat]

private lemma differentExponent_pointPlaceEquiv (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (x : (H.map sl2zToPSL2R).CompactifiedQuotient) :
    (Place.differentExponent ℂ (RatFunc ℂ) (pointPlaceEquiv H x) : ℤ) =
      (localMultiplicity (jMapToSphere H) x : ℤ) - 1 := by
  have htame := Place.isTame_of_charZero ℂ (RatFunc ℂ) (pointPlaceEquiv H x)
  have h := (Place.ramificationIdx_eq_differentExponent_add_one_iff ℂ (RatFunc ℂ)
    (pointPlaceEquiv H x)).mpr htame
  rw [pointPlaceEquiv_ramificationIdx H x] at h
  omega

/-- Coefficient of `canonicalDivisor H` at an interior point `x = ofQuotient p`: equals `e_x - 1`,
where `e_x = localMultiplicity (jMapToSphere H) x`. -/
theorem coeff_canonicalDivisor_ofQuotient (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (p : MulAction.orbitRel.Quotient (H.map sl2zToPSL2R) ℍ) :
    (canonicalDivisor H).coeff (pointPlaceEquiv H (ofQuotient p)) =
      (localMultiplicity (jMapToSphere H) (ofQuotient p) : ℤ) - 1 := by
  rw [canonicalDivisor_eq, WeilDivisor.coeff_add, Divisor.coeff_conorm,
    Divisor.coeff_different, pointPlaceEquiv_restrict, pointPlaceEquiv_ramificationIdx,
    differentExponent_pointPlaceEquiv]
  have hne_inf : jMapToSphere H (ofQuotient p) ≠ (∞ : OnePoint ℂ) := by
    induction p using Quotient.inductionOn with
    | _ τ => rw [jMapToSphere_ofQuotient]; exact OnePoint.coe_ne_infty _
  have hP_ne : spherePlace (jMapToSphere H (ofQuotient p)) ≠ Place.infty ℂ := by
    rw [← spherePlace_infty]
    exact fun h ↦ hne_inf (spherePlace.injective h)
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hP_ne]
  ring

/-- Coefficient of `canonicalDivisor H` at a cusp `x = ofCusp C`: equals `-e_x - 1`,
where `e_x = localMultiplicity (jMapToSphere H) x`. -/
theorem coeff_canonicalDivisor_ofCusp (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (C : (H.map sl2zToPSL2R).CuspOrbit) :
    (canonicalDivisor H).coeff (pointPlaceEquiv H (ofCusp C)) =
      -(localMultiplicity (jMapToSphere H) (ofCusp C) : ℤ) - 1 := by
  rw [canonicalDivisor_eq, WeilDivisor.coeff_add, Divisor.coeff_conorm,
    Divisor.coeff_different, pointPlaceEquiv_restrict, pointPlaceEquiv_ramificationIdx,
    differentExponent_pointPlaceEquiv]
  have hinf : jMapToSphere H (ofCusp C) = (∞ : OnePoint ℂ) :=
    jMapToSphere_ofCusp H C
  rw [hinf, spherePlace_infty, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self]
  ring

end PaperLib.VectorValuedModular
