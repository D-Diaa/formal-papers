/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive
public import TauCeti.FieldTheory.FunctionField.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.FieldTheory.GaloisGroups.Blocks
import TauCeti.FieldTheory.FunctionField.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Monodromy Galois group of a univariate polynomial

Given a field `K` and a polynomial `f ∈ K[X]` of degree `n ≥ 2` with `(n : K) ≠ 0`, this file
sets up the rational-function extension `K(x) / K(f(x))` and the monodromy polynomial
`f(Z) - f(x) ∈ K(f(x))[Z]`, establishes irreducibility, separability, and the isomorphism
`K(x) ≃ₐ[K(f(x))] K(f(x))(x₀)` for any root `x₀` in the splitting field `L`, and proves the
two key bridges in the Fried–Turnwald dictionary over algebraically closed `K`:

* Indecomposability of `f` implies primitivity of the monodromy group `Gal(L / K(f(x)))` on the
  root set of `f(Z) - f(x)` (via Lüroth's theorem and single-pole normalization).
* `2`-transitivity of `Gal(L / K(f(x)))` on the root set implies irreducibility of the bivariate
  difference quotient `(f(X) - f(Y)) / (X - Y) ∈ K[X, Y]` (via Gauss's lemma).
-/

namespace Polynomial

open TauCeti
open scoped IntermediateField

@[expose] public section

/-- The subfield `K(f(x))` of `RatFunc K` generated over `K` by `f(x)`. -/
noncomputable def baseField {K : Type*} [Field K] (f : K[X]) :
    IntermediateField K (RatFunc K) :=
  K⟮algebraMap K[X] (RatFunc K) f⟯

/-- `f(x)` lies in `baseField f`. -/
@[simp]
theorem mem_baseField_self {K : Type*} [Field K] (f : K[X]) :
    algebraMap K[X] (RatFunc K) f ∈ baseField f :=
  IntermediateField.mem_adjoin_simple_self K _

/-- The monodromy polynomial `f(Z) - f(x)` over `K(f(x))`. -/
noncomputable def monodromyPoly {K : Type*} [Field K] (f : K[X]) : (baseField f)[X] :=
  f.map (algebraMap K (baseField f)) -
    C ⟨algebraMap K[X] (RatFunc K) f, mem_baseField_self f⟩

end

section Setup

variable {K : Type*} [Field K] {f : K[X]}

public theorem algebraMap_poly_ne_C (hdeg : 1 ≤ f.natDegree) :
    ¬ ∃ c : K, algebraMap K[X] (RatFunc K) f = RatFunc.C c := by
  rintro ⟨c, hc⟩
  rw [← RatFunc.algebraMap_C] at hc
  have hf : f = C c := RatFunc.algebraMap_injective K hc
  rw [hf, natDegree_C] at hdeg
  omega

private theorem transcendental_algebraMap_poly (hdeg : 1 ≤ f.natDegree) :
    Transcendental K (algebraMap K[X] (RatFunc K) f) :=
  RatFunc.transcendental_of_ne_C _ (algebraMap_poly_ne_C hdeg)

/-- The canonical `K`-algebra isomorphism `RatFunc K ≃ₐ[K] baseField f` sending `X ↦ f(x)`. -/
public noncomputable def baseFieldEquiv (hdeg : 1 ≤ f.natDegree) :
    RatFunc K ≃ₐ[K] baseField f :=
  RatFunc.algEquivOfTranscendental (algebraMap K[X] (RatFunc K) f)
    (transcendental_algebraMap_poly hdeg)

@[simp]
public theorem baseFieldEquiv_X (hdeg : 1 ≤ f.natDegree) :
    (baseFieldEquiv hdeg RatFunc.X : RatFunc K) = algebraMap K[X] (RatFunc K) f :=
  RatFunc.algEquivOfTranscendental_X (algebraMap K[X] (RatFunc K) f)
    (transcendental_algebraMap_poly hdeg)

public theorem baseFieldEquiv_algebraMap (hdeg : 1 ≤ f.natDegree) (g : K[X]) :
    (baseFieldEquiv hdeg (algebraMap K[X] (RatFunc K) g) : RatFunc K) =
      algebraMap K[X] (RatFunc K) (g.comp f) := by
  have h1 := RatFunc.algEquivOfTranscendental_algebraMap (algebraMap K[X] (RatFunc K) f)
    (transcendental_algebraMap_poly hdeg) g
  have h2 := congrArg Subtype.val h1
  change (baseFieldEquiv hdeg (algebraMap K[X] (RatFunc K) g) : RatFunc K) =
    (aeval (IntermediateField.AdjoinSimple.gen K (algebraMap K[X] (RatFunc K) f)) g :
      RatFunc K) at h2
  rw [h2, ← IntermediateField.coe_val, ← aeval_algHom_apply]
  change aeval (algebraMap K[X] (RatFunc K) f) g = algebraMap K[X] (RatFunc K) (g.comp f)
  rw [aeval_algebraMap_apply, comp_eq_aeval]

public theorem isFunctionField_baseField (hdeg : 1 ≤ f.natDegree) :
    IsFunctionField K (baseField f) :=
  (transcendental_algebraMap_poly hdeg).isFunctionField_adjoin

public theorem finrank_baseField_ratFunc :
    Module.finrank (baseField f) (RatFunc K) = f.natDegree := by
  change Module.finrank K⟮algebraMap K[X] (RatFunc K) f⟯ (RatFunc K) = f.natDegree
  rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    natDegree_one, Nat.max_zero]

public theorem finiteDimensional_baseField_ratFunc (hdeg : 1 ≤ f.natDegree) :
    FiniteDimensional (baseField f) (RatFunc K) := by
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_baseField_ratFunc]
  omega

public theorem natDegree_monodromyPoly (hdeg : 1 ≤ f.natDegree) :
    (monodromyPoly f).natDegree = f.natDegree := by
  have hinj := (algebraMap K (baseField f)).injective
  have hdeg_map : (f.map (algebraMap K (baseField f))).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  have hlt : (C (⟨algebraMap K[X] (RatFunc K) f,
      IntermediateField.mem_adjoin_simple_self K _⟩ : baseField f)).natDegree <
      (f.map (algebraMap K (baseField f))).natDegree := by
    rw [natDegree_C, hdeg_map]
    omega
  rw [monodromyPoly, natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg_map]

public theorem monodromyPoly_ne_zero (hdeg : 1 ≤ f.natDegree) : monodromyPoly f ≠ 0 := by
  intro h0
  have hd := natDegree_monodromyPoly hdeg
  rw [h0, natDegree_zero] at hd
  omega

public theorem leadingCoeff_monodromyPoly (hdeg : 1 ≤ f.natDegree) :
    (monodromyPoly f).leadingCoeff = algebraMap K (baseField f) f.leadingCoeff := by
  have hinj := (algebraMap K (baseField f)).injective
  have hdeg_map : (f.map (algebraMap K (baseField f))).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective hinj f
  have hlt : (C (⟨algebraMap K[X] (RatFunc K) f,
      IntermediateField.mem_adjoin_simple_self K _⟩ : baseField f)).degree <
      (f.map (algebraMap K (baseField f))).degree := by
    have hne : f.map (algebraMap K (baseField f)) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg_map
      omega
    rw [degree_eq_natDegree hne, hdeg_map]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < f.natDegree))
  rw [monodromyPoly, leadingCoeff_sub_of_degree_lt hlt, leadingCoeff_map_of_injective hinj]

public theorem aeval_X_monodromyPoly :
    aeval (RatFunc.X : RatFunc K) (monodromyPoly f) = 0 := by
  rw [monodromyPoly, map_sub, aeval_C, aeval_map_algebraMap]
  change aeval (RatFunc.X : RatFunc K) f - algebraMap K[X] (RatFunc K) f = 0
  have h1 : aeval (RatFunc.X : RatFunc K) f = algebraMap K[X] (RatFunc K) f := by
    rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left, AlgHom.id_apply]
  rw [h1, sub_self]

public theorem minpoly_X_baseField (hdeg : 1 ≤ f.natDegree) :
    minpoly (baseField f) (RatFunc.X : RatFunc K) =
      C ((monodromyPoly f).leadingCoeff)⁻¹ * monodromyPoly f := by
  set c : baseField f := (monodromyPoly f).leadingCoeff
  have hlc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr (monodromyPoly_ne_zero hdeg)
  have hint : IsIntegral (baseField f) (RatFunc.X : RatFunc K) :=
    (RatFunc.isAlgebraic_adjoin_simple_X (algebraMap K[X] (RatFunc K) f)
      (algebraMap_poly_ne_C hdeg)).isIntegral
  have hdvd : minpoly (baseField f) (RatFunc.X : RatFunc K) ∣ monodromyPoly f :=
    minpoly.dvd (baseField f) _ aeval_X_monodromyPoly
  have hdeg_min : (minpoly (baseField f) (RatFunc.X : RatFunc K)).natDegree = f.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint,
      (RatFunc.IntermediateField.adjoinXEquiv (baseField f)).toLinearEquiv.finrank_eq,
      finrank_baseField_ratFunc]
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact monodromyPoly_ne_zero hdeg hq
  have hmin0 : minpoly (baseField f) (RatFunc.X : RatFunc K) ≠ 0 := minpoly.ne_zero hint
  have hqdeg : q.natDegree = 0 := by
    have hmul := natDegree_mul hmin0 hq0
    rw [← hq, natDegree_monodromyPoly hdeg, hdeg_min] at hmul
    omega
  rw [eq_C_of_natDegree_eq_zero hqdeg] at hq
  have hqc : q.coeff 0 = c := by
    have hlc := congrArg leadingCoeff hq
    rw [leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul, leadingCoeff_C] at hlc
    exact hlc.symm
  have hfac : monodromyPoly f = minpoly (baseField f) (RatFunc.X : RatFunc K) * C c := by
    rwa [hqc] at hq
  calc
    minpoly (baseField f) (RatFunc.X : RatFunc K) =
        minpoly (baseField f) (RatFunc.X : RatFunc K) * (C c * C c⁻¹) := by
      rw [← C_mul, mul_inv_cancel₀ hlc0, C_1, mul_one]
    _ = C c⁻¹ * (minpoly (baseField f) (RatFunc.X : RatFunc K) * C c) := by ring
    _ = C c⁻¹ * monodromyPoly f := by rw [← hfac]

public theorem irreducible_monodromyPoly (hdeg : 1 ≤ f.natDegree) :
    Irreducible (monodromyPoly f) := by
  have hint : IsIntegral (baseField f) (RatFunc.X : RatFunc K) :=
    (RatFunc.isAlgebraic_adjoin_simple_X (algebraMap K[X] (RatFunc K) f)
      (algebraMap_poly_ne_C hdeg)).isIntegral
  have hirr : Irreducible (minpoly (baseField f) (RatFunc.X : RatFunc K)) :=
    minpoly.irreducible hint
  have hlc0 : (monodromyPoly f).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (monodromyPoly_ne_zero hdeg)
  have hu : IsUnit (C (monodromyPoly f).leadingCoeff) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc0)
  have heq : monodromyPoly f =
      minpoly (baseField f) (RatFunc.X : RatFunc K) * C (monodromyPoly f).leadingCoeff := by
    rw [minpoly_X_baseField hdeg, mul_comm (C _⁻¹), mul_assoc, ← C_mul,
      inv_mul_cancel₀ hlc0, C_1, mul_one]
  rw [heq]
  exact (irreducible_mul_isUnit hu).mpr hirr

public theorem separable_monodromyPoly (hdeg : 1 ≤ f.natDegree) (hnK : (f.natDegree : K) ≠ 0) :
    (monodromyPoly f).Separable := by
  have hderiv : derivative (monodromyPoly f) =
      (derivative f).map (algebraMap K (baseField f)) := by
    rw [monodromyPoly, derivative_sub, derivative_C, sub_zero, derivative_map]
  have hdf_ne : derivative f ≠ 0 := by
    intro h0
    have hcoeff : (derivative f).coeff (f.natDegree - 1) = 0 := by rw [h0, coeff_zero]
    rw [coeff_derivative, ← Nat.cast_add_one, Nat.sub_add_cancel hdeg, ← leadingCoeff] at hcoeff
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
      intro hf0; rw [hf0, natDegree_zero] at hdeg; omega)
    exact mul_ne_zero hlc hnK hcoeff
  have hderiv_ne : derivative (monodromyPoly f) ≠ 0 := by
    rw [hderiv]
    exact (Polynomial.map_ne_zero_iff (algebraMap K (baseField f)).injective).mpr hdf_ne
  have hderiv_deg : (derivative (monodromyPoly f)).natDegree < (monodromyPoly f).natDegree := by
    rw [hderiv, natDegree_map_eq_of_injective (algebraMap K (baseField f)).injective,
      natDegree_monodromyPoly hdeg]
    exact natDegree_derivative_lt (by omega)
  have hndvd : ¬ monodromyPoly f ∣ derivative (monodromyPoly f) := fun hdvd =>
    not_lt_of_ge (natDegree_le_of_dvd hdvd hderiv_ne) hderiv_deg
  exact (irreducible_monodromyPoly hdeg).coprime_iff_not_dvd.mpr hndvd

public theorem isGalois_splittingField (hdeg : 1 ≤ f.natDegree) (hnK : (f.natDegree : K) ≠ 0) :
    IsGalois (baseField f) (monodromyPoly f).SplittingField :=
  IsGalois.of_separable_splitting_field (separable_monodromyPoly hdeg hnK)

public theorem card_rootSet_monodromyPoly (hdeg : 1 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0) :
    Nat.card ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) = f.natDegree := by
  classical
  have hsep := separable_monodromyPoly hdeg hnK
  have hcard := Polynomial.card_rootSet_eq_natDegree hsep
    (SplittingField.splits (monodromyPoly f))
  rw [Nat.card_eq_fintype_card, hcard, natDegree_monodromyPoly hdeg]

public theorem nonempty_rootSet_monodromyPoly (hdeg : 1 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0) :
    Nonempty ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) := by
  have hc := card_rootSet_monodromyPoly hdeg hnK
  exact Nat.card_pos_iff.mp (by omega) |>.1

public theorem minpoly_root_eq (hdeg : 1 ≤ f.natDegree)
    (x₀ : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField) :
    minpoly (baseField f) (x₀ : (monodromyPoly f).SplittingField) =
      minpoly (baseField f) (RatFunc.X : RatFunc K) := by
  have hirr := irreducible_monodromyPoly hdeg
  have hlc0 : (monodromyPoly f).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (monodromyPoly_ne_zero hdeg)
  have hmonic : (C (monodromyPoly f).leadingCoeff⁻¹ * monodromyPoly f).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc0]
  have hu : IsUnit (C (monodromyPoly f).leadingCoeff⁻¹) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc0))
  have hirr' : Irreducible (C (monodromyPoly f).leadingCoeff⁻¹ * monodromyPoly f) := by
    rw [mul_comm]
    exact (irreducible_mul_isUnit hu).mpr hirr
  have hroot : aeval (x₀ : (monodromyPoly f).SplittingField)
      (C (monodromyPoly f).leadingCoeff⁻¹ * monodromyPoly f) = 0 := by
    rw [map_mul, (mem_rootSet.mp x₀.2).2, mul_zero]
  rw [minpoly_X_baseField hdeg]
  exact (minpoly.eq_of_irreducible_of_monic hirr' hroot hmonic).symm

private noncomputable def adjoinRootCongr {F : Type*} [Field F] {p q : F[X]} (h : p = q) :
    AdjoinRoot p ≃ₐ[F] AdjoinRoot q :=
  h ▸ AlgEquiv.refl

private theorem adjoinRootCongr_root {F : Type*} [Field F] {p q : F[X]} (h : p = q) :
    adjoinRootCongr h (AdjoinRoot.root p) = AdjoinRoot.root q := by
  cases h; rfl

private noncomputable def adjoinEquivOfMinpolyEq
    {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    {a : E₁} {b : E₂} (ha : IsIntegral F a) (hb : IsIntegral F b)
    (hmin : minpoly F a = minpoly F b) : F⟮a⟯ ≃ₐ[F] F⟮b⟯ :=
  ((IntermediateField.adjoinRootEquivAdjoin F ha).symm.trans (adjoinRootCongr hmin)).trans
    (IntermediateField.adjoinRootEquivAdjoin F hb)

private theorem adjoinEquivOfMinpolyEq_gen
    {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂] [Algebra F E₁] [Algebra F E₂]
    {a : E₁} {b : E₂} (ha : IsIntegral F a) (hb : IsIntegral F b)
    (hmin : minpoly F a = minpoly F b) :
    adjoinEquivOfMinpolyEq ha hb hmin (IntermediateField.AdjoinSimple.gen F a) =
      IntermediateField.AdjoinSimple.gen F b := by
  unfold adjoinEquivOfMinpolyEq
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, adjoinRootCongr_root,
    IntermediateField.adjoinRootEquivAdjoin_apply_root]

private theorem isIntegral_X_baseField (hdeg : 1 ≤ f.natDegree) :
    IsIntegral (baseField f) (RatFunc.X : RatFunc K) :=
  (RatFunc.isAlgebraic_adjoin_simple_X (algebraMap K[X] (RatFunc K) f)
    (algebraMap_poly_ne_C hdeg)).isIntegral

/-- For any root `x₀` of `monodromyPoly f` in its splitting field `L`, the `K(f(x))`-algebra
isomorphism `RatFunc K ≃ₐ[baseField f] (baseField f)⟮x₀⟯` sending `X ↦ x₀`. -/
public noncomputable def adjoinRootEquiv (hdeg : 1 ≤ f.natDegree)
    (x₀ : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField) :
    RatFunc K ≃ₐ[baseField f]
      (baseField f)⟮(x₀ : (monodromyPoly f).SplittingField)⟯ :=
  (RatFunc.IntermediateField.adjoinXEquiv (baseField f)).symm.trans
    (adjoinEquivOfMinpolyEq (isIntegral_X_baseField hdeg)
      (Algebra.IsIntegral.isIntegral (R := baseField f) (x₀ : (monodromyPoly f).SplittingField))
      (minpoly_root_eq hdeg x₀).symm)

@[simp]
public theorem adjoinRootEquiv_X (hdeg : 1 ≤ f.natDegree)
    (x₀ : (monodromyPoly f).rootSet (monodromyPoly f).SplittingField) :
    ((adjoinRootEquiv hdeg x₀ RatFunc.X :
      (baseField f)⟮(x₀ : (monodromyPoly f).SplittingField)⟯) :
        (monodromyPoly f).SplittingField) = (x₀ : (monodromyPoly f).SplittingField) := by
  have hX : (RatFunc.IntermediateField.adjoinXEquiv (baseField f)).symm RatFunc.X =
      IntermediateField.AdjoinSimple.gen (baseField f) (RatFunc.X : RatFunc K) := by
    apply (RatFunc.IntermediateField.adjoinXEquiv (baseField f)).injective
    rw [AlgEquiv.apply_symm_apply]
    rfl
  dsimp only [adjoinRootEquiv, AlgEquiv.trans_apply]
  rw [hX, adjoinEquivOfMinpolyEq_gen]
  rfl

public theorem faithfulSMul_gal_rootSet :
    FaithfulSMul (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) where
  eq_of_smul_eq_smul h := by
    ext x hx
    exact congrArg Subtype.val (h ⟨x, hx⟩)

public theorem isPretransitive_gal_rootSet (hdeg : 1 ≤ f.natDegree) :
    MulAction.IsPretransitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) := by
  refine ⟨fun x y => ?_⟩
  have hx := minpoly_root_eq hdeg x
  have hy := minpoly_root_eq hdeg y
  obtain ⟨g, hg⟩ :=
    (Normal.minpoly_eq_iff_mem_orbit (monodromyPoly f).SplittingField).mp (hy.trans hx.symm)
  exact ⟨g, Subtype.ext hg⟩

end Setup

section IndecToPrimitive

variable {K : Type*} [Field K] [IsAlgClosed K] {f : K[X]}

/-- If `E` is an intermediate field `K(f(x)) < E < K(x)` over algebraically closed `K`, then `f`
decomposes as `g.comp h` with `2 ≤ g.natDegree` and `2 ≤ h.natDegree`. -/
private theorem exists_comp_of_proper_intermediateField (hdeg : 2 ≤ f.natDegree)
    {E : IntermediateField K (RatFunc K)} (hbot : baseField f < E) (htop : E < ⊤) :
    ∃ g h : K[X], 2 ≤ g.natDegree ∧ 2 ≤ h.natDegree ∧ f = g.comp h := by
  set y : RatFunc K := algebraMap K[X] (RatFunc K) f
  have hdeg1 : 1 ≤ f.natDegree := by omega
  have hE_ne_bot : E ≠ ⊥ := by
    intro h0
    have hle : baseField f ≤ ⊥ := h0 ▸ hbot.le
    have hy_bot : y ∈ (⊥ : IntermediateField K (RatFunc K)) :=
      hle (IntermediateField.mem_adjoin_simple_self K y)
    obtain ⟨c, hc⟩ := hy_bot
    exact algebraMap_poly_ne_C hdeg1 ⟨c, hc.symm⟩
  -- Install `FiniteDimensional E (RatFunc K)` (hence `Algebra.IsIntegral E (RatFunc K)`).
  have hfin_E : FiniteDimensional E (RatFunc K) := by
    have hfin_base := finiteDimensional_baseField_ratFunc hdeg1
    let _ : Algebra (baseField f) E :=
      (IntermediateField.inclusion hbot.le).toRingHom.toAlgebra
    let _ : IsScalarTower (baseField f) E (RatFunc K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Module.Finite.of_restrictScalars_finite (baseField f) E (RatFunc K)
  -- Apply Lüroth's theorem: `E = K(u)`.
  set u : RatFunc K := RatFunc.Luroth.generator E
  have hEu : E = K⟮u⟯ := RatFunc.Luroth.eq_adjoin_generator
  let eu : RatFunc K ≃ₐ[K] E := RatFunc.Luroth.algEquiv hE_ne_bot
  -- Normalize the generator `u` to `u'` so that `(Place.infty K).restrict K E` maps to `infty K`.
  have ⟨u', hu'_tr, hEu', hQinf⟩ : ∃ (u' : RatFunc K) (hu' : Transcendental K u')
      (hE' : E = K⟮u'⟯),
      ((Place.infty K).restrict K E).map
        ((RatFunc.algEquivOfTranscendental u' hu').trans
          (IntermediateField.equivOfEq hE'.symm)).symm = Place.infty K := by
    let Q₀ : Place K (RatFunc K) := ((Place.infty K).restrict K E).map eu.symm
    have hQ₀_deg : Q₀.degree = 1 :=
      Q₀.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc K)
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hQ₀_deg with hinf | ⟨c, hc⟩
    · have hu_tr : Transcendental K u :=
        RatFunc.transcendental_of_ne_C u (RatFunc.Luroth.generator_ne_C hE_ne_bot)
      refine ⟨u, hu_tr, hEu, ?_⟩
      let e' : RatFunc K ≃ₐ[K] E :=
        (RatFunc.algEquivOfTranscendental u hu_tr).trans (IntermediateField.equivOfEq hEu.symm)
      rw [← Place.X_notMem_integers_iff_eq_infty, Place.mem_integers_iff_ord_nonneg, not_le]
      rw [Place.ord_map, AlgEquiv.symm_symm]
      have he'X : (e' RatFunc.X : RatFunc K) = u := by
        simp [e', RatFunc.algEquivOfTranscendental_X]
      have heu_u : eu.symm (e' RatFunc.X) = RatFunc.X := by
        apply eu.injective
        rw [AlgEquiv.apply_symm_apply]
        apply Subtype.ext
        rw [he'X]
        exact (RatFunc.Luroth.algEquiv_X hE_ne_bot).symm
      have hord_eq : ((Place.infty K).restrict K E).ord (e' RatFunc.X) =
          Q₀.ord (eu.symm (e' RatFunc.X)) := by
        rw [show Q₀ = ((Place.infty K).restrict K E).map eu.symm from rfl, Place.ord_map,
          AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
      rw [hord_eq, heu_u, hinf, Place.ord_infty, RatFunc.intDegree_X]
      norm_num
    · set u' : RatFunc K := (u - RatFunc.C c)⁻¹
      have hu_ne_c : u - RatFunc.C c ≠ 0 := by
        intro h0
        exact RatFunc.Luroth.generator_ne_C hE_ne_bot ⟨c, sub_eq_zero.mp h0⟩
      have hEu' : E = K⟮u'⟯ := by
        rw [hEu]
        refine le_antisymm ?_ ?_
        · rw [IntermediateField.adjoin_simple_le_iff]
          have hu'mem : u' ∈ K⟮u'⟯ := IntermediateField.mem_adjoin_simple_self K u'
          have hinv : u - RatFunc.C c ∈ K⟮u'⟯ := by
            have := K⟮u'⟯.inv_mem hu'mem
            simpa [u'] using this
          have hc_mem : RatFunc.C c ∈ K⟮u'⟯ := K⟮u'⟯.algebraMap_mem c
          simpa using K⟮u'⟯.add_mem hinv hc_mem
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact K⟮u⟯.inv_mem (K⟮u⟯.sub_mem (IntermediateField.mem_adjoin_simple_self K u)
            (K⟮u⟯.algebraMap_mem c))
      have hu'_tr : Transcendental K u' := by
        refine RatFunc.transcendental_of_ne_C u' ?_
        rintro ⟨d, hd⟩
        have hbot' : E = ⊥ := by
          rw [hEu', hd, IntermediateField.adjoin_simple_eq_bot_iff]
          exact ⟨d, rfl⟩
        exact hE_ne_bot hbot'
      refine ⟨u', hu'_tr, hEu', ?_⟩
      let e' : RatFunc K ≃ₐ[K] E :=
        (RatFunc.algEquivOfTranscendental u' hu'_tr).trans (IntermediateField.equivOfEq hEu'.symm)
      rw [← Place.X_notMem_integers_iff_eq_infty, Place.mem_integers_iff_ord_nonneg, not_le]
      rw [Place.ord_map, AlgEquiv.symm_symm]
      have he'X : (e' RatFunc.X : RatFunc K) = u' := by
        simp [e', RatFunc.algEquivOfTranscendental_X]
      have heu_u' : eu.symm (e' RatFunc.X) = (RatFunc.X - RatFunc.C c)⁻¹ := by
        apply eu.injective
        rw [AlgEquiv.apply_symm_apply]
        apply Subtype.ext
        rw [he'X, map_inv₀, map_sub]
        have heuX : (eu RatFunc.X : RatFunc K) = u := RatFunc.Luroth.algEquiv_X hE_ne_bot
        have heuC : (eu (RatFunc.C c) : RatFunc K) = RatFunc.C c := by
          change (eu (algebraMap K (RatFunc K) c) : RatFunc K) = algebraMap K (RatFunc K) c
          rw [AlgEquiv.commutes]
          rfl
        change u' = ((eu RatFunc.X : RatFunc K) - (eu (RatFunc.C c) : RatFunc K))⁻¹
        rw [heuX, heuC]
      have hord_eq : ((Place.infty K).restrict K E).ord (e' RatFunc.X) =
          Q₀.ord (eu.symm (e' RatFunc.X)) := by
        rw [show Q₀ = ((Place.infty K).restrict K E).map eu.symm from rfl, Place.ord_map,
          AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
      rw [hord_eq, heu_u', hc, Place.ord_inv, Place.ord_adicOfIrreducible_X_sub_C_self]
      norm_num
  let e' : RatFunc K ≃ₐ[K] E :=
    (RatFunc.algEquivOfTranscendental u' hu'_tr).trans (IntermediateField.equivOfEq hEu'.symm)
  have he'X : (e' RatFunc.X : RatFunc K) = u' := by
    simp [e', RatFunc.algEquivOfTranscendental_X]
  -- Step 1: `u'` has no finite poles in `RatFunc K`, hence `u' = algebraMap h` for some `h : K[X]`.
  have hu'_poly : ∃ h : K[X], algebraMap K[X] (RatFunc K) h = u' := by
    rw [← Place.forall_ord_adicOfIrreducible_nonneg_iff]
    intro q hq
    by_contra hlt
    push Not at hlt
    let Pq : Place K (RatFunc K) := Place.adicOfIrreducible hq
    have h1 : (Pq.restrict K E).ord (e' RatFunc.X) < 0 := by
      have hpos : (0 : ℤ) < Place.ramificationIdx E Pq :=
        by exact_mod_cast Place.ramificationIdx_pos E Pq
      have hord := Place.ord_algebraMap_restrict K E Pq (e' RatFunc.X)
      change Pq.ord (e' RatFunc.X : RatFunc K) = _ at hord
      rw [he'X] at hord
      nlinarith
    have h2 : ((Pq.restrict K E).map e'.symm).ord RatFunc.X < 0 := by
      rwa [Place.ord_map, AlgEquiv.symm_symm]
    have h3 : (Pq.restrict K E).map e'.symm = Place.infty K :=
      Place.X_notMem_integers_iff_eq_infty.mp (by
        rw [Place.mem_integers_iff_ord_nonneg, not_le]; exact h2)
    have hQinf' : ((Place.infty K).restrict K E).map e'.symm = Place.infty K := hQinf
    have h4 : Pq.restrict K E = (Place.infty K).restrict K E := by
      calc
        Pq.restrict K E = ((Pq.restrict K E).map e'.symm).map e' :=
          (Place.map_map_symm e' _).symm
        _ = (((Place.infty K).restrict K E).map e'.symm).map e' := by rw [h3, hQinf']
        _ = (Place.infty K).restrict K E := Place.map_map_symm e' _
    have hyE : y ∈ E := hbot.le (IntermediateField.mem_adjoin_simple_self K y)
    have h5 : Pq.ord y < 0 := by
      have hinf_y : (Place.infty K).ord y < 0 := by
        rw [Place.ord_infty, RatFunc.intDegree_polynomial]
        omega
      have hinfE : ((Place.infty K).restrict K E).ord ⟨y, hyE⟩ < 0 := by
        have hord := Place.ord_algebraMap_restrict K E (Place.infty K) ⟨y, hyE⟩
        change (Place.infty K).ord y = _ at hord
        have hpos : (0 : ℤ) < Place.ramificationIdx E (Place.infty K) :=
          by exact_mod_cast Place.ramificationIdx_pos E (Place.infty K)
        nlinarith
      rw [← h4] at hinfE
      have hord := Place.ord_algebraMap_restrict K E Pq ⟨y, hyE⟩
      change Pq.ord y = _ at hord
      have hpos : (0 : ℤ) < Place.ramificationIdx E Pq :=
        by exact_mod_cast Place.ramificationIdx_pos E Pq
      nlinarith
    have h6 : 0 ≤ Pq.ord y := by
      rw [Place.ord_adicOfIrreducible_algebraMap hq]
      exact Nat.cast_nonneg _
    omega
  obtain ⟨h, hh_eq⟩ := hu'_poly
  -- Step 2: `e'.symm ⟨y, hyE⟩` has no finite poles in `RatFunc K`, hence is `algebraMap g`.
  have hyE : y ∈ E := hbot.le (IntermediateField.mem_adjoin_simple_self K y)
  have hIsFF_E : IsFunctionField K E := hEu' ▸ hu'_tr.isFunctionField_adjoin
  have hy_poly : ∃ g : K[X], algebraMap K[X] (RatFunc K) g = e'.symm ⟨y, hyE⟩ := by
    rw [← Place.forall_ord_adicOfIrreducible_nonneg_iff]
    intro q hq
    let Rq : Place K E := (Place.adicOfIrreducible hq).map e'
    obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (k := K) (k' := K)
      hIsFF_E (IsFunctionField.ratFunc K) Rq
    have hP_ne_inf : P ≠ Place.infty K := by
      intro hinf
      have h1 : Place.adicOfIrreducible hq = Place.infty K := by
        calc
          Place.adicOfIrreducible hq = Rq.map e'.symm := (Place.map_symm_map e' _).symm
          _ = ((Place.infty K).restrict K E).map e'.symm := by rw [← hP, hinf]
          _ = Place.infty K := hQinf
      exact Place.adicOfIrreducible_ne_infty hq h1
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q', hq', rfl⟩
    · exact absurd rfl hP_ne_inf
    have hPy : 0 ≤ (Place.adicOfIrreducible hq').ord y := by
      rw [Place.ord_adicOfIrreducible_algebraMap hq']
      exact Nat.cast_nonneg _
    have hRqy : 0 ≤ Rq.ord ⟨y, hyE⟩ := by
      have hP' : (Place.adicOfIrreducible hq').restrict K E = Rq := hP
      have hord := Place.ord_algebraMap_restrict K E (Place.adicOfIrreducible hq') ⟨y, hyE⟩
      change (Place.adicOfIrreducible hq').ord y = _ at hord
      rw [hP'] at hord
      have hpos : (0 : ℤ) < Place.ramificationIdx E (Place.adicOfIrreducible hq') :=
        by exact_mod_cast Place.ramificationIdx_pos E (Place.adicOfIrreducible hq')
      nlinarith
    simpa [Rq, Place.ord_map] using hRqy
  obtain ⟨g, hg_eq⟩ := hy_poly
  -- Step 3: `f = g.comp h` and both degrees are `≥ 2`.
  have hf_comp : f = g.comp h := by
    apply RatFunc.algebraMap_injective K
    have h1 : (e' (algebraMap K[X] (RatFunc K) g) : RatFunc K) = y := by
      rw [hg_eq, AlgEquiv.apply_symm_apply]
    have h2 : (e' (algebraMap K[X] (RatFunc K) g) : RatFunc K) =
        algebraMap K[X] (RatFunc K) (g.comp h) := by
      have ha := RatFunc.algEquivOfTranscendental_algebraMap u' hu'_tr g
      have hb : (e' (algebraMap K[X] (RatFunc K) g) : RatFunc K) =
          (aeval (IntermediateField.AdjoinSimple.gen K u') g : RatFunc K) := by
        simp [e', ha]
      rw [hb, ← IntermediateField.coe_val, ← aeval_algHom_apply]
      change aeval u' g = algebraMap K[X] (RatFunc K) (g.comp h)
      rw [← hh_eq, aeval_algebraMap_apply, ← comp_eq_aeval]
    exact h1.symm.trans h2
  have hrankE : Module.finrank E (RatFunc K) = h.natDegree := by
    have hE_eq : E = K⟮algebraMap K[X] (RatFunc K) h⟯ := by rwa [hh_eq]
    have hcongr : ∀ {E₁ E₂ : IntermediateField K (RatFunc K)}, E₁ = E₂ →
        Module.finrank E₁ (RatFunc K) = Module.finrank E₂ (RatFunc K) := by
      rintro _ _ rfl; rfl
    rw [hcongr hE_eq, RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap,
      RatFunc.denom_algebraMap, natDegree_one, Nat.max_zero]
  have hh_deg : 2 ≤ h.natDegree := by
    have hne1 : Module.finrank E (RatFunc K) ≠ 1 := by
      intro h1
      have htop_eq : E = ⊤ := by
        rw [eq_top_iff]
        intro z _
        -- Every element of `RatFunc K` is an `E`-multiple of `1` since `finrank E = 1`.
        have hspan : Submodule.span E ({(1 : RatFunc K)} : Set (RatFunc K)) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [h1, finrank_span_singleton (one_ne_zero : (1 : RatFunc K) ≠ 0)]
        have hz : z ∈ Submodule.span E ({(1 : RatFunc K)} : Set (RatFunc K)) :=
          hspan ▸ Submodule.mem_top
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
        rw [← ha, Algebra.smul_def, mul_one]
        exact a.2
      exact htop.ne htop_eq
    have hpos : 0 < Module.finrank E (RatFunc K) := Module.finrank_pos
    omega
  have hg_deg : 2 ≤ g.natDegree := by
    have hf_mul : f.natDegree = g.natDegree * h.natDegree := by
      rw [hf_comp, natDegree_comp]
    have hg_ne0 : g.natDegree ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hf_mul; omega
    have hg_ne1 : g.natDegree ≠ 1 := by
      intro h1
      rw [h1, one_mul] at hf_mul
      -- `[RatFunc K : baseField f] = h.natDegree = [RatFunc K : E]` forces `baseField f = E`.
      let _ : Algebra (baseField f) E :=
        (IntermediateField.inclusion hbot.le).toRingHom.toAlgebra
      let _ : IsScalarTower (baseField f) E (RatFunc K) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hfin_base := finiteDimensional_baseField_ratFunc hdeg1
      let _ : FiniteDimensional (baseField f) E :=
        FiniteDimensional.left (baseField f) E (RatFunc K)
      have hmul := Module.finrank_mul_finrank (baseField f) E (RatFunc K)
      rw [finrank_baseField_ratFunc, hrankE, hf_mul] at hmul
      have hrank1 : Module.finrank (baseField f) E = 1 :=
        Nat.eq_of_mul_eq_mul_right (by omega : 0 < h.natDegree) (by linarith)
      have heq : baseField f = E := by
        refine le_antisymm hbot.le fun z hz => ?_
        have hspan : Submodule.span (baseField f) ({(1 : E)} : Set E) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [hrank1, finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)]
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
          (hspan ▸ Submodule.mem_top : (⟨z, hz⟩ : E) ∈ _)
        have hval := congrArg Subtype.val ha
        change (a : RatFunc K) * 1 = z at hval
        rw [mul_one] at hval
        exact hval ▸ a.2
      exact hbot.ne heq
    omega
  exact ⟨g, h, hg_deg, hh_deg, hf_comp⟩

/-- Over an algebraically closed field `K`, an indecomposable polynomial `f` of degree `≥ 2` with
`(f.natDegree : K) ≠ 0` has a primitive monodromy Galois group on the roots of `f(Z) - f(x)`. -/
public theorem isPreprimitive_gal_rootSet_of_indec (hdeg : 2 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0)
    (hindec : ∀ g h : K[X], 2 ≤ g.natDegree → 2 ≤ h.natDegree → f ≠ g.comp h) :
    MulAction.IsPreprimitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) := by
  have hdeg1 : 1 ≤ f.natDegree := by omega
  let L := (monodromyPoly f).SplittingField
  let _ : IsGalois (baseField f) L := isGalois_splittingField hdeg1 hnK
  obtain ⟨x₀⟩ := nonempty_rootSet_monodromyPoly hdeg1 hnK
  have hx₀_ne_bot : (baseField f)⟮(x₀ : L)⟯ ≠ ⊥ := by
    intro h0
    have hrank := IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := baseField f) (x₀ : L))
    have hrankX : (minpoly (baseField f) (RatFunc.X : RatFunc K)).natDegree = f.natDegree := by
      have hintX : IsIntegral (baseField f) (RatFunc.X : RatFunc K) :=
        (RatFunc.isAlgebraic_adjoin_simple_X (algebraMap K[X] (RatFunc K) f)
          (algebraMap_poly_ne_C hdeg1)).isIntegral
      rw [← IntermediateField.adjoin.finrank hintX,
        (RatFunc.IntermediateField.adjoinXEquiv (baseField f)).toLinearEquiv.finrank_eq,
        finrank_baseField_ratFunc]
    rw [minpoly_root_eq hdeg1 x₀, hrankX, h0, IntermediateField.finrank_bot] at hrank
    omega
  -- Show `(baseField f)⟮x₀⟯` is an atom in `IntermediateField (baseField f) L`.
  have hatom : IsAtom ((baseField f)⟮(x₀ : L)⟯ : IntermediateField (baseField f) L) := by
    refine ⟨hx₀_ne_bot, fun E' hE' => ?_⟩
    by_contra hE'_ne_bot
    let e := adjoinRootEquiv hdeg1 x₀
    let E_sub : IntermediateField (baseField f) (RatFunc K) :=
      { carrier := e.symm '' {z : (baseField f)⟮(x₀ : L)⟯ | (z : L) ∈ E'}
        mul_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a * b, E'.mul_mem ha hb, map_mul e.symm a b⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, E'.add_mem ha hb, map_add e.symm a b⟩
        algebraMap_mem' := fun r =>
          ⟨algebraMap (baseField f) _ r, E'.algebraMap_mem r, AlgEquiv.commutes e.symm r⟩
        inv_mem' := by
          rintro _ ⟨a, ha, rfl⟩
          exact ⟨a⁻¹, E'.inv_mem ha, map_inv₀ e.symm a⟩ }
    let E : IntermediateField K (RatFunc K) := E_sub.restrictScalars K
    have hbase_le : baseField f ≤ E := fun z hz =>
      ⟨algebraMap (baseField f) _ ⟨z, hz⟩, E'.algebraMap_mem ⟨z, hz⟩, by
        rw [AlgEquiv.commutes]; rfl⟩
    have hbase_lt : baseField f < E := lt_of_le_of_ne hbase_le fun heq => by
      apply hE'_ne_bot
      refine le_antisymm ?_ bot_le
      intro z hz
      have hz_adj : z ∈ (baseField f)⟮(x₀ : L)⟯ := hE'.le hz
      have hmemE : e.symm ⟨z, hz_adj⟩ ∈ E := ⟨⟨z, hz_adj⟩, hz, rfl⟩
      have hmem : e.symm ⟨z, hz_adj⟩ ∈ baseField f := heq.ge hmemE
      obtain ⟨r, hr⟩ : ∃ r : baseField f, algebraMap (baseField f) (RatFunc K) r =
          e.symm ⟨z, hz_adj⟩ := ⟨⟨e.symm ⟨z, hz_adj⟩, hmem⟩, rfl⟩
      have h2 := congrArg e hr
      rw [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at h2
      have hval := congrArg Subtype.val h2
      exact ⟨r, hval⟩
    have hE_lt : E < ⊤ := lt_top_iff_ne_top.mpr fun htop => by
      apply hE'.ne
      refine le_antisymm hE'.le fun z hz => ?_
      have hmem : e.symm ⟨z, hz⟩ ∈ E := htop ▸ IntermediateField.mem_top
      obtain ⟨a, ha, haeq⟩ := hmem
      have ha_eq : (a : L) = z := congrArg Subtype.val (e.symm.injective haeq)
      exact ha_eq ▸ ha
    obtain ⟨g, h, hg, hh, hcomp⟩ := exists_comp_of_proper_intermediateField hdeg hbase_lt hE_lt
    exact hindec g h hg hh hcomp
  have hdeg_mono : 1 < (monodromyPoly f).natDegree := by
    rw [natDegree_monodromyPoly hdeg1]; omega
  exact (TauCeti.isPreprimitive_iff_isAtom_adjoin_simple (irreducible_monodromyPoly hdeg1)
    (separable_monodromyPoly hdeg1 hnK) hdeg_mono x₀).mpr hatom

end IndecToPrimitive

section TwoTransitiveToIrreducible

/-- The `K`-algebra isomorphism `MvPolynomial (Fin 2) K ≃ₐ[K] (K[X])[X]` sending `X 0 ↦ X`
and `X 1 ↦ C X`. -/
private noncomputable def mvFinTwoEquiv (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K ≃ₐ[K] (K[X])[X] :=
  (MvPolynomial.finSuccEquiv K 1).trans
    (Polynomial.mapAlgEquiv
      ((MvPolynomial.finSuccEquiv K 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))))

private theorem mvFinTwoEquiv_X_zero (K : Type*) [Field K] :
    mvFinTwoEquiv K (MvPolynomial.X 0) = Polynomial.X := by
  simp [mvFinTwoEquiv, MvPolynomial.finSuccEquiv_X_zero]

private theorem mvFinTwoEquiv_X_one (K : Type*) [Field K] :
    mvFinTwoEquiv K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
  rw [h1]
  let e0 : MvPolynomial (Fin 1) K ≃ₐ[K] K[X] :=
    (MvPolynomial.finSuccEquiv K 0).trans
      (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)))
  change Polynomial.mapAlgEquiv e0 (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X (0 : Fin 1).succ))
    = Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  congr 1
  change Polynomial.mapAlgEquiv _ (MvPolynomial.finSuccEquiv K 0 (MvPolynomial.X 0)) = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.coe_mapAlgEquiv, Polynomial.map_X]

variable {K : Type*} [Field K] {f : K[X]}

private theorem mvFinTwoEquiv_aeval_X_zero (f : K[X]) :
    mvFinTwoEquiv K (aeval (MvPolynomial.X 0) f) = f.map Polynomial.C := by
  rw [← aeval_algHom_apply, mvFinTwoEquiv_X_zero, aeval_def]
  change eval₂ (Polynomial.C.comp Polynomial.C) Polynomial.X f = f.map Polynomial.C
  rw [← eval₂_map, eval₂_C_X]

private theorem mvFinTwoEquiv_aeval_X_one (f : K[X]) :
    mvFinTwoEquiv K (aeval (MvPolynomial.X 1) f) = Polynomial.C f := by
  rw [← aeval_algHom_apply, mvFinTwoEquiv_X_one]
  rw [aeval_def, eval₂_eq_sum_range, Polynomial.C_eq_algebraMap]
  conv_rhs => rw [as_sum_range_C_mul_X_pow f]
  simp only [map_sum, map_mul, map_pow, ← Polynomial.C_eq_algebraMap]
  rfl

/-- A separable polynomial over a field cannot be divisible by `(X - C r) ^ 2`. -/
private theorem not_sq_dvd_of_separable {L : Type*} [Field L] {p : L[X]}
    (hsep : p.Separable) (r : L) : ¬ (X - C r) ^ 2 ∣ p := by
  rintro ⟨q, rfl⟩
  obtain ⟨a, b, hab⟩ := hsep
  have h1 := congrArg (eval r) hab
  simp only [eval_add, eval_mul, eval_one, eval_pow, eval_sub, eval_X, eval_C, sub_self,
    zero_pow (by norm_num : 2 ≠ 0), zero_mul, derivative_mul, derivative_pow,
    derivative_X_sub_C, mul_one, mul_zero, add_zero, Nat.reduceSub, pow_one] at h1
  exact zero_ne_one h1

/-- If a separable polynomial `Q` over a field `F` splits in a Galois extension `L / F`, has
positive degree, and `Gal(L / F)` acts transitively on `Q.rootSet L`, then `Q` is irreducible. -/
private theorem irreducible_of_separable_of_splits_of_transitive
    {F L : Type*} [Field F] [Field L] [Algebra F L]
    {Q : F[X]} (hQ_deg : 1 ≤ Q.natDegree) (hsep : Q.Separable)
    (hsplits : (Q.map (algebraMap F L)).Splits)
    (htrans : ∀ r₁ r₂ : L, r₁ ∈ Q.rootSet L → r₂ ∈ Q.rootSet L →
      ∃ σ : L ≃ₐ[F] L, σ r₁ = r₂) :
    Irreducible Q := by
  have hQ0 : Q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hQ_deg; omega
  refine irreducible_iff.mpr ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · by_contra hnot
    push Not at hnot
    obtain ⟨hAu, hBu⟩ := hnot
    have hA0 : A ≠ 0 := fun h0 => hQ0 (by rw [hAB, h0, zero_mul])
    have hB0 : B ≠ 0 := fun h0 => hQ0 (by rw [hAB, h0, mul_zero])
    have hAdeg : 1 ≤ A.natDegree := by
      by_contra h0
      exact hAu (isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree hA0]; exact_mod_cast (by omega : A.natDegree = 0)))
    have hBdeg : 1 ≤ B.natDegree := by
      by_contra h0
      exact hBu (isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree hB0]; exact_mod_cast (by omega : B.natDegree = 0)))
    have hQmap : Q.map (algebraMap F L) = A.map (algebraMap F L) * B.map (algebraMap F L) := by
      rw [hAB, Polynomial.map_mul]
    have hAsplits : (A.map (algebraMap F L)).Splits :=
      hsplits.of_dvd (map_ne_zero hQ0) (hQmap ▸ dvd_mul_right _ _)
    have hBsplits : (B.map (algebraMap F L)).Splits :=
      hsplits.of_dvd (map_ne_zero hQ0) (hQmap ▸ dvd_mul_left _ _)
    have hAmap_deg : (A.map (algebraMap F L)).degree ≠ 0 := by
      rw [degree_map_eq_of_injective (algebraMap F L).injective, degree_eq_natDegree hA0]
      exact_mod_cast (by omega : A.natDegree ≠ 0)
    have hBmap_deg : (B.map (algebraMap F L)).degree ≠ 0 := by
      rw [degree_map_eq_of_injective (algebraMap F L).injective, degree_eq_natDegree hB0]
      exact_mod_cast (by omega : B.natDegree ≠ 0)
    obtain ⟨r₁, hr₁⟩ := hAsplits.exists_eval_eq_zero hAmap_deg
    obtain ⟨r₂, hr₂⟩ := hBsplits.exists_eval_eq_zero hBmap_deg
    have hr₁_A : aeval r₁ A = 0 := by rwa [aeval_def, ← eval_map]
    have hr₂_B : aeval r₂ B = 0 := by rwa [aeval_def, ← eval_map]
    have hr₁_Q : r₁ ∈ Q.rootSet L :=
      (mem_rootSet_of_ne hQ0).mpr (by rw [hAB, map_mul, hr₁_A, zero_mul])
    have hr₂_Q : r₂ ∈ Q.rootSet L :=
      (mem_rootSet_of_ne hQ0).mpr (by rw [hAB, map_mul, hr₂_B, mul_zero])
    obtain ⟨σ, hσ⟩ := htrans r₁ r₂ hr₁_Q hr₂_Q
    have hr₂_A : aeval r₂ A = 0 := by
      rw [← hσ, aeval_algHom_apply, hr₁_A, map_zero]
    have hdvdA : X - C r₂ ∣ A.map (algebraMap F L) :=
      dvd_iff_isRoot.mpr (by rwa [IsRoot.def, eval_map, ← aeval_def])
    have hdvdB : X - C r₂ ∣ B.map (algebraMap F L) :=
      dvd_iff_isRoot.mpr (by rwa [IsRoot.def, eval_map, ← aeval_def])
    have hsq : (X - C r₂) ^ 2 ∣ Q.map (algebraMap F L) := by
      rw [sq, hQmap]
      exact mul_dvd_mul hdvdA hdvdB
    exact not_sq_dvd_of_separable hsep.map r₂ hsq

/-- If a separable polynomial `P` of degree `≥ 2` over a field `F` has a `2`-transitive Galois
group on its roots in `P.SplittingField`, and `x₀` is a root, then the quotient polynomial
`Q = P / (X - x₀)` over `F⟮x₀⟯` is irreducible. -/
private theorem irreducible_quotient_of_two_pretransitive
    {F : Type*} [Field F] {P : F[X]} (hdeg : 2 ≤ P.natDegree) (hPsep : P.Separable)
    (h2 : MulAction.IsMultiplyPretransitive P.Gal (P.rootSet P.SplittingField) 2)
    (x₀ : P.rootSet P.SplittingField) {Q : (F⟮(x₀ : P.SplittingField)⟯)[X]}
    (hQ_eq : (Polynomial.X - Polynomial.C (⟨(x₀ : P.SplittingField),
        IntermediateField.mem_adjoin_simple_self _ _⟩ : F⟮(x₀ : P.SplittingField)⟯)) * Q =
      P.map (algebraMap F F⟮(x₀ : P.SplittingField)⟯)) :
    Irreducible Q := by
  let L := P.SplittingField
  let Fx := F⟮(x₀ : L)⟯
  have hP0 : P ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hPmap0 : P.map (algebraMap F Fx) ≠ 0 := map_ne_zero hP0
  have hQ0 : Q ≠ 0 := fun h0 => hPmap0 (by rw [← hQ_eq, h0, mul_zero])
  have hQ_deg : 1 ≤ Q.natDegree := by
    have hmul := natDegree_mul
      (X_sub_C_ne_zero (⟨(x₀ : L), IntermediateField.mem_adjoin_simple_self _ _⟩ : Fx)) hQ0
    rw [hQ_eq, natDegree_map_eq_of_injective (algebraMap F Fx).injective, natDegree_X_sub_C] at hmul
    omega
  have hPsep' : (P.map (algebraMap F Fx)).Separable := hPsep.map
  have hQsep : Q.Separable := (hQ_eq ▸ hPsep').of_mul_right
  have hPsplits : ((P.map (algebraMap F Fx)).map (algebraMap Fx L)).Splits := by
    rw [Polynomial.map_map]
    exact SplittingField.splits P
  have hQsplits : (Q.map (algebraMap Fx L)).Splits := by
    refine hPsplits.of_dvd (map_ne_zero hPmap0) ?_
    rw [← hQ_eq, Polynomial.map_mul]
    exact dvd_mul_left _ _
  refine irreducible_of_separable_of_splits_of_transitive hQ_deg hQsep hQsplits ?_
  intro r₁ r₂ hr₁ hr₂
  have h_mem_P : ∀ r : L, r ∈ Q.rootSet L → r ∈ P.rootSet L := fun r hr => by
    rw [mem_rootSet_of_ne hP0]
    have h := congrArg (aeval r) hQ_eq
    rw [map_mul, (mem_rootSet_of_ne hQ0).mp hr, mul_zero, aeval_map_algebraMap] at h
    exact h.symm
  have hr₁_P : r₁ ∈ P.rootSet L := h_mem_P r₁ hr₁
  have hr₂_P : r₂ ∈ P.rootSet L := h_mem_P r₂ hr₂
  have hne_x₀ : ∀ r : L, r ∈ Q.rootSet L → r ≠ (x₀ : L) := by
    intro r hr heq
    subst heq
    have hsepL : (P.map (algebraMap F L)).Separable := hPsep.map
    have hdvdQ : X - C (x₀ : L) ∣ Q.map (algebraMap Fx L) :=
      dvd_iff_isRoot.mpr (by
        rw [IsRoot.def, eval_map, ← aeval_def]
        exact (mem_rootSet_of_ne hQ0).mp hr)
    have hsq : (X - C (x₀ : L)) ^ 2 ∣ P.map (algebraMap F L) := by
      have hmap := congrArg (Polynomial.map (algebraMap Fx L)) hQ_eq
      rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map] at hmap
      change (X - C (x₀ : L)) * Q.map (algebraMap Fx L) = P.map (algebraMap F L) at hmap
      rw [← hmap, sq]
      exact mul_dvd_mul_left _ hdvdQ
    exact not_sq_dvd_of_separable hsepL (x₀ : L) hsq
  have hr₁_ne : (⟨r₁, hr₁_P⟩ : P.rootSet L) ≠ x₀ :=
    fun h => hne_x₀ r₁ hr₁ (congrArg Subtype.val h)
  have hr₂_ne : (⟨r₂, hr₂_P⟩ : P.rootSet L) ≠ x₀ :=
    fun h => hne_x₀ r₂ hr₂ (congrArg Subtype.val h)
  let u : Fin 2 ↪ P.rootSet L :=
    ⟨![x₀, ⟨r₁, hr₁_P⟩], fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [hr₁_ne.symm]⟩
  let v : Fin 2 ↪ P.rootSet L :=
    ⟨![x₀, ⟨r₂, hr₂_P⟩], fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [hr₂_ne.symm]⟩
  obtain ⟨g, hg⟩ := h2.exists_smul_eq u v
  let g' : L ≃ₐ[F] L := g
  have hgx₀ : g' (x₀ : L) = (x₀ : L) := by
    have h0 : ((g • u) 0 : P.rootSet L) = v 0 := congrArg (fun w => w 0) hg
    exact congrArg Subtype.val h0
  have hgr : g' r₁ = r₂ := by
    have h1 : ((g • u) 1 : P.rootSet L) = v 1 := congrArg (fun w => w 1) hg
    exact congrArg Subtype.val h1
  have hg_fix : ∀ z : Fx, g' (z : L) = (z : L) := by
    have hmem : g' ∈ Fx.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have hle : Fx ≤ IntermediateField.fixedField (Subgroup.zpowers g') := by
        rw [IntermediateField.adjoin_simple_le_iff]
        intro ⟨h, hh⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
        have hpow : ∀ n : ℕ, (g' ^ n) (x₀ : L) = (x₀ : L) := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hgx₀]
        have hinv : g'⁻¹ (x₀ : L) = (x₀ : L) := by
          apply g'.injective
          rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hgx₀]
        cases k with
        | ofNat n => simpa using hpow n
        | negSucc n =>
          have hpow_inv : ∀ m : ℕ, (g'⁻¹ ^ m) (x₀ : L) = (x₀ : L) := fun m => by
            induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
          simpa [zpow_negSucc, inv_pow] using hpow_inv (n + 1)
      exact hle hz ⟨g', Subgroup.mem_zpowers g'⟩
    exact fun z => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hmem z.1 z.2
  exact ⟨{ g'.toRingEquiv with commutes' := fun z => hg_fix z }, hgr⟩

/-- If the monodromy Galois group of `f` acts `2`-transitively on the roots of `f(Z) - f(x)`,
then the bivariate difference quotient `φ` satisfying `(X₀ - X₁) * φ = f(X₀) - f(X₁)` is
irreducible in `MvPolynomial (Fin 2) K`. -/
public theorem irreducible_bivariate_of_two_pretransitive (hdeg : 2 ≤ f.natDegree)
    (hnK : (f.natDegree : K) ≠ 0) {φ : MvPolynomial (Fin 2) K}
    (hφ : (MvPolynomial.X 0 - MvPolynomial.X 1) * φ =
      aeval (MvPolynomial.X 0) f - aeval (MvPolynomial.X 1) f)
    (h2 : MulAction.IsMultiplyPretransitive (monodromyPoly f).Gal
      ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) 2) :
    Irreducible φ := by
  have hdeg1 : 1 ≤ f.natDegree := by omega
  have hf0 : f ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hdeg; omega
  have hflc0 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  -- Step 1: Pass to `Φ ∈ (K[X])[X]` satisfying `(X - C X) * Φ = f.map C - C f`.
  let Φ : (K[X])[X] := mvFinTwoEquiv K φ
  have hΦ_eq : (Polynomial.X - Polynomial.C Polynomial.X) * Φ =
      f.map Polynomial.C - Polynomial.C f := by
    have h1 := congrArg (mvFinTwoEquiv K) hφ
    simpa only [map_mul, map_sub, mvFinTwoEquiv_X_zero, mvFinTwoEquiv_X_one,
      mvFinTwoEquiv_aeval_X_zero, mvFinTwoEquiv_aeval_X_one] using h1
  have hΦ_lc : Φ.leadingCoeff = Polynomial.C f.leadingCoeff := by
    have hlin_monic : (Polynomial.X - Polynomial.C (Polynomial.X : K[X])).Monic :=
      monic_X_sub_C _
    have hdeg_map : (f.map (Polynomial.C : K →+* K[X])).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective Polynomial.C_injective f
    have hlt : (Polynomial.C f).degree < (f.map (Polynomial.C : K →+* K[X])).degree := by
      have hne : f.map (Polynomial.C : K →+* K[X]) ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hdeg_map; omega
      rw [degree_eq_natDegree hne, hdeg_map]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (by omega : 0 < f.natDegree))
    have h1 := congrArg leadingCoeff hΦ_eq
    rw [leadingCoeff_mul, hlin_monic.leadingCoeff, one_mul, leadingCoeff_sub_of_degree_lt hlt,
      leadingCoeff_map_of_injective Polynomial.C_injective] at h1
    exact h1
  -- Step 2: Scale `Φ` by a unit to make it monic in `(K[X])[X]`, then apply Gauss's lemma.
  let u : (K[X])[X] := Polynomial.C (Polynomial.C f.leadingCoeff⁻¹)
  have hu : IsUnit u := isUnit_C.mpr (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hflc0)))
  have hmonic : (Φ * u).Monic := by
    rw [Monic, leadingCoeff_mul, hΦ_lc, leadingCoeff_C, ← C_mul, mul_inv_cancel₀ hflc0, C_1]
  rw [← MulEquiv.irreducible_iff (mvFinTwoEquiv K).toMulEquiv]
  change Irreducible Φ
  rw [← irreducible_mul_isUnit hu]
  rw [hmonic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)]
  have hu_map : IsUnit (u.map (algebraMap K[X] (RatFunc K))) :=
    hu.map (Polynomial.mapRingHom (algebraMap K[X] (RatFunc K)))
  rw [Polynomial.map_mul, irreducible_mul_isUnit hu_map]
  -- Step 3: Transport along `adjoinRootEquiv : RatFunc K ≃ₐ[baseField f] Fx`.
  let L := (monodromyPoly f).SplittingField
  obtain ⟨x₀⟩ := nonempty_rootSet_monodromyPoly hdeg1 hnK
  let Fx := (baseField f)⟮(x₀ : L)⟯
  let ex : RatFunc K ≃ₐ[baseField f] Fx := adjoinRootEquiv hdeg1 x₀
  let Q : Fx[X] := (Φ.map (algebraMap K[X] (RatFunc K))).map ex.toRingHom
  have hQ_equiv : Irreducible (Φ.map (algebraMap K[X] (RatFunc K))) ↔ Irreducible Q :=
    (MulEquiv.irreducible_iff (Polynomial.mapAlgEquiv ex).toMulEquiv).symm
  rw [hQ_equiv]
  -- Show `(X - C ⟨x₀, _⟩) * Q = (monodromyPoly f).map (algebraMap (baseField f) Fx)`.
  have hQ_eq : (Polynomial.X - Polynomial.C (⟨(x₀ : L),
      IntermediateField.mem_adjoin_simple_self _ _⟩ : Fx)) * Q =
      (monodromyPoly f).map (algebraMap (baseField f) Fx) := by
    let ψ : K[X] →+* Fx := ex.toRingHom.comp (algebraMap K[X] (RatFunc K))
    have h1 := congrArg (Polynomial.map ψ) hΦ_eq
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Polynomial.map_map] at h1
    have hψQ : Φ.map ψ = Q := by
      simp [Q, ψ, Polynomial.map_map]
    have hψX : ψ Polynomial.X =
        ⟨(x₀ : L), IntermediateField.mem_adjoin_simple_self _ _⟩ := by
      apply Subtype.ext
      change (ex (algebraMap K[X] (RatFunc K) Polynomial.X) : L) = (x₀ : L)
      rw [RatFunc.algebraMap_X]
      exact adjoinRootEquiv_X hdeg1 x₀
    have hψf : ψ f = algebraMap (baseField f) Fx
        ⟨algebraMap K[X] (RatFunc K) f, IntermediateField.mem_adjoin_simple_self K _⟩ :=
      ex.commutes ⟨algebraMap K[X] (RatFunc K) f, IntermediateField.mem_adjoin_simple_self K _⟩
    have hψC : ψ.comp Polynomial.C =
        (algebraMap (baseField f) Fx).comp (algebraMap K (baseField f)) := by
      apply RingHom.ext
      intro c
      change ex (algebraMap K[X] (RatFunc K) (Polynomial.C c)) =
        algebraMap (baseField f) Fx (algebraMap K (baseField f) c)
      rw [RatFunc.algebraMap_C]
      exact ex.commutes (algebraMap K (baseField f) c)
    rw [hψQ, hψX, hψf, hψC] at h1
    have hmap_mono : (monodromyPoly f).map (algebraMap (baseField f) Fx) =
        f.map ((algebraMap (baseField f) Fx).comp (algebraMap K (baseField f))) -
          C (algebraMap (baseField f) Fx
            ⟨algebraMap K[X] (RatFunc K) f, mem_baseField_self f⟩) := by
      rw [← Polynomial.map_map, ← map_C, ← Polynomial.map_sub]
      rfl
    exact h1.trans hmap_mono.symm
  have hPdeg : 2 ≤ (monodromyPoly f).natDegree := by
    rw [natDegree_monodromyPoly hdeg1]; exact hdeg
  exact irreducible_quotient_of_two_pretransitive hPdeg (separable_monodromyPoly hdeg1 hnK)
    h2 x₀ hQ_eq

end TwoTransitiveToIrreducible

end Polynomial
