module

public import PaperLib.AlgebraicGeometry.ArtinModuli.StandardBasisFlatness
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import TauCeti.RingTheory.Henselization.Algebra
public import TauCeti.RingTheory.Henselization.Local
public import TauCeti.RingTheory.Henselization.Map
public import TauCeti.RingTheory.Henselization.Noetherian
public import TauCeti.RingTheory.Henselization.Quotient
public import TauCeti.RingTheory.MvPolynomial.Ideal

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Henselizations of Polynomial Rings, Nagata Automorphisms, and Weierstrass Division

This module develops the local analytic-algebraic infrastructure used in the inductive step of
Artin's approximation theorem over a field `k`:

1. `polyHensel k r := TauCeti.Henselization.algebra (MvPolynomial.idealOfVars (Fin r) k)`, its
   canonical injective embedding `polyHenselToPowerSeries r : polyHensel k r →ₐ[k[X]] k⟦X⟧`
   (yielding `IsDomain (polyHensel k r)`), the exact congruence correspondence
   `mem_pow_maximalIdeal_polyHensel_iff`, and the univariate lift
   `polyHenselSuccLift r : Polynomial (polyHensel k r) →+* polyHensel k (r + 1)`.
2. The Nagata coordinate change `X₀ ↦ X₀`, `Xᵢ ↦ Xᵢ + X₀^(B^i)` on `k[X₀, …, Xᵣ]`,
   `polyHensel k (r + 1)`, and `k⟦X₀, …, Xᵣ⟧`, together with `exists_nagata_regular`: any nonzero
   power series becomes `X₀`-regular after a Nagata automorphism.
3. Polynomial divisibility uniqueness for Weierstrass division by powers of a distinguished
   polynomial (`weierstrass_poly_div_unique`).

## Main declarations

- `TauCeti.Deformation.polyHensel`, `TauCeti.Deformation.polyHenselToPowerSeries`,
  `TauCeti.Deformation.polyHenselToPowerSeries_injective`,
  `TauCeti.Deformation.mem_pow_maximalIdeal_polyHensel_iff`,
  `TauCeti.Deformation.evalPolyHensel`, `TauCeti.Deformation.polyHenselSuccLift`.
- `TauCeti.Deformation.nagataPolyEquiv`, `TauCeti.Deformation.nagataHenselEquiv`,
  `TauCeti.Deformation.nagataPSEquiv`, `TauCeti.Deformation.exists_nagata_regular`.
- `TauCeti.Deformation.isDistinguishedAt_pow`, `TauCeti.Deformation.weierstrass_poly_div_unique`.
-/

@[expose] public section

universe u

namespace TauCeti.Deformation

/-! ### 1. The Henselization `polyHensel k r` and Its Embedding into `MvPowerSeries (Fin r) k` -/

section PolyHensel

/-- The henselization of `k[X₀, …, X_{r-1}]` at the maximal ideal `(X₀, …, X_{r-1})`. -/
noncomputable abbrev polyHensel (k : Type u) [Field k] (r : ℕ) :=
  TauCeti.Henselization.algebra (MvPolynomial.idealOfVars (Fin r) k)

/-- The canonical `k[X₀, …, X_{r-1}]`-algebra embedding from `polyHensel k r` into
`MvPowerSeries (Fin r) k`, constructed by composing the completion map with the canonical
identifications of adic completions. -/
noncomputable def polyHenselToPowerSeries {k : Type u} [Field k] (r : ℕ) :
    polyHensel k r →ₐ[MvPolynomial (Fin r) k] MvPowerSeries (Fin r) k :=
  let I₀ := MvPolynomial.idealOfVars (Fin r) k
  let toComp : polyHensel k r →ₐ[MvPolynomial (Fin r) k]
      AdicCompletion (TauCeti.Henselization.extended I₀) (polyHensel k r) :=
    IsScalarTower.toAlgHom (MvPolynomial (Fin r) k) (polyHensel k r)
      (AdicCompletion (TauCeti.Henselization.extended I₀) (polyHensel k r))
  (MvPowerSeries.toAdicCompletionAlgEquiv (Fin r) k).symm.toAlgHom.comp
    ((TauCeti.Henselization.completionEquiv I₀).symm.toAlgHom.comp toComp)

/-- The embedding `polyHenselToPowerSeries r` restricts to the canonical coercion
`MvPolynomial (Fin r) k → MvPowerSeries (Fin r) k` on polynomials. -/
theorem polyHenselToPowerSeries_algebraMap {k : Type u} [Field k] (r : ℕ)
    (p : MvPolynomial (Fin r) k) :
    polyHenselToPowerSeries r (algebraMap (MvPolynomial (Fin r) k) (polyHensel k r) p) =
      (p : MvPowerSeries (Fin r) k) := by
  exact (polyHenselToPowerSeries r).commutes p

/-- Composing `polyHenselToPowerSeries r` with `MvPowerSeries.toAdicCompletion` agrees with the
adic completion map of `polyHensel k r` via `TauCeti.Henselization.completionEquiv`. -/
theorem toAdicCompletion_polyHenselToPowerSeries {k : Type u} [Field k] (r : ℕ)
    (x : polyHensel k r) :
    MvPowerSeries.toAdicCompletion (Fin r) k (polyHenselToPowerSeries r x) =
      (TauCeti.Henselization.completionEquiv (MvPolynomial.idealOfVars (Fin r) k)).symm
        (AdicCompletion.of
          (TauCeti.Henselization.extended (MvPolynomial.idealOfVars (Fin r) k))
          (polyHensel k r) x) := by
  rw [← MvPowerSeries.toAdicCompletionAlgEquiv_apply]
  dsimp only [polyHenselToPowerSeries, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [(MvPowerSeries.toAdicCompletionAlgEquiv (Fin r) k).apply_symm_apply]
  rfl

/-- The canonical `k[X]`-algebra homomorphism `polyHenselToPowerSeries r` is injective. -/
theorem polyHenselToPowerSeries_injective {k : Type u} [Field k] (r : ℕ) :
    Function.Injective (polyHenselToPowerSeries (k := k) r) := by
  let I₀ := MvPolynomial.idealOfVars (Fin r) k
  have hff : Module.FaithfullyFlat (polyHensel k r)
      (AdicCompletion (TauCeti.Henselization.extended I₀) (polyHensel k r)) :=
    TauCeti.Henselization.faithfullyFlat_adicCompletion I₀
  have _ : FaithfulSMul (polyHensel k r)
      (AdicCompletion (TauCeti.Henselization.extended I₀) (polyHensel k r)) :=
    Module.FaithfullyFlat.faithfulSMul
  have hof_inj : Function.Injective
      (AdicCompletion.of (TauCeti.Henselization.extended I₀) (polyHensel k r)) :=
    FaithfulSMul.algebraMap_injective (polyHensel k r)
      (AdicCompletion (TauCeti.Henselization.extended I₀) (polyHensel k r))
  intro x y hxy
  have h1 := congrArg (MvPowerSeries.toAdicCompletion (Fin r) k) hxy
  rw [toAdicCompletion_polyHenselToPowerSeries, toAdicCompletion_polyHenselToPowerSeries] at h1
  exact hof_inj ((TauCeti.Henselization.completionEquiv I₀).symm.injective h1)

/-- The henselization `polyHensel k r` is an integral domain, inherited along the injective
homomorphism `polyHenselToPowerSeries r`. -/
instance isDomain_polyHensel {k : Type u} [Field k] (r : ℕ) :
    IsDomain (polyHensel k r) :=
  let _ : IsDomain (MvPowerSeries (Fin r) k) := NoZeroDivisors.to_isDomain _
  Function.Injective.isDomain (polyHenselToPowerSeries (k := k) r).toRingHom
    (polyHenselToPowerSeries_injective r)

private theorem evalₐ_toAdicCompletion_eq_mk_truncTotal {k : Type u} [Field k] {r : ℕ}
    (n : ℕ) (f : MvPowerSeries (Fin r) k) :
    AdicCompletion.evalₐ (MvPolynomial.idealOfVars (Fin r) k) n
      (MvPowerSeries.toAdicCompletion (Fin r) k f) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin r) k ^ n)
        (MvPowerSeries.truncTotal n f) := by
  have hval : AdicCompletion.eval (MvPolynomial.idealOfVars (Fin r) k)
      (MvPolynomial (Fin r) k) n (MvPowerSeries.toAdicCompletion (Fin r) k f) =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars (Fin r) k ^ n • ⊤)
        (MvPowerSeries.truncTotal n f) :=
    MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal
  have hle : (MvPolynomial.idealOfVars (Fin r) k ^ n • ⊤ : Ideal (MvPolynomial (Fin r) k)) ≤
      MvPolynomial.idealOfVars (Fin r) k ^ n := by
    simp [smul_eq_mul]
  rw [← AdicCompletion.factor_eval_eq_evalₐ _ _ hle, hval]
  rfl

/-- An element of `polyHensel k r` lies in `𝔪 ^ n` iff its image in `MvPowerSeries (Fin r) k`
lies in `𝔪 ^ n`. -/
theorem mem_pow_maximalIdeal_polyHensel_iff {k : Type u} [Field k] {r : ℕ}
    (n : ℕ) (x : polyHensel k r) :
    x ∈ IsLocalRing.maximalIdeal (polyHensel k r) ^ n ↔
      polyHenselToPowerSeries r x ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n := by
  let I₀ := MvPolynomial.idealOfVars (Fin r) k
  have h1 : AdicCompletion.evalₐ I₀ n
      (MvPowerSeries.toAdicCompletion (Fin r) k (polyHenselToPowerSeries r x)) =
      (TauCeti.Henselization.quotientPowEquiv I₀ n).symm
        (Ideal.Quotient.mk (TauCeti.Henselization.extended I₀ ^ n) x) := by
    rw [toAdicCompletion_polyHenselToPowerSeries,
      TauCeti.Henselization.evalₐ_completionEquiv_symm, AdicCompletion.evalₐ_of]
  rw [evalₐ_toAdicCompletion_eq_mk_truncTotal] at h1
  rw [TauCeti.Henselization.maximalIdeal_eq_extended I₀, ← Ideal.Quotient.eq_zero_iff_mem]
  rw [mem_pow_maximalIdeal_mvPowerSeries_iff]
  have hiff0 : Ideal.Quotient.mk (TauCeti.Henselization.extended I₀ ^ n) x = 0 ↔
      Ideal.Quotient.mk (I₀ ^ n)
        (MvPowerSeries.truncTotal n (polyHenselToPowerSeries r x)) = 0 := by
    rw [h1]
    exact ⟨fun h0 ↦ by rw [h0, map_zero],
      fun h0 ↦ (TauCeti.Henselization.quotientPowEquiv I₀ n).symm.injective (by simpa using h0)⟩
  rw [hiff0, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h d hd
    have hc := h d hd
    rwa [MvPowerSeries.coeff_truncTotal _ hd] at hc
  · intro h d hd
    rw [MvPowerSeries.coeff_truncTotal _ hd]
    exact h d hd

/-- An element of `polyHensel k r` is a unit iff its image under `polyHenselToPowerSeries r` is a
unit in `MvPowerSeries (Fin r) k`. -/
theorem isUnit_polyHensel_iff {k : Type u} [Field k] {r : ℕ} (x : polyHensel k r) :
    IsUnit x ↔ IsUnit (polyHenselToPowerSeries r x) := by
  have h := mem_pow_maximalIdeal_polyHensel_iff (k := k) (r := r) 1 x
  simp only [pow_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  tauto

/-- Evaluating a polynomial in `k[X₀, …, X_{r-1}, Y₀, …, Y_{M-1}]` at `(X, y')` in
`polyHensel k r`. -/
noncomputable def evalPolyHensel {k : Type u} [Field k] {r M : ℕ}
    (y' : Fin M → polyHensel k r) :
    MvPolynomial (Fin r ⊕ Fin M) k →+* polyHensel k r :=
  MvPolynomial.eval₂Hom
    ((algebraMap (MvPolynomial (Fin r) k) (polyHensel k r)).comp MvPolynomial.C)
    (Sum.elim (fun i ↦ algebraMap (MvPolynomial (Fin r) k) (polyHensel k r) (MvPolynomial.X i)) y')

/-- `evalPolyHensel y'` maps a constant polynomial `C c` to the image of `C c` in
`polyHensel k r`. -/
@[simp, grind =]
theorem evalPolyHensel_C {k : Type u} [Field k] {r M : ℕ}
    (y' : Fin M → polyHensel k r) (c : k) :
    evalPolyHensel y' (MvPolynomial.C c) =
      algebraMap (MvPolynomial (Fin r) k) (polyHensel k r) (MvPolynomial.C c) :=
  MvPolynomial.eval₂Hom_C _ _ c

/-- `evalPolyHensel y'` maps a base variable `X (Sum.inl i)` to the image of `X i` in
`polyHensel k r`. -/
@[simp, grind =]
theorem evalPolyHensel_X_inl {k : Type u} [Field k] {r M : ℕ}
    (y' : Fin M → polyHensel k r) (i : Fin r) :
    evalPolyHensel y' (MvPolynomial.X (Sum.inl i)) =
      algebraMap (MvPolynomial (Fin r) k) (polyHensel k r) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inl i)

/-- `evalPolyHensel y'` maps a fiber variable `X (Sum.inr j)` to `y' j`. -/
@[simp, grind =]
theorem evalPolyHensel_X_inr {k : Type u} [Field k] {r M : ℕ}
    (y' : Fin M → polyHensel k r) (j : Fin M) :
    evalPolyHensel y' (MvPolynomial.X (Sum.inr j)) = y' j :=
  MvPolynomial.eval₂Hom_X' _ _ (Sum.inr j)

/-- Applying `polyHenselToPowerSeries r` after `evalPolyHensel y'` agrees with evaluating `P` in
`MvPowerSeries (Fin r) k` at `(X, polyHenselToPowerSeries r ∘ y')`. -/
theorem polyHenselToPowerSeries_evalPolyHensel {k : Type u} [Field k] {r M : ℕ}
    (y' : Fin M → polyHensel k r) (P : MvPolynomial (Fin r ⊕ Fin M) k) :
    polyHenselToPowerSeries r (evalPolyHensel y' P) =
      MvPolynomial.aeval (Sum.elim MvPowerSeries.X (polyHenselToPowerSeries r ∘ y')) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [evalPolyHensel_C, polyHenselToPowerSeries_algebraMap, MvPolynomial.aeval_C]
    exact MvPolynomial.coe_C c
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp =>
    simp only [map_mul, hp]
    congr 1
    cases t with
    | inl i =>
      simp only [evalPolyHensel_X_inl, polyHenselToPowerSeries_algebraMap, MvPolynomial.aeval_X,
        Sum.elim_inl]
      exact MvPolynomial.coe_X i
    | inr j =>
      simp [evalPolyHensel_X_inr]

/-- The natural shift homomorphism `polyHensel k r →+* polyHensel k (r + 1)` induced by
`Xᵢ ↦ X_{i+1}`. -/
noncomputable def henselShift {k : Type u} [Field k] (r : ℕ) :
    polyHensel k r →+* polyHensel k (r + 1) :=
  TauCeti.Henselization.map (MvPolynomial.rename (Fin.succ : Fin r → Fin (r + 1))).toRingHom
    (by
      rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨i.succ, by simp⟩)

/-- On polynomials, `henselShift r` agrees with variable renaming along `Fin.succ`. -/
@[simp, grind =]
theorem henselShift_algebraMap {k : Type u} [Field k] (r : ℕ) (p : MvPolynomial (Fin r) k) :
    henselShift r (algebraMap (MvPolynomial (Fin r) k) (polyHensel k r) p) =
      algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1))
        (MvPolynomial.rename (Fin.succ : Fin r → Fin (r + 1)) p) :=
  TauCeti.Henselization.map_algebraMap _ _ p

/-- Under `polyHenselToPowerSeries` and `MvPowerSeries.finSuccEquiv`, `henselShift r` corresponds
to inclusion of constant univariate power series via `PowerSeries.C`. -/
theorem polyHenselToPowerSeries_henselShift {k : Type u} [Field k] (r : ℕ)
    (x : polyHensel k r) :
    polyHenselToPowerSeries (r + 1) (henselShift r x) =
      (MvPowerSeries.finSuccEquiv k r).symm
        (PowerSeries.C (polyHenselToPowerSeries r x)) := by
  let f₁ : polyHensel k r →+* MvPowerSeries (Fin (r + 1)) k :=
    (polyHenselToPowerSeries (r + 1)).toRingHom.comp (henselShift r)
  let f₂ : polyHensel k r →+* MvPowerSeries (Fin (r + 1)) k :=
    ((MvPowerSeries.finSuccEquiv k r).symm.toRingHom.comp PowerSeries.C).comp
      (polyHenselToPowerSeries r).toRingHom
  suffices hf : f₁ = f₂ from DFunLike.congr_fun hf x
  have hcomp : f₁.comp (algebraMap (MvPolynomial (Fin r) k) (polyHensel k r)) =
      f₂.comp (algebraMap (MvPolynomial (Fin r) k) (polyHensel k r)) := by
    apply RingHom.ext
    intro p
    simp only [f₁, f₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, henselShift_algebraMap,
      polyHenselToPowerSeries_algebraMap, RingHom.coe_coe]
    change ((MvPolynomial.rename (Fin.succ : Fin r → Fin (r + 1)) p :
        MvPolynomial (Fin (r + 1)) k) : MvPowerSeries (Fin (r + 1)) k) =
      (MvPowerSeries.finSuccEquiv k r).symm (PowerSeries.C (p : MvPowerSeries (Fin r) k))
    apply (MvPowerSeries.finSuccEquiv k r).injective
    rw [AlgEquiv.apply_symm_apply]
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.rename_C, MvPolynomial.coe_C, MvPolynomial.coe_C,
        MvPowerSeries.finSuccEquiv_C]
    | add p q hp hq =>
      simp only [map_add, MvPolynomial.coe_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.coe_mul, MvPolynomial.coe_X,
        hp, MvPowerSeries.finSuccEquiv_X_succ]
  refine TauCeti.Henselization.ringHom_ext_of_map_le_jacobson hcomp ?_
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  change (Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) k))).map _ ≤ _
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  simp only [f₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    henselShift_algebraMap, polyHenselToPowerSeries_algebraMap,
    MvPolynomial.rename_X, SetLike.mem_coe]
  rw [MvPolynomial.coe_X, mvPowerSeries_maximalIdeal_eq_span_X]
  exact Ideal.subset_span ⟨i.succ, rfl⟩

/-- `henselShift r` maps the maximal ideal of `polyHensel k r` into the maximal ideal of
`polyHensel k (r + 1)`. -/
theorem henselShift_mem_maximalIdeal {k : Type u} [Field k] {r : ℕ}
    {x : polyHensel k r} (hx : x ∈ IsLocalRing.maximalIdeal (polyHensel k r)) :
    henselShift r x ∈ IsLocalRing.maximalIdeal (polyHensel k (r + 1)) := by
  rw [TauCeti.Henselization.maximalIdeal_eq_extended] at hx ⊢
  exact TauCeti.Henselization.map_extended_le _ _ (Ideal.mem_map_of_mem _ hx)

/-- Evaluating univariate polynomials over `polyHensel k r` at `X₀` in `polyHensel k (r + 1)`. -/
noncomputable def polyHenselSuccLift {k : Type u} [Field k] (r : ℕ) :
    Polynomial (polyHensel k r) →+* polyHensel k (r + 1) :=
  Polynomial.eval₂RingHom (henselShift r)
    (algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1)) (MvPolynomial.X 0))

/-- `polyHenselSuccLift r` sends a constant polynomial `C a` to `henselShift r a`. -/
@[simp, grind =]
theorem polyHenselSuccLift_C {k : Type u} [Field k] (r : ℕ) (a : polyHensel k r) :
    polyHenselSuccLift r (Polynomial.C a) = henselShift r a :=
  Polynomial.eval₂_C _ _

/-- `polyHenselSuccLift r` sends the indeterminate `X` to the image of `X₀` in
`polyHensel k (r + 1)`. -/
@[simp, grind =]
theorem polyHenselSuccLift_X {k : Type u} [Field k] (r : ℕ) :
    polyHenselSuccLift r Polynomial.X =
      algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1)) (MvPolynomial.X 0) :=
  Polynomial.eval₂_X _ _

/-- Under `polyHenselToPowerSeries (r + 1)` and `MvPowerSeries.finSuccEquiv`,
`polyHenselSuccLift r P` is the image of `P` as a univariate power series over
`MvPowerSeries (Fin r) k`. -/
theorem polyHenselToPowerSeries_succLift {k : Type u} [Field k] (r : ℕ)
    (P : Polynomial (polyHensel k r)) :
    polyHenselToPowerSeries (r + 1) (polyHenselSuccLift r P) =
      (MvPowerSeries.finSuccEquiv k r).symm
        ((P.map (polyHenselToPowerSeries r).toRingHom : Polynomial (MvPowerSeries (Fin r) k)) :
          PowerSeries (MvPowerSeries (Fin r) k)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.coe_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X,
      map_mul, map_pow]
    have hC : polyHenselSuccLift r (Polynomial.C a) = henselShift r a :=
      Polynomial.eval₂_C _ _
    have hX : polyHenselSuccLift r Polynomial.X =
        algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1)) (MvPolynomial.X 0) :=
      Polynomial.eval₂_X _ _
    rw [hC, hX, polyHenselToPowerSeries_henselShift, polyHenselToPowerSeries_algebraMap,
      MvPolynomial.coe_X]
    congr 1
    apply (MvPowerSeries.finSuccEquiv k r).injective
    simp only [map_pow, AlgEquiv.apply_symm_apply, MvPowerSeries.finSuccEquiv_X_zero]

/-- The lift `polyHenselSuccLift r P` of a positive-degree polynomial `P` whose lower coefficients
lie in the maximal ideal of `polyHensel k r` lies in the maximal ideal of
`polyHensel k (r + 1)`. -/
theorem polyHenselSuccLift_mem_maximalIdeal_of_distinguished {k : Type u} [Field k] {r : ℕ}
    {P : Polynomial (polyHensel k r)} (hd : 1 ≤ P.natDegree)
    (hcoeff : ∀ i < P.natDegree, P.coeff i ∈ IsLocalRing.maximalIdeal (polyHensel k r)) :
    polyHenselSuccLift r P ∈ IsLocalRing.maximalIdeal (polyHensel k (r + 1)) := by
  rw [P.as_sum_range, map_sum]
  refine Ideal.sum_mem _ fun i hi ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp only [pow_zero, mul_one]
    have hC : polyHenselSuccLift r (Polynomial.C (P.coeff 0)) = henselShift r (P.coeff 0) :=
      Polynomial.eval₂_C _ _
    rw [hC]
    exact henselShift_mem_maximalIdeal (hcoeff 0 (by omega))
  · refine Ideal.mul_mem_left _ _ ?_
    have hX0 : polyHenselSuccLift r Polynomial.X ∈
        IsLocalRing.maximalIdeal (polyHensel k (r + 1)) := by
      have hX : polyHenselSuccLift r Polynomial.X =
          algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1)) (MvPolynomial.X 0) :=
        Polynomial.eval₂_X _ _
      rw [hX, TauCeti.Henselization.maximalIdeal_eq_extended]
      refine Ideal.mem_map_of_mem _ ?_
      change MvPolynomial.X (0 : Fin (r + 1)) ∈ MvPolynomial.idealOfVars (Fin (r + 1)) k
      rw [MvPolynomial.idealOfVars]
      exact Ideal.subset_span ⟨0, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ hX0

/-- The lift `polyHenselSuccLift r P` of a monic polynomial `P` over `polyHensel k r` is
nonzero. -/
theorem polyHenselSuccLift_ne_zero_of_monic {k : Type u} [Field k] {r : ℕ}
    {P : Polynomial (polyHensel k r)} (hP : P.Monic) :
    polyHenselSuccLift r P ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x ↦ PowerSeries.coeff P.natDegree
    (MvPowerSeries.finSuccEquiv k r (polyHenselToPowerSeries (r + 1) x))) h0
  rw [polyHenselToPowerSeries_succLift, AlgEquiv.apply_symm_apply, map_zero, map_zero, map_zero,
    Polynomial.coeff_coe, Polynomial.coeff_map, hP.coeff_natDegree, map_one] at h1
  exact one_ne_zero h1

/-- The lift `polyHenselSuccLift r P` is a unit in `polyHensel k (r + 1)` iff the constant
coefficient `P.coeff 0` is a unit in `polyHensel k r`. -/
theorem isUnit_polyHenselSuccLift_iff {k : Type u} [Field k] {r : ℕ}
    (P : Polynomial (polyHensel k r)) :
    IsUnit (polyHenselSuccLift r P) ↔ IsUnit (P.coeff 0) := by
  rw [isUnit_polyHensel_iff, isUnit_polyHensel_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    MvPowerSeries.isUnit_iff_constantCoeff, polyHenselToPowerSeries_succLift]
  have hconst : MvPowerSeries.constantCoeff ((MvPowerSeries.finSuccEquiv k r).symm
      ((P.map (polyHenselToPowerSeries r).toRingHom : Polynomial (MvPowerSeries (Fin r) k)) :
        PowerSeries (MvPowerSeries (Fin r) k))) =
      MvPowerSeries.constantCoeff (polyHenselToPowerSeries r (P.coeff 0)) := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hc := MvPowerSeries.coeff_coeff_finSuccEquiv
      ((MvPowerSeries.finSuccEquiv k r).symm
        ((P.map (polyHenselToPowerSeries r).toRingHom : Polynomial (MvPowerSeries (Fin r) k)) :
          PowerSeries (MvPowerSeries (Fin r) k))) (k := 0) (x := 0)
    rw [AlgEquiv.apply_symm_apply, Finsupp.cons_zero_zero, Polynomial.coeff_coe,
      Polynomial.coeff_map] at hc
    exact hc.symm
  rw [hconst]

end PolyHensel

/-! ### 2. Nagata Coordinate Changes and Regularity of Nonzero Power Series -/

section Nagata

/-- The Nagata polynomial substitution `X₀ ↦ X₀`, `X_{i+1} ↦ X_{i+1} + X₀^(B^(i+1))`. -/
noncomputable def nagataPolyFun {k : Type u} [Field k] {r : ℕ} (B : ℕ) :
    Fin (r + 1) → MvPolynomial (Fin (r + 1)) k :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.X i.succ + MvPolynomial.X 0 ^ (B ^ (i.val + 1))

/-- The inverse Nagata polynomial substitution `X₀ ↦ X₀`, `X_{i+1} ↦ X_{i+1} - X₀^(B^(i+1))`. -/
noncomputable def nagataPolyInvFun {k : Type u} [Field k] {r : ℕ} (B : ℕ) :
    Fin (r + 1) → MvPolynomial (Fin (r + 1)) k :=
  Fin.cases (MvPolynomial.X 0) fun i ↦
    MvPolynomial.X i.succ - MvPolynomial.X 0 ^ (B ^ (i.val + 1))

/-- The Nagata `k`-algebra automorphism of `MvPolynomial (Fin (r + 1)) k`. -/
noncomputable def nagataPolyEquiv {k : Type u} [Field k] {r : ℕ} (B : ℕ) :
    MvPolynomial (Fin (r + 1)) k ≃ₐ[k] MvPolynomial (Fin (r + 1)) k :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval (nagataPolyFun (k := k) (r := r) B))
    (MvPolynomial.aeval (nagataPolyInvFun (k := k) (r := r) B))
    (by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [nagataPolyFun, nagataPolyInvFun]
      · simp [nagataPolyFun, nagataPolyInvFun])
    (by
      apply MvPolynomial.algHom_ext
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [nagataPolyFun, nagataPolyInvFun]
      · simp [nagataPolyFun, nagataPolyInvFun])

/-- `nagataPolyEquiv B` evaluates each variable `X j` to `nagataPolyFun B j`. -/
@[simp, grind =]
theorem nagataPolyEquiv_X {k : Type u} [Field k] {r : ℕ} (B : ℕ) (j : Fin (r + 1)) :
    nagataPolyEquiv (k := k) (r := r) B (MvPolynomial.X j) = nagataPolyFun B j := by
  simp [nagataPolyEquiv]

/-- For `1 ≤ B`, the Nagata polynomial automorphism `nagataPolyEquiv B` maps the ideal of
variables into itself. -/
theorem nagataPolyEquiv_map_idealOfVars {k : Type u} [Field k] {r : ℕ}
    (B : ℕ) (hB : 1 ≤ B) :
    (MvPolynomial.idealOfVars (Fin (r + 1)) k).map
      (nagataPolyEquiv (k := k) (r := r) B).toRingHom ≤
        MvPolynomial.idealOfVars (Fin (r + 1)) k := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact Ideal.subset_span ⟨0, by simp [nagataPolyEquiv, nagataPolyFun]⟩
  · have heval : (nagataPolyEquiv (k := k) (r := r) B).toRingHom (MvPolynomial.X i.succ) =
        MvPolynomial.X i.succ + MvPolynomial.X 0 ^ (B ^ (i.val + 1)) := by
      simp [nagataPolyEquiv, nagataPolyFun]
    rw [heval]
    refine Ideal.add_mem _ (Ideal.subset_span ⟨i.succ, rfl⟩) ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow (i.val + 1) B hB))
    rw [hm, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

/-- For `1 ≤ B`, the inverse Nagata polynomial automorphism `(nagataPolyEquiv B).symm` maps the
ideal of variables into itself. -/
theorem nagataPolyEquiv_symm_map_idealOfVars {k : Type u} [Field k] {r : ℕ}
    (B : ℕ) (hB : 1 ≤ B) :
    (MvPolynomial.idealOfVars (Fin (r + 1)) k).map
      (nagataPolyEquiv (k := k) (r := r) B).symm.toRingHom ≤
        MvPolynomial.idealOfVars (Fin (r + 1)) k := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact Ideal.subset_span ⟨0, by simp [nagataPolyEquiv, nagataPolyInvFun]⟩
  · have heval : (nagataPolyEquiv (k := k) (r := r) B).symm.toRingHom (MvPolynomial.X i.succ) =
        MvPolynomial.X i.succ - MvPolynomial.X 0 ^ (B ^ (i.val + 1)) := by
      simp [nagataPolyEquiv, nagataPolyInvFun]
    rw [heval]
    refine Ideal.sub_mem _ (Ideal.subset_span ⟨i.succ, rfl⟩) ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow (i.val + 1) B hB))
    rw [hm, pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)

/-- The Nagata ring automorphism on `polyHensel k (r + 1)`. -/
noncomputable def nagataHenselEquiv {k : Type u} [Field k] {r : ℕ} (B : ℕ) (hB : 1 ≤ B) :
    polyHensel k (r + 1) ≃+* polyHensel k (r + 1) :=
  let fwd := TauCeti.Henselization.map (nagataPolyEquiv (k := k) (r := r) B).toRingHom
    (nagataPolyEquiv_map_idealOfVars B hB)
  let bwd := TauCeti.Henselization.map (nagataPolyEquiv (k := k) (r := r) B).symm.toRingHom
    (nagataPolyEquiv_symm_map_idealOfVars B hB)
  { toFun := fwd
    invFun := bwd
    left_inv := fun x ↦ by
      have hcomp : bwd.comp fwd = RingHom.id _ := by
        dsimp only [fwd, bwd]
        rw [← TauCeti.Henselization.map_comp]
        have hid : (nagataPolyEquiv (k := k) (r := r) B).symm.toRingHom.comp
            (nagataPolyEquiv (k := k) (r := r) B).toRingHom = RingHom.id _ := by
          apply RingHom.ext; intro p; simp
        generalize_proofs hgf
        revert hgf
        rw [hid]
        intro _
        exact TauCeti.Henselization.map_id (I := MvPolynomial.idealOfVars (Fin (r + 1)) k)
      exact DFunLike.congr_fun hcomp x
    right_inv := fun x ↦ by
      have hcomp : fwd.comp bwd = RingHom.id _ := by
        dsimp only [fwd, bwd]
        rw [← TauCeti.Henselization.map_comp]
        have hid : (nagataPolyEquiv (k := k) (r := r) B).toRingHom.comp
            (nagataPolyEquiv (k := k) (r := r) B).symm.toRingHom = RingHom.id _ := by
          apply RingHom.ext; intro p; simp
        generalize_proofs hfg
        revert hfg
        rw [hid]
        intro _
        exact TauCeti.Henselization.map_id (I := MvPolynomial.idealOfVars (Fin (r + 1)) k)
      exact DFunLike.congr_fun hcomp x
    map_mul' := fwd.map_mul
    map_add' := fwd.map_add }

/-- On polynomials, `nagataHenselEquiv B hB` agrees with `nagataPolyEquiv B`. -/
@[simp, grind =]
theorem nagataHenselEquiv_algebraMap {k : Type u} [Field k] {r : ℕ}
    (B : ℕ) (hB : 1 ≤ B) (p : MvPolynomial (Fin (r + 1)) k) :
    nagataHenselEquiv B hB (algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1)) p) =
      algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1))
        (nagataPolyEquiv B p) :=
  TauCeti.Henselization.map_algebraMap _ _ p

/-- On polynomials, `(nagataHenselEquiv B hB).symm` agrees with `(nagataPolyEquiv B).symm`. -/
@[simp, grind =]
theorem nagataHenselEquiv_symm_algebraMap {k : Type u} [Field k] {r : ℕ}
    (B : ℕ) (hB : 1 ≤ B) (p : MvPolynomial (Fin (r + 1)) k) :
    (nagataHenselEquiv B hB).symm
        (algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1)) p) =
      algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1))
        ((nagataPolyEquiv B).symm p) :=
  TauCeti.Henselization.map_algebraMap _ _ p

/-- The Nagata power-series substitution tuple. -/
noncomputable def nagataPSFun {k : Type u} [Field k] {r : ℕ} (B : ℕ) :
    Fin (r + 1) → MvPowerSeries (Fin (r + 1)) k :=
  Fin.cases (MvPowerSeries.X 0) fun i ↦
    MvPowerSeries.X i.succ + MvPowerSeries.X 0 ^ (B ^ (i.val + 1))

/-- The inverse Nagata power-series substitution tuple. -/
noncomputable def nagataPSInvFun {k : Type u} [Field k] {r : ℕ} (B : ℕ) :
    Fin (r + 1) → MvPowerSeries (Fin (r + 1)) k :=
  Fin.cases (MvPowerSeries.X 0) fun i ↦
    MvPowerSeries.X i.succ - MvPowerSeries.X 0 ^ (B ^ (i.val + 1))

/-- For `1 ≤ B`, the Nagata tuple `nagataPSFun B` has zero constant coefficients and admits
power-series substitution. -/
theorem hasSubst_nagataPSFun {k : Type u} [Field k] {r : ℕ} (B : ℕ) (hB : 1 ≤ B) :
    MvPowerSeries.HasSubst (nagataPSFun (k := k) (r := r) B) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [nagataPSFun]
  · simp only [nagataPSFun, Fin.cases_succ, map_add, MvPowerSeries.constantCoeff_X, map_pow,
      zero_add]
    exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ hB))

/-- For `1 ≤ B`, the inverse Nagata tuple `nagataPSInvFun B` has zero constant coefficients and
admits power-series substitution. -/
theorem hasSubst_nagataPSInvFun {k : Type u} [Field k] {r : ℕ} (B : ℕ) (hB : 1 ≤ B) :
    MvPowerSeries.HasSubst (nagataPSInvFun (k := k) (r := r) B) := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ ?_
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [nagataPSInvFun]
  · simp only [nagataPSInvFun, Fin.cases_succ, map_sub, MvPowerSeries.constantCoeff_X, map_pow,
      zero_sub, neg_eq_zero]
    exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ hB))

/-- The Nagata `k`-algebra automorphism of `MvPowerSeries (Fin (r + 1)) k`. -/
noncomputable def nagataPSEquiv {k : Type u} [Field k] {r : ℕ} (B : ℕ) (hB : 1 ≤ B) :
    MvPowerSeries (Fin (r + 1)) k ≃ₐ[k] MvPowerSeries (Fin (r + 1)) k :=
  AlgEquiv.ofAlgHom
    (MvPowerSeries.substAlgHom (hasSubst_nagataPSFun (k := k) (r := r) B hB))
    (MvPowerSeries.substAlgHom (hasSubst_nagataPSInvFun (k := k) (r := r) B hB))
    (by
      apply AlgHom.ext
      intro f
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.coe_substAlgHom]
      rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_nagataPSInvFun (k := k) (r := r) B hB)
        (hasSubst_nagataPSFun (k := k) (r := r) B hB)]
      have heq : (fun s ↦ MvPowerSeries.subst (nagataPSFun (k := k) (r := r) B)
          (nagataPSInvFun (k := k) (r := r) B s)) = MvPowerSeries.X := by
        funext s
        refine Fin.cases ?_ (fun i ↦ ?_) s
        · simp [nagataPSInvFun, nagataPSFun,
            MvPowerSeries.subst_X (hasSubst_nagataPSFun (k := k) (r := r) B hB)]
        · simp only [nagataPSInvFun, Fin.cases_succ,
            MvPowerSeries.subst_sub (hasSubst_nagataPSFun (k := k) (r := r) B hB),
            MvPowerSeries.subst_pow (hasSubst_nagataPSFun (k := k) (r := r) B hB),
            MvPowerSeries.subst_X (hasSubst_nagataPSFun (k := k) (r := r) B hB)]
          simp [nagataPSFun]
      rw [heq, MvPowerSeries.subst_self, id_eq])
    (by
      apply AlgHom.ext
      intro f
      simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPowerSeries.coe_substAlgHom]
      rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_nagataPSFun (k := k) (r := r) B hB)
        (hasSubst_nagataPSInvFun (k := k) (r := r) B hB)]
      have heq : (fun s ↦ MvPowerSeries.subst (nagataPSInvFun (k := k) (r := r) B)
          (nagataPSFun (k := k) (r := r) B s)) = MvPowerSeries.X := by
        funext s
        refine Fin.cases ?_ (fun i ↦ ?_) s
        · simp [nagataPSFun, nagataPSInvFun,
            MvPowerSeries.subst_X (hasSubst_nagataPSInvFun (k := k) (r := r) B hB)]
        · simp only [nagataPSFun, Fin.cases_succ,
            MvPowerSeries.subst_add (hasSubst_nagataPSInvFun (k := k) (r := r) B hB),
            MvPowerSeries.subst_pow (hasSubst_nagataPSInvFun (k := k) (r := r) B hB),
            MvPowerSeries.subst_X (hasSubst_nagataPSInvFun (k := k) (r := r) B hB)]
          simp [nagataPSInvFun]
      rw [heq, MvPowerSeries.subst_self, id_eq])

/-- On polynomials coerced to power series, `nagataPSEquiv B hB` agrees with
`nagataPolyEquiv B`. -/
theorem nagataPSEquiv_coe {k : Type u} [Field k] {r : ℕ} (B : ℕ) (hB : 1 ≤ B)
    (p : MvPolynomial (Fin (r + 1)) k) :
    nagataPSEquiv B hB (p : MvPowerSeries (Fin (r + 1)) k) =
      (nagataPolyEquiv B p : MvPowerSeries (Fin (r + 1)) k) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [nagataPSEquiv, nagataPolyEquiv]
  | add p q hp hq => simp only [MvPolynomial.coe_add, map_add, hp, hq]
  | mul_X p j hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, hp]
    congr 1
    simp only [nagataPSEquiv, AlgEquiv.ofAlgHom_apply, MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.subst_X (hasSubst_nagataPSFun B hB), nagataPolyEquiv, MvPolynomial.aeval_X]
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [nagataPSFun, nagataPolyFun]
    · simp [nagataPSFun, nagataPolyFun]

/-- The embedding `polyHenselToPowerSeries (r + 1)` intertwines `nagataHenselEquiv B hB` with
`nagataPSEquiv B hB`. -/
theorem polyHenselToPowerSeries_nagataHenselEquiv {k : Type u} [Field k] {r : ℕ}
    (B : ℕ) (hB : 1 ≤ B) (x : polyHensel k (r + 1)) :
    polyHenselToPowerSeries (r + 1) (nagataHenselEquiv B hB x) =
      nagataPSEquiv B hB (polyHenselToPowerSeries (r + 1) x) := by
  let f₁ : polyHensel k (r + 1) →+* MvPowerSeries (Fin (r + 1)) k :=
    (polyHenselToPowerSeries (r + 1)).toRingHom.comp (nagataHenselEquiv B hB).toRingHom
  let f₂ : polyHensel k (r + 1) →+* MvPowerSeries (Fin (r + 1)) k :=
    (nagataPSEquiv B hB).toRingHom.comp (polyHenselToPowerSeries (r + 1)).toRingHom
  suffices hf : f₁ = f₂ from DFunLike.congr_fun hf x
  have hcomp : f₁.comp (algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1))) =
      f₂.comp (algebraMap (MvPolynomial (Fin (r + 1)) k) (polyHensel k (r + 1))) := by
    apply RingHom.ext
    intro p
    simp only [f₁, f₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, nagataHenselEquiv_algebraMap, polyHenselToPowerSeries_algebraMap]
    exact (nagataPSEquiv_coe B hB p).symm
  refine TauCeti.Henselization.ringHom_ext_of_map_le_jacobson hcomp ?_
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  change (Ideal.span (Set.range
    (MvPolynomial.X : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k))).map _ ≤ _
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  simp only [f₁, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, nagataHenselEquiv_algebraMap,
    polyHenselToPowerSeries_algebraMap]
  rw [← nagataPSEquiv_coe B hB (MvPolynomial.X j), MvPolynomial.coe_X, SetLike.mem_coe,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not]
  simp only [nagataPSEquiv, AlgEquiv.ofAlgHom_apply, MvPowerSeries.coe_substAlgHom]
  exact MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_nagataPSFun B hB)
    (fun s ↦ by
      refine Fin.cases (by simp [nagataPSFun]) (fun i ↦ ?_) s
      simp only [nagataPSFun, Fin.cases_succ, map_add, MvPowerSeries.constantCoeff_X, map_pow,
        zero_add]
      exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ hB)))
    (MvPowerSeries.constantCoeff_X j)

/-- The embedding `polyHenselToPowerSeries (r + 1)` intertwines `(nagataHenselEquiv B hB).symm`
with `(nagataPSEquiv B hB).symm`. -/
theorem polyHenselToPowerSeries_nagataHenselEquiv_symm {k : Type u} [Field k] {r : ℕ}
    (B : ℕ) (hB : 1 ≤ B) (x : polyHensel k (r + 1)) :
    polyHenselToPowerSeries (r + 1) ((nagataHenselEquiv B hB).symm x) =
      (nagataPSEquiv B hB).symm (polyHenselToPowerSeries (r + 1) x) := by
  apply (nagataPSEquiv B hB).injective
  rw [← polyHenselToPowerSeries_nagataHenselEquiv B hB, RingEquiv.apply_symm_apply,
    AlgEquiv.apply_symm_apply]

private theorem subst_mem_pow_maximalIdeal_of_constantCoeff_zero {k : Type u} [Field k] {r : ℕ}
    {a : Fin r → MvPowerSeries (Fin r) k} (ha : MvPowerSeries.HasSubst a)
    (ha0 : ∀ j, MvPowerSeries.constantCoeff (a j) = 0)
    {n : ℕ} {f : MvPowerSeries (Fin r) k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n) :
    MvPowerSeries.subst a f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) ^ n := by
  rw [mem_pow_maximalIdeal_mvPowerSeries_iff] at hf ⊢
  have hord : (n : ℕ∞) ≤ f.order := MvPowerSeries.le_order fun d hd ↦
    hf d (Nat.cast_lt.mp hd)
  have ha1 : (1 : ℕ∞) ≤ ⨅ j, (a j).order :=
    le_iInf fun j ↦ MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (ha0 j)
  have hsubst_ord : (n : ℕ∞) ≤ (MvPowerSeries.subst a f).order := by
    calc
      (n : ℕ∞) = 1 * (n : ℕ∞) := (one_mul _).symm
      _ ≤ (⨅ j, (a j).order) * f.order := mul_le_mul' ha1 hord
      _ ≤ (MvPowerSeries.subst a f).order := MvPowerSeries.le_order_subst ha f
  intro d hd
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) hsubst_ord)

/-- The Nagata power-series automorphism `nagataPSEquiv B hB` preserves every power of the maximal
ideal of `MvPowerSeries (Fin (r + 1)) k`. -/
theorem nagataPSEquiv_mem_pow_maximalIdeal_iff {k : Type u} [Field k] {r : ℕ}
    (B : ℕ) (hB : 1 ≤ B) (n : ℕ) (f : MvPowerSeries (Fin (r + 1)) k) :
    nagataPSEquiv B hB f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ n ↔
      f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ n := by
  have ha0 : ∀ j, MvPowerSeries.constantCoeff (nagataPSFun (k := k) (r := r) B j) = 0 := fun j ↦ by
    refine Fin.cases (by simp [nagataPSFun]) (fun i ↦ ?_) j
    simp only [nagataPSFun, Fin.cases_succ, map_add, MvPowerSeries.constantCoeff_X, map_pow,
      zero_add]
    exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ hB))
  have hb0 : ∀ j, MvPowerSeries.constantCoeff (nagataPSInvFun (k := k) (r := r) B j) = 0 :=
    fun j ↦ by
      refine Fin.cases (by simp [nagataPSInvFun]) (fun i ↦ ?_) j
      simp only [nagataPSInvFun, Fin.cases_succ, map_sub, MvPowerSeries.constantCoeff_X, map_pow,
        zero_sub, neg_eq_zero]
      exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ hB))
  constructor
  · intro hf
    have hinv : MvPowerSeries.subst (nagataPSInvFun B) (nagataPSEquiv B hB f) ∈
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin (r + 1)) k) ^ n :=
      subst_mem_pow_maximalIdeal_of_constantCoeff_zero (hasSubst_nagataPSInvFun B hB) hb0 hf
    have hsymm : MvPowerSeries.subst (nagataPSInvFun B) (nagataPSEquiv B hB f) = f := by
      simpa [nagataPSEquiv] using (nagataPSEquiv (k := k) (r := r) B hB).symm_apply_apply f
    rwa [hsymm] at hinv
  · intro hf
    simp only [nagataPSEquiv, AlgEquiv.ofAlgHom_apply, MvPowerSeries.coe_substAlgHom]
    exact subst_mem_pow_maximalIdeal_of_constantCoeff_zero (hasSubst_nagataPSFun B hB) ha0 hf

private theorem exists_revLex_min_coeff {k : Type u} [Field k] {r : ℕ}
    {f : MvPowerSeries (Fin (r + 1)) k} (hf : f ≠ 0) :
    ∃ d₀ : Fin (r + 1) →₀ ℕ, MvPowerSeries.coeff d₀ f ≠ 0 ∧
      ∀ d : Fin (r + 1) →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → d ≠ d₀ →
        ∃ j : Fin (r + 1), d₀ j < d j ∧ ∀ i : Fin (r + 1), j < i → d₀ i = d i := by
  classical
  let S₀ : Set (Fin (r + 1) →₀ ℕ) := { d | MvPowerSeries.coeff d f ≠ 0 }
  have hS₀ : S₀.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hf
    ext d
    by_contra hne
    have hmem : d ∈ S₀ := hne
    rw [h] at hmem
    exact hmem
  let step : ℕ → Set (Fin (r + 1) →₀ ℕ) → Set (Fin (r + 1) →₀ ℕ) := fun m T ↦
    if hm : m < r + 1 then
      if T.Nonempty then
        { d ∈ T | d ⟨r - m, by omega⟩ = sInf { c : ℕ | ∃ x ∈ T, x ⟨r - m, by omega⟩ = c } }
      else ∅
    else T
  let T : ℕ → Set (Fin (r + 1) →₀ ℕ) := fun m ↦ Nat.rec S₀ step m
  have hT_ne : ∀ m, (T m).Nonempty := by
    intro m
    induction m with
    | zero => exact hS₀
    | succ m ih =>
      change (step m (T m)).Nonempty
      dsimp only [step]
      by_cases hm : m < r + 1
      · simp only [dite_eq_left hm, ite_eq_left ih]
        have hS_ne : { c : ℕ | ∃ x ∈ T m, x ⟨r - m, by omega⟩ = c }.Nonempty :=
          let ⟨x, hx⟩ := ih; ⟨x ⟨r - m, by omega⟩, x, hx, rfl⟩
        obtain ⟨d, hd, hdeq⟩ := Nat.sInf_mem hS_ne
        exact ⟨d, hd, hdeq⟩
      · simp only [dite_eq_right hm]
        exact ih
  have hT_sub : ∀ m, T (m + 1) ⊆ T m := by
    intro m d hd
    change d ∈ step m (T m) at hd
    dsimp only [step] at hd
    by_cases hm : m < r + 1
    · simp only [dite_eq_left hm, ite_eq_left (hT_ne m), Set.mem_ofPred_eq] at hd
      exact hd.1
    · simp only [dite_eq_right hm] at hd
      exact hd
  have hT_mono : ∀ {a b : ℕ}, a ≤ b → T b ⊆ T a := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact (hT_sub m).trans ih
  have hT_min : ∀ (m : ℕ) (hm : m < r + 1) {d d' : Fin (r + 1) →₀ ℕ},
      d ∈ T (m + 1) → d' ∈ T m → d ⟨r - m, by omega⟩ ≤ d' ⟨r - m, by omega⟩ := by
    intro m hm d d' hd hd'
    change d ∈ step m (T m) at hd
    simp only [step, dite_eq_left hm, ite_eq_left (hT_ne m), Set.mem_ofPred_eq] at hd
    rw [hd.2]
    exact Nat.sInf_le ⟨d', hd', rfl⟩
  have hT_eq_of_mem : ∀ (m : ℕ) (hm : m < r + 1) {d d' : Fin (r + 1) →₀ ℕ},
      d ∈ T (m + 1) → d' ∈ T m → d' ⟨r - m, by omega⟩ = d ⟨r - m, by omega⟩ → d' ∈ T (m + 1) := by
    intro m hm d d' hd hd' heq
    change d ∈ step m (T m) at hd
    change d' ∈ step m (T m)
    simp only [step, dite_eq_left hm, ite_eq_left (hT_ne m), Set.mem_ofPred_eq] at hd ⊢
    exact ⟨hd', heq.trans hd.2⟩
  obtain ⟨d₀, hd₀⟩ := hT_ne (r + 1)
  refine ⟨d₀, hT_mono (Nat.zero_le (r + 1)) hd₀, fun d hd hne ↦ ?_⟩
  let diffSet : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ d i ≠ d₀ i
  have hdiff_ne : diffSet.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext i
    by_contra hi
    have hmem : i ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  let j : Fin (r + 1) := diffSet.max' hdiff_ne
  have hj_ne : d j ≠ d₀ j := (Finset.mem_filter.mp (Finset.max'_mem diffSet hdiff_ne)).2
  have hgt_eq : ∀ i : Fin (r + 1), j < i → d₀ i = d i := by
    intro i hi
    by_contra hneq
    have hmem : i ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hneq⟩
    exact not_le_of_gt hi (Finset.le_max' diffSet i hmem)
  have hd_in : ∀ s : ℕ, s ≤ r - j.val → d ∈ T s := by
    intro s hs
    induction s with
    | zero => exact hd
    | succ s ih =>
      have hs_lt : s < r + 1 := by omega
      have hidx_gt : j < ⟨r - s, by omega⟩ := by
        change j.val < r - s; omega
      have hsame : d ⟨r - s, by omega⟩ = d₀ ⟨r - s, by omega⟩ := (hgt_eq _ hidx_gt).symm
      exact hT_eq_of_mem s hs_lt (hT_mono (by omega : s + 1 ≤ r + 1) hd₀) (ih (by omega)) hsame
  have hle_j : d₀ j ≤ d j := by
    have ht_lt : r - j.val < r + 1 := by omega
    have hmin := hT_min (r - j.val) ht_lt (hT_mono (by omega : r - j.val + 1 ≤ r + 1) hd₀)
      (hd_in (r - j.val) le_rfl)
    have hidx : (⟨r - (r - j.val), by omega⟩ : Fin (r + 1)) = j := by
      apply Fin.ext; dsimp; omega
    rwa [hidx] at hmin
  exact ⟨j, lt_of_le_of_ne hle_j (Ne.symm hj_ne), hgt_eq⟩

/-- Every nonzero multivariate power series becomes `X₀`-regular after a Nagata automorphism. -/
theorem exists_nagata_regular {k : Type u} [Field k] {r : ℕ}
    {f : MvPowerSeries (Fin (r + 1)) k} (hf : f ≠ 0) :
    ∃ (B : ℕ) (hB : 1 ≤ B),
      (MvPowerSeries.finSuccEquiv k r (nagataPSEquiv B hB f)).map
        (IsLocalRing.residue (MvPowerSeries (Fin r) k)) ≠ 0 := by
  classical
  obtain ⟨d₀, hd₀_ne, hd₀_min⟩ := exists_revLex_min_coeff hf
  let B : ℕ := d₀.degree + 1
  have hB : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
  let w : (Fin (r + 1) →₀ ℕ) → ℕ := fun d ↦ ∑ i : Fin (r + 1), d i * B ^ i.val
  have hw_lt : ∀ d : Fin (r + 1) →₀ ℕ, MvPowerSeries.coeff d f ≠ 0 → d ≠ d₀ → w d₀ < w d := by
    intro d hd hne
    obtain ⟨j, hj_lt, hgt_eq⟩ := hd₀_min d hd hne
    have hsum_split : ∀ g : Fin (r + 1) → ℕ,
        ∑ i : Fin (r + 1), g i =
          (∑ i ∈ Finset.univ.filter (· < j), g i) + g j +
            (∑ i ∈ Finset.univ.filter (j < ·), g i) := by
      intro g
      have hunion : (Finset.univ : Finset (Fin (r + 1))) =
          (Finset.univ.filter (· < j)) ∪ ({j} ∪ Finset.univ.filter (j < ·)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton, true_and, true_iff]
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      have hdisj1 : Disjoint (Finset.univ.filter (· < j))
          ({j} ∪ Finset.univ.filter (j < ·)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have hlt : i < j := (Finset.mem_filter.mp hi1).2
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hi2
        rcases hi2 with rfl | hgt
        · exact lt_irrefl _ hlt
        · exact lt_asymm hlt hgt.2
      have hdisj2 : Disjoint ({j} : Finset (Fin (r + 1))) (Finset.univ.filter (j < ·)) := by
        rw [Finset.disjoint_singleton_left]
        simp
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, add_assoc]
    have hhi_eq : ∑ i ∈ Finset.univ.filter (j < ·), d₀ i * B ^ i.val =
        ∑ i ∈ Finset.univ.filter (j < ·), d i * B ^ i.val :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hgt_eq i (Finset.mem_filter.mp hi).2]
    have hlow_lt : ∑ i ∈ Finset.univ.filter (· < j), d₀ i * B ^ i.val < B ^ j.val := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hemp : Finset.univ.filter (· < j) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          exact Fin.le_def.mpr (by omega)
        rw [hemp, Finset.sum_empty, hj0, pow_zero]
        exact Nat.zero_lt_one
      · have hle1 : ∑ i ∈ Finset.univ.filter (· < j), d₀ i * B ^ i.val ≤
            ∑ i ∈ Finset.univ.filter (· < j), d₀ i * B ^ (j.val - 1) :=
          Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right hB (by
              have hlt : i.val < j.val := (Finset.mem_filter.mp hi).2
              omega))
        rw [← Finset.sum_mul] at hle1
        have hsum_le : ∑ i ∈ Finset.univ.filter (· < j), d₀ i ≤ d₀.degree := by
          have h1 : ∑ i ∈ Finset.univ.filter (· < j), d₀ i ≤ ∑ i : Fin (r + 1), d₀ i :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have h2 : ∑ i : Fin (r + 1), d₀ i = d₀.degree := by
            change ∑ i : Fin (r + 1), d₀ i = ∑ i ∈ d₀.support, d₀ i
            exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
              Finsupp.notMem_support_iff.mp hi).symm
          omega
        have hmul : (∑ i ∈ Finset.univ.filter (· < j), d₀ i) * B ^ (j.val - 1) ≤
            d₀.degree * B ^ (j.val - 1) := Nat.mul_le_mul_right _ hsum_le
        have hpow_pos : 0 < B ^ (j.val - 1) := Nat.one_le_pow _ _ hB
        have hlt2 : d₀.degree * B ^ (j.val - 1) < B * B ^ (j.val - 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpow_pos
        have hpow_eq : B * B ^ (j.val - 1) = B ^ j.val := by
          rw [← pow_succ', Nat.sub_add_cancel hjpos]
        omega
    have hmid_le : d₀ j * B ^ j.val + B ^ j.val ≤ d j * B ^ j.val := by
      have : (d₀ j + 1) * B ^ j.val ≤ d j * B ^ j.val :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj_lt)
      simpa [add_mul, one_mul] using this
    dsimp only [w]
    rw [hsum_split (fun i ↦ d₀ i * B ^ i.val), hsum_split (fun i ↦ d i * B ^ i.val), hhi_eq]
    have h0le : 0 ≤ ∑ i ∈ Finset.univ.filter (· < j), d i * B ^ i.val := Nat.zero_le _
    omega
  have hX0_pow : ∀ m : ℕ, (MvPowerSeries.X (0 : Fin (r + 1)) : MvPowerSeries (Fin (r + 1)) k) ^ m =
      MvPowerSeries.monomial (Finsupp.single 0 m) 1 := fun m ↦ by
    induction m with
    | zero => simp [MvPowerSeries.monomial_zero_eq_C]
    | succ m ih =>
      rw [pow_succ, ih, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, mul_one,
        ← Finsupp.single_add]
  let π₀ : Fin (r + 1) → MvPowerSeries (Fin (r + 1)) k :=
    Fin.cases (MvPowerSeries.X 0) (fun _ ↦ 0)
  have hπ₀ : MvPowerSeries.HasSubst π₀ := MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
    refine Fin.cases (by simp [π₀]) (fun _ ↦ by simp [π₀]) s
  have hcoeff_π₀ : ∀ (h : MvPowerSeries (Fin (r + 1)) k) (n : ℕ),
      MvPowerSeries.coeff (Finsupp.single 0 n) (MvPowerSeries.subst π₀ h) =
        MvPowerSeries.coeff (Finsupp.single 0 n) h := by
    intro h n
    rw [MvPowerSeries.coeff_subst hπ₀]
    rw [finsum_eq_single _ (Finsupp.single 0 n)]
    · have hprod : (Finsupp.single (0 : Fin (r + 1)) n).prod (fun s e ↦ π₀ s ^ e) =
          MvPowerSeries.X 0 ^ n := by
        simp [Finsupp.prod_single_index, π₀]
      rw [hprod, hX0_pow, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · intro d hd_ne
      by_cases hex : ∃ i : Fin r, d i.succ ≠ 0
      · obtain ⟨i, hi⟩ := hex
        have hzero : d.prod (fun s e ↦ π₀ s ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
            (by simp [π₀, zero_pow hi])
        rw [hzero, map_zero, smul_zero]
      · push Not at hex
        have hd_eq : d = Finsupp.single 0 (d 0) := by
          ext s
          refine Fin.cases (by simp) (fun i ↦ by simp [hex i]) s
        have hne_n : d 0 ≠ n := fun h0 ↦ hd_ne (by rw [hd_eq, h0])
        have hprod : d.prod (fun s e ↦ π₀ s ^ e) = MvPowerSeries.X 0 ^ (d 0) := by
          conv_lhs => rw [hd_eq]
          simp [Finsupp.prod_single_index, π₀]
        rw [hprod, hX0_pow,
          MvPowerSeries.coeff_monomial_ne
            (fun heq ↦ hne_n (by simpa using (congrArg (· 0) heq).symm)),
          smul_zero]
  have hcomp_fun : (fun s : Fin (r + 1) ↦
      MvPowerSeries.subst π₀ (nagataPSFun (k := k) (r := r) B s)) =
      (fun s : Fin (r + 1) ↦ MvPowerSeries.X 0 ^ (B ^ s.val)) := by
    funext s
    refine Fin.cases ?_ (fun i ↦ ?_) s
    · simp [nagataPSFun, π₀, MvPowerSeries.subst_X hπ₀]
    · simp [nagataPSFun, π₀, MvPowerSeries.subst_add hπ₀, MvPowerSeries.subst_pow hπ₀,
        MvPowerSeries.subst_X hπ₀]
  have hcoeff_target : MvPowerSeries.coeff (Finsupp.single 0 (w d₀)) (nagataPSEquiv B hB f) =
      MvPowerSeries.coeff d₀ f := by
    rw [← hcoeff_π₀]
    simp only [nagataPSEquiv, AlgEquiv.ofAlgHom_apply, MvPowerSeries.coe_substAlgHom]
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_nagataPSFun B hB) hπ₀, hcomp_fun]
    have hpow_subst : MvPowerSeries.HasSubst (fun s : Fin (r + 1) ↦
        (MvPowerSeries.X 0 : MvPowerSeries (Fin (r + 1)) k) ^ (B ^ s.val)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
        rw [map_pow, MvPowerSeries.constantCoeff_X]
        exact zero_pow (Nat.ne_of_gt (Nat.one_le_pow _ _ hB))
    rw [MvPowerSeries.coeff_subst hpow_subst]
    have hprod_w : ∀ d : Fin (r + 1) →₀ ℕ,
        d.prod (fun s e ↦ ((MvPowerSeries.X 0 : MvPowerSeries (Fin (r + 1)) k) ^
          (B ^ s.val)) ^ e) = MvPowerSeries.X 0 ^ (w d) := by
      intro d
      simp only [Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
      congr 1
      dsimp only [w]
      rw [← Finset.sum_subset (Finset.subset_univ d.support)]
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · intro i _ hi
        rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
    rw [finsum_eq_single _ d₀]
    · rw [hprod_w d₀, hX0_pow, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one]
    · intro d hd_ne
      by_cases hcd : MvPowerSeries.coeff d f = 0
      · simp [hcd]
      · have hneq_w : w d ≠ w d₀ := (hw_lt d hcd hd_ne).ne'
        rw [hprod_w d, hX0_pow,
          MvPowerSeries.coeff_monomial_ne
            (fun heq ↦ hneq_w (by simpa using (congrArg (· 0) heq).symm)),
          smul_zero]
  refine ⟨B, hB, ?_⟩
  intro hmap0
  have hcw := congrArg (PowerSeries.coeff (w d₀)) hmap0
  rw [PowerSeries.coeff_map, map_zero] at hcw
  have hmem : PowerSeries.coeff (w d₀) (MvPowerSeries.finSuccEquiv k r (nagataPSEquiv B hB f)) ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) :=
    (IsLocalRing.residue_eq_zero_iff _).mp hcw
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    MvPowerSeries.coeff_coeff_finSuccEquiv] at hmem
  have hcons : Finsupp.cons (w d₀) (0 : Fin r →₀ ℕ) = Finsupp.single 0 (w d₀) := by
    ext j
    refine Fin.cases (by simp) (fun i ↦ by simp) j
  rw [hcons, hcoeff_target] at hmem
  exact hd₀_ne hmem

end Nagata

/-! ### 3. Weierstrass Division Uniqueness for Polynomial Multiples -/

section Weierstrass

/-- The constant polynomial `1` is distinguished at every ideal `I` of a commutative ring `R`. -/
theorem isDistinguishedAt_one {R : Type*} [CommRing R] (I : Ideal R) :
    (1 : Polynomial R).IsDistinguishedAt I :=
  ⟨⟨fun hi ↦ by simp at hi⟩, Polynomial.monic_one⟩

/-- Any natural-number power `w ^ L` of a polynomial `w` distinguished at `I` is distinguished
at `I`. -/
theorem isDistinguishedAt_pow {R : Type*} [CommRing R] {I : Ideal R}
    {w : Polynomial R} (hw : w.IsDistinguishedAt I) (L : ℕ) :
    (w ^ L).IsDistinguishedAt I := by
  induction L with
  | zero => rw [pow_zero]; exact isDistinguishedAt_one I
  | succ L ih => rw [pow_succ]; exact ih.mul hw

/-- If a polynomial `P_poly` over `P_r = MvPowerSeries (Fin r) k` is divisible in `PowerSeries P_r`
by `w ^ L` for a distinguished polynomial `w`, then the power-series quotient is already a
polynomial `Q` with `P_poly = w ^ L * Q`. -/
theorem weierstrass_poly_div_unique {k : Type u} [Field k] {r : ℕ}
    {w : Polynomial (MvPowerSeries (Fin r) k)}
    (hw : w.IsDistinguishedAt (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k)))
    (L : ℕ) (P_poly : Polynomial (MvPowerSeries (Fin r) k))
    (q_ps : PowerSeries (MvPowerSeries (Fin r) k))
    (hdvd : (P_poly : PowerSeries (MvPowerSeries (Fin r) k)) =
      ((w ^ L : Polynomial (MvPowerSeries (Fin r) k)) : PowerSeries (MvPowerSeries (Fin r) k)) *
        q_ps) :
    ∃ Q : Polynomial (MvPowerSeries (Fin r) k),
      P_poly = w ^ L * Q ∧ (Q : PowerSeries (MvPowerSeries (Fin r) k)) = q_ps := by
  let P_r := MvPowerSeries (Fin r) k
  let 𝔪_r := IsLocalRing.maximalIdeal P_r
  have _ : IsAdicComplete 𝔪_r P_r := isAdicComplete_maximalIdeal_mvPowerSeries r
  have hwL : (w ^ L).IsDistinguishedAt 𝔪_r := isDistinguishedAt_pow hw L
  have h1_notMem : PowerSeries.constantCoeff (1 : PowerSeries P_r) ∉ 𝔪_r := by
    rw [map_one]
    exact Ideal.IsMaximal.ne_top inferInstance ∘ (Ideal.eq_top_iff_one _).mpr
  have hwL_ne : ((w ^ L : Polynomial P_r) : PowerSeries P_r).map (IsLocalRing.residue P_r) ≠ 0 :=
    hwL.map_ne_zero_of_eq_mul _ 1 h1_notMem (mul_one _).symm
  have hord_eq : (((w ^ L : Polynomial P_r) : PowerSeries P_r).map
      (IsLocalRing.residue P_r)).order.toNat = (w ^ L).natDegree := by
    have h := hwL.coe_natDegree_eq_order_map _ 1 h1_notMem (mul_one _).symm
    change ((PowerSeries.map (Ideal.Quotient.mk 𝔪_r)) ↑(w ^ L)).order.toNat = (w ^ L).natDegree
    rw [← h, ENat.toNat_natCast]
  let Q : Polynomial P_r := P_poly /ₘ (w ^ L)
  let R : Polynomial P_r := P_poly %ₘ (w ^ L)
  have hdiv : P_poly = (w ^ L) * Q + R := by
    have h := Polynomial.modByMonic_add_div P_poly (w ^ L)
    rw [add_comm] at h
    exact h.symm
  have hR_deg : R.degree < (((w ^ L : Polynomial P_r) : PowerSeries P_r).map
      (IsLocalRing.residue P_r)).order.toNat := by
    rw [hord_eq, ← Polynomial.degree_eq_natDegree hwL.monic.ne_zero]
    exact Polynomial.degree_modByMonic_lt P_poly hwL.monic
  have hW1 : (P_poly : PowerSeries P_r).IsWeierstrassDivision (w ^ L : Polynomial P_r)
      (Q : PowerSeries P_r) R :=
    ⟨hR_deg, by rw [← Polynomial.coe_mul, ← Polynomial.coe_add, ← hdiv]⟩
  have hW2 : (P_poly : PowerSeries P_r).IsWeierstrassDivision (w ^ L : Polynomial P_r) q_ps 0 :=
    ⟨by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _,
      by rw [Polynomial.coe_zero, add_zero]; exact hdvd⟩
  obtain ⟨hQ_eq, hR_eq⟩ := hW1.elim hwL_ne hW2
  refine ⟨Q, ?_, hQ_eq⟩
  rw [hdiv, hR_eq, add_zero]

end Weierstrass

end TauCeti.Deformation
