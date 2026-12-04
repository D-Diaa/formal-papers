module

public import Mathlib.FieldTheory.PrimitiveElement
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Basic
import PaperLib.FieldTheory.FunctionField.WeilReciprocity
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Graph Places and Local Ratio Representations on Constant Extensions

Let `k` be an algebraically closed field of characteristic zero, `F / k` an algebraic function
field, and `K / k` an algebraically closed extension field with base-changed function field
`F_K = FractionRing (K ⊗[k] F)`. This module constructs the graph places `graphPlace hF K hFK τ`
attached to `k`-embeddings `τ : F →ₐ[k] K`, proves that `1 ⊗ x - τ x` is a uniformizer at
`graphPlace τ` for every transcendental `x ∈ F`, establishes the complete disjoint classification
of all places of `F_K / K` into constant places `constPlace P` and graph places `graphPlace τ`,
and derives local denominator-avoiding ratio representations `z = u / v` for functions integral
at either a graph place or a constant place.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer (2009), Chapters I and III.
* A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*, Actualités Sci. Ind.
  **1041**, Hermann, Paris (1948).
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ConstantExtensionPlaces
open scoped BigOperators IntermediateField TensorProduct WithZero

namespace PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceExtension

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-! ### 0. Field-Valued Place Evaluation and Primitive-Element Helpers -/

/-- Total evaluation `F → k` at a place `P` of `F / k` (`IsAlgClosed k`), equal to `placeEval`
on `P.integers` and `0` outside. -/
noncomputable def placeVal {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) (f : F) : k := by
  classical
  exact if hf : f ∈ P.integers then placeEval hF P ⟨f, hf⟩ else 0

theorem placeVal_of_mem {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) {f : F} (hf : f ∈ P.integers) :
    placeVal hF P f = placeEval hF P ⟨f, hf⟩ := by
  classical
  dsimp only [placeVal]
  split_ifs
  rfl

/-- An algebra homomorphism between fields over `k` preserves transcendence over `k`. -/
theorem transcendental_map_algHom {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] (τ : F →ₐ[k] L) {x : F} (hx : Transcendental k x) :
    Transcendental k (τ x) := fun ⟨p, hp0, hpeval⟩ ↦ by
  have h0 : τ (Polynomial.aeval x p) = τ 0 := by
    rw [← Polynomial.aeval_algHom_apply, hpeval, map_zero]
  exact hx ⟨p, hp0, τ.injective h0⟩

@[simp]
theorem placeVal_zero {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) : placeVal hF P 0 = 0 := by
  rw [placeVal_of_mem hF P P.integers.zero_mem]; exact map_zero (placeEval hF P)

@[simp]
theorem placeVal_one {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) : placeVal hF P 1 = 1 := by
  rw [placeVal_of_mem hF P P.integers.one_mem]; exact map_one (placeEval hF P)

@[simp]
theorem placeVal_algebraMap {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) (c : k) :
    placeVal hF P (algebraMap k F c) = c := by
  rw [placeVal_of_mem hF P (P.algebraMap_mem_integers c)]
  exact (placeEval hF P).commutes c

theorem placeVal_add {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) {a b : F} (ha : a ∈ P.integers)
    (hb : b ∈ P.integers) : placeVal hF P (a + b) = placeVal hF P a + placeVal hF P b := by
  rw [placeVal_of_mem hF P (add_mem ha hb), placeVal_of_mem hF P ha, placeVal_of_mem hF P hb]
  exact map_add (placeEval hF P) ⟨a, ha⟩ ⟨b, hb⟩

theorem placeVal_sub {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) {a b : F} (ha : a ∈ P.integers)
    (hb : b ∈ P.integers) : placeVal hF P (a - b) = placeVal hF P a - placeVal hF P b := by
  rw [placeVal_of_mem hF P (sub_mem ha hb), placeVal_of_mem hF P ha, placeVal_of_mem hF P hb]
  exact map_sub (placeEval hF P) ⟨a, ha⟩ ⟨b, hb⟩

theorem placeVal_mul {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) {a b : F} (ha : a ∈ P.integers)
    (hb : b ∈ P.integers) : placeVal hF P (a * b) = placeVal hF P a * placeVal hF P b := by
  rw [placeVal_of_mem hF P (mul_mem ha hb), placeVal_of_mem hF P ha, placeVal_of_mem hF P hb]
  exact map_mul (placeEval hF P) ⟨a, ha⟩ ⟨b, hb⟩

theorem placeVal_pow {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) {a : F} (ha : a ∈ P.integers) (n : ℕ) :
    placeVal hF P (a ^ n) = placeVal hF P a ^ n := by
  rw [placeVal_of_mem hF P (pow_mem ha n), placeVal_of_mem hF P ha]
  exact map_pow (placeEval hF P) ⟨a, ha⟩ n

theorem placeVal_sum {k F ι : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ∈ P.integers) :
    placeVal hF P (∑ i ∈ s, f i) = ∑ i ∈ s, placeVal hF P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hf_a : f a ∈ P.integers := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, f i ∈ P.integers := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      placeVal_add hF P hf_a (sum_mem hf_t), ih hf_t]

theorem ord_pos_of_placeVal_eq_zero {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) {f : F} (hf : f ∈ P.integers) (hf0 : f ≠ 0)
    (hev : placeVal hF P f = 0) : 0 < P.ord f := by
  rw [placeVal_of_mem hF P hf, placeEval_eq_zero_iff] at hev
  exact (P.valuation_lt_one_iff_ord_pos hf0).mp (P.mem_maximalIdeal_iff_valuation_lt_one.mp hev)

theorem placeVal_eq_zero_of_ord_pos {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (P : Place k F) {f : F} (hf : f ∈ P.integers)
    (hpos : 0 < P.ord f) : placeVal hF P f = 0 := by
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hpos; omega
  rw [placeVal_of_mem hF P hf, placeEval_eq_zero_iff, P.mem_maximalIdeal_iff_valuation_lt_one]
  exact (P.valuation_lt_one_iff_ord_pos hf0).mpr hpos

/-- If `y` is a primitive element of `F / k⟮x⟯`, then `{x, y}` generates `F` over `k`. -/
theorem adjoin_pair_eq_top_of_primitive {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x y : F} (hy : k⟮x⟯⟮y⟯ = ⊤) : IntermediateField.adjoin k ({x, y} : Set F) = ⊤ := by
  rw [eq_top_iff]; intro a _
  let Exy : IntermediateField k F := IntermediateField.adjoin k ({x, y} : Set F)
  have hkx : k⟮x⟯ ≤ Exy :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  let Exy_kx : IntermediateField k⟮x⟯ F :=
    { __ := Exy.toSubfield
      algebraMap_mem' := fun b ↦ hkx b.2 }
  have hle : k⟮x⟯⟮y⟯ ≤ Exy_kx :=
    IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  exact hle (hy ▸ trivial)

/-- Two `k`-algebra homomorphisms `σ, τ : F →ₐ[k] K` agreeing on `{x, y}` with `k⟮x⟯⟮y⟯ = ⊤` are
equal. -/
theorem algHom_eq_of_primitive {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F]
    [Algebra k K] {x y : F} (hy : k⟮x⟯⟮y⟯ = ⊤) {σ τ : F →ₐ[k] K} (hx : σ x = τ x)
    (hy_eq : σ y = τ y) : σ = τ := by
  ext f
  let Eeq : IntermediateField k F :=
    { carrier := {w : F | σ w = τ w}
      add_mem' := fun {a b} ha hb ↦ by
        change σ (a + b) = τ (a + b); rw [map_add, map_add, ha, hb]
      zero_mem' := by change σ 0 = τ 0; simp
      mul_mem' := fun {a b} ha hb ↦ by
        change σ (a * b) = τ (a * b); rw [map_mul, map_mul, ha, hb]
      one_mem' := by change σ 1 = τ 1; simp
      inv_mem' := fun {a} ha ↦ by change σ a⁻¹ = τ a⁻¹; rw [map_inv₀, map_inv₀, ha]
      algebraMap_mem' := fun c ↦ by change σ (algebraMap k F c) = τ (algebraMap k F c); simp }
  have hle : IntermediateField.adjoin k ({x, y} : Set F) ≤ Eeq :=
    IntermediateField.adjoin_le_iff.mpr (by rintro a (rfl | rfl) <;> assumption)
  exact hle (adjoin_pair_eq_top_of_primitive hy ▸ trivial)

/-- Over an algebraically closed constant field `k`, every relative residue degree in an algebraic
extension of function fields is `1`. -/
theorem relativeDegree_eq_one_of_isAlgClosed {k F F' : Type*} [Field k] [IsAlgClosed k]
    [Field F] [Field F'] [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
    [Algebra.IsIntegral F F'] (hF' : IsFunctionField k F') (Q : Place k F') :
    Place.relativeDegree k F Q = 1 := by
  have hdegQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF'
  have _ : FiniteDimensional k Q.ResidueField :=
    .of_finrank_eq_succ (Q.degree_eq_finrank.symm.trans hdegQ)
  have _ : FiniteDimensional k (Q.restrict k F).ResidueField :=
    Module.Finite.of_injective
      (IsScalarTower.toAlgHom k (Q.restrict k F).ResidueField Q.ResidueField).toLinearMap
      (algebraMap (Q.restrict k F).ResidueField Q.ResidueField).injective
  have _ : FiniteDimensional (Q.restrict k F).ResidueField Q.ResidueField :=
    Module.Finite.of_restrictScalars_finite k (Q.restrict k F).ResidueField Q.ResidueField
  have hmul := Module.finrank_mul_finrank k (Q.restrict k F).ResidueField Q.ResidueField
  have h1 : Module.finrank k Q.ResidueField = 1 := Q.degree_eq_finrank.symm.trans hdegQ
  have hpos1 : 0 < Module.finrank k (Q.restrict k F).ResidueField := Module.finrank_pos
  have hpos2 : 0 < Module.finrank (Q.restrict k F).ResidueField Q.ResidueField := Module.finrank_pos
  rw [Place.relativeDegree_def]
  nlinarith

/-! ### 1. Graph Places and Classification of Places on `FractionRing (K ⊗[k] F)` -/

/-- Canonical evaluation `K`-algebra homomorphism `K ⊗[k] F →ₐ[K] K`, `c ⊗ f ↦ c * τ f`,
induced by a `k`-embedding `τ : F →ₐ[k] K`. -/
noncomputable def evalMap {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
    (τ : F →ₐ[k] K) : K ⊗[k] F →ₐ[K] K where
  __ := Algebra.TensorProduct.lift (AlgHom.id k K) τ (fun _ _ ↦ Commute.all _ _)
  commutes' c := by
    change Algebra.TensorProduct.lift (AlgHom.id k K) τ (fun _ _ ↦ Commute.all _ _)
      (c ⊗ₜ[k] 1) = c
    simp

@[simp]
theorem evalMap_tmul {k F K : Type*} [Field k] [Field F] [Field K] [Algebra k F] [Algebra k K]
    (τ : F →ₐ[k] K) (c : K) (f : F) : evalMap τ (c ⊗ₜ[k] f) = c * τ f := by
  change Algebra.TensorProduct.lift (AlgHom.id k K) τ (fun _ _ ↦ Commute.all _ _)
    (c ⊗ₜ[k] f) = c * τ f
  simp

/-- A place `q'` of `RatFunc K` where `X - a` has positive order equals
`Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)`. -/
theorem place_ratFunc_eq_adic_X_sub_C_of_ord_pos {K : Type*} [Field K] (q' : Place K (RatFunc K))
    (a : K) (hpos : 0 < q'.ord (RatFunc.X - algebraMap K (RatFunc K) a)) :
    q' = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := by
  set q := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
  have hX_int : (RatFunc.X : RatFunc K) ∈ q'.integers := by
    have h1 := q'.mem_integers_iff_ord_nonneg.mpr hpos.le
    rw [← sub_add_cancel (RatFunc.X : RatFunc K) (algebraMap K (RatFunc K) a)]
    exact add_mem h1 (q'.algebraMap_mem_integers a)
  have hpoly_int := q'.algebraMap_polynomial_mem_integers hX_int (by simp)
  have hp_pos : 0 < q'.ord
      (algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C a)) := by
    simpa [map_sub, RatFunc.algebraMap_X, Polynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)] using hpos
  have _hlt := (q'.valuation_lt_one_iff_ord_pos
    (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a))).mpr hp_pos
  have hle : q.integers ≤ q'.integers := by
    intro r hr
    rw [← RatFunc.num_div_denom r, div_eq_mul_inv]
    refine mul_mem (hpoly_int r.num) ?_
    rw [Place.mem_integers_iff_ord_nonneg, Place.ord_inv]
    have hd_ord : q'.ord (algebraMap (Polynomial K) (RatFunc K) r.denom) = 0 := by
      have hnn := q'.mem_integers_iff_ord_nonneg.mp (hpoly_int r.denom)
      by_contra hne0
      have hd_pos : 0 < q'.ord (algebraMap (Polynomial K) (RatFunc K) r.denom) := by omega
      have hdvd : Polynomial.X - Polynomial.C a ∣ r.denom := by
        by_contra hndvd
        obtain ⟨u, v, huv⟩ := (Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hndvd
        have h1 := congrArg (algebraMap (Polynomial K) (RatFunc K)) huv
        rw [map_add, map_mul, map_mul, map_one] at h1
        have hlt_a : q'.valuation (algebraMap (Polynomial K) (RatFunc K) u *
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C a)) < 1 := by
          rcases eq_or_ne u 0 with rfl | hu0
          · simp
          · refine (q'.valuation_lt_one_iff_ord_pos (mul_ne_zero (RatFunc.algebraMap_ne_zero hu0)
              (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a)))).mpr ?_
            rw [q'.ord_mul (RatFunc.algebraMap_ne_zero hu0)
              (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero a))]
            have hu_nn := q'.mem_integers_iff_ord_nonneg.mp (hpoly_int u)
            omega
        have hlt_b : q'.valuation (algebraMap (Polynomial K) (RatFunc K) v *
            algebraMap (Polynomial K) (RatFunc K) r.denom) < 1 := by
          rcases eq_or_ne v 0 with rfl | hv0
          · simp
          · refine (q'.valuation_lt_one_iff_ord_pos (mul_ne_zero (RatFunc.algebraMap_ne_zero hv0)
              (RatFunc.algebraMap_ne_zero r.denom_ne_zero))).mpr ?_
            rw [q'.ord_mul (RatFunc.algebraMap_ne_zero hv0)
              (RatFunc.algebraMap_ne_zero r.denom_ne_zero)]
            have hv_nn := q'.mem_integers_iff_ord_nonneg.mp (hpoly_int v)
            omega
        have hlt1 := lt_of_le_of_lt (q'.valuation.map_add _ _) (max_lt hlt_a hlt_b)
        rw [h1, map_one] at hlt1
        exact lt_irrefl _ hlt1
      have hnum_not : ¬ Polynomial.X - Polynomial.C a ∣ r.num := fun hnd ↦
        (Polynomial.irreducible_X_sub_C a).not_isUnit
          (r.isCoprime_num_denom.isUnit_of_dvd' hnd hdvd)
      have hnum0 : r.num ≠ 0 := fun h0 ↦ hnum_not (h0 ▸ dvd_zero _)
      have hnum_ord : q.ord (algebraMap (Polynomial K) (RatFunc K) r.num) = 0 := by
        have hnn := q.mem_integers_iff_ord_nonneg.mp (q.algebraMap_polynomial_mem_integers
          (Place.X_mem_integers_adicOfIrreducible _) (by simp) r.num)
        by_contra hne1
        have hlt_q := (q.valuation_lt_one_iff_ord_pos
          (RatFunc.algebraMap_ne_zero hnum0)).mpr (by omega)
        rw [Place.valuation_adicOfIrreducible] at hlt_q
        have hmemP := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible _) r.num).mp hlt_q
        rw [IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal,
          Ideal.mem_span_singleton] at hmemP
        exact hnum_not hmemP
      have hden_pos_q : 0 < q.ord (algebraMap (Polynomial K) (RatFunc K) r.denom) := by
        obtain ⟨s, hs⟩ := hdvd
        have hs0 : s ≠ 0 := fun h0 ↦ r.denom_ne_zero (by rw [hs, h0, mul_zero])
        rw [hs, map_mul, q.ord_mul (RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero _))
          (RatFunc.algebraMap_ne_zero hs0),
          (Place.isUniformizer_iff_ord_eq_one q).mp (Place.isUniformizer_adicOfIrreducible _)]
        have hs_nn := q.mem_integers_iff_ord_nonneg.mp (q.algebraMap_polynomial_mem_integers
          (Place.X_mem_integers_adicOfIrreducible _) (by simp) s)
        omega
      have hr_nn := q.mem_integers_iff_ord_nonneg.mp hr
      rw [← RatFunc.num_div_denom r, q.ord_div (RatFunc.algebraMap_ne_zero hnum0)
        (RatFunc.algebraMap_ne_zero r.denom_ne_zero), hnum_ord] at hr_nn
      omega
    omega
  exact (Place.eq_of_integers_le hle).symm

private theorem eval_ratFunc_adic_X_sub_C {k F K : Type*} [Field k] [Field F] [Field K]
    [IsAlgClosed K] [Algebra k F] [Algebra k K] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [Algebra (RatFunc k) (RatFunc K)]
    [IsScalarTower k (RatFunc k) (RatFunc K)] {x : F}
    (hx_map : algebraMap (RatFunc k) F RatFunc.X = x)
    (hXK_map : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (τ : F →ₐ[k] K) (hτx : Transcendental k (τ x)) :
    let q := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (τ x))
    ∀ r : RatFunc k,
      algebraMap (RatFunc k) (RatFunc K) r ∈ q.integers ∧
      placeVal (IsFunctionField.ratFunc K) q (algebraMap (RatFunc k) (RatFunc K) r) =
        τ (algebraMap (RatFunc k) F r) := by
  intro q
  have hX_mem : (RatFunc.X : RatFunc K) ∈ q.integers :=
    Place.X_mem_integers_adicOfIrreducible (Polynomial.irreducible_X_sub_C (τ x))
  have hX_eval : placeVal (IsFunctionField.ratFunc K) q (RatFunc.X : RatFunc K) = τ x := by
    have hord : q.ord (RatFunc.X - algebraMap K (RatFunc K) (τ x)) = 1 := by
      have h1 : RatFunc.X - algebraMap K (RatFunc K) (τ x) =
          algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (τ x)) := by
        rw [map_sub, RatFunc.algebraMap_X, Polynomial.C_eq_algebraMap,
          ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
      rw [h1]
      exact (Place.isUniformizer_iff_ord_eq_one q).mp
        (Place.isUniformizer_adicOfIrreducible (Polynomial.irreducible_X_sub_C (τ x)))
    have hsub0 : placeVal (IsFunctionField.ratFunc K) q
        (RatFunc.X - algebraMap K (RatFunc K) (τ x)) = 0 :=
      placeVal_eq_zero_of_ord_pos (IsFunctionField.ratFunc K) q
        (sub_mem hX_mem (q.algebraMap_mem_integers (τ x))) (by omega)
    rw [placeVal_sub _ q hX_mem (q.algebraMap_mem_integers (τ x)), placeVal_algebraMap] at hsub0
    exact sub_eq_zero.mp hsub0
  have hpoly (s : Polynomial k) :
      algebraMap (RatFunc k) (RatFunc K) (algebraMap (Polynomial k) (RatFunc k) s) ∈ q.integers ∧
      placeVal (IsFunctionField.ratFunc K) q
        (algebraMap (RatFunc k) (RatFunc K) (algebraMap (Polynomial k) (RatFunc k) s)) =
        τ (algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) s)) := by
    induction s using Polynomial.induction_on' with
    | add s₁ s₂ h₁ h₂ =>
      refine ⟨by rw [map_add, map_add]; exact add_mem h₁.1 h₂.1, ?_⟩
      rw [map_add, map_add, map_add, map_add, placeVal_add _ q h₁.1 h₂.1, h₁.2, h₂.2]
    | monomial n c =>
      have hlhs : algebraMap (RatFunc k) (RatFunc K)
          (algebraMap (Polynomial k) (RatFunc k) (Polynomial.monomial n c)) =
          algebraMap K (RatFunc K) (algebraMap k K c) * (RatFunc.X : RatFunc K) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
          RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc K),
          IsScalarTower.algebraMap_apply k K (RatFunc K), hXK_map]
      have hrhs : τ (algebraMap (RatFunc k) F
          (algebraMap (Polynomial k) (RatFunc k) (Polynomial.monomial n c))) =
          algebraMap k K c * (τ x) ^ n := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
          RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply k (RatFunc k) F, hx_map,
          map_mul, map_pow, τ.commutes]
      rw [hlhs, hrhs]
      refine ⟨mul_mem (q.algebraMap_mem_integers _) (pow_mem hX_mem n), ?_⟩
      rw [placeVal_mul _ q (q.algebraMap_mem_integers _) (pow_mem hX_mem n),
        placeVal_algebraMap, placeVal_pow _ q hX_mem n, hX_eval]
  intro r
  have hr_eq : r = algebraMap (Polynomial k) (RatFunc k) r.num /
      algebraMap (Polynomial k) (RatFunc k) r.denom := (RatFunc.num_div_denom r).symm
  have hden_ne : τ (algebraMap (RatFunc k) F
      (algebraMap (Polynomial k) (RatFunc k) r.denom)) ≠ 0 := by
    have h1 : algebraMap (RatFunc k) F (algebraMap (Polynomial k) (RatFunc k) r.denom) =
        Polynomial.aeval x r.denom := by
      induction r.denom using Polynomial.induction_on' with
      | add s₁ s₂ h₁ h₂ => rw [map_add, map_add, Polynomial.aeval_add, h₁, h₂]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.aeval_mul, Polynomial.aeval_C,
          Polynomial.aeval_X_pow, map_mul, map_pow, map_mul, map_pow,
          Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
          RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply k (RatFunc k) F, hx_map]
    rw [h1, ← Polynomial.aeval_algHom_apply]
    exact fun h0 ↦ hτx ⟨r.denom, r.denom_ne_zero, h0⟩
  have hden_ord : q.ord (algebraMap (RatFunc k) (RatFunc K)
      (algebraMap (Polynomial k) (RatFunc k) r.denom)) = 0 := by
    have hnn := q.mem_integers_iff_ord_nonneg.mp (hpoly r.denom).1
    by_contra hne
    have h0 := placeVal_eq_zero_of_ord_pos (IsFunctionField.ratFunc K) q (hpoly r.denom).1
      (by omega)
    rw [(hpoly r.denom).2] at h0
    exact hden_ne h0
  have hinv_mem : (algebraMap (RatFunc k) (RatFunc K)
      (algebraMap (Polynomial k) (RatFunc k) r.denom))⁻¹ ∈ q.integers := by
    rw [q.mem_integers_iff_ord_nonneg, q.ord_inv, hden_ord]; simp
  have hmem : algebraMap (RatFunc k) (RatFunc K) r ∈ q.integers := by
    rw [hr_eq, map_div₀, div_eq_mul_inv]
    exact mul_mem (hpoly r.num).1 hinv_mem
  refine ⟨hmem, ?_⟩
  have hmul : algebraMap (RatFunc k) (RatFunc K) r *
      algebraMap (RatFunc k) (RatFunc K) (algebraMap (Polynomial k) (RatFunc k) r.denom) =
      algebraMap (RatFunc k) (RatFunc K) (algebraMap (Polynomial k) (RatFunc k) r.num) := by
    rw [← map_mul]; congr 1
    conv_lhs => arg 1; rw [hr_eq]
    exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero r.denom_ne_zero)
  have hev := congrArg (placeVal (IsFunctionField.ratFunc K) q) hmul
  rw [placeVal_mul _ q hmem (hpoly r.denom).1, (hpoly r.denom).2, (hpoly r.num).2] at hev
  apply mul_right_cancel₀ hden_ne
  rw [hev, ← map_mul, ← map_mul]; congr 2
  conv_rhs => arg 1; rw [hr_eq]
  exact (div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).symm

private theorem exists_place_above_adic_eval_eq {k F K : Type*} [Field k]
    [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    [Algebra (RatFunc k) F]
    [Algebra (RatFunc K) (FractionRing (K ⊗[k] F))]
    [IsScalarTower K (RatFunc K) (FractionRing (K ⊗[k] F))]
    [FiniteDimensional (RatFunc K) (FractionRing (K ⊗[k] F))]
    [Algebra (RatFunc k) (RatFunc K)]
    [Algebra (RatFunc k) (FractionRing (K ⊗[k] F))]
    [IsScalarTower (RatFunc k) F (FractionRing (K ⊗[k] F))]
    [IsScalarTower (RatFunc k) (RatFunc K) (FractionRing (K ⊗[k] F))]
    [Algebra (RatFunc k) K]
    (pbF : PowerBasis (RatFunc k) F)
    (pbK : PowerBasis (RatFunc K) (FractionRing (K ⊗[k] F)))
    (hpb_gen : pbK.gen = algebraMap F (FractionRing (K ⊗[k] F)) pbF.gen)
    (hpb_dim : pbK.dim = pbF.dim)
    (q : Place K (RatFunc K))
    (hq_rk : ∀ r : RatFunc k, algebraMap (RatFunc k) (RatFunc K) r ∈ q.integers ∧
      placeVal (IsFunctionField.ratFunc K) q (algebraMap (RatFunc k) (RatFunc K) r) =
        algebraMap (RatFunc k) K r)
    (hint_F : ∀ (f : F) (Q : Place K (FractionRing (K ⊗[k] F))),
      Q.restrict K (RatFunc K) = q → tensorRightMap k K F f ∈ Q.integers)
    (σ : F →ₐ[RatFunc k] K) :
    ∃ Q : Place K (FractionRing (K ⊗[k] F)), Q.restrict K (RatFunc K) = q ∧
      placeVal hFK Q (tensorRightMap k K F pbF.gen) = σ pbF.gen := by
  classical
  let F_K := FractionRing (K ⊗[k] F)
  have hright_eq : ∀ f : F, algebraMap F F_K f = tensorRightMap k K F f := fun f ↦ by
    rw [tensorRightMap_apply]
    exact IsScalarTower.algebraMap_apply F (K ⊗[k] F) F_K f
  by_cases hgen0 : algebraMap K F_K (σ pbF.gen) - pbK.gen = 0
  · obtain ⟨Q, hQ⟩ := Place.restrict_surjective (k := K) (F := RatFunc K) hFK q
    refine ⟨Q, hQ, ?_⟩
    rw [← hright_eq, ← hpb_gen, ← sub_eq_zero.mp hgen0, placeVal_algebraMap]
  · have hminK : minpoly (RatFunc K) pbK.gen =
        (minpoly (RatFunc k) pbF.gen).map (algebraMap (RatFunc k) (RatFunc K)) := by
      have hmon : ((minpoly (RatFunc k) pbF.gen).map
          (algebraMap (RatFunc k) (RatFunc K))).Monic :=
        (minpoly.monic pbF.isIntegral_gen).map _
      have haev : Polynomial.aeval pbK.gen
          ((minpoly (RatFunc k) pbF.gen).map (algebraMap (RatFunc k) (RatFunc K))) = 0 := by
        rw [Polynomial.aeval_map_algebraMap, hpb_gen]
        have h1 : Polynomial.aeval (algebraMap F F_K pbF.gen) (minpoly (RatFunc k) pbF.gen) =
            algebraMap F F_K (Polynomial.aeval pbF.gen (minpoly (RatFunc k) pbF.gen)) := by simp
        rw [h1, minpoly.aeval, map_zero]
      obtain ⟨r, hr⟩ := minpoly.dvd (RatFunc K) pbK.gen haev
      have hdeg : (minpoly (RatFunc K) pbK.gen).natDegree =
          ((minpoly (RatFunc k) pbF.gen).map (algebraMap (RatFunc k) (RatFunc K))).natDegree := by
        rw [pbK.natDegree_minpoly, hpb_dim, ← pbF.natDegree_minpoly,
          (minpoly.monic pbF.isIntegral_gen).natDegree_map]
      have hr0 : r ≠ 0 := fun h0 ↦ hmon.ne_zero (by rw [hr, h0, mul_zero])
      have hdeg_r : r.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hr
        rw [Polynomial.natDegree_mul (minpoly.monic pbK.isIntegral_gen).ne_zero hr0] at h1; omega
      have hlc : r.leadingCoeff = 1 := by
        have h1 := congrArg Polynomial.leadingCoeff hr
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul,
          (minpoly.monic pbK.isIntegral_gen).leadingCoeff, one_mul] at h1
        exact h1.symm
      have hr1 : r = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_r]
        have : r.coeff 0 = 1 := by rwa [Polynomial.leadingCoeff, hdeg_r] at hlc
        rw [this, map_one]
      rw [hr, hr1, mul_one]
    let u : F_Kˣ := Units.mk0 (algebraMap K F_K (σ pbF.gen) - pbK.gen) hgen0
    have hnorm_eq : Algebra.norm (RatFunc K) (u : F_K) =
        ((minpoly (RatFunc k) pbF.gen).map (algebraMap (RatFunc k) (RatFunc K))).eval
          (algebraMap K (RatFunc K) (σ pbF.gen)) := by
      rw [← hminK, ← charpoly_leftMulMatrix pbK, Matrix.eval_charpoly,
        Algebra.norm_eq_matrix_det pbK.basis]
      congr 1
      simp only [u, Units.val_mk0, map_sub]
      have hsc : Algebra.leftMulMatrix pbK.basis (algebraMap K F_K (σ pbF.gen)) =
          Matrix.scalar (Fin pbK.dim) (algebraMap K (RatFunc K) (σ pbF.gen)) := by
        rw [IsScalarTower.algebraMap_apply K (RatFunc K) F_K]
        ext i j
        simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Matrix.scalar_apply,
          Matrix.diagonal_apply]
        change (pbK.basis.repr (algebraMap (RatFunc K) F_K
          (algebraMap K (RatFunc K) (σ pbF.gen)) * pbK.basis j)) i = _
        rw [← Algebra.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
        by_cases hij : j = i
        · subst hij; simp
        · have hji : i ≠ j := Ne.symm hij; simp [hij, hji]
      rw [hsc]
    have hnorm_mem : Algebra.norm (RatFunc K) (u : F_K) ∈ q.integers := by
      rw [hnorm_eq, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact sum_mem fun i _ ↦ mul_mem (hq_rk _).1 (pow_mem (q.algebraMap_mem_integers _) i)
    have hnorm_ev : placeVal (IsFunctionField.ratFunc K) q (Algebra.norm (RatFunc K) (u : F_K)) =
        0 := by
      rw [hnorm_eq, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      rw [placeVal_sum (IsFunctionField.ratFunc K) q (Finset.range _) _
        (fun i _ ↦ mul_mem (hq_rk _).1 (pow_mem (q.algebraMap_mem_integers _) i))]
      have hrew : ∑ i ∈ Finset.range ((minpoly (RatFunc k) pbF.gen).natDegree + 1),
          placeVal (IsFunctionField.ratFunc K) q
            (algebraMap (RatFunc k) (RatFunc K) ((minpoly (RatFunc k) pbF.gen).coeff i) *
              algebraMap K (RatFunc K) (σ pbF.gen) ^ i) =
          σ (Polynomial.aeval pbF.gen (minpoly (RatFunc k) pbF.gen)) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [placeVal_mul _ q (hq_rk _).1 (pow_mem (q.algebraMap_mem_integers _) i),
          (hq_rk _).2, placeVal_pow _ q (q.algebraMap_mem_integers _) i, placeVal_algebraMap,
          map_mul, map_pow, σ.commutes]
      rw [hrew, minpoly.aeval, map_zero]
    have hord_pos : 0 < q.ord (Algebra.norm (RatFunc K) (u : F_K)) :=
      ord_pos_of_placeVal_eq_zero (IsFunctionField.ratFunc K) q hnorm_mem
        (Algebra.norm_ne_zero_iff.mpr u.ne_zero) hnorm_ev
    rw [Place.ord_norm (RatFunc K) (IsFunctionField.ratFunc K) q u] at hord_pos
    let S_Q := (Place.finite_setOf_restrict_eq (k' := K) (F' := F_K) K (RatFunc K) q).toFinset
    have hex : ∃ Q ∈ S_Q, 0 < Q.ord (u : F_K) := by
      by_contra hall; push Not at hall
      have hle : ∑ Q ∈ S_Q, (Place.relativeDegree K (RatFunc K) Q : ℤ) * Q.ord (u : F_K) ≤ 0 :=
        Finset.sum_nonpos fun Q hQ ↦
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hall Q hQ)
      exact not_lt_of_ge hle hord_pos
    obtain ⟨Q, hQ_mem, hQ_pos⟩ := hex
    have hQ : Q.restrict K (RatFunc K) = q := (Set.Finite.mem_toFinset _).mp hQ_mem
    refine ⟨Q, hQ, ?_⟩
    have hu_mem : (u : F_K) ∈ Q.integers :=
      sub_mem (Q.algebraMap_mem_integers _) (by rw [hpb_gen, hright_eq]; exact hint_F _ Q hQ)
    have h0 := placeVal_eq_zero_of_ord_pos hFK Q hu_mem hQ_pos
    dsimp only [u, Units.val_mk0] at h0
    rw [hpb_gen, hright_eq, placeVal_sub hFK Q (Q.algebraMap_mem_integers _) (hint_F _ Q hQ),
      placeVal_algebraMap] at h0
    exact (sub_eq_zero.mp h0).symm

private theorem exists_graphPlace_and_ord_eq_one_aux {k F K : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F]
    [Field K] [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
    [Algebra (RatFunc K) (FractionRing (K ⊗[k] F))]
    [IsScalarTower K (RatFunc K) (FractionRing (K ⊗[k] F))]
    [FiniteDimensional (RatFunc K) (FractionRing (K ⊗[k] F))]
    [Algebra (RatFunc k) (RatFunc K)] [IsScalarTower k (RatFunc k) (RatFunc K)]
    [Algebra (RatFunc k) (FractionRing (K ⊗[k] F))]
    [IsScalarTower (RatFunc k) F (FractionRing (K ⊗[k] F))]
    [IsScalarTower (RatFunc k) (RatFunc K) (FractionRing (K ⊗[k] F))]
    {x : F} (hx_map : algebraMap (RatFunc k) F RatFunc.X = x)
    (hxK_map : algebraMap (RatFunc K) (FractionRing (K ⊗[k] F)) RatFunc.X =
      algebraMap F (FractionRing (K ⊗[k] F)) x)
    (hXK_map : algebraMap (RatFunc k) (RatFunc K) RatFunc.X = RatFunc.X)
    (hfin : Module.finrank (RatFunc K) (FractionRing (K ⊗[k] F)) = Module.finrank (RatFunc k) F)
    (pbF : PowerBasis (RatFunc k) F)
    (pbK : PowerBasis (RatFunc K) (FractionRing (K ⊗[k] F)))
    (hpb_gen : pbK.gen = algebraMap F (FractionRing (K ⊗[k] F)) pbF.gen)
    (hpb_dim : pbK.dim = pbF.dim)
    (τ : F →ₐ[k] K) (hτx : Transcendental k (τ x)) :
    ∃ Q : Place K (FractionRing (K ⊗[k] F)),
      (∀ f : F, tensorRightMap k K F f ∈ Q.integers ∧
        placeVal hFK Q (tensorRightMap k K F f) = τ f) ∧
      Q.ord (tensorRightMap k K F x - algebraMap K (FractionRing (K ⊗[k] F)) (τ x)) = 1 ∧
      ∀ Q' : Place K (FractionRing (K ⊗[k] F)),
        (∀ f : F, tensorRightMap k K F f ∈ Q'.integers ∧
          placeVal hFK Q' (tensorRightMap k K F f) = τ f) → Q' = Q := by
  classical
  let F_K := FractionRing (K ⊗[k] F)
  have hright_eq : ∀ f : F, algebraMap F F_K f = tensorRightMap k K F f := fun f ↦ by
    rw [tensorRightMap_apply]
    exact IsScalarTower.algebraMap_apply F (K ⊗[k] F) F_K f
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero (RatFunc k) :=
    charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have _ : Algebra.IsSeparable (RatFunc k) F := inferInstance
  set q := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C (τ x))
  have hq_unif : q.ord (RatFunc.X - algebraMap K (RatFunc K) (τ x)) = 1 := by
    have h1 : RatFunc.X - algebraMap K (RatFunc K) (τ x) =
        algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (τ x)) := by
      rw [map_sub, RatFunc.algebraMap_X, Polynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
    rw [h1]
    exact (Place.isUniformizer_iff_ord_eq_one q).mp
      (Place.isUniformizer_adicOfIrreducible (Polynomial.irreducible_X_sub_C (τ x)))
  have hq_rk := eval_ratFunc_adic_X_sub_C hx_map hXK_map τ hτx
  have hint_F (f : F) : ∀ Q : Place K F_K, Q.restrict K (RatFunc K) = q →
      tensorRightMap k K F f ∈ Q.integers := by
    intro Q hQ
    rw [← hright_eq f]
    have hRk_int : ∀ r : RatFunc k, algebraMap (RatFunc k) F_K r ∈ Q.integers := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc K) F_K,
        ← Place.mem_integers_restrict_iff K (RatFunc K) Q, hQ]
      exact (hq_rk r).1
    exact Q.mem_integers_of_isIntegral (R := RatFunc k) hRk_int
      ((Algebra.IsIntegral.isIntegral (R := RatFunc k) f).map
        (IsScalarTower.toAlgHom (RatFunc k) F F_K))
  let φ_τ : RatFunc k →ₐ[k] K := τ.comp (IsScalarTower.toAlgHom k (RatFunc k) F)
  let _ : Algebra (RatFunc k) K := φ_τ.toRingHom.toAlgebra
  have hτ_alg : ∀ r : RatFunc k, algebraMap (RatFunc k) K r = τ (algebraMap (RatFunc k) F r) :=
    fun _ ↦ rfl
  let S_Q : Finset (Place K F_K) :=
    (Place.finite_setOf_restrict_eq (k' := K) (F' := F_K) K (RatFunc K) q).toFinset
  have hSQ_mem : ∀ Q : Place K F_K, Q ∈ S_Q ↔ Q.restrict K (RatFunc K) = q := fun Q ↦
    Set.Finite.mem_toFinset _
  let σOfQ (Q : Place K F_K) (hQ : Q.restrict K (RatFunc K) = q) : F →ₐ[RatFunc k] K :=
    { toFun := fun f ↦ placeVal hFK Q (tensorRightMap k K F f)
      map_one' := by rw [map_one, placeVal_one]
      map_mul' := fun f g ↦ by
        rw [map_mul, placeVal_mul hFK Q (hint_F f Q hQ) (hint_F g Q hQ)]
      map_zero' := by rw [map_zero, placeVal_zero]
      map_add' := fun f g ↦ by
        rw [map_add, placeVal_add hFK Q (hint_F f Q hQ) (hint_F g Q hQ)]
      commutes' := fun r ↦ by
        rw [← hright_eq, ← IsScalarTower.algebraMap_apply (RatFunc k) F F_K,
          IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc K) F_K]
        have hres : placeVal hFK Q
            (algebraMap (RatFunc K) F_K (algebraMap (RatFunc k) (RatFunc K) r)) =
            placeVal (IsFunctionField.ratFunc K) q (algebraMap (RatFunc k) (RatFunc K) r) := by
          have hr_int := (hq_rk r).1
          have hmemQ : algebraMap (RatFunc K) F_K (algebraMap (RatFunc k) (RatFunc K) r) ∈
              Q.integers := by
            rwa [← Place.mem_integers_restrict_iff K (RatFunc K) Q, hQ]
          set c := placeVal (IsFunctionField.ratFunc K) q (algebraMap (RatFunc k) (RatFunc K) r)
          have hq0 : placeVal (IsFunctionField.ratFunc K) q
              (algebraMap (RatFunc k) (RatFunc K) r - algebraMap K (RatFunc K) c) = 0 := by
            rw [placeVal_sub _ q hr_int (q.algebraMap_mem_integers c), placeVal_algebraMap,
              sub_self]
          have hsub_eq : algebraMap (RatFunc K) F_K (algebraMap (RatFunc k) (RatFunc K) r) -
              algebraMap K F_K c = algebraMap (RatFunc K) F_K
                (algebraMap (RatFunc k) (RatFunc K) r - algebraMap K (RatFunc K) c) := by
            rw [map_sub, ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K]
          have hQ0 : placeVal hFK Q (algebraMap (RatFunc K) F_K
              (algebraMap (RatFunc k) (RatFunc K) r) - algebraMap K F_K c) = 0 := by
            by_cases hz : algebraMap (RatFunc k) (RatFunc K) r - algebraMap K (RatFunc K) c = 0
            · rw [hsub_eq, hz, map_zero, placeVal_zero]
            · have hpos_q : 0 < q.ord (algebraMap (RatFunc k) (RatFunc K) r -
                  algebraMap K (RatFunc K) c) :=
                ord_pos_of_placeVal_eq_zero (IsFunctionField.ratFunc K) q
                  (sub_mem hr_int (q.algebraMap_mem_integers c)) hz hq0
              have hpos_Q : 0 < Q.ord (algebraMap (RatFunc K) F_K
                  (algebraMap (RatFunc k) (RatFunc K) r) - algebraMap K F_K c) := by
                rw [hsub_eq, Place.ord_algebraMap_restrict K (RatFunc K) Q, hQ]
                exact mul_pos (Nat.cast_pos.mpr (Place.ramificationIdx_pos _ Q)) hpos_q
              exact placeVal_eq_zero_of_ord_pos hFK Q
                (sub_mem hmemQ (Q.algebraMap_mem_integers c)) hpos_Q
          rw [placeVal_sub hFK Q hmemQ (Q.algebraMap_mem_integers c), placeVal_algebraMap] at hQ0
          exact sub_eq_zero.mp hQ0
        rw [hres, (hq_rk r).2, hτ_alg] }
  have hsurj : ∀ σ : F →ₐ[RatFunc k] K, ∃ Q : Place K F_K,
      ∃ hQ : Q.restrict K (RatFunc K) = q, σOfQ Q hQ = σ := fun σ ↦ by
    obtain ⟨Q, hQ, hgen⟩ := exists_place_above_adic_eval_eq hFK pbF pbK hpb_gen hpb_dim q hq_rk
      hint_F σ
    exact ⟨Q, hQ, pbF.algHom_ext hgen⟩
  have hfund := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    K (RatFunc K) (IsFunctionField.ratFunc K) q hSQ_mem
  have hsum_e : ∑ Q ∈ S_Q, Place.ramificationIdx (RatFunc K) Q = Module.finrank (RatFunc k) F := by
    rw [← hfin, ← hfund]
    exact Finset.sum_congr rfl fun Q _ ↦ by
      rw [relativeDegree_eq_one_of_isAlgClosed hFK Q, mul_one]
  have hcard_hom : Fintype.card (F →ₐ[RatFunc k] K) = Module.finrank (RatFunc k) F :=
    AlgHom.card (RatFunc k) F K
  have hcard_le : Fintype.card (F →ₐ[RatFunc k] K) ≤ S_Q.card := by
    let f_Q : {Q // Q ∈ S_Q} → (F →ₐ[RatFunc k] K) := fun Q ↦ σOfQ Q.1 ((hSQ_mem Q.1).mp Q.2)
    have hf_surj : Function.Surjective f_Q := fun σ ↦ by
      obtain ⟨Q, hQ, hσ⟩ := hsurj σ
      exact ⟨⟨Q, (hSQ_mem Q).mpr hQ⟩, hσ⟩
    simpa [Fintype.card_coe] using Fintype.card_le_of_surjective f_Q hf_surj
  have hcard_ge : S_Q.card ≤ ∑ Q ∈ S_Q, Place.ramificationIdx (RatFunc K) Q := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun Q _ ↦ Place.ramificationIdx_pos (RatFunc K) Q
  have hcard_eq : S_Q.card = Fintype.card (F →ₐ[RatFunc k] K) := by omega
  have he_eq_one : ∀ Q ∈ S_Q, Place.ramificationIdx (RatFunc K) Q = 1 := by
    intro Q hQ
    by_contra hne
    have hge2 : 2 ≤ Place.ramificationIdx (RatFunc K) Q := by
      have := Place.ramificationIdx_pos (RatFunc K) Q; omega
    have hlt : S_Q.card < ∑ Q' ∈ S_Q, Place.ramificationIdx (RatFunc K) Q' := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_lt_sum (fun Q' _ ↦ Place.ramificationIdx_pos (RatFunc K) Q') ⟨Q, hQ, hge2⟩
    omega
  let f_Q : {Q // Q ∈ S_Q} → (F →ₐ[RatFunc k] K) := fun Q ↦ σOfQ Q.1 ((hSQ_mem Q.1).mp Q.2)
  have hf_bij : Function.Bijective f_Q :=
    (Fintype.bijective_iff_surjective_and_card f_Q).mpr
      ⟨fun σ ↦ by obtain ⟨Q, hQ, hσ⟩ := hsurj σ; exact ⟨⟨Q, (hSQ_mem Q).mpr hQ⟩, hσ⟩,
       by simpa [Fintype.card_coe] using hcard_eq⟩
  let τ_rk : F →ₐ[RatFunc k] K := { __ := τ, commutes' := fun _ ↦ rfl }
  obtain ⟨⟨Q, hQ_mem⟩, hQ_eq⟩ := hf_bij.2 τ_rk
  have hQ := (hSQ_mem Q).mp hQ_mem
  refine ⟨Q, fun f ↦ ⟨hint_F f Q hQ, congrArg (fun g : F →ₐ[RatFunc k] K ↦ g f) hQ_eq⟩, ?_, ?_⟩
  · have hsub : tensorRightMap k K F x - algebraMap K F_K (τ x) =
        algebraMap (RatFunc K) F_K (RatFunc.X - algebraMap K (RatFunc K) (τ x)) := by
      rw [map_sub, hxK_map, hright_eq, ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K]
    rw [hsub, Place.ord_algebraMap_restrict K (RatFunc K) Q, hQ,
      he_eq_one Q hQ_mem, hq_unif, Nat.cast_one, one_mul]
  · intro Q' hQ'
    have hQ'_res : Q'.restrict K (RatFunc K) = q := by
      have hsub_mem : tensorRightMap k K F x - algebraMap K F_K (τ x) ∈ Q'.integers :=
        sub_mem (hQ' x).1 (Q'.algebraMap_mem_integers (τ x))
      have hsub_ev : placeVal hFK Q' (tensorRightMap k K F x - algebraMap K F_K (τ x)) = 0 := by
        rw [placeVal_sub hFK Q' (hQ' x).1 (Q'.algebraMap_mem_integers _), (hQ' x).2,
          placeVal_algebraMap, sub_self]
      have hsub_ne : tensorRightMap k K F x - algebraMap K F_K (τ x) ≠ 0 := by
        intro h0
        have hsub_eq : tensorRightMap k K F x - algebraMap K F_K (τ x) =
            algebraMap (RatFunc K) F_K (RatFunc.X - algebraMap K (RatFunc K) (τ x)) := by
          rw [map_sub, hxK_map, hright_eq, ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K]
        have h1 : algebraMap (RatFunc K) F_K (RatFunc.X - algebraMap K (RatFunc K) (τ x)) = 0 :=
          hsub_eq.symm.trans h0
        have h2 : RatFunc.X - algebraMap K (RatFunc K) (τ x) = 0 :=
          (RingHom.injective (algebraMap (RatFunc K) F_K)) (h1.trans (map_zero _).symm)
        have h3 :
            algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C (τ x)) = 0 := by
          rw [map_sub, RatFunc.algebraMap_X, Polynomial.C_eq_algebraMap,
            ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
          exact h2
        exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero (τ x)) h3
      have hsub_pos : 0 < Q'.ord (tensorRightMap k K F x - algebraMap K F_K (τ x)) :=
        ord_pos_of_placeVal_eq_zero hFK Q' hsub_mem hsub_ne hsub_ev
      have hq'_ord : 0 < (Q'.restrict K (RatFunc K)).ord
          (RatFunc.X - algebraMap K (RatFunc K) (τ x)) := by
        have hsub : tensorRightMap k K F x - algebraMap K F_K (τ x) =
            algebraMap (RatFunc K) F_K (RatFunc.X - algebraMap K (RatFunc K) (τ x)) := by
          rw [map_sub, hxK_map, hright_eq, ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K]
        rw [hsub, Place.ord_algebraMap_restrict K (RatFunc K) Q'] at hsub_pos
        have _he_pos : (0 : ℤ) < Place.ramificationIdx (RatFunc K) Q' :=
          Nat.cast_pos.mpr (Place.ramificationIdx_pos (RatFunc K) Q')
        nlinarith
      exact place_ratFunc_eq_adic_X_sub_C_of_ord_pos (Q'.restrict K (RatFunc K)) (τ x) hq'_ord
    have hQ'_mem : Q' ∈ S_Q := (hSQ_mem Q').mpr hQ'_res
    have hfeq : f_Q ⟨Q', hQ'_mem⟩ = f_Q ⟨Q, hQ_mem⟩ := by
      rw [hQ_eq]
      exact AlgHom.ext fun f ↦ (hQ' f).2
    exact congrArg Subtype.val (hf_bij.1 hfeq)

private theorem exists_graphPlace_and_ord_eq_one {k F K : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F)
    [Field K] [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    {x : F} (hx : Transcendental k x) (τ : F →ₐ[k] K) :
    ∃ Q : Place K (FractionRing (K ⊗[k] F)),
      (∀ f : F, tensorRightMap k K F f ∈ Q.integers ∧
        placeVal hFK Q (tensorRightMap k K F f) = τ f) ∧
      Q.ord (tensorRightMap k K F x - algebraMap K (FractionRing (K ⊗[k] F)) (τ x)) = 1 ∧
      ∀ Q' : Place K (FractionRing (K ⊗[k] F)),
        (∀ f : F, tensorRightMap k K F f ∈ Q'.integers ∧
          placeVal hFK Q' (tensorRightMap k K F f) = τ f) → Q' = Q := by
  let F_K := FractionRing (K ⊗[k] F)
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have _ : CharZero F_K := charZero_of_injective_algebraMap (algebraMap K F_K).injective
  have H_disj : (IsScalarTower.toAlgHom k K F_K).fieldRange.LinearDisjoint F := by
    let i := IsScalarTower.toAlgHom k (K ⊗[k] F) F_K
    have H := (Subalgebra.LinearDisjoint.include_range k K F).map i
      (IsFractionRing.injective (K ⊗[k] F) F_K)
    rw [IntermediateField.linearDisjoint_iff, AlgHom.fieldRange_toSubalgebra]
    simpa only [← AlgHom.range_comp,
      show i.comp Algebra.TensorProduct.includeLeft = IsScalarTower.toAlgHom k K F_K from
        AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq K (K ⊗[k] F) F_K).symm,
      show i.comp Algebra.TensorProduct.includeRight = IsScalarTower.toAlgHom k F F_K from
        AlgHom.toRingHom_injective (IsScalarTower.algebraMap_eq F (K ⊗[k] F) F_K).symm] using H
  have hcomp_top : constantCompositum F K F_K = ⊤ := by
    rw [constantCompositum_def]
    have hs : (algebraMap (K ⊗[k] F) F_K).range =
        Subring.closure (Set.range (algebraMap F F_K) ∪ Set.range (algebraMap K F_K)) := by
      rw [RingHom.range_eq_map, ← Algebra.TensorProduct.closure_range_union_range_eq_top k K F,
        RingHom.map_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
        show (algebraMap (K ⊗[k] F) F_K) ∘
            (Algebra.TensorProduct.includeLeft : K →ₐ[k] K ⊗[k] F) = algebraMap K F_K from
          funext fun c ↦ (IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K c).symm,
        show (algebraMap (K ⊗[k] F) F_K) ∘
            (Algebra.TensorProduct.includeRight : F →ₐ[k] K ⊗[k] F) = algebraMap F F_K from
          funext fun f ↦ (IsScalarTower.algebraMap_apply F (K ⊗[k] F) F_K f).symm,
        Set.union_comm]
    apply IntermediateField.toSubfield_injective
    rw [IntermediateField.adjoin_toSubfield,
      ← IsFractionRing.ringHom_fieldRange_eq_of_comp_eq_of_range_eq
        (f := RingHom.id F_K) (g := algebraMap (K ⊗[k] F) F_K) rfl hs]
    exact RingHom.fieldRange_eq_top_iff.mpr Function.surjective_id
  have hxK : Transcendental K (algebraMap F F_K x) := H_disj.transcendental_algebraMap hx
  have hxk : Transcendental k (algebraMap F F_K x) :=
    (transcendental_algebraMap_iff (algebraMap F F_K).injective).mpr hx
  let _ := ratFuncAlgebraOfTranscendental hx
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hx
  let _ : FiniteDimensional (RatFunc k) F := isFunctionField_iff_functionField.mp hF
  let _ := ratFuncAlgebraOfTranscendental hxK
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hxK
  let _ : FiniteDimensional (RatFunc K) F_K := isFunctionField_iff_functionField.mp hFK
  let _ := ratFuncAlgebraOfTranscendental hxk
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hxk
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental_algebraMap (F' := F_K) hx
  have hXk : Transcendental k (RatFunc.X : RatFunc K) := fun halg ↦
    RatFunc.transcendental_X (halg.tower_top K)
  let _ := ratFuncAlgebraOfTranscendental hXk
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental hXk
  let _ : IsScalarTower (RatFunc k) (RatFunc K) F_K :=
    isScalarTower_ratFunc_ratFunc_of_transcendental hxk hxK hXk
  have hsub_eq : (IsScalarTower.toAlgHom k (RatFunc k) F).fieldRange = k⟮x⟯ := by
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      induction q using RatFunc.induction_on with
      | f p r _ =>
        rw [map_div₀]
        have hpoly (s : Polynomial k) : algebraMap (RatFunc k) F
            (algebraMap (Polynomial k) (RatFunc k) s) ∈ k⟮x⟯ := by
          induction s using Polynomial.induction_on' with
          | add s₁ s₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
              Polynomial.C_eq_algebraMap,
              ← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
              RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply k (RatFunc k) F,
              algebraMap_ratFuncAlgebraOfTranscendental_X]
            exact mul_mem (IntermediateField.algebraMap_mem _ c)
              (pow_mem (IntermediateField.mem_adjoin_simple_self k x) n)
        exact div_mem (hpoly p) (hpoly r)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨RatFunc.X, algebraMap_ratFuncAlgebraOfTranscendental_X hx⟩
  have hK_eq : IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) =
      (IsScalarTower.toAlgHom K (RatFunc K) F_K).fieldRange := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      rw [← hsub_eq] at hy
      obtain ⟨q, rfl⟩ := hy
      refine ⟨algebraMap (RatFunc k) (RatFunc K) q, ?_⟩
      change algebraMap (RatFunc K) F_K (algebraMap (RatFunc k) (RatFunc K) q) =
        algebraMap F F_K (algebraMap (RatFunc k) F q)
      rw [← IsScalarTower.algebraMap_apply (RatFunc k) (RatFunc K) F_K,
        ← IsScalarTower.algebraMap_apply (RatFunc k) F F_K]
    · rintro _ ⟨q, rfl⟩
      induction q using RatFunc.induction_on with
      | f p r _ =>
        rw [map_div₀]
        have hx_mem : algebraMap F F_K x ∈
            IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) :=
          IntermediateField.subset_adjoin K _
            ⟨⟨x, IntermediateField.mem_adjoin_simple_self k x⟩, rfl⟩
        have hpoly (s : Polynomial K) : algebraMap (RatFunc K) F_K
            (algebraMap (Polynomial K) (RatFunc K) s) ∈
            IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) := by
          induction s using Polynomial.induction_on' with
          | add s₁ s₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂
          | monomial n c =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
              Polynomial.C_eq_algebraMap,
              ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
              RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply K (RatFunc K) F_K,
              algebraMap_ratFuncAlgebraOfTranscendental_X]
            exact mul_mem (IntermediateField.algebraMap_mem _ c) (pow_mem hx_mem n)
        exact div_mem (hpoly p) (hpoly r)
  let eRK : RatFunc K ≃ₐ[K] IntermediateField.adjoin K (Set.range (algebraMap k⟮x⟯ F_K)) :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K (RatFunc K) F_K)).trans
      (IntermediateField.equivOfEq hK_eq.symm)
  let eRk_sub : RatFunc k ≃ₐ[k] k⟮x⟯ :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k (RatFunc k) F)).trans
      (IntermediateField.equivOfEq hsub_eq)
  have _ : CharZero (RatFunc k) :=
    charZero_of_injective_algebraMap (algebraMap k (RatFunc k)).injective
  have _ : Algebra.IsSeparable (RatFunc k) F := inferInstance
  let pbF := Field.powerBasisOfFiniteOfSeparable (RatFunc k) F
  let bF_sub : Module.Basis (Fin pbF.dim) k⟮x⟯ F :=
    Module.Basis.mk (v := pbF.basis)
      (by
        rw [linearIndependent_iff']
        intro s c hsum j hj
        have h0 : ∑ i ∈ s, eRk_sub.symm (c i) • pbF.basis i = 0 := by
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
          rw [Algebra.smul_def, Algebra.smul_def]
          congr 1
          exact congrArg Subtype.val (eRk_sub.apply_symm_apply (c i))
        exact eRk_sub.symm.injective
          ((linearIndependent_iff'.mp pbF.basis.linearIndependent s _ h0 j hj).trans
            (map_zero _).symm))
      (by
        intro w _
        rw [← pbF.basis.sum_repr w]
        exact Submodule.sum_mem _ fun i _ ↦ by
          have hsmul : pbF.basis.repr w i • pbF.basis i =
              eRk_sub (pbF.basis.repr w i) • pbF.basis i := by
            rw [Algebra.smul_def, Algebra.smul_def]; rfl
          rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hbF_sub (i : Fin pbF.dim) : bF_sub i = pbF.basis i := Module.Basis.mk_apply _ _ i
  let bFK_sub := constantExtensionBasisOfLinearDisjoint H_disj hcomp_top k⟮x⟯ bF_sub
  let bFK : Module.Basis (Fin pbF.dim) (RatFunc K) F_K :=
    Module.Basis.mk (v := fun i ↦ algebraMap F F_K (pbF.basis i))
      (by
        rw [linearIndependent_iff']
        intro s c hsum j hj
        have h0 : ∑ i ∈ s, eRK (c i) • bFK_sub i = 0 := by
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
          rw [Algebra.smul_def, Algebra.smul_def, constantExtensionBasisOfLinearDisjoint_apply,
            hbF_sub]
          rfl
        exact eRK.injective
          ((linearIndependent_iff'.mp bFK_sub.linearIndependent s _ h0 j hj).trans
            (map_zero _).symm))
      (by
        intro w _
        rw [← bFK_sub.sum_repr w]
        exact Submodule.sum_mem _ fun i _ ↦ by
          have hsmul : bFK_sub.repr w i • bFK_sub i = eRK.symm (bFK_sub.repr w i) •
              algebraMap F F_K (pbF.basis i) := by
            rw [Algebra.smul_def, Algebra.smul_def,
              constantExtensionBasisOfLinearDisjoint_apply, hbF_sub]
            congr 1
            exact (congrArg Subtype.val (eRK.apply_symm_apply (bFK_sub.repr w i))).symm
          rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  let pbK : PowerBasis (RatFunc K) F_K :=
    { gen := algebraMap F F_K pbF.gen
      dim := pbF.dim
      basis := bFK
      basis_eq_pow := fun i ↦ by
        rw [Module.Basis.mk_apply, pbF.basis_eq_pow, map_pow] }
  have hfin : Module.finrank (RatFunc K) F_K = Module.finrank (RatFunc k) F := by
    rw [Module.finrank_eq_card_basis bFK, Module.finrank_eq_card_basis pbF.basis]
  have hτx : Transcendental k (τ x) := transcendental_map_algHom τ hx
  exact exists_graphPlace_and_ord_eq_one_aux hFK
    (algebraMap_ratFuncAlgebraOfTranscendental_X hx)
    (algebraMap_ratFuncAlgebraOfTranscendental_X hxK)
    (algebraMap_ratFuncAlgebraOfTranscendental_X hXk)
    hfin pbF pbK rfl rfl τ hτx

/-- **Graph place** on `FractionRing (K ⊗[k] F)` attached to a `k`-embedding `τ : F →ₐ[k] K`:
the unique place of `FractionRing (K ⊗[k] F) / K` at which `1 ⊗ f` is integral with residue
`τ f` for every `f ∈ F`. -/
noncomputable def graphPlace {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K) :
    Place K (FractionRing (K ⊗[k] F)) :=
  (exists_graphPlace_and_ord_eq_one hF hFK hF.exists_transcendental.choose_spec τ).choose

theorem tensorRightMap_mem_integers_graphPlace {k F : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K]
    [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K) (f : F) :
    tensorRightMap k K F f ∈ (graphPlace hF K hFK τ).integers :=
  ((exists_graphPlace_and_ord_eq_one hF hFK hF.exists_transcendental.choose_spec
    τ).choose_spec.1 f).1

theorem placeVal_graphPlace_tensorRightMap {k F : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (τ : F →ₐ[k] K) (f : F) :
    placeVal hFK (graphPlace hF K hFK τ) (tensorRightMap k K F f) = τ f :=
  ((exists_graphPlace_and_ord_eq_one hF hFK hF.exists_transcendental.choose_spec
    τ).choose_spec.1 f).2

theorem algebraMap_mem_integers_graphPlace {k F : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (τ : F →ₐ[k] K) (u : K ⊗[k] F) :
    algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) u ∈ (graphPlace hF K hFK τ).integers := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | tmul c f =>
    rw [show c ⊗ₜ[k] f = (c ⊗ₜ[k] 1) * (1 ⊗ₜ[k] f) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul]
    have hf : algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (1 ⊗ₜ[k] f) ∈
        (graphPlace hF K hFK τ).integers := by
      rw [← tensorRightMap_apply f]
      exact tensorRightMap_mem_integers_graphPlace hF K hFK τ f
    refine mul_mem ?_ hf
    have hc : algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (c ⊗ₜ[k] 1) =
        algebraMap K (FractionRing (K ⊗[k] F)) c :=
      (IsScalarTower.algebraMap_apply K (K ⊗[k] F) _ c).symm
    rw [hc]; exact (graphPlace hF K hFK τ).algebraMap_mem_integers c

@[simp]
theorem placeVal_graphPlace_algebraMap {k F : Type*} [Field k] [CharZero k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (τ : F →ₐ[k] K) (u : K ⊗[k] F) :
    placeVal hFK (graphPlace hF K hFK τ) (algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) u) =
      evalMap τ u := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ =>
    rw [map_add, map_add,
      placeVal_add hFK _ (algebraMap_mem_integers_graphPlace hF K hFK τ u₁)
        (algebraMap_mem_integers_graphPlace hF K hFK τ u₂), h₁, h₂]
  | tmul c f =>
    rw [evalMap_tmul, show c ⊗ₜ[k] f = (c ⊗ₜ[k] 1) * (1 ⊗ₜ[k] f) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul]
    have hc : algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) (c ⊗ₜ[k] 1) =
        algebraMap K (FractionRing (K ⊗[k] F)) c :=
      (IsScalarTower.algebraMap_apply K (K ⊗[k] F) _ c).symm
    rw [hc, ← tensorRightMap_apply f,
      placeVal_mul hFK _ ((graphPlace hF K hFK τ).algebraMap_mem_integers c)
        (tensorRightMap_mem_integers_graphPlace hF K hFK τ f), placeVal_algebraMap,
      placeVal_graphPlace_tensorRightMap]

/-- Uniqueness of `graphPlace`: any place of `FractionRing (K ⊗[k] F) / K` evaluating `1 ⊗ f`
to `τ f` for all `f ∈ F` equals `graphPlace hF K hFK τ`. -/
theorem graphPlace_unique {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K)
    {Q : Place K (FractionRing (K ⊗[k] F))}
    (hQ : ∀ f : F, tensorRightMap k K F f ∈ Q.integers ∧
      placeVal hFK Q (tensorRightMap k K F f) = τ f) :
    Q = graphPlace hF K hFK τ :=
  (exists_graphPlace_and_ord_eq_one hF hFK hF.exists_transcendental.choose_spec
    τ).choose_spec.2.2 Q hQ

/-- For **every** transcendental element `x ∈ F`, `1 ⊗ x - τ x` is a uniformizer at
`graphPlace hF K hFK τ`. -/
theorem graphPlace_ord_sub_eq_one {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K)
    {x : F} (hx : Transcendental k x) :
    (graphPlace hF K hFK τ).ord
      (tensorRightMap k K F x - algebraMap K (FractionRing (K ⊗[k] F)) (τ x)) = 1 := by
  obtain ⟨Q, hQ_ev, hQ_ord, _⟩ := exists_graphPlace_and_ord_eq_one hF hFK hx τ
  rw [← graphPlace_unique hF K hFK τ hQ_ev]
  exact hQ_ord

theorem graphPlace_injective {k F : Type*} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) :
    Function.Injective (graphPlace hF K hFK) := by
  intro τ₁ τ₂ h
  ext f
  rw [← placeVal_graphPlace_tensorRightMap hF K hFK τ₁ f, h,
    placeVal_graphPlace_tensorRightMap hF K hFK τ₂ f]

theorem constPlace_ne_graphPlace {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K] [Algebra k K]
    [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (P : Place k F) (τ : F →ₐ[k] K) :
    constPlace hF K hFK P ≠ graphPlace hF K hFK τ := by
  intro heq
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have hmem := tensorRightMap_mem_integers_graphPlace hF K hFK τ t⁻¹
  rw [← heq, Place.mem_integers_iff_ord_nonneg, constPlace_ord_tensorRightMap, P.ord_inv, ht]
    at hmem
  omega

/-- **Complete classification of places on `FractionRing (K ⊗[k] F)`**: every place of
`FractionRing (K ⊗[k] F) / K` is either a constant place `constPlace P` or a graph place
`graphPlace τ`. -/
theorem place_eq_constPlace_or_graphPlace {k F : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] [IsDomain (K ⊗[k] F)] (hFK : IsFunctionField K (FractionRing (K ⊗[k] F)))
    (Q : Place K (FractionRing (K ⊗[k] F))) :
    (∃ P : Place k F, Q = constPlace hF K hFK P) ∨
      (∃ τ : F →ₐ[k] K, Q = graphPlace hF K hFK τ) := by
  by_cases hconst : ∃ P : Place k F, Q = constPlace hF K hFK P
  · exact Or.inl hconst
  · push Not at hconst
    have hint : ∀ f : F, tensorRightMap k K F f ∈ Q.integers :=
      tensorRightMap_mem_integers_of_ne_constPlace hF K hFK hconst
    let τ : F →ₐ[k] K :=
      { toFun := fun f ↦ placeVal hFK Q (tensorRightMap k K F f)
        map_one' := by rw [map_one, placeVal_one]
        map_mul' := fun f g ↦ by rw [map_mul, placeVal_mul hFK Q (hint f) (hint g)]
        map_zero' := by rw [map_zero, placeVal_zero]
        map_add' := fun f g ↦ by rw [map_add, placeVal_add hFK Q (hint f) (hint g)]
        commutes' := fun c ↦ by
          have hc : tensorRightMap k K F (algebraMap k F c) =
              algebraMap K (FractionRing (K ⊗[k] F)) (algebraMap k K c) := by
            rw [tensorRightMap_apply,
              show (1 : K) ⊗ₜ[k] algebraMap k F c = algebraMap k K c ⊗ₜ[k] (1 : F) by
                rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
                  TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]]
            exact (IsScalarTower.algebraMap_apply K (K ⊗[k] F) _ (algebraMap k K c)).symm
          rw [hc, placeVal_algebraMap] }
    exact Or.inr ⟨τ, graphPlace_unique hF K hFK τ (fun f ↦ ⟨hint f, rfl⟩)⟩

/-! ### 2. Local Ratio Representations at Graph and Constant Places -/

/-- Any function `z ∈ FractionRing (K ⊗[k] F)` integral at `graphPlace τ` can be written as a
ratio `u / v` with `u, v ∈ K ⊗[k] F` and `evalMap τ v ≠ 0`. -/
theorem exists_ratio_evalMap_ne_zero_of_mem_integers_graphPlace {k F : Type*} [Field k]
    [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (K : Type*)
    [Field K] [IsAlgClosed K] [Algebra k K] [IsDomain (K ⊗[k] F)]
    (hFK : IsFunctionField K (FractionRing (K ⊗[k] F))) (τ : F →ₐ[k] K)
    {z : FractionRing (K ⊗[k] F)} (hz : z ∈ (graphPlace hF K hFK τ).integers) :
    ∃ u v : K ⊗[k] F, evalMap τ v ≠ 0 ∧
      z * algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) v =
        algebraMap (K ⊗[k] F) (FractionRing (K ⊗[k] F)) u := by
  classical
  rcases eq_or_ne z 0 with rfl | hz0
  · exact ⟨0, 1, by simp, by simp⟩
  let F_K := FractionRing (K ⊗[k] F)
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have _ : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮x⟯).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element k⟮x⟯ F
  let Dz := Divisor.principal hFK (Units.mk0 z hz0)
  let S_poles : Finset (Place K F_K) := Dz.support.filter fun Q ↦ Q.ord z < 0
  have hQ_sep (Q : Place K F_K) (hQ_graph : ∃ σ : F →ₐ[k] K, Q = graphPlace hF K hFK σ)
      (hQ_ne : Q ≠ graphPlace hF K hFK τ) :
      ∃ w : K ⊗[k] F, evalMap τ w ≠ 0 ∧ 0 < Q.ord (algebraMap (K ⊗[k] F) F_K w) := by
    obtain ⟨σ, rfl⟩ := hQ_graph
    have hστ : σ ≠ τ := fun h ↦ hQ_ne (by rw [h])
    by_cases hx_eq : σ x = τ x
    · have hy_ne : σ y ≠ τ y := fun hy_eq ↦ hστ (algHom_eq_of_primitive hy hx_eq hy_eq)
      have hev_ne : evalMap τ (1 ⊗ₜ[k] y - σ y ⊗ₜ[k] 1) ≠ 0 := by
        rw [map_sub, evalMap_tmul, evalMap_tmul, one_mul, map_one, mul_one]
        exact sub_ne_zero.mpr (Ne.symm hy_ne)
      have hw_ne : algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] y - σ y ⊗ₜ[k] 1) ≠ 0 := fun h0 ↦
        hev_ne (by
          rw [IsFractionRing.injective (K ⊗[k] F) F_K (h0.trans (map_zero _).symm), map_zero])
      refine ⟨1 ⊗ₜ[k] y - σ y ⊗ₜ[k] 1, hev_ne, ord_pos_of_placeVal_eq_zero hFK _
        (algebraMap_mem_integers_graphPlace hF K hFK σ _) hw_ne
        (by rw [placeVal_graphPlace_algebraMap, map_sub, evalMap_tmul, evalMap_tmul]; simp)⟩
    · have hev_ne : evalMap τ (1 ⊗ₜ[k] x - σ x ⊗ₜ[k] 1) ≠ 0 := by
        rw [map_sub, evalMap_tmul, evalMap_tmul, one_mul, map_one, mul_one]
        exact sub_ne_zero.mpr (Ne.symm hx_eq)
      have hw_ne : algebraMap (K ⊗[k] F) F_K (1 ⊗ₜ[k] x - σ x ⊗ₜ[k] 1) ≠ 0 := fun h0 ↦
        hev_ne (by
          rw [IsFractionRing.injective (K ⊗[k] F) F_K (h0.trans (map_zero _).symm), map_zero])
      refine ⟨1 ⊗ₜ[k] x - σ x ⊗ₜ[k] 1, hev_ne, ord_pos_of_placeVal_eq_zero hFK _
        (algebraMap_mem_integers_graphPlace hF K hFK σ _) hw_ne
        (by rw [placeVal_graphPlace_algebraMap, map_sub, evalMap_tmul, evalMap_tmul]; simp)⟩
  let wOf (Q : Place K F_K) : K ⊗[k] F :=
    if h : (∃ σ : F →ₐ[k] K, Q = graphPlace hF K hFK σ) ∧ Q ≠ graphPlace hF K hFK τ then
      (hQ_sep Q h.1 h.2).choose
    else 1
  let v : K ⊗[k] F := ∏ Q ∈ S_poles, wOf Q ^ (-Q.ord z).toNat
  have hv_ev : evalMap τ v ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun Q _ ↦ by
      rw [map_pow]
      refine pow_ne_zero _ ?_
      dsimp only [wOf]
      split_ifs with h
      · exact (hQ_sep Q h.1 h.2).choose_spec.1
      · simp
  have hv_ne : algebraMap (K ⊗[k] F) F_K v ≠ 0 := fun h0 ↦
    hv_ev (by
      rw [IsFractionRing.injective (K ⊗[k] F) F_K (h0.trans (map_zero _).symm), map_zero])
  have hzv_graph : ∀ σ : F →ₐ[k] K, 0 ≤ (graphPlace hF K hFK σ).ord
      (z * algebraMap (K ⊗[k] F) F_K v) := by
    intro σ
    rw [(graphPlace hF K hFK σ).ord_mul hz0 hv_ne]
    by_cases hneg : (graphPlace hF K hFK σ).ord z < 0
    · have hne : graphPlace hF K hFK σ ≠ graphPlace hF K hFK τ := by
        intro heq; rw [heq] at hneg
        exact absurd ((graphPlace hF K hFK τ).mem_integers_iff_ord_nonneg.mp hz) (not_le.mpr hneg)
      have hmem : graphPlace hF K hFK σ ∈ S_poles :=
        Finset.mem_filter.mpr ⟨WeilDivisor.mem_support_iff.mpr
          (by rw [Divisor.coeff_principal, Units.val_mk0]; omega), hneg⟩
      have hv_ord : (-((graphPlace hF K hFK σ).ord z)) ≤
          (graphPlace hF K hFK σ).ord (algebraMap (K ⊗[k] F) F_K v) := by
        have hfac : ∀ Q ∈ S_poles,
            algebraMap (K ⊗[k] F) F_K (wOf Q ^ (-Q.ord z).toNat) ≠ 0 := fun Q _ h0 ↦ by
          have hw0 : wOf Q = 0 := eq_zero_of_pow_eq_zero (IsFractionRing.injective (K ⊗[k] F) F_K
            (h0.trans (map_zero _).symm))
          have hev0 : evalMap τ (wOf Q) = 0 := by rw [hw0, map_zero]
          dsimp only [wOf] at hev0
          split_ifs at hev0 with h
          · exact (hQ_sep Q h.1 h.2).choose_spec.1 hev0
          · simp at hev0
        rw [map_prod, (graphPlace hF K hFK σ).ord_prod S_poles hfac]
        have hterm_nn : ∀ Q ∈ S_poles,
            0 ≤ (graphPlace hF K hFK σ).ord
              (algebraMap (K ⊗[k] F) F_K (wOf Q ^ (-Q.ord z).toNat)) := fun Q _ ↦
          (graphPlace hF K hFK σ).mem_integers_iff_ord_nonneg.mp
            (algebraMap_mem_integers_graphPlace hF K hFK σ _)
        have hle_single := Finset.single_le_sum hterm_nn hmem
        have hw_pos : 1 ≤ (graphPlace hF K hFK σ).ord
            (algebraMap (K ⊗[k] F) F_K (wOf (graphPlace hF K hFK σ))) := by
          dsimp only [wOf]
          split_ifs with h
          · exact (hQ_sep _ h.1 h.2).choose_spec.2
          · exact absurd ⟨⟨σ, rfl⟩, hne⟩ h
        rw [map_pow, (graphPlace hF K hFK σ).ord_pow] at hle_single
        have htoNat : ((-((graphPlace hF K hFK σ).ord z)).toNat : ℤ) =
            -((graphPlace hF K hFK σ).ord z) := Int.toNat_of_nonneg (by omega)
        nlinarith
      omega
    · have hv_nn : 0 ≤ (graphPlace hF K hFK σ).ord (algebraMap (K ⊗[k] F) F_K v) :=
        (graphPlace hF K hFK σ).mem_integers_iff_ord_nonneg.mp
          (algebraMap_mem_integers_graphPlace hF K hFK σ v)
      omega
  let u0 := z * algebraMap (K ⊗[k] F) F_K v
  have hu0_ne : u0 ≠ 0 := mul_ne_zero hz0 hv_ne
  let Du0 := Divisor.principal hFK (Units.mk0 u0 hu0_ne)
  let S_const : Finset (Place k F) :=
    Du0.support.biUnion fun Q ↦
      if h : ∃ P : Place k F, Q = constPlace hF K hFK P then {h.choose} else ∅
  let B_u : Divisor k F :=
    ∑ P ∈ S_const, ((-(constPlace hF K hFK P).ord u0) ⊔ 0) • WeilDivisor.ofPoint P
  have hu0_mem : u0 ∈ riemannRochSpace (constDiv hF K hFK B_u) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hu0_ne]
    intro Q
    rcases place_eq_constPlace_or_graphPlace hF K hFK Q with ⟨P, rfl⟩ | ⟨σ, rfl⟩
    · rw [coeff_constDiv_constPlace]
      by_cases hneg : (constPlace hF K hFK P).ord u0 < 0
      · have hP_mem : P ∈ S_const := by
          refine Finset.mem_biUnion.mpr ⟨constPlace hF K hFK P,
            WeilDivisor.mem_support_iff.mpr
              (by rw [Divisor.coeff_principal, Units.val_mk0]; omega), ?_⟩
          split_ifs with hexP
          · rw [Finset.mem_singleton]
            exact constPlace_injective hF K hFK hexP.choose_spec
          · exact absurd ⟨P, rfl⟩ hexP
        have hcoeff : B_u.coeff P = (-(constPlace hF K hFK P).ord u0) ⊔ 0 := by
          dsimp only [B_u]
          rw [WeilDivisor.coeff, Finsupp.finsetSum_apply, Finset.sum_eq_single P]
          · change (((-(constPlace hF K hFK P).ord u0) ⊔ 0) • WeilDivisor.ofPoint P).coeff P = _
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
          · intro P' _ hne
            change (((-(constPlace hF K hFK P').ord u0) ⊔ 0) • WeilDivisor.ofPoint P').coeff P = 0
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hne.symm, mul_zero]
          · intro h; exact absurd hP_mem h
        rw [hcoeff]; omega
      · have hBnn : 0 ≤ B_u.coeff P := by
          dsimp only [B_u]
          rw [WeilDivisor.coeff, Finsupp.finsetSum_apply]
          refine Finset.sum_nonneg fun P' _ ↦ ?_
          change 0 ≤ (((-(constPlace hF K hFK P').ord u0) ⊔ 0) • WeilDivisor.ofPoint P').coeff P
          rw [WeilDivisor.coeff_zsmul]
          exact mul_nonneg le_sup_right
            (WeilDivisor.coeff_le_coeff (WeilDivisor.ofPoint_nonneg P') P)
        omega
    · rw [coeff_constDiv_of_not_range hF K hFK B_u
        (fun P ↦ (constPlace_ne_graphPlace hF K hFK P σ).symm), neg_zero]
      exact hzv_graph σ
  rw [riemannRochSpace_constDiv_eq_span hF K hFK B_u] at hu0_mem
  have hu0_range : u0 ∈ (algebraMap (K ⊗[k] F) F_K).range :=
    Submodule.span_induction
      (p := fun w _ ↦ w ∈ (algebraMap (K ⊗[k] F) F_K).range)
      (fun x hx ↦ by
        obtain ⟨f, -, rfl⟩ := hx
        exact ⟨1 ⊗ₜ[k] f, (tensorRightMap_apply f).symm⟩)
      (zero_mem _)
      (fun _ _ _ _ ha hb ↦ add_mem ha hb)
      (fun c _ _ ha ↦ by
        obtain ⟨w, rfl⟩ := ha
        refine ⟨(c ⊗ₜ[k] 1) * w, ?_⟩
        rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply K (K ⊗[k] F) F_K]
        rfl)
      hu0_mem
  obtain ⟨u, hu⟩ := hu0_range
  exact ⟨u, v, hv_ev, hu.symm⟩

end PaperLib.GaloisRepresentation.ModularNewform.GraphPlaceExtension
