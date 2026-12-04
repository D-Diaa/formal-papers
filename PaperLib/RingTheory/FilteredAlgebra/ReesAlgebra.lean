module

public import PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import PaperLib.Algebra.Algebra.WordFiltration.Noetherian

/-!
# Rees Algebras, Deformation Fibers, Flatness, and Weighted Noetherian Transfer

Building on `PaperLib.RingTheory.FilteredAlgebra.Basic.Lifting`, this module develops the Rees
algebra `reesSubalgebra F ⊆ A[X]`, its special and generic deformation fibers, `k[X]`-flatness
over a field, functoriality, and the exhaustive weight filtration `reesWeightFiltration F`:

1. **Rees algebra & fibers**: `reesSubalgebra F`, `reesMonomial`, central `reesParam F`, special
   fiber `reesSymbolHom F` (`reesQuotParamEquivAssociatedGraded`), scalar evaluation `reesEvalHom`,
   generic unit fibers (`reesQuotParamSubUnitEquiv`, `reesQuotParamSubOneEquiv`), and
   `k[X]`-torsion-freeness and flatness (`reesPolyHom`, `reesPolyModule`,
   `isTorsionFree_reesSubalgebra`, `flat_reesSubalgebra`).
2. **Functoriality**: `reesMap` and `reesMapEquiv`.
3. **Exhaustive weight filtration & permanence**: `reesWeightFiltration F`, the polynomial
   isomorphism `associatedGradedReesWeightEquiv : AssociatedGraded (reesWeightFiltration F) ≃ₐ[R]
   (AssociatedGraded F)[X]`, unconditional left Noetherian equivalence
   `isNoetherianRing_reesSubalgebra_iff`, domain permanence
   `isDomain_reesSubalgebra_of_associatedGraded`, and the non-reduced graded counterexample
   `twiceDegFiltration`.

## Main declarations

- `PaperLib.RingTheory.FilteredAlgebra.reesSubalgebra`, `reesMonomial`, `reesParam`,
  `reesParam_mem_center`, `reesSymbolHom`, `reesSymbolHom_surjective`, `ker_reesSymbolHom`,
  `iInf_pow_span_reesParam`, `reesQuotParamEquivAssociatedGraded`, `reesEvalHom`, `reesPolyHom`,
  `reesPolyModule`, `isTorsionFree_reesSubalgebra`, `flat_reesSubalgebra`, `reesMap`,
  `reesSymbolHom_comp_reesMap`, `reesEvalHom_comp_reesMap`, `reesMapEquiv`,
  `reesEvalHom_unit_surjective`, `ker_reesEvalHom_unit`, `reesQuotParamSubUnitEquiv`,
  `reesQuotParamSubOneEquiv`.
- `PaperLib.RingTheory.FilteredAlgebra.reesWeightFiltration`,
  `associatedGradedReesWeightEquiv`, `associatedGradedReesWeightEquiv_symbol`,
  `isNoetherianRing_reesSubalgebra_iff`, `noZeroDivisors_reesSubalgebra_of_associatedGraded`,
  `isDomain_reesSubalgebra_of_associatedGraded`, `twiceDegFiltration`,
  `isDomain_reesSubalgebra_twiceDegFiltration_and_nilpotent_symbol`.
-/

public section

open Algebra.Filtration
open scoped DirectSum Polynomial

namespace PaperLib.RingTheory.FilteredAlgebra

/-! ### The Rees algebra, central parameter, and deformation fibers -/

section ReesAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma isTwoSided_span_singleton_of_mem_center {S : Type*} [Ring S] {c : S}
    (hc : c ∈ Subring.center S) : (Ideal.span ({c} : Set S)).IsTwoSided where
  mul_mem_of_left b ha := by
    rcases Ideal.mem_span_singleton'.mp ha with ⟨q, rfl⟩
    exact Ideal.mem_span_singleton'.mpr
      ⟨q * b, by rw [mul_assoc, Subring.mem_center_iff.mp hc b, ← mul_assoc]⟩

private noncomputable def quotSpanAlgEquiv {S B : Type*} [Ring S] [Algebra R S] [Ring B]
    [Algebra R B] (I : Ideal S) [I.IsTwoSided] (f : S →ₐ[R] B)
    (hker : RingHom.ker f.toRingHom = I) (hsurj : Function.Surjective f) : (S ⧸ I) ≃ₐ[R] B :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ I f fun _ ha ↦ RingHom.mem_ker.mp (hker.symm ▸ ha))
    ⟨fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq.mpr
        (hker ▸ RingHom.mem_ker.mpr (by rw [map_sub, sub_eq_zero]; exact hxy)),
    fun b ↦ let ⟨a, ha⟩ := hsurj b; ⟨Ideal.Quotient.mk I a, ha⟩⟩

variable (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]

/-- The Rees algebra `ℛ_F(A) ⊆ A[X]` of `p : A[X]` with `∀ n, p.coeff n ∈ F n`. -/
def reesSubalgebra : Subalgebra R A[X] where
  carrier := {p : A[X] | ∀ n : ℕ, p.coeff n ∈ F n}
  mul_mem' {p q} hp hq n := (Polynomial.coeff_mul p q n) ▸ Submodule.sum_mem (F n) fun x hx ↦
    Finset.mem_antidiagonal.mp hx ▸ SetLike.mul_mem_graded (hp x.1) (hq x.2)
  one_mem' n := by rcases eq_or_ne n 0 with rfl | hn <;> simp [Polynomial.coeff_one, *,
    SetLike.one_mem_graded]
  add_mem' {p q} hp hq n := (Polynomial.coeff_add p q n) ▸ (F n).add_mem (hp n) (hq n)
  zero_mem' n := by simp
  algebraMap_mem' r n := by
    rcases eq_or_ne n 0 with rfl | hn <;> simp [Polynomial.coeff_C, *, algebraMap_mem_zero]

/-- Definitional characterization of `reesSubalgebra F`. -/
theorem reesSubalgebra_def :
    (reesSubalgebra F : Set A[X]) = {p : A[X] | ∀ n : ℕ, p.coeff n ∈ F n} := by rfl

@[grind =]
theorem mem_reesSubalgebra_iff (p : A[X]) :
    p ∈ reesSubalgebra F ↔ ∀ n : ℕ, p.coeff n ∈ F n := Iff.rfl

/-- For `a ∈ F n`, `Polynomial.monomial n a` belongs to `reesSubalgebra F`. -/
theorem monomial_mem_reesSubalgebra {n : ℕ} {a : A} (ha : a ∈ F n) :
    Polynomial.monomial n a ∈ reesSubalgebra F := fun k ↦ by
  rcases eq_or_ne n k with rfl | hnk <;> simp [Polynomial.coeff_monomial, *]

/-- Homogeneous degree-`n` monomial embedding `F n →ₗ[R] reesSubalgebra F`. -/
noncomputable def reesMonomial (n : ℕ) : F n →ₗ[R] reesSubalgebra F where
  toFun a := ⟨Polynomial.monomial n a.1, monomial_mem_reesSubalgebra F a.2⟩
  map_add' a b := Subtype.ext ((Polynomial.monomial n).map_add a.1 b.1)
  map_smul' r a := Subtype.ext (Polynomial.smul_monomial r n a.1).symm

/-- Definitional formula for `reesMonomial F n a`. -/
theorem reesMonomial_def (n : ℕ) (a : F n) :
    reesMonomial F n a =
      ⟨Polynomial.monomial n a.1, monomial_mem_reesSubalgebra F a.2⟩ := by rfl

@[simp, grind =]
theorem coe_reesMonomial (n : ℕ) (a : F n) :
    (reesMonomial F n a : A[X]) = Polynomial.monomial n a.1 := by rfl

@[simp]
theorem reesMonomial_mul_reesMonomial {i j : ℕ} (a : F i) (b : F j) :
    reesMonomial F i a * reesMonomial F j b =
      reesMonomial F (i + j) ⟨a.1 * b.1, SetLike.mul_mem_graded a.2 b.2⟩ :=
  Subtype.ext (Polynomial.monomial_mul_monomial i j a.1 b.1)

private lemma eq_sum_reesMonomial (p : reesSubalgebra F) :
    p = ∑ n ∈ p.1.support,
      reesMonomial F n ⟨p.1.coeff n, (mem_reesSubalgebra_iff F p.1).mp p.2 n⟩ := by
  refine Subtype.ext ((Polynomial.as_sum_support_C_mul_X_pow p.1).trans ?_)
  change ∑ i ∈ p.1.support, Polynomial.C (p.1.coeff i) * Polynomial.X ^ i =
    (reesSubalgebra F).val
      (∑ n ∈ p.1.support, reesMonomial F n ⟨p.1.coeff n, (mem_reesSubalgebra_iff F p.1).mp p.2 n⟩)
  rw [map_sum (reesSubalgebra F).val]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change Polynomial.C (p.1.coeff n) * Polynomial.X ^ n = (reesMonomial F n _ : A[X])
  rw [coe_reesMonomial, Polynomial.C_mul_X_pow_eq_monomial]

/-- The central deformation parameter `t = 1_A X ∈ reesSubalgebra F`. -/
noncomputable def reesParam : reesSubalgebra F :=
  ⟨Polynomial.X, fun n ↦ by
    rcases eq_or_ne 1 n with rfl | hn <;> simp [Polynomial.coeff_X, *, one_mem_step]⟩

@[simp, grind =]
theorem coe_reesParam : (reesParam F : A[X]) = Polynomial.X := by rfl

/-- `reesParam F` lies in the center of `reesSubalgebra F`. -/
theorem reesParam_mem_center : reesParam F ∈ Subring.center (reesSubalgebra F) :=
  Subring.mem_center_iff.mpr fun p ↦ Subtype.ext (Polynomial.commute_X p.1).eq.symm

/-- `reesParam F - algebraMap R (reesSubalgebra F) r` lies in the center of `reesSubalgebra F`. -/
theorem reesParam_sub_algebraMap_mem_center (r : R) :
    reesParam F - algebraMap R (reesSubalgebra F) r ∈ Subring.center (reesSubalgebra F) :=
  (Subring.center _).sub_mem (reesParam_mem_center F)
    (Subring.mem_center_iff.mpr fun p ↦ (Algebra.commutes r p).symm)

/-- The ideal generated by `reesParam F` is two-sided. -/
instance instIsTwoSidedSpanReesParam :
    (Ideal.span ({reesParam F} : Set (reesSubalgebra F))).IsTwoSided :=
  isTwoSided_span_singleton_of_mem_center (reesParam_mem_center F)

/-- The ideal generated by `reesParam F - algebraMap R _ r` is two-sided. -/
instance instIsTwoSidedSpanReesParamSub (r : R) :
    (Ideal.span ({reesParam F - algebraMap R (reesSubalgebra F) r} :
      Set (reesSubalgebra F))).IsTwoSided :=
  isTwoSided_span_singleton_of_mem_center (reesParam_sub_algebraMap_mem_center F r)

/-- The ideal generated by `reesParam F - 1` is two-sided. -/
instance instIsTwoSidedSpanReesParamSubOne :
    (Ideal.span ({reesParam F - 1} : Set (reesSubalgebra F))).IsTwoSided :=
  (show reesParam F - 1 = reesParam F - algebraMap R _ 1 by rw [map_one]) ▸
    instIsTwoSidedSpanReesParamSub F 1

private lemma reesSymbolSum_eq_sum_of_subset (p : reesSubalgebra F) {s : Finset ℕ}
    (hs : p.1.support ⊆ s) :
    ∑ n ∈ p.1.support, symbol F n ⟨p.1.coeff n, (mem_reesSubalgebra_iff F p.1).mp p.2 n⟩ =
      ∑ n ∈ s, symbol F n ⟨p.1.coeff n, (mem_reesSubalgebra_iff F p.1).mp p.2 n⟩ :=
  Finset.sum_subset hs fun n _ hn ↦
    (congrArg (symbol F n) (Subtype.ext (Polynomial.notMem_support_iff.mp hn))).trans (map_zero _)

private noncomputable def reesSymbolAdd : reesSubalgebra F →+ AssociatedGraded F where
  toFun p :=
    ∑ n ∈ p.1.support, symbol F n ⟨p.1.coeff n, (mem_reesSubalgebra_iff F p.1).mp p.2 n⟩
  map_zero' := by
    change ∑ n ∈ (0 : A[X]).support, symbol F n ⟨(0 : A[X]).coeff n, _⟩ = 0; simp
  map_add' p q := by
    classical
    rw [reesSymbolSum_eq_sum_of_subset F (p + q) Polynomial.support_add,
      reesSymbolSum_eq_sum_of_subset F p Finset.subset_union_left,
      reesSymbolSum_eq_sum_of_subset F q Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← map_add]; exact congrArg (symbol F n) (Subtype.ext (Polynomial.coeff_add p.1 q.1 n))

private lemma reesSymbolAdd_reesMonomial (n : ℕ) (a : F n) :
    reesSymbolAdd F (reesMonomial F n a) = symbol F n a :=
  (reesSymbolSum_eq_sum_of_subset F (reesMonomial F n a)
    (Polynomial.support_monomial_subset n a.1)).trans (by
      rw [Finset.sum_singleton]
      exact congrArg (symbol F n) (Subtype.ext (Polynomial.coeff_monomial_same n a.1)))

/-- Special-fiber symbol homomorphism `reesSubalgebra F →ₐ[R] AssociatedGraded F`. -/
noncomputable def reesSymbolHom : reesSubalgebra F →ₐ[R] AssociatedGraded F where
  toAddMonoidHom := reesSymbolAdd F
  map_one' := by
    change reesSymbolAdd F 1 = 1
    rw [show (1 : reesSubalgebra F) = reesMonomial F 0 ⟨1, SetLike.one_mem_graded F⟩ from
      Subtype.ext Polynomial.monomial_zero_one.symm, reesSymbolAdd_reesMonomial, symbol_one]
  map_mul' p q := by
    change reesSymbolAdd F (p * q) = reesSymbolAdd F p * reesSymbolAdd F q
    conv_lhs =>
      rw [eq_sum_reesMonomial F p, eq_sum_reesMonomial F q, Finset.sum_mul, map_sum]
      simp [Finset.mul_sum, map_sum, reesMonomial_mul_reesMonomial, reesSymbolAdd_reesMonomial]
    conv_rhs =>
      rw [eq_sum_reesMonomial F p, eq_sum_reesMonomial F q, map_sum, map_sum, Finset.sum_mul]
      simp [reesSymbolAdd_reesMonomial, Finset.mul_sum, symbol_mul_symbol]
  commutes' r := by
    change reesSymbolAdd F (algebraMap R _ r) = algebraMap R _ r
    rw [show algebraMap R (reesSubalgebra F) r =
        reesMonomial F 0 ⟨algebraMap R A r, algebraMap_mem_zero F r⟩ from
      Subtype.ext (Polynomial.monomial_zero_left (a := algebraMap R A r)).symm,
      reesSymbolAdd_reesMonomial, symbol_algebraMap]

/-- Coefficient-sum formula for `reesSymbolHom F p`. -/
theorem reesSymbolHom_apply (p : reesSubalgebra F) :
    reesSymbolHom F p =
      ∑ n ∈ p.1.support,
        symbol F n ⟨p.1.coeff n, (mem_reesSubalgebra_iff F p.1).mp p.2 n⟩ := by rfl

@[simp, grind =]
theorem reesSymbolHom_reesMonomial (n : ℕ) (a : F n) :
    reesSymbolHom F (reesMonomial F n a) = symbol F n a := reesSymbolAdd_reesMonomial F n a

@[simp]
theorem reesSymbolHom_reesParam : reesSymbolHom F (reesParam F) = 0 := by
  rw [show reesParam F = reesMonomial F 1 ⟨1, one_mem_step F 1⟩ from
    Subtype.ext Polynomial.monomial_one_one_eq_X.symm,
    reesSymbolHom_reesMonomial, symbol_eq_zero_iff, prev_succ]
  exact SetLike.one_mem_graded F

/-- `reesSymbolHom F` is unconditionally surjective onto `AssociatedGraded F`. -/
theorem reesSymbolHom_surjective : Function.Surjective (reesSymbolHom F) := fun u ↦ by
  induction u using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n w =>
    obtain ⟨a, rfl⟩ := principalSymbol_surjective F n w
    exact ⟨reesMonomial F n a, by simp [symbol_def, DirectSum.lof_eq_of]⟩
  | add _ _ hx hy =>
    rcases hx with ⟨p, rfl⟩; rcases hy with ⟨q, rfl⟩; exact ⟨p + q, map_add _ p q⟩

/-- The kernel of `reesSymbolHom F` is `Ideal.span {reesParam F}`. -/
theorem ker_reesSymbolHom :
    RingHom.ker (reesSymbolHom F).toRingHom =
      Ideal.span ({reesParam F} : Set (reesSubalgebra F)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    rw [SetLike.mem_coe, RingHom.mem_ker]; exact reesSymbolHom_reesParam F)))
  intro p hp
  have hp' : reesSymbolHom F p = 0 := RingHom.mem_ker.mp hp
  have hcoeff : ∀ k : ℕ, p.1.coeff k ∈ prev F k := fun k ↦ by
    classical
    have hk := congrArg (fun z : AssociatedGraded F ↦ z k) hp'
    rw [reesSymbolHom_apply, reesSymbolSum_eq_sum_of_subset F p (Finset.subset_insert k _),
      DirectSum.sum_apply, Finset.sum_eq_single k (fun n _ hnk ↦ by
        simp [symbol_def, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hnk)])
        (fun h ↦ absurd (Finset.mem_insert_self k _) h)] at hk
    simpa [symbol_def, DirectSum.lof_eq_of, principalSymbol_eq_zero_iff] using hk
  have hmem : p.1.divX ∈ reesSubalgebra F := fun k ↦ by
    rw [Polynomial.coeff_divX]; simpa [prev_succ] using hcoeff (k + 1)
  have h0 : p.1.coeff 0 = 0 := by have := hcoeff 0; rwa [prev_zero, Submodule.mem_bot] at this
  exact Ideal.mem_span_singleton'.mpr ⟨⟨p.1.divX, hmem⟩, Subtype.ext (by
    change p.1.divX * (reesParam F : A[X]) = p.1
    rw [coe_reesParam]; simpa [h0] using p.1.divX_mul_X_add)⟩

/-- `⨅ m : ℕ, Ideal.span {reesParam F} ^ m = ⊥`. -/
theorem iInf_pow_span_reesParam :
    (⨅ m : ℕ, Ideal.span ({reesParam F} : Set (reesSubalgebra F)) ^ m) = ⊥ := by
  rw [eq_bot_iff]; intro p hp; rw [Ideal.mem_iInf] at hp; rw [Ideal.mem_bot]
  refine Subtype.ext ?_; ext k
  have hpk := hp (k + 1)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hpk
  rcases hpk with ⟨q, hq⟩
  have hval : p.1 = q.1 * Polynomial.X ^ (k + 1) := by
    simpa [map_mul, map_pow, coe_reesParam] using congrArg (reesSubalgebra F).val hq.symm
  rw [hval, Polynomial.coeff_mul_X_pow']; simp

/-- Canonical special-fiber `R`-algebra isomorphism
`reesSubalgebra F ⧸ Ideal.span {reesParam F} ≃ₐ[R] AssociatedGraded F`. -/
noncomputable def reesQuotParamEquivAssociatedGraded :
    (reesSubalgebra F ⧸ Ideal.span ({reesParam F} : Set (reesSubalgebra F))) ≃ₐ[R]
      AssociatedGraded F :=
  quotSpanAlgEquiv _ (reesSymbolHom F) (ker_reesSymbolHom F) (reesSymbolHom_surjective F)

@[simp]
theorem reesQuotParamEquivAssociatedGraded_mk (p : reesSubalgebra F) :
    reesQuotParamEquivAssociatedGraded F (Ideal.Quotient.mk _ p) = reesSymbolHom F p := by rfl

/-- Scalar specialization homomorphism `reesSubalgebra F →ₐ[R] A` sending `X` to `μ • 1`. -/
noncomputable def reesEvalHom (μ : R) : reesSubalgebra F →ₐ[R] A :=
  (Polynomial.eval₂AlgHom (AlgHom.id R A) (algebraMap R A μ) fun a ↦
    (Algebra.commutes μ a).symm).comp (reesSubalgebra F).val

/-- Coefficient-sum formula for `reesEvalHom F μ p`. -/
theorem reesEvalHom_apply (μ : R) (p : reesSubalgebra F) :
    reesEvalHom F μ p = p.1.sum fun n a ↦ μ ^ n • a := by
  change p.1.eval₂ (AlgHom.id R A).toRingHom (algebraMap R A μ) = _
  rw [Polynomial.eval₂_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change p.1.coeff n * algebraMap R A μ ^ n = μ ^ n • p.1.coeff n
  rw [← map_pow, ← Algebra.commutes (μ ^ n) (p.1.coeff n), ← Algebra.smul_def]

@[simp, grind =]
theorem reesEvalHom_reesMonomial (μ : R) (n : ℕ) (a : F n) :
    reesEvalHom F μ (reesMonomial F n a) = μ ^ n • a.1 := by
  rw [reesEvalHom_apply, coe_reesMonomial]
  exact Polynomial.sum_monomial_index (f := fun k x ↦ μ ^ k • x) a.1 (smul_zero _)

@[simp]
theorem reesEvalHom_reesParam (μ : R) : reesEvalHom F μ (reesParam F) = algebraMap R A μ := by
  rw [show reesParam F = reesMonomial F 1 ⟨1, one_mem_step F 1⟩ from
    Subtype.ext Polynomial.monomial_one_one_eq_X.symm,
    reesEvalHom_reesMonomial, pow_one, Algebra.algebraMap_eq_smul_one]

/-- When `F` is exhaustive, `reesEvalHom F u` at any unit `u : Rˣ` is surjective. -/
theorem reesEvalHom_unit_surjective [IsExhaustive F] (u : Rˣ) :
    Function.Surjective (reesEvalHom F (u : R)) := fun a ↦ by
  obtain ⟨n, hn⟩ := exists_mem F a
  refine ⟨reesMonomial F n ⟨((u⁻¹ : Rˣ) : R) ^ n • a, (F n).smul_mem _ hn⟩, ?_⟩
  rw [reesEvalHom_reesMonomial, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

/-- For `u : Rˣ`, `ker (reesEvalHom F u)` equals `Ideal.span {reesParam F - algebraMap R _ u}`. -/
theorem ker_reesEvalHom_unit (u : Rˣ) :
    RingHom.ker (reesEvalHom F (u : R)).toRingHom =
      Ideal.span ({reesParam F - algebraMap R (reesSubalgebra F) (u : R)} :
        Set (reesSubalgebra F)) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      reesEvalHom_reesParam, AlgHom.commutes, sub_self])))
  intro p hp
  have hp' : reesEvalHom F (u : R) p = 0 := RingHom.mem_ker.mp hp
  let S : ℕ → A := fun k ↦ ∑ i ∈ Finset.range (k + 1), (u : R) ^ i • p.1.coeff i
  let qcoeff : ℕ → A := fun k ↦ -(((u⁻¹ : Rˣ) : R) ^ (k + 1) • S k)
  have hq_vanish : ∀ k ≥ p.1.natDegree, qcoeff k = 0 := fun k hk ↦ by
    have hS : S k = 0 :=
      (Polynomial.sum_eq_of_subset _ (fun _ ↦ smul_zero _) fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hk))).symm.trans
        ((reesEvalHom_apply F (u : R) p).symm.trans hp')
    simp [qcoeff, hS]
  let qpoly : A[X] := ∑ k ∈ Finset.range p.1.natDegree, Polynomial.monomial k (qcoeff k)
  have hq_coeff : ∀ k : ℕ, qpoly.coeff k = qcoeff k := fun k ↦ by
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hlt
    · rfl
    · exact (hq_vanish k (Nat.le_of_not_lt hlt)).symm
  have hq_mem : qpoly ∈ reesSubalgebra F := fun k ↦ by
    rw [hq_coeff]
    exact (F k).neg_mem ((F k).smul_mem _ (Submodule.sum_mem (F k) fun i hi ↦ (F k).smul_mem _
      (mono F (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        ((mem_reesSubalgebra_iff F p.1).mp p.2 i))))
  refine Ideal.mem_span_singleton'.mpr ⟨⟨qpoly, hq_mem⟩, Subtype.ext ?_⟩; ext k
  change (qpoly * (Polynomial.X - Polynomial.C (algebraMap R A (u : R)))).coeff k = p.1.coeff k
  have hr : ∀ a : A, a * algebraMap R A (u : R) = (u : R) • a := fun a ↦
    (Algebra.commutes (u : R) a).symm.trans (Algebra.smul_def (u : R) a).symm
  cases k with
  | zero =>
    rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C,
      zero_sub, hr, hq_coeff]; simp [qcoeff, S, smul_smul]
  | succ k =>
    rw [Polynomial.coeff_mul_X_sub_C, hr, hq_coeff, hq_coeff]
    have hstep : -((u : R) • qcoeff (k + 1)) = ((u⁻¹ : Rˣ) : R) ^ (k + 1) • S (k + 1) := by
      simp only [qcoeff, smul_neg, neg_neg, smul_smul, pow_succ', ← mul_assoc, Units.mul_inv,
        one_mul]
    rw [sub_eq_add_neg, hstep, show S (k + 1) = S k + (u : R) ^ (k + 1) • p.1.coeff (k + 1) from
      Finset.sum_range_succ (n := k + 1) _, smul_add, smul_smul, ← mul_pow, Units.inv_mul,
      one_pow, one_smul]; simp [qcoeff]

/-- Generic-fiber `R`-algebra isomorphism at a unit `u : Rˣ` for an exhaustive filtration `F`. -/
noncomputable def reesQuotParamSubUnitEquiv [IsExhaustive F] (u : Rˣ) :
    (reesSubalgebra F ⧸
      Ideal.span ({reesParam F - algebraMap R (reesSubalgebra F) (u : R)} :
        Set (reesSubalgebra F))) ≃ₐ[R] A :=
  quotSpanAlgEquiv _ (reesEvalHom F (u : R)) (ker_reesEvalHom_unit F u)
    (reesEvalHom_unit_surjective F u)

@[simp]
theorem reesQuotParamSubUnitEquiv_mk [IsExhaustive F] (u : Rˣ) (p : reesSubalgebra F) :
    reesQuotParamSubUnitEquiv F u (Ideal.Quotient.mk _ p) = reesEvalHom F (u : R) p := by rfl

/-- Canonical generic-fiber `R`-algebra isomorphism at `t = 1` for an exhaustive filtration `F`. -/
noncomputable def reesQuotParamSubOneEquiv [IsExhaustive F] :
    (reesSubalgebra F ⧸ Ideal.span ({reesParam F - 1} : Set (reesSubalgebra F))) ≃ₐ[R] A :=
  quotSpanAlgEquiv _ (reesEvalHom F 1)
    (by simpa only [Units.val_one, map_one] using ker_reesEvalHom_unit F 1)
    (by simpa only [Units.val_one] using reesEvalHom_unit_surjective F 1)

@[simp]
theorem reesQuotParamSubOneEquiv_mk [IsExhaustive F] (p : reesSubalgebra F) :
    reesQuotParamSubOneEquiv F (Ideal.Quotient.mk _ p) = reesEvalHom F 1 p := by rfl

/-- Canonical `R`-algebra homomorphism `R[X] →ₐ[R] reesSubalgebra F` sending `X` to
`reesParam F`. -/
noncomputable def reesPolyHom : R[X] →ₐ[R] reesSubalgebra F :=
  Polynomial.eval₂AlgHom (Algebra.ofId R (reesSubalgebra F)) (reesParam F) fun _ ↦
    Subring.mem_center_iff.mp (reesParam_mem_center F) _

@[simp]
theorem reesPolyHom_X : reesPolyHom F Polynomial.X = reesParam F :=
  Polynomial.eval₂_X _ _

theorem coe_reesPolyHom (f : R[X]) :
    (reesPolyHom F f : A[X]) = Polynomial.map (algebraMap R A) f := by
  have h : (reesSubalgebra F).val.comp (reesPolyHom F) =
      Polynomial.mapAlgHom (Algebra.ofId R A) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, reesPolyHom_X]
    change (reesParam F : A[X]) = Polynomial.map (algebraMap R A) Polynomial.X
    rw [coe_reesParam, Polynomial.map_X]
  exact DFunLike.congr_fun h f

/-- The `R[X]`-module structure on `reesSubalgebra F` sending `X` to `reesParam F`. -/
@[instance_reducible, expose] noncomputable def reesPolyModule : Module R[X] (reesSubalgebra F) :=
  Module.compHom (reesSubalgebra F) (reesPolyHom F).toRingHom

end ReesAlgebra

section ReesPolyFlat

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
  (F : ℕ → Submodule k A) [IsRingFiltration F (prev F)]

/-- Over a field `k`, `reesSubalgebra F` is torsion-free as a `k[X]`-module via `X ↦ t`. -/
theorem isTorsionFree_reesSubalgebra :
    @Module.IsTorsionFree k[X] (reesSubalgebra F) _ _ (reesPolyModule F) := by
  let _ : Module k[X] (reesSubalgebra F) := reesPolyModule F
  refine ⟨fun {f} hf p q hpq ↦ ?_⟩
  rw [← sub_eq_zero, ← smul_sub] at hpq
  by_contra hpne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hpne
  have h1 : (p - q).1 ≠ 0 := fun h ↦ hsub (Subtype.ext h)
  have hmul0 : Polynomial.map (algebraMap k A) f * (p - q).1 = 0 := by
    have hcoe := congrArg Subtype.val hpq
    change ((reesPolyHom F f * (p - q) : reesSubalgebra F) : A[X]) = 0 at hcoe
    rwa [Subalgebra.coe_mul, coe_reesPolyHom] at hcoe
  have hcoeff := congrArg (fun g : A[X] ↦ g.coeff (f.natDegree + (p - q).1.natDegree)) hmul0
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (f.natDegree, (p - q).1.natDegree)
    (fun ⟨i, j⟩ hij hne ↦ by
      have hij' : i + j = f.natDegree + (p - q).1.natDegree := Finset.mem_antidiagonal.mp hij
      by_cases hi : f.natDegree < i
      · simp [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hi]
      · have hj : (p - q).1.natDegree < j := by
          by_contra hle; apply hne; ext <;> omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero])
    (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr rfl) hnot),
    Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
  change algebraMap k A f.leadingCoeff * (p - q).1.leadingCoeff = 0 at hcoeff
  have hlc : (p - q).1.leadingCoeff = 0 := by
    have := congrArg (algebraMap k A f.leadingCoeff⁻¹ * ·) hcoeff
    rw [← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero),
      map_one, one_mul, mul_zero] at this
    exact this
  exact h1 (Polynomial.leadingCoeff_eq_zero.mp hlc)

/-- Over a field `k`, `reesSubalgebra F` is flat as a `k[X]`-module via `X ↦ t`. -/
theorem flat_reesSubalgebra :
    @Module.Flat k[X] (reesSubalgebra F) _ _ (reesPolyModule F) := by
  let _ : Module k[X] (reesSubalgebra F) := reesPolyModule F
  have := isTorsionFree_reesSubalgebra F
  exact Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    ((Submodule.isTorsionFree_iff_torsion_eq_bot).mp inferInstance)

end ReesPolyFlat

section ReesFunctoriality

variable {R A B C : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B] [Ring C] [Algebra R C]
  {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B} {FC : ℕ → Submodule R C}
  [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] [IsRingFiltration FC (prev FC)]

/-- Functorial Rees algebra homomorphism `reesSubalgebra FA →ₐ[R] reesSubalgebra FB`. -/
noncomputable def reesMap {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) :
    reesSubalgebra FA →ₐ[R] reesSubalgebra FB :=
  ((Polynomial.mapAlgHom φ).comp (reesSubalgebra FA).val).codRestrict (reesSubalgebra FB)
    fun p n ↦ by
      change (Polynomial.mapAlgHom φ p.1).coeff n ∈ FB n
      rw [Polynomial.coeff_mapAlgHom_apply]
      exact (isFilteredAlgHom_iff FA FB φ).mp hφ n ((mem_reesSubalgebra_iff FA p.1).mp p.2 n)

@[simp, grind =]
theorem coe_reesMap {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) (p : reesSubalgebra FA) :
    (reesMap hφ p : B[X]) = Polynomial.map φ.toRingHom p.1 := by rfl

@[simp]
theorem reesMap_reesMonomial {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) (n : ℕ)
    (a : FA n) :
    reesMap hφ (reesMonomial FA n a) =
      reesMonomial FB n ⟨φ a.1, (isFilteredAlgHom_iff FA FB φ).mp hφ n a.2⟩ :=
  Subtype.ext (Polynomial.map_monomial φ.toRingHom)

@[simp]
theorem reesMap_reesParam {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) :
    reesMap hφ (reesParam FA) = reesParam FB := Subtype.ext (Polynomial.map_X φ.toRingHom)

@[simp]
theorem reesMap_id : reesMap (isFilteredAlgHom_id FA) = AlgHom.id R (reesSubalgebra FA) := by
  ext p n; exact congrArg (fun q : A[X] ↦ q.coeff n) Polynomial.map_id

/-- Functoriality of `reesMap` under composition of filtered algebra homomorphisms. -/
theorem reesMap_comp {ψ : B →ₐ[R] C} {φ : A →ₐ[R] B}
    (hψ : IsFilteredAlgHom FB FC ψ) (hφ : IsFilteredAlgHom FA FB φ) :
    reesMap (hψ.comp hφ) = (reesMap hψ).comp (reesMap hφ) := by
  ext p n
  exact congrArg (fun q : C[X] ↦ q.coeff n)
    (Polynomial.map_map φ.toRingHom ψ.toRingHom p.1).symm

/-- `reesMap hφ` intertwines `reesSymbolHom` and `mapAssociatedGraded`. -/
theorem reesSymbolHom_comp_reesMap {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) :
    (reesSymbolHom FB).comp (reesMap hφ) = (mapAssociatedGraded hφ).comp (reesSymbolHom FA) := by
  refine AlgHom.ext fun p ↦ ?_
  change reesSymbolHom FB (reesMap hφ p) = mapAssociatedGraded hφ (reesSymbolHom FA p)
  conv_lhs => rw [eq_sum_reesMonomial FA p]
  conv_rhs => rw [eq_sum_reesMonomial FA p]
  simp_rw [map_sum, reesMap_reesMonomial, reesSymbolHom_reesMonomial, mapAssociatedGraded_symbol]

/-- `reesMap hφ` intertwines scalar specialization: `ev_μ ∘ ℛ(φ) = φ ∘ ev_μ`. -/
theorem reesEvalHom_comp_reesMap {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) (μ : R) :
    (reesEvalHom FB μ).comp (reesMap hφ) = φ.comp (reesEvalHom FA μ) := by
  refine AlgHom.ext fun p ↦ ?_
  change reesEvalHom FB μ (reesMap hφ p) = φ (reesEvalHom FA μ p)
  conv_lhs => rw [eq_sum_reesMonomial FA p]
  conv_rhs => rw [eq_sum_reesMonomial FA p]
  simp_rw [map_sum, reesMap_reesMonomial, reesEvalHom_reesMonomial, map_smul]

/-- Explicit Rees algebra equivalence induced by a filtered `R`-algebra equivalence. -/
noncomputable def reesMapEquiv (e : A ≃ₐ[R] B) (he : IsFilteredAlgHom FA FB e.toAlgHom)
    (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) :
    reesSubalgebra FA ≃ₐ[R] reesSubalgebra FB :=
  AlgEquiv.ofAlgHom (reesMap he) (reesMap hesym)
    (by ext p n; simp [e.apply_symm_apply]) (by ext p n; simp [e.symm_apply_apply])

@[simp, grind =]
theorem coe_reesMapEquiv (e : A ≃ₐ[R] B) (he : IsFilteredAlgHom FA FB e.toAlgHom)
    (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) (p : reesSubalgebra FA) :
    (reesMapEquiv e he hesym p : B[X]) = Polynomial.map e.toRingHom p.1 := by rfl

@[simp]
theorem reesMapEquiv_symm (e : A ≃ₐ[R] B) (he : IsFilteredAlgHom FA FB e.toAlgHom)
    (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) :
    (reesMapEquiv e he hesym).symm = reesMapEquiv e.symm hesym he := by ext p; rfl

end ReesFunctoriality

/-! ### Exhaustive weight filtration and Rees Noetherian / domain permanence -/

section ReesWeight

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]

/-- Exhaustive weight filtration `V_n ℛ_F(A)` on `reesSubalgebra F`: elements `p` with
`p.coeff k = 0` for `k > n` and `p.coeff k ∈ F (n - k)` for `k ≤ n`. -/
@[expose] def reesWeightFiltration (n : ℕ) : Submodule R (reesSubalgebra F) where
  carrier := {p : reesSubalgebra F |
    (∀ k > n, p.1.coeff k = 0) ∧ ∀ k ≤ n, p.1.coeff k ∈ F (n - k)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ (F _).zero_mem⟩
  add_mem' {p q} hp hq := ⟨fun k hk ↦ by simp [hp.1 k hk, hq.1 k hk],
    fun k hk ↦ by simpa using (F _).add_mem (hp.2 k hk) (hq.2 k hk)⟩
  smul_mem' r {p} hp := ⟨fun k hk ↦ by simp [hp.1 k hk],
    fun k hk ↦ by simpa using (F _).smul_mem r (hp.2 k hk)⟩

/-- Definitional characterization of `reesWeightFiltration F n`. -/
theorem reesWeightFiltration_def (n : ℕ) :
    (reesWeightFiltration F n : Set (reesSubalgebra F)) =
      {p : reesSubalgebra F | (∀ k > n, p.1.coeff k = 0) ∧ ∀ k ≤ n, p.1.coeff k ∈ F (n - k)} :=
  rfl

@[grind =]
theorem mem_reesWeightFiltration_iff (n : ℕ) (p : reesSubalgebra F) :
    p ∈ reesWeightFiltration F n ↔
      (∀ k > n, p.1.coeff k = 0) ∧ ∀ k ≤ n, p.1.coeff k ∈ F (n - k) :=
  Iff.rfl

/-- Graded monoid structure on `reesWeightFiltration F`. -/
instance instGradedMonoidReesWeightFiltration :
    SetLike.GradedMonoid (reesWeightFiltration F) where
  one_mem := ⟨fun k hk ↦ by simp [Polynomial.coeff_one, hk.ne'],
    fun k hk ↦ by
      obtain rfl := Nat.le_zero.mp hk
      simpa using SetLike.one_mem_graded F⟩
  mul_mem {i j p q} hp hq := by
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [Subalgebra.coe_mul, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
      by_cases hi : i < x.1
      · simp [hp.1 x.1 hi]
      · simp [hq.1 x.2 (by omega)]
    · rw [Subalgebra.coe_mul, Polynomial.coeff_mul]
      refine Submodule.sum_mem _ fun x hx ↦ ?_
      have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
      by_cases hi : i < x.1
      · simp [hp.1 x.1 hi]
      · by_cases hj : j < x.2
        · simp [hq.1 x.2 hj]
        · have hadd : (i - x.1) + (j - x.2) = i + j - k := by omega
          exact hadd ▸ SetLike.mul_mem_graded (hp.2 x.1 (by omega)) (hq.2 x.2 (by omega))

/-- `reesWeightFiltration F` is an increasing ring filtration on `reesSubalgebra F`. -/
instance instIsRingFiltrationReesWeightFiltration :
    IsRingFiltration (reesWeightFiltration F) (prev (reesWeightFiltration F)) :=
  isRingFiltration fun m n hmn p hp ↦
    ⟨fun k hk ↦ hp.1 k (lt_of_le_of_lt hmn hk), fun k hk ↦ by
      by_cases hkm : m < k
      · rw [hp.1 k hkm]; exact (F _).zero_mem
      · exact mono F (by omega) (hp.2 k (by omega))⟩

/-- `reesWeightFiltration F` is unconditionally exhaustive on `reesSubalgebra F`. -/
instance instIsExhaustiveReesWeightFiltration : IsExhaustive (reesWeightFiltration F) :=
  (isExhaustive_iff_forall_exists_mem (mono (reesWeightFiltration F))).mpr fun p ↦
    ⟨2 * p.1.natDegree,
      fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      fun k hk ↦ by
        by_cases hkd : p.1.natDegree < k
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hkd]; exact (F _).zero_mem
        · exact mono F (by omega) ((mem_reesSubalgebra_iff F p.1).mp p.2 k)⟩

private lemma reesMonomial_mem_reesWeight {n k : ℕ} (hkn : k ≤ n) {a : A}
    (ha : a ∈ F (n - k)) (hak : a ∈ F k) :
    reesMonomial F k ⟨a, hak⟩ ∈ reesWeightFiltration F n := by
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · simp [Polynomial.coeff_monomial, show k ≠ m by omega]
  · rw [coe_reesMonomial]
    rcases eq_or_ne k m with rfl | hkm <;> simp [Polynomial.coeff_monomial, *]

private lemma reesParam_mem_reesWeight : reesParam F ∈ reesWeightFiltration F 1 := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp [Polynomial.coeff_X, show 1 ≠ k by omega]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
      simp [Polynomial.coeff_X, SetLike.one_mem_graded]

private lemma reesWeight_symbol_congr {m n : ℕ} (h : m = n) {p q : reesSubalgebra F}
    (hp : p ∈ reesWeightFiltration F m) (hq : q ∈ reesWeightFiltration F n) (hpq : p = q) :
    symbol (reesWeightFiltration F) m ⟨p, hp⟩ = symbol (reesWeightFiltration F) n ⟨q, hq⟩ := by
  subst h; subst hpq; rfl

private noncomputable def gradedPieceToReesWeight (d : ℕ) :
    GradedPiece F d →ₗ[R] GradedPiece (reesWeightFiltration F) (2 * d) :=
  Submodule.liftQ ((prev F d).comap (F d).subtype)
    { toFun := fun a ↦ principalSymbol (reesWeightFiltration F) (2 * d)
        ⟨reesMonomial F d a,
          reesMonomial_mem_reesWeight F (by omega) (by simp [Nat.two_mul, a.2]) a.2⟩
      map_add' := fun a b ↦ by
        rw [← map_add]; exact congrArg _ (Subtype.ext ((reesMonomial F d).map_add a b))
      map_smul' := fun r a ↦ by
        rw [← map_smul]; exact congrArg _ (Subtype.ext ((reesMonomial F d).map_smul r a)) }
    (fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, principalSymbol_eq_zero_iff]
      rw [Submodule.mem_comap, Submodule.subtype_apply] at ha
      cases d with
      | zero =>
        rw [prev_zero, Submodule.mem_bot] at ha ⊢
        exact Subtype.ext (by simp [ha])
      | succ m =>
        rw [prev_succ] at ha
        change reesMonomial F (m + 1) a ∈ prev (reesWeightFiltration F) ((2 * m + 1) + 1)
        rw [prev_succ]
        exact reesMonomial_mem_reesWeight F (by omega) (by simp [Nat.two_mul, ha]) a.2)

private noncomputable def associatedGradedToReesWeightLinear :
    AssociatedGraded F →ₗ[R] AssociatedGraded (reesWeightFiltration F) :=
  DirectSum.toModule R ℕ (AssociatedGraded (reesWeightFiltration F)) fun d ↦
    DirectSum.lof R ℕ (GradedPiece (reesWeightFiltration F)) (2 * d) ∘ₗ
      gradedPieceToReesWeight F d

private lemma associatedGradedToReesWeightLinear_symbol (d : ℕ) (a : F d) :
    associatedGradedToReesWeightLinear F (symbol F d a) =
      symbol (reesWeightFiltration F) (2 * d)
        ⟨reesMonomial F d a,
          reesMonomial_mem_reesWeight F (by omega) (by simp [Nat.two_mul, a.2]) a.2⟩ := by
  rw [symbol_def, associatedGradedToReesWeightLinear, LinearMap.comp_apply, DirectSum.toModule_lof,
    LinearMap.comp_apply]; rfl

private noncomputable def associatedGradedToReesWeight :
    AssociatedGraded F →ₐ[R] AssociatedGraded (reesWeightFiltration F) :=
  AlgHom.ofLinearMap (associatedGradedToReesWeightLinear F)
    (by
      rw [← symbol_one F, associatedGradedToReesWeightLinear_symbol,
        ← symbol_one (reesWeightFiltration F)]
      exact reesWeight_symbol_congr F rfl _ _ (Subtype.ext Polynomial.monomial_zero_one))
    (fun x y ↦ by
      induction x using DirectSum.induction_on with
      | zero => simp
      | add _ _ hx₁ hx₂ => rw [add_mul, map_add, map_add, hx₁, hx₂, add_mul]
      | of i u =>
        obtain ⟨a, rfl⟩ := principalSymbol_surjective F i u
        rw [← DirectSum.lof_eq_of R, lof_principalSymbol]
        induction y using DirectSum.induction_on with
        | zero => simp
        | add _ _ hy₁ hy₂ => rw [mul_add, map_add, map_add, hy₁, hy₂, mul_add]
        | of j v =>
          obtain ⟨b, rfl⟩ := principalSymbol_surjective F j v
          rw [← DirectSum.lof_eq_of R, lof_principalSymbol, symbol_mul_symbol,
            associatedGradedToReesWeightLinear_symbol, associatedGradedToReesWeightLinear_symbol,
            associatedGradedToReesWeightLinear_symbol, symbol_mul_symbol]
          exact reesWeight_symbol_congr F (by omega) _ _
            (reesMonomial_mul_reesMonomial F a b).symm)

private noncomputable def reesWeightParam : AssociatedGraded (reesWeightFiltration F) :=
  symbol (reesWeightFiltration F) 1 ⟨reesParam F, reesParam_mem_reesWeight F⟩

private lemma reesWeightParam_comm (u : AssociatedGraded (reesWeightFiltration F)) :
    Commute (reesWeightParam F) u := by
  induction u using DirectSum.induction_on with
  | zero => simp [Commute, SemiconjBy]
  | add _ _ hx hy => exact hx.add_right hy
  | of n w =>
    obtain ⟨p, rfl⟩ := principalSymbol_surjective (reesWeightFiltration F) n w
    change reesWeightParam F * symbol (reesWeightFiltration F) n p =
      symbol (reesWeightFiltration F) n p * reesWeightParam F
    rw [reesWeightParam, symbol_mul_symbol, symbol_mul_symbol]
    exact reesWeight_symbol_congr F (Nat.add_comm 1 n) _ _
      ((Subring.mem_center_iff.mp (reesParam_mem_center F) p.1).symm)

private noncomputable def polyToAssociatedGradedReesWeight :
    (AssociatedGraded F)[X] →ₐ[R] AssociatedGraded (reesWeightFiltration F) :=
  Polynomial.eval₂AlgHom (associatedGradedToReesWeight F) (reesWeightParam F)
    (fun _ ↦ (reesWeightParam_comm F _).symm)

private lemma polyToAssociatedGradedReesWeight_monomial (e d : ℕ) (a : F d) :
    polyToAssociatedGradedReesWeight F (Polynomial.monomial e (symbol F d a)) =
      symbol (reesWeightFiltration F) (2 * d + e)
        ⟨reesMonomial F (d + e) ⟨a.1, mono F (Nat.le_add_right d e) a.2⟩,
          reesMonomial_mem_reesWeight F (by omega) (by
            rw [show 2 * d + e - (d + e) = d by omega]; exact a.2) _⟩ := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
  have hc : polyToAssociatedGradedReesWeight F (Polynomial.C (symbol F d a)) =
      symbol (reesWeightFiltration F) (2 * d) ⟨reesMonomial F d a,
        reesMonomial_mem_reesWeight F (by omega) (by simp [Nat.two_mul, a.2]) a.2⟩ := by
    change Polynomial.eval₂ (associatedGradedToReesWeight F).toRingHom (reesWeightParam F)
      (Polynomial.C (symbol F d a)) = _
    rw [Polynomial.eval₂_C]
    exact associatedGradedToReesWeightLinear_symbol F d a
  have hX : polyToAssociatedGradedReesWeight F Polynomial.X = reesWeightParam F :=
    Polynomial.eval₂_X _ _
  have hx : (reesWeightParam F) ^ e = symbol (reesWeightFiltration F) e
      ⟨reesParam F ^ e, by
        induction e with
        | zero => simpa using SetLike.one_mem_graded (reesWeightFiltration F)
        | succ m ih =>
          rw [pow_succ]; exact SetLike.mul_mem_graded ih (reesParam_mem_reesWeight F)⟩ := by
    induction e with
    | zero => rw [pow_zero, ← symbol_one (reesWeightFiltration F)]; rfl
    | succ m ih =>
      rw [pow_succ, ih]; change _ * reesWeightParam F = _
      rw [reesWeightParam, symbol_mul_symbol]; rfl
  rw [hc, hX, hx, symbol_mul_symbol]
  exact reesWeight_symbol_congr F rfl _ _ (Subtype.ext (by
    change Polynomial.monomial d a.1 * (reesParam F : A[X]) ^ e =
      Polynomial.monomial (d + e) a.1
    rw [coe_reesParam, Polynomial.monomial_mul_X_pow]))

private noncomputable def reesWeightPieceToPoly (n : ℕ) :
    GradedPiece (reesWeightFiltration F) n →ₗ[R] (AssociatedGraded F)[X] :=
  Submodule.liftQ ((prev (reesWeightFiltration F) n).comap (reesWeightFiltration F n).subtype)
    { toFun := fun p ↦ ∑ d ∈ Finset.range (n / 2 + 1),
        Polynomial.monomial (n - 2 * d)
          (symbol F d ⟨p.1.1.coeff (n - d),
            mono F (by omega) (p.2.2 (n - d) (Nat.sub_le n d))⟩)
      map_add' := fun p q ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← map_add]
        exact congrArg (Polynomial.monomial (n - 2 * d)) (by
          rw [← map_add]; exact congrArg (symbol F d) (Subtype.ext (Polynomial.coeff_add _ _ _)))
      map_smul' := fun r p ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Polynomial.smul_monomial]
        exact congrArg (Polynomial.monomial (n - 2 * d)) (by
          rw [← map_smul]; exact congrArg (symbol F d) (Subtype.ext (by simp))) }
    (fun p hp ↦ by
      rw [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Submodule.mem_comap, Submodule.subtype_apply] at hp
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd' : 2 * d ≤ n := by have := Finset.mem_range.mp hd; omega
      cases n with
      | zero =>
        rw [prev_zero, Submodule.mem_bot] at hp
        simp [hp]
      | succ m =>
        rw [prev_succ] at hp
        cases d with
        | zero =>
          simp [hp.1 (m + 1) (Nat.lt_succ_self m)]
        | succ k =>
          have h2k : 2 * (k + 1) ≤ m + 1 := by have := Finset.mem_range.mp hd; omega
          have hmem : p.1.1.coeff (m + 1 - (k + 1)) ∈ prev F (k + 1) := by
            rw [prev_succ, show F k = F (m - (m + 1 - (k + 1))) from congrArg F (by omega)]
            exact hp.2 (m + 1 - (k + 1)) (by omega)
          rw [show (symbol F (k + 1) _ = 0) from (symbol_eq_zero_iff F _).mpr hmem,
            Polynomial.monomial_zero_right])

private noncomputable def associatedGradedReesWeightToPoly :
    AssociatedGraded (reesWeightFiltration F) →ₗ[R] (AssociatedGraded F)[X] :=
  DirectSum.toModule R ℕ (AssociatedGraded F)[X] fun n ↦
    reesWeightPieceToPoly F n

private lemma associatedGradedReesWeightToPoly_symbol (n : ℕ) (p : reesWeightFiltration F n) :
    associatedGradedReesWeightToPoly F (symbol (reesWeightFiltration F) n p) =
      ∑ d ∈ Finset.range (n / 2 + 1), Polynomial.monomial (n - 2 * d)
        (symbol F d ⟨p.1.1.coeff (n - d),
          mono F (by omega) (p.2.2 (n - d) (Nat.sub_le n d))⟩) := by
  rw [symbol_def, LinearMap.comp_apply, associatedGradedReesWeightToPoly,
    DirectSum.toModule_lof]; rfl

private lemma associatedGradedReesWeightToPoly_leftInv :
    Function.LeftInverse (associatedGradedReesWeightToPoly F)
      (polyToAssociatedGradedReesWeight F) := fun f ↦ by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial e u =>
    induction u using DirectSum.induction_on with
    | zero => simp
    | add _ _ hx hy =>
      rw [map_add (Polynomial.monomial e), map_add, map_add, hx, hy]
    | of d w =>
      obtain ⟨a, rfl⟩ := principalSymbol_surjective F d w
      rw [← DirectSum.lof_eq_of R, lof_principalSymbol, polyToAssociatedGradedReesWeight_monomial,
        associatedGradedReesWeightToPoly_symbol]
      rw [Finset.sum_eq_single d (fun d' hd' hne ↦ ?_) fun hnot ↦
          absurd (Finset.mem_range.mpr (by omega)) hnot]
      · simp only [coe_reesMonomial, Polynomial.coeff_monomial_same,
          show 2 * d + e - d = d + e by omega, show 2 * d + e - 2 * d = e by omega]
      · have hne' : d + e ≠ 2 * d + e - d' := by
          have := Finset.mem_range.mp hd'; omega
        simp [Polynomial.coeff_monomial, hne']

private lemma associatedGradedReesWeightToPoly_rightInv :
    Function.RightInverse (associatedGradedReesWeightToPoly F)
      (polyToAssociatedGradedReesWeight F) := fun u ↦ by
  induction u using DirectSum.induction_on with
  | zero => simp
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | of n w =>
    obtain ⟨p, rfl⟩ := principalSymbol_surjective (reesWeightFiltration F) n w
    rw [← DirectSum.lof_eq_of R, lof_principalSymbol]
    let term : Fin (n + 1) → reesWeightFiltration F n := fun k ↦
      ⟨reesMonomial F k.1 ⟨p.1.1.coeff k.1, (mem_reesSubalgebra_iff F p.1.1).mp p.1.2 k.1⟩,
        reesMonomial_mem_reesWeight F (Nat.lt_succ_iff.mp k.isLt)
          (p.2.2 k.1 (Nat.lt_succ_iff.mp k.isLt)) _⟩
    have hp_sum : p = ∑ k : Fin (n + 1), term k := by
      ext1; ext1; ext m
      change (p.1.1 : A[X]).coeff m = ((reesSubalgebra F).val
        ((reesWeightFiltration F n).subtype (∑ k : Fin (n + 1), term k))).coeff m
      rw [map_sum (reesWeightFiltration F n).subtype, map_sum (reesSubalgebra F).val,
        Polynomial.finsetSum_coeff]
      by_cases hm : m ≤ n
      · rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩
          (fun k _ hne ↦ by
            simp [term, Polynomial.coeff_monomial, show (k : ℕ) ≠ m from Fin.val_ne_of_ne hne])
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp [term]
      · rw [p.2.1 m (Nat.lt_of_not_ge hm)]
        exact (Finset.sum_eq_zero fun k _ ↦ by
          simp [term, Polynomial.coeff_monomial, show (k : ℕ) ≠ m by have := k.isLt; omega]).symm
    rw [hp_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    by_cases h2k : 2 * (k : ℕ) < n
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hprev : (term k).1 ∈ prev (reesWeightFiltration F) n := by
        subst hm; rw [prev_succ]
        exact reesMonomial_mem_reesWeight F (by omega)
          (mono F (by omega) ((mem_reesSubalgebra_iff F p.1.1).mp p.1.2 k.1)) _
      have h0 : symbol (reesWeightFiltration F) n (term k) = 0 :=
        (symbol_eq_zero_iff (reesWeightFiltration F) _).mpr hprev
      rw [h0, map_zero, map_zero]
    · rw [associatedGradedReesWeightToPoly_symbol,
        Finset.sum_eq_single (n - k.1)
          (fun d' hd' hne ↦ by
            have := Finset.mem_range.mp hd'
            simp [term, Polynomial.coeff_monomial, show (k : ℕ) ≠ n - d' by omega])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      have hterm_eq : (Polynomial.monomial (n - 2 * (n - k.1)))
          (symbol F (n - k.1) ⟨(term k).1.1.coeff (n - (n - k.1)),
            mono F (by omega) ((term k).2.2 (n - (n - k.1)) (Nat.sub_le n (n - k.1)))⟩) =
          Polynomial.monomial (n - 2 * (n - k.1)) (symbol F (n - k.1) ⟨p.1.1.coeff k.1,
            mono F (by omega) (p.2.2 k.1 hk)⟩) := by
        refine congrArg (Polynomial.monomial _) (congrArg (symbol F (n - k.1)) (Subtype.ext ?_))
        simp [term, coe_reesMonomial, show n - (n - k.1) = k.1 by omega]
      rw [hterm_eq, polyToAssociatedGradedReesWeight_monomial]
      exact reesWeight_symbol_congr F (by omega) _ _ (Subtype.ext (by
        simp [coe_reesMonomial, show n - k.1 + (n - 2 * (n - k.1)) = k.1 by omega]))

/-- **Weighted associated graded polynomial isomorphism**: for any increasing algebra filtration
`F` (without assuming exhaustivity), `AssociatedGraded (reesWeightFiltration F) ≃ₐ[R]
(AssociatedGraded F)[X]`. -/
noncomputable def associatedGradedReesWeightEquiv :
    AssociatedGraded (reesWeightFiltration F) ≃ₐ[R] (AssociatedGraded F)[X] :=
  (AlgEquiv.ofBijective (polyToAssociatedGradedReesWeight F)
    ⟨(associatedGradedReesWeightToPoly_leftInv F).injective,
      (associatedGradedReesWeightToPoly_rightInv F).surjective⟩).symm

/-- Explicit formula for `associatedGradedReesWeightEquiv F` on homogeneous weighted symbols. -/
theorem associatedGradedReesWeightEquiv_symbol {n : ℕ} (p : reesWeightFiltration F n) :
    associatedGradedReesWeightEquiv F (symbol (reesWeightFiltration F) n p) =
      ∑ d ∈ Finset.range (n / 2 + 1), Polynomial.monomial (n - 2 * d)
        (symbol F d ⟨p.1.1.coeff (n - d),
          mono F (by omega) (p.2.2 (n - d) (Nat.sub_le n d))⟩) := by
  have h := associatedGradedReesWeightToPoly_rightInv F (symbol (reesWeightFiltration F) n p)
  change (associatedGradedReesWeightEquiv F).symm
      (associatedGradedReesWeightToPoly F (symbol (reesWeightFiltration F) n p)) =
      symbol (reesWeightFiltration F) n p at h
  have h' := congrArg (associatedGradedReesWeightEquiv F) h
  rw [(associatedGradedReesWeightEquiv F).apply_symm_apply] at h'
  exact h'.symm.trans (associatedGradedReesWeightToPoly_symbol F n p)

/-- **Unconditional left Noetherian equivalence**: `reesSubalgebra F` is left Noetherian iff
`AssociatedGraded F` is left Noetherian (without assuming exhaustivity). -/
theorem isNoetherianRing_reesSubalgebra_iff :
    IsNoetherianRing (reesSubalgebra F) ↔ IsNoetherianRing (AssociatedGraded F) := by
  refine ⟨fun _ ↦ isNoetherianRing_of_surjective (reesSubalgebra F) (AssociatedGraded F)
    (reesSymbolHom F).toRingHom (reesSymbolHom_surjective F), fun _ ↦ ?_⟩
  have : IsNoetherianRing (AssociatedGraded F)[X] := PaperLib.Polynomial.isNoetherianRing_of_ring
  have : IsNoetherianRing (AssociatedGraded (reesWeightFiltration F)) :=
    isNoetherianRing_of_ringEquiv (AssociatedGraded F)[X]
      (associatedGradedReesWeightEquiv F).symm.toRingEquiv
  exact isNoetherianRing_of_associatedGraded (reesWeightFiltration F)

/-- **Zero-divisor permanence for Rees algebras**: if `AssociatedGraded F` has no zero divisors,
then `reesSubalgebra F` has no zero divisors (without assuming exhaustivity). -/
theorem noZeroDivisors_reesSubalgebra_of_associatedGraded
    [NoZeroDivisors (AssociatedGraded F)] : NoZeroDivisors (reesSubalgebra F) := by
  have : NoZeroDivisors (AssociatedGraded (reesWeightFiltration F)) :=
    (associatedGradedReesWeightEquiv F).toMulEquiv.noZeroDivisors (AssociatedGraded F)[X]
  exact noZeroDivisors_of_associatedGraded (reesWeightFiltration F)

/-- **Domain permanence for Rees algebras**: if `AssociatedGraded F` is a domain, then
`reesSubalgebra F` is a domain (without assuming exhaustivity). -/
theorem isDomain_reesSubalgebra_of_associatedGraded
    [IsDomain (AssociatedGraded F)] : IsDomain (reesSubalgebra F) := by
  have : IsDomain (AssociatedGraded (reesWeightFiltration F)) :=
    Function.Injective.isDomain (associatedGradedReesWeightEquiv F).toRingHom
      (associatedGradedReesWeightEquiv F).injective
  exact isDomain_of_associatedGraded (reesWeightFiltration F)

end ReesWeight

section NonReducedGradedWitness

/-- Twice-degree filtration on `R[X]`: `F 0 = R` and `F (n + 1) = R[X]_{\le 2n + 1}`. -/
noncomputable def twiceDegFiltration (R : Type*) [CommRing R] : ℕ → Submodule R R[X]
  | 0 => Polynomial.degreeLE R 0
  | n + 1 => Polynomial.degreeLE R (2 * n + 1)

private lemma twiceDegFiltration_mono (R : Type*) [CommRing R] :
    Monotone (twiceDegFiltration R) := fun m n hmn ↦ by
  cases m with
  | zero => cases n with
    | zero => exact le_rfl
    | succ k =>
      rw [twiceDegFiltration, twiceDegFiltration]
      exact Polynomial.degreeLE_mono (by norm_cast; omega)
  | succ m => cases n with
    | zero => omega
    | succ k =>
      rw [twiceDegFiltration, twiceDegFiltration]
      exact Polynomial.degreeLE_mono (by norm_cast; omega)

instance instGradedMonoidTwiceDegFiltration (R : Type*) [CommRing R] :
    SetLike.GradedMonoid (twiceDegFiltration R) where
  one_mem := Polynomial.mem_degreeLE.mpr Polynomial.degree_one_le
  mul_mem {i j p q} hp hq := by
    cases i with
    | zero => cases j with
      | zero =>
        refine Polynomial.mem_degreeLE.mpr ((Polynomial.degree_mul_le p q).trans ?_)
        simpa using add_le_add (Polynomial.mem_degreeLE.mp hp) (Polynomial.mem_degreeLE.mp hq)
      | succ n =>
        refine Polynomial.mem_degreeLE.mpr ((Polynomial.degree_mul_le p q).trans ?_)
        simpa using add_le_add (Polynomial.mem_degreeLE.mp hp) (Polynomial.mem_degreeLE.mp hq)
    | succ m => cases j with
      | zero =>
        refine Polynomial.mem_degreeLE.mpr ((Polynomial.degree_mul_le p q).trans ?_)
        simpa using add_le_add (Polynomial.mem_degreeLE.mp hp) (Polynomial.mem_degreeLE.mp hq)
      | succ n =>
        rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega]
        refine Polynomial.mem_degreeLE.mpr ((Polynomial.degree_mul_le p q).trans ?_)
        have := add_le_add (Polynomial.mem_degreeLE.mp hp) (Polynomial.mem_degreeLE.mp hq)
        exact this.trans (by norm_cast; omega)

instance instIsRingFiltrationTwiceDegFiltration (R : Type*) [CommRing R] :
    IsRingFiltration (twiceDegFiltration R) (prev (twiceDegFiltration R)) :=
  isRingFiltration (twiceDegFiltration_mono R)

instance instIsExhaustiveTwiceDegFiltration (R : Type*) [CommRing R] :
    IsExhaustive (twiceDegFiltration R) :=
  (isExhaustive_iff_forall_exists_mem (twiceDegFiltration_mono R)).mpr fun p ↦
    ⟨p.natDegree + 1, Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_le_natDegree.trans (by norm_cast; omega))⟩

/-- Over any integral domain `R`, `reesSubalgebra (twiceDegFiltration R)` is an integral domain
while `symbol (twiceDegFiltration R) 2 (X ^ 2)` is nonzero and square-zero. -/
theorem isDomain_reesSubalgebra_twiceDegFiltration_and_nilpotent_symbol (R : Type*) [CommRing R]
    [IsDomain R] :
    IsDomain (reesSubalgebra (twiceDegFiltration R)) ∧
      ∃ x : twiceDegFiltration R 2, (x : R[X]) = Polynomial.X ^ 2 ∧
        symbol (twiceDegFiltration R) 2 x ≠ 0 ∧
        symbol (twiceDegFiltration R) 2 x ^ 2 = 0 := by
  have hx2 : (Polynomial.X ^ 2 : R[X]) ∈ twiceDegFiltration R 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, twiceDegFiltration, Polynomial.mem_degreeLE]
    exact (Polynomial.degree_X_pow_le 2).trans (by norm_cast)
  have hx2_ne : (Polynomial.X ^ 2 : R[X]) ∉ prev (twiceDegFiltration R) 2 := by
    rw [prev_succ, twiceDegFiltration, Polynomial.mem_degreeLE, Polynomial.degree_X_pow]
    norm_cast
  have hx4 : (Polynomial.X ^ 4 : R[X]) ∈ prev (twiceDegFiltration R) 4 := by
    rw [prev_succ, twiceDegFiltration, Polynomial.mem_degreeLE]
    exact (Polynomial.degree_X_pow_le 4).trans (by norm_cast)
  refine ⟨inferInstance, ⟨Polynomial.X ^ 2, hx2⟩, rfl,
    mt (symbol_eq_zero_iff (twiceDegFiltration R) _).mp hx2_ne, ?_⟩
  rw [sq, symbol_mul_symbol, symbol_eq_zero_iff]
  simpa [show (2 : ℕ) + 2 = 4 by rfl, show (Polynomial.X ^ 2 : R[X]) * Polynomial.X ^ 2 =
    Polynomial.X ^ 4 by ring] using hx4

end NonReducedGradedWitness

end PaperLib.RingTheory.FilteredAlgebra
