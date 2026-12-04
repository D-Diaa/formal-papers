/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.KoszulComplex.ExtResolution
public import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Koszul Resolution and `Ext`-Concentration of the Polynomial Augmentation Ideal

For an arbitrary commutative ring `k`, left multiplication by the indeterminate `X` on the
univariate polynomial ring `k[X]` is an injective `k[X]`-linear endomorphism without any
integral-domain or nontriviality assumption on `k`. Consequently, `X` is a regular element of
`k[X]` and the length-`1` sequence `(X)` is weakly `k[X]`-regular.

Specializing the Koszul projective resolution and Poincaré self-duality of
`PaperLib.RingTheory.KoszulComplex.ExtResolution` to the singleton weakly regular sequence `(X)`
computes `Ext^j_{k[X]}(k[X] ⧸ (X), k[X])` in all cohomological degrees: it vanishes for every
`j ≠ 1`, is canonically isomorphic as a `k[X]`-module to `k[X] ⧸ (X)` in degree `1`, and is
`k`-linearly equivalent to `k` via the augmentation quotient equivalence `k[X] ⧸ (X) ≃ₐ[k] k`.
Finally, for any nontrivial commutative ring `k`, any `ℕ`-graded family of `k`-modules that
vanishes away from a degree `r₁` and is `k`-linearly equivalent to `k` in degree `r₂` forces
`r₁ = r₂`.

## Main definitions

* `PaperLib.RingTheory.Polynomial.mulXLinearMap`: left multiplication by `X` as a
  `k[X]`-linear endomorphism of `k[X]`.
* `PaperLib.RingTheory.Polynomial.quotientSpanXAlgEquiv`: the canonical `k`-algebra equivalence
  `(k[X] ⧸ (X)) ≃ₐ[k] k` induced by evaluation at `0`.
* `PaperLib.RingTheory.Polynomial.extQuotientSpanXSelfOneIso`: the canonical
  `ModuleCat (Polynomial k)` isomorphism `Ext^1_{k[X]}(k[X] ⧸ (X), k[X]) ≅ k[X] ⧸ (X)`.
* `PaperLib.RingTheory.Polynomial.extQuotientSpanXSelfOneLinearEquiv`: the `k`-linear
  equivalence `Ext^1_{k[X]}(k[X] ⧸ (X), k[X]) ≃ₗ[k] k`.

## Main results

* `PaperLib.RingTheory.Polynomial.ker_mulXLinearMap`,
  `PaperLib.RingTheory.Polynomial.isSMulRegular_X`, and
  `PaperLib.RingTheory.Polynomial.isWeaklyRegular_singleton_X`: injectivity of multiplication by
  `X` and weak regularity of `(X)` in `k[X]` over an arbitrary commutative ring `k`.
* `PaperLib.RingTheory.Polynomial.ext_quotientSpanX_self_isZero_of_ne_one`: vanishing of
  `Ext^j_{k[X]}(k[X] ⧸ (X), k[X])` for all `j ≠ 1`.
* `PaperLib.RingTheory.Polynomial.ext_concentration_degree_unique`: uniqueness of the
  concentration degree for a graded family of `k`-modules over a nontrivial commutative ring `k`.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics **38**, Cambridge University Press, 1994, ISBN 0-521-43500-5, MR1269324,
  `doi:10.1017/cbo9781139644136`.
* William G. Dwyer, John P. C. Greenlees, and Srikanth Iyengar, *Duality in algebra and
  topology*, Advances in Mathematics **200** (2006), no. 2, 357–402,
  `doi:10.1016/j.aim.2005.11.004`.

## Tags

polynomial ring, augmentation ideal, Koszul complex, regular sequence, Ext, Gorenstein duality
-/

public section

noncomputable section

universe u v

namespace PaperLib.RingTheory.Polynomial

open CategoryTheory Limits Opposite
open scoped ModuleCat.Algebra

/-- Left multiplication by `Polynomial.X` as a `Polynomial k`-linear endomorphism of
`Polynomial k`. -/
@[expose]
def mulXLinearMap (k : Type u) [CommRing k] : Polynomial k →ₗ[Polynomial k] Polynomial k :=
  LinearMap.mulLeft (Polynomial k) Polynomial.X

/-- Evaluating `mulXLinearMap k` at `p` yields `Polynomial.X * p`. -/
@[simp]
theorem mulXLinearMap_apply (k : Type u) [CommRing k] (p : Polynomial k) :
    mulXLinearMap k p = Polynomial.X * p :=
  rfl

/-- Over an arbitrary commutative ring `k`, multiplication by `Polynomial.X` on `Polynomial k`
has trivial kernel. -/
theorem ker_mulXLinearMap (k : Type u) [CommRing k] : LinearMap.ker (mulXLinearMap k) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro p q hpq
  ext n
  have h := congrArg (fun f : Polynomial k ↦ f.coeff (n + 1)) hpq
  simpa only [mulXLinearMap_apply, Polynomial.coeff_X_mul] using h

/-- Over an arbitrary commutative ring `k`, `Polynomial.X` is a regular element of
`Polynomial k`. -/
theorem isSMulRegular_X (k : Type u) [CommRing k] :
    IsSMulRegular (Polynomial k) (Polynomial.X : Polynomial k) := by
  intro p q hpq
  exact (LinearMap.ker_eq_bot.mp (ker_mulXLinearMap k)) hpq

/-- Over an arbitrary commutative ring `k`, the length-`1` sequence `(X)` is weakly regular on
`Polynomial k`. -/
theorem isWeaklyRegular_singleton_X (k : Type u) [CommRing k] :
    _root_.RingTheory.Sequence.IsWeaklyRegular (Polynomial k)
      (List.ofFn (![Polynomial.X] : Fin 1 → Polynomial k)) := by
  rw [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero,
    _root_.RingTheory.Sequence.isWeaklyRegular_cons_iff]
  exact ⟨isSMulRegular_X k, _root_.RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩

/-- The canonical `k`-algebra equivalence `(Polynomial k ⧸ (X)) ≃ₐ[k] k` induced by evaluation
at `0`. -/
def quotientSpanXAlgEquiv (k : Type u) [CommRing k] :
    (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k))) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (by simp only [map_zero, sub_zero])).trans
    (Polynomial.quotientSpanXSubCAlgEquiv (0 : k))

/-- On a quotient class `Ideal.Quotient.mk _ p`, `quotientSpanXAlgEquiv k` extracts the constant
coefficient `p.coeff 0`. -/
@[simp]
theorem quotientSpanXAlgEquiv_mk (k : Type u) [CommRing k] (p : Polynomial k) :
    quotientSpanXAlgEquiv k (Ideal.Quotient.mk _ p) = p.coeff 0 := by
  change Polynomial.quotientSpanXSubCAlgEquiv (0 : k) (Ideal.Quotient.mk _ p) = p.coeff 0
  rw [Polynomial.quotientSpanXSubCAlgEquiv_mk, Polynomial.coeff_zero_eq_eval_zero]

/-- The inverse of `quotientSpanXAlgEquiv k` sends `a : k` to the class of the constant
polynomial `Polynomial.C a`. -/
@[simp]
theorem quotientSpanXAlgEquiv_symm_apply (k : Type u) [CommRing k] (a : k) :
    (quotientSpanXAlgEquiv k).symm a = Ideal.Quotient.mk _ (Polynomial.C a) := by
  apply (quotientSpanXAlgEquiv k).injective
  rw [AlgEquiv.apply_symm_apply, quotientSpanXAlgEquiv_mk, Polynomial.coeff_C_zero]

private theorem span_range_singleton_X_eq (k : Type u) [CommRing k] :
    Ideal.span (Set.range (![Polynomial.X] : Fin 1 → Polynomial k)) =
      Ideal.span ({Polynomial.X} : Set (Polynomial k)) := by
  congr 1
  ext p
  simp only [Set.mem_range, Fin.exists_fin_one, Matrix.cons_val_zero, Set.mem_singleton_iff,
    eq_comm]

private def quotientSpanRangeXIso (k : Type u) [CommRing k] :
    ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span (Set.range (![Polynomial.X] : Fin 1 → Polynomial k))) ≅
      ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k))) :=
  (Submodule.quotEquivOfEq _ _ (span_range_singleton_X_eq k)).toModuleIso

/-- Over an arbitrary commutative ring `k`, `Ext^j_{k[X]}(k[X] ⧸ (X), k[X])` vanishes in every
cohomological degree `j ≠ 1`. -/
theorem ext_quotientSpanX_self_isZero_of_ne_one (k : Type u) [CommRing k] {j : ℕ}
    (hj : j ≠ 1) :
    Limits.IsZero (((_root_.Ext (Polynomial k) (ModuleCat.{u} (Polynomial k)) j).obj
      (Opposite.op (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k)))))).obj
      (ModuleCat.of (Polynomial k) (Polynomial k))) := by
  have hzero := _root_.RingTheory.Koszul.extSelf_isZero_of_ne
    (![Polynomial.X] : Fin 1 → Polynomial k) (isWeaklyRegular_singleton_X k) hj
  have hiso := (((_root_.Ext (Polynomial k) (ModuleCat.{u} (Polynomial k)) j).mapIso
    (quotientSpanRangeXIso k).symm.op).app (ModuleCat.of (Polynomial k) (Polynomial k)))
  exact Limits.IsZero.of_iso hzero hiso.symm

/-- Over an arbitrary commutative ring `k`, `Ext^1_{k[X]}(k[X] ⧸ (X), k[X])` is canonically
isomorphic in `ModuleCat.{u} (Polynomial k)` to `k[X] ⧸ (X)`. -/
def extQuotientSpanXSelfOneIso (k : Type u) [CommRing k] :
    ((_root_.Ext (Polynomial k) (ModuleCat.{u} (Polynomial k)) 1).obj
      (Opposite.op (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k)))))).obj
      (ModuleCat.of (Polynomial k) (Polynomial k)) ≅
      ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k))) :=
  (((_root_.Ext (Polynomial k) (ModuleCat.{u} (Polynomial k)) 1).mapIso
      (quotientSpanRangeXIso k).op).app (ModuleCat.of (Polynomial k) (Polynomial k))) ≪≫
    _root_.RingTheory.Koszul.extSelfTopIso (![Polynomial.X] : Fin 1 → Polynomial k)
      (isWeaklyRegular_singleton_X k) ≪≫
    quotientSpanRangeXIso k

/-- Over an arbitrary commutative ring `k`, restricting scalars along `k → k[X]` and composing
with `quotientSpanXAlgEquiv k` gives a `k`-linear equivalence
`Ext^1_{k[X]}(k[X] ⧸ (X), k[X]) ≃ₗ[k] k`. -/
def extQuotientSpanXSelfOneLinearEquiv (k : Type u) [CommRing k] :
    ((_root_.Ext (Polynomial k) (ModuleCat.{u} (Polynomial k)) 1).obj
      (Opposite.op (ModuleCat.of (Polynomial k)
        (Polynomial k ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial k)))))).obj
      (ModuleCat.of (Polynomial k) (Polynomial k)) ≃ₗ[k] k :=
  ((extQuotientSpanXSelfOneIso k).toLinearEquiv.restrictScalars k).trans
    (quotientSpanXAlgEquiv k).toLinearEquiv

/-- If `k` is a nontrivial commutative ring and an `ℕ`-indexed family of `k`-modules vanishes
outside degree `r₁` while being `k`-linearly equivalent to `k` in degree `r₂`, then `r₁ = r₂`. -/
theorem ext_concentration_degree_unique {k : Type u} [CommRing k] [Nontrivial k]
    (E : ℕ → Type v) [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] {r₁ r₂ : ℕ}
    (hvan₁ : ∀ i : ℕ, i ≠ r₁ → Subsingleton (E i)) (hiso₂ : Nonempty (E r₂ ≃ₗ[k] k)) :
    r₁ = r₂ := by
  by_contra hne
  obtain ⟨e⟩ := hiso₂
  have hsub : Subsingleton (E r₂) := hvan₁ r₂ (Ne.symm hne)
  have hk : Subsingleton k := e.symm.toEquiv.subsingleton
  exact not_subsingleton k hk

/-- Non-vacuity witness over `ℤ`: `Ext^0_{ℤ[X]}(ℤ[X] ⧸ (X), ℤ[X])` vanishes while
`Ext^1_{ℤ[X]}(ℤ[X] ⧸ (X), ℤ[X])` is nontrivial. -/
example :
    Limits.IsZero (((_root_.Ext (Polynomial ℤ) (ModuleCat.{0} (Polynomial ℤ)) 0).obj
      (Opposite.op (ModuleCat.of (Polynomial ℤ)
        (Polynomial ℤ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℤ)))))).obj
      (ModuleCat.of (Polynomial ℤ) (Polynomial ℤ))) ∧
    Nontrivial (((_root_.Ext (Polynomial ℤ) (ModuleCat.{0} (Polynomial ℤ)) 1).obj
      (Opposite.op (ModuleCat.of (Polynomial ℤ)
        (Polynomial ℤ ⧸ Ideal.span ({Polynomial.X} : Set (Polynomial ℤ)))))).obj
      (ModuleCat.of (Polynomial ℤ) (Polynomial ℤ))) :=
  ⟨ext_quotientSpanX_self_isZero_of_ne_one ℤ (by decide),
    (extQuotientSpanXSelfOneLinearEquiv ℤ).toEquiv.nontrivial_congr.mpr inferInstance⟩

end PaperLib.RingTheory.Polynomial

end

end
