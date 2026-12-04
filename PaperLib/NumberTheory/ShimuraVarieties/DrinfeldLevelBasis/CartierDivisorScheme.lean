module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Tactic.Ring

/-!
# Katz–Mazur Sum-of-Sections Effective Cartier Divisors on the Relative Affine Line

This module formalizes the algebraic core of Katz–Mazur's theory of finite effective Cartier
divisors and full sets of sections over arbitrary commutative base rings `R` (N. M. Katz and
B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies 108, Princeton
University Press, 1985, Ch. 1, §1.2–1.3 and §1.8–1.10) on the local coordinate chart
`𝔸¹_R = Spec(R[X])`:

1. **Sum-of-sections Cartier divisor polynomial (`cartierDivisorPoly`)**: monicity, regularity in
   `(Polynomial R)⁰`, degree `|ι|`, Vieta formulas, reindexing invariance, base-change
   functoriality along `φ : R →+* S`, and disjoint-union additivity over `ι₁ ⊕ ι₂`.
2. **Closed subscheme inclusion & monic degree rigidity (`IsSubCartierDivisor`,
   `IsExactCartierDivisor`)**: Euclidean remainder and `AdjoinRoot` coordinate-ring equivalences,
   and Katz–Mazur monic degree rigidity over arbitrary commutative rings.
3. **Regular-difference, étale unit-difference, and integral-domain criteria**: unified
   equivalence with pointwise vanishing `∀ i, T.eval (x i) = 0` when pairwise differences belong
   to `R⁰`, specializing to `IsUnit (x i - x j)` over arbitrary rings and injective families over
   integral domains.
4. **Newton two-point remainder, `DualNumber R` deformations, and `ZMod 4` nilpotent sharpness**:
   divided-difference remainder identity, universal `{0, ε}` obstruction on `X²`, Katz–Mazur's
   `{0, 2}` witness on `X²` over `ZMod 4` with mod-`2` collapse, and concrete positive witnesses.

## Main declarations

* `ShimuraVarieties.CartierDivisor.cartierDivisorPoly`: monic Cartier divisor polynomial
  `∏ i : ι, (X - C (x i))` of a finite family `x : ι → R`.
* `ShimuraVarieties.CartierDivisor.IsSubCartierDivisor` and
  `ShimuraVarieties.CartierDivisor.IsExactCartierDivisor`: schematic Cartier divisor inclusion
  `cartierDivisorPoly x ∣ T` and exact equality `cartierDivisorPoly x = T`.
* `ShimuraVarieties.CartierDivisor.subCartierDivisorAlgHom`,
  `ShimuraVarieties.CartierDivisor.exactCartierDivisorAlgEquiv`, and
  `ShimuraVarieties.CartierDivisor.powerBasis_adjoinRoot_cartierDivisorPoly_dim`: coordinate-ring
  morphisms and free `R`-rank `|ι|` on `AdjoinRoot`.
* `ShimuraVarieties.CartierDivisor.isSubCartierDivisor_iff_isExactCartierDivisor_of_monic`:
  Katz–Mazur monic degree rigidity over arbitrary commutative rings.
* `ShimuraVarieties.CartierDivisor.isSubCartierDivisor_iff_forall_eval_eq_zero_of_isUnit_sub` and
  `ShimuraVarieties.CartierDivisor.isSubCartierDivisor_iff_forall_eval_eq_zero_of_injective`:
  étale unit-difference and integral-domain criteria.
* `ShimuraVarieties.CartierDivisor.modByMonic_cartierDivisorPoly_fin_two`: two-point Newton
  interpolation remainder modulo `cartierDivisorPoly x`.
* `ShimuraVarieties.CartierDivisor.not_isSubCartierDivisor_dualNilpotentPair_sq` and
  `ShimuraVarieties.CartierDivisor.not_isSubCartierDivisor_zmod4NilpotentPair_sq`: `DualNumber R`
  and `ZMod 4` nilpotent sharpness witnesses on `X²`, paired with concrete positive witnesses
  `isExactCartierDivisor_intSignedTriple`, `isExactCartierDivisor_zmod2CollapsedOrigin`,
  `isExactCartierDivisor_zmod2CollapsedUnit`, and `isExactCartierDivisor_zmod4EtalePair`.
-/

@[expose] public section

namespace ShimuraVarieties.CartierDivisor

open Polynomial
open scoped nonZeroDivisors

-- 1. Sum-of-sections effective Cartier divisor polynomial

section CartierDivisorPoly

variable {R S : Type*} [CommRing R] [CommRing S]
variable {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]

/-- The Katz–Mazur sum-of-sections effective Cartier divisor polynomial
`P_div(x; X) = ∏ i : ι, (X - C (x i))` cutting out `∑_{i ∈ ι} [x_i]` on `𝔸¹_R`. -/
noncomputable def cartierDivisorPoly (x : ι → R) : Polynomial R :=
  ∏ i : ι, (X - C (x i))

/-- Unfolding equation for `cartierDivisorPoly`. -/
@[simp]
theorem cartierDivisorPoly_def (x : ι → R) :
    cartierDivisorPoly x = ∏ i : ι, (X - C (x i)) :=
  rfl

/-- Over an empty index type, the sum-of-sections Cartier divisor polynomial is `1`. -/
theorem cartierDivisorPoly_empty [IsEmpty ι] (x : ι → R) :
    cartierDivisorPoly x = 1 := by
  simp [cartierDivisorPoly]

/-- Over a singleton index type, `cartierDivisorPoly x` is the linear factor `X - C (x default)`. -/
theorem cartierDivisorPoly_unique [Unique ι] (x : ι → R) :
    cartierDivisorPoly x = X - C (x default) := by
  simp [cartierDivisorPoly, Finset.univ_unique]

/-- When all sections equal `c ∈ R`, `cartierDivisorPoly` collapses to `(X - C c) ^ |ι|`. -/
theorem cartierDivisorPoly_const (c : R) :
    cartierDivisorPoly (fun _ : ι => c) = (X - C c) ^ Fintype.card ι := by
  simp [cartierDivisorPoly]

/-- Explicit product form of `cartierDivisorPoly` for `x : Fin 2 → R`. -/
theorem cartierDivisorPoly_fin_two (x : Fin 2 → R) :
    cartierDivisorPoly x = (X - C (x 0)) * (X - C (x 1)) := by
  rw [cartierDivisorPoly_def, Fin.prod_univ_two]

/-- Expanded quadratic Vieta form of `cartierDivisorPoly` for `x : Fin 2 → R`. -/
theorem cartierDivisorPoly_fin_two_expand (x : Fin 2 → R) :
    cartierDivisorPoly x = X ^ 2 - C (x 0 + x 1) * X + C (x 0 * x 1) := by
  rw [cartierDivisorPoly_fin_two, map_add, map_mul]
  ring

/-- Every Katz–Mazur sum-of-sections divisor polynomial is monic over any commutative ring `R`. -/
theorem cartierDivisorPoly_monic (x : ι → R) :
    (cartierDivisorPoly x).Monic := by
  rw [cartierDivisorPoly_def]
  exact monic_prod_of_monic Finset.univ (fun i => X - C (x i)) (fun i _ => monic_X_sub_C (x i))

/-- Because `cartierDivisorPoly x` is monic, it is a regular element in `(Polynomial R)⁰` over any
commutative ring `R`, confirming that it defines an effective Cartier divisor on `𝔸¹_R`. -/
theorem cartierDivisorPoly_mem_nonZeroDivisors (x : ι → R) :
    cartierDivisorPoly x ∈ (Polynomial R)⁰ :=
  (cartierDivisorPoly_monic x).mem_nonZeroDivisors

/-- Over a nontrivial commutative ring `R`, `cartierDivisorPoly x` is nonzero. -/
theorem cartierDivisorPoly_ne_zero [Nontrivial R] (x : ι → R) :
    cartierDivisorPoly x ≠ 0 :=
  (cartierDivisorPoly_monic x).ne_zero

/-- Over a nontrivial commutative ring `R`, `cartierDivisorPoly x` has `natDegree = |ι|`. -/
theorem natDegree_cartierDivisorPoly [Nontrivial R] (x : ι → R) :
    (cartierDivisorPoly x).natDegree = Fintype.card ι := by
  rw [cartierDivisorPoly_def, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
  simp

/-- Over a nontrivial commutative ring `R`, `cartierDivisorPoly x` has `degree = |ι|`. -/
theorem degree_cartierDivisorPoly [Nontrivial R] (x : ι → R) :
    (cartierDivisorPoly x).degree = Fintype.card ι := by
  rw [degree_eq_natDegree (cartierDivisorPoly_ne_zero x), natDegree_cartierDivisorPoly]

/-- Over any commutative ring `R`, `(cartierDivisorPoly x).natDegree ≤ Fintype.card ι`. -/
theorem natDegree_cartierDivisorPoly_le (x : ι → R) :
    (cartierDivisorPoly x).natDegree ≤ Fintype.card ι := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · rw [Subsingleton.elim (cartierDivisorPoly x) 0]
    simp
  · exact (natDegree_cartierDivisorPoly x).le

/-- Evaluating `cartierDivisorPoly x` at `r : R` gives `∏ i : ι, (r - x i)`. -/
theorem eval_cartierDivisorPoly (x : ι → R) (r : R) :
    (cartierDivisorPoly x).eval r = ∏ i : ι, (r - x i) := by
  rw [cartierDivisorPoly_def, eval_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp

/-- Evaluating `cartierDivisorPoly x` at `s : S` in an `R`-algebra `S`. -/
theorem aeval_cartierDivisorPoly [Algebra R S] (x : ι → R) (s : S) :
    aeval s (cartierDivisorPoly x) = ∏ i : ι, (s - algebraMap R S (x i)) := by
  rw [cartierDivisorPoly_def, map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp

/-- Every section `x i` is a root of `cartierDivisorPoly x`. -/
theorem eval_cartierDivisorPoly_self (x : ι → R) (i : ι) :
    (cartierDivisorPoly x).eval (x i) = 0 := by
  rw [eval_cartierDivisorPoly]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (x i))

/-- Every linear factor `X - C (x i)` divides `cartierDivisorPoly x`. -/
theorem X_sub_C_dvd_cartierDivisorPoly (x : ι → R) (i : ι) :
    X - C (x i) ∣ cartierDivisorPoly x := by
  rw [cartierDivisorPoly_def]
  exact Finset.dvd_prod_of_mem (fun j => X - C (x j)) (Finset.mem_univ i)

/-- Constant-term (Vieta norm) formula for `cartierDivisorPoly x`. -/
theorem coeff_cartierDivisorPoly_zero (x : ι → R) :
    (cartierDivisorPoly x).coeff 0 = ∏ i : ι, (-x i) := by
  rw [coeff_zero_eq_eval_zero, eval_cartierDivisorPoly]
  simp

/-- Subleading coefficient (Vieta trace) formula `(cartierDivisorPoly x).coeff (|ι| - 1) = -∑ x_i`
when `ι` is nonempty. -/
theorem coeff_cartierDivisorPoly_card_pred [Nonempty ι] (x : ι → R) :
    (cartierDivisorPoly x).coeff (Fintype.card ι - 1) = -∑ i : ι, x i := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have hpos : 0 < (cartierDivisorPoly x).natDegree := by
      rw [natDegree_cartierDivisorPoly]
      exact Fintype.card_pos
    rw [← natDegree_cartierDivisorPoly x, ← nextCoeff_of_natDegree_pos hpos]
    rw [cartierDivisorPoly_def, prod_X_sub_C_nextCoeff]

/-- Permutation / reindexing invariance of `cartierDivisorPoly` along `e : ι₁ ≃ ι₂`. -/
theorem cartierDivisorPoly_comp_equiv (e : ι₁ ≃ ι₂) (x : ι₂ → R) :
    cartierDivisorPoly (x ∘ e) = cartierDivisorPoly x := by
  rw [cartierDivisorPoly_def, cartierDivisorPoly_def]
  exact Equiv.prod_comp e (fun i => X - C (x i))

/-- Base-change functoriality of `cartierDivisorPoly` along any ring homomorphism `φ : R →+* S`. -/
theorem map_cartierDivisorPoly (φ : R →+* S) (x : ι → R) :
    (cartierDivisorPoly x).map φ = cartierDivisorPoly (φ ∘ x) := by
  rw [cartierDivisorPoly_def, Polynomial.map_prod, cartierDivisorPoly_def]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [Function.comp_apply]

/-- Disjoint-union additivity of sum-of-sections Cartier divisors over `ι₁ ⊕ ι₂`. -/
theorem cartierDivisorPoly_sumElim (x : ι₁ → R) (y : ι₂ → R) :
    cartierDivisorPoly (Sum.elim x y) = cartierDivisorPoly x * cartierDivisorPoly y := by
  rw [cartierDivisorPoly_def, Fintype.prod_sum_type, cartierDivisorPoly_def, cartierDivisorPoly_def]
  rfl

/-- Extending a section family `x : ι → R` by a single point `a : R` along `Option ι`. -/
theorem cartierDivisorPoly_optionElim (a : R) (x : ι → R) :
    cartierDivisorPoly (fun o : Option ι => Option.elim o a x) =
      (X - C a) * cartierDivisorPoly x := by
  rw [cartierDivisorPoly_def, Fintype.prod_option, cartierDivisorPoly_def]
  simp

/-- Subfamily divisibility along an injection `f : ι₁ ↪ ι₂`. -/
theorem cartierDivisorPoly_comp_embedding_dvd (f : ι₁ ↪ ι₂) (x : ι₂ → R) :
    cartierDivisorPoly (x ∘ f) ∣ cartierDivisorPoly x := by
  classical
  rw [cartierDivisorPoly_def, cartierDivisorPoly_def]
  change (∏ i ∈ Finset.univ, (fun j => X - C (x j)) (f i)) ∣ ∏ j ∈ Finset.univ, (X - C (x j))
  rw [← Finset.prod_map Finset.univ f (fun j => X - C (x j))]
  exact Finset.prod_dvd_prod_of_subset (Finset.univ.map f) Finset.univ
    (fun j => X - C (x j)) (Finset.subset_univ _)

/-- Affine translation equivariance: translating `x i` by `t` corresponds to composing with
`X + C t`. -/
theorem cartierDivisorPoly_add_const_comp_X_add_C (x : ι → R) (t : R) :
    (cartierDivisorPoly (fun i => x i + t)).comp (X + C t) = cartierDivisorPoly x := by
  rw [cartierDivisorPoly_def, cartierDivisorPoly_def]
  change compRingHom (X + C t) (∏ i, (X - C (x i + t))) = ∏ i, (X - C (x i))
  rw [map_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change (X - C (x i + t)).comp (X + C t) = X - C (x i)
  rw [sub_comp, X_comp, C_comp, map_add, add_sub_add_right_eq_sub]

end CartierDivisorPoly

-- 2. Closed subscheme inclusion, coordinate rings, and monic degree rigidity

section SubAndExactCartierDivisor

variable {R S : Type*} [CommRing R] [CommRing S]
variable {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]

/-- Katz–Mazur closed-subscheme / effective Cartier divisor inclusion (`∑_{i ∈ ι} [x_i] ⊆ V(T)` on
`𝔸¹_R`), defined algebraically by divisibility `cartierDivisorPoly x ∣ T` in `R[X]`. -/
def IsSubCartierDivisor (x : ι → R) (T : Polynomial R) : Prop :=
  cartierDivisorPoly x ∣ T

/-- Unfolding equivalence for `IsSubCartierDivisor`. -/
@[simp]
theorem isSubCartierDivisor_def (x : ι → R) (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ cartierDivisorPoly x ∣ T :=
  Iff.rfl

/-- Exact effective Cartier divisor equality (`[V(T)] = ∑_{i ∈ ι} [x_i]` on `𝔸¹_R`), defined for
monic `T` by the polynomial identity `cartierDivisorPoly x = T` (Katz–Mazur Theorem 1.10.1). -/
def IsExactCartierDivisor (x : ι → R) (T : Polynomial R) : Prop :=
  cartierDivisorPoly x = T

/-- Unfolding equivalence for `IsExactCartierDivisor`. -/
@[simp]
theorem isExactCartierDivisor_def (x : ι → R) (T : Polynomial R) :
    IsExactCartierDivisor x T ↔ cartierDivisorPoly x = T :=
  Iff.rfl

/-- Reflexivity of `IsExactCartierDivisor` on `cartierDivisorPoly x`. -/
theorem isExactCartierDivisor_self (x : ι → R) :
    IsExactCartierDivisor x (cartierDivisorPoly x) :=
  rfl

/-- Reflexivity of `IsSubCartierDivisor` on `cartierDivisorPoly x`. -/
theorem isSubCartierDivisor_self (x : ι → R) :
    IsSubCartierDivisor x (cartierDivisorPoly x) :=
  dvd_rfl

/-- Exact Cartier divisor equality implies sub-divisor inclusion. -/
theorem IsExactCartierDivisor.isSubCartierDivisor {x : ι → R} {T : Polynomial R}
    (h : IsExactCartierDivisor x T) :
    IsSubCartierDivisor x T := by
  rw [isExactCartierDivisor_def] at h
  rw [isSubCartierDivisor_def, h]

/-- Euclidean remainder characterization: `IsSubCartierDivisor x T` holds if and only if
`T %ₘ cartierDivisorPoly x = 0`. -/
theorem isSubCartierDivisor_iff_modByMonic_eq_zero (x : ι → R) (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ T %ₘ cartierDivisorPoly x = 0 :=
  (modByMonic_eq_zero_iff_dvd (cartierDivisorPoly_monic x)).symm

/-- Coordinate-ring characterization: `IsSubCartierDivisor x T` holds if and only if `T` vanishes
in the coordinate `R`-algebra `AdjoinRoot (cartierDivisorPoly x)` of `∑_i [x_i]`. -/
theorem isSubCartierDivisor_iff_adjoinRoot_mk_eq_zero (x : ι → R) (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ AdjoinRoot.mk (cartierDivisorPoly x) T = 0 :=
  AdjoinRoot.mk_eq_zero.symm

/-- The divisor coordinate `R`-algebra `AdjoinRoot (cartierDivisorPoly x)` is a free and finitely
generated `R`-module over any commutative ring `R`. -/
theorem free_and_finite_adjoinRoot_cartierDivisorPoly (x : ι → R) :
    Module.Free R (AdjoinRoot (cartierDivisorPoly x)) ∧
      Module.Finite R (AdjoinRoot (cartierDivisorPoly x)) :=
  ⟨(cartierDivisorPoly_monic x).free_adjoinRoot, (cartierDivisorPoly_monic x).finite_adjoinRoot⟩

/-- Over a nontrivial commutative ring `R`, the canonical `R`-power basis of
`AdjoinRoot (cartierDivisorPoly x)` has rank `Fintype.card ι`. -/
theorem powerBasis_adjoinRoot_cartierDivisorPoly_dim [Nontrivial R] (x : ι → R) :
    (AdjoinRoot.powerBasis' (cartierDivisorPoly_monic x)).dim = Fintype.card ι := by
  rw [AdjoinRoot.powerBasis'_dim, natDegree_cartierDivisorPoly]

/-- Canonical `R`-algebra quotient morphism `AdjoinRoot T →ₐ[R] AdjoinRoot (cartierDivisorPoly x)`
dual to the closed subscheme immersion `∑_i [x_i] ↪ V(T)` when `IsSubCartierDivisor x T`. -/
noncomputable def subCartierDivisorAlgHom {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) :
    AdjoinRoot T →ₐ[R] AdjoinRoot (cartierDivisorPoly x) :=
  AdjoinRoot.algHomOfDvd R T (cartierDivisorPoly x) h

/-- Unfolding equation for `subCartierDivisorAlgHom`. -/
@[simp]
theorem subCartierDivisorAlgHom_def {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) :
    subCartierDivisorAlgHom h = AdjoinRoot.algHomOfDvd R T (cartierDivisorPoly x) h :=
  rfl

/-- `subCartierDivisorAlgHom` maps `AdjoinRoot.root T` to
`AdjoinRoot.root (cartierDivisorPoly x)`. -/
theorem subCartierDivisorAlgHom_root {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) :
    subCartierDivisorAlgHom h (AdjoinRoot.root T) = AdjoinRoot.root (cartierDivisorPoly x) :=
  AdjoinRoot.algHomOfDvd_root T (cartierDivisorPoly x) h

/-- `subCartierDivisorAlgHom` is surjective, reflecting that `∑_i [x_i] ↪ V(T)` is a closed
immersion of affine `R`-schemes. -/
theorem subCartierDivisorAlgHom_surjective {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) :
    Function.Surjective (subCartierDivisorAlgHom h) := by
  intro z
  refine AdjoinRoot.induction_on (cartierDivisorPoly x) z (fun P => ⟨AdjoinRoot.mk T P, ?_⟩)
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, subCartierDivisorAlgHom_root,
    AdjoinRoot.aeval_eq]

/-- Canonical `R`-algebra isomorphism `AdjoinRoot T ≃ₐ[R] AdjoinRoot (cartierDivisorPoly x)`
induced by `IsExactCartierDivisor x T`. -/
noncomputable def exactCartierDivisorAlgEquiv {x : ι → R} {T : Polynomial R}
    (h : IsExactCartierDivisor x T) :
    AdjoinRoot T ≃ₐ[R] AdjoinRoot (cartierDivisorPoly x) :=
  AdjoinRoot.algEquivOfEq R T (cartierDivisorPoly x) h.symm

/-- Unfolding equation for `exactCartierDivisorAlgEquiv`. -/
@[simp]
theorem exactCartierDivisorAlgEquiv_def {x : ι → R} {T : Polynomial R}
    (h : IsExactCartierDivisor x T) :
    exactCartierDivisorAlgEquiv h =
      AdjoinRoot.algEquivOfEq R T (cartierDivisorPoly x) h.symm :=
  rfl

/-- `exactCartierDivisorAlgEquiv` identifies `AdjoinRoot.root T` with
`AdjoinRoot.root (cartierDivisorPoly x)`. -/
theorem exactCartierDivisorAlgEquiv_root {x : ι → R} {T : Polynomial R}
    (h : IsExactCartierDivisor x T) :
    exactCartierDivisorAlgEquiv h (AdjoinRoot.root T) =
      AdjoinRoot.root (cartierDivisorPoly x) := by
  have hassoc : Associated T (cartierDivisorPoly x) := by
    rw [isExactCartierDivisor_def] at h
    rw [h]
  exact AdjoinRoot.algEquivOfAssociated_root T (cartierDivisorPoly x) hassoc

/-- `IsSubCartierDivisor x` is closed under addition. -/
theorem IsSubCartierDivisor.add {x : ι → R} {T₁ T₂ : Polynomial R}
    (h₁ : IsSubCartierDivisor x T₁) (h₂ : IsSubCartierDivisor x T₂) :
    IsSubCartierDivisor x (T₁ + T₂) :=
  dvd_add h₁ h₂

/-- `IsSubCartierDivisor x` is closed under subtraction. -/
theorem IsSubCartierDivisor.sub {x : ι → R} {T₁ T₂ : Polynomial R}
    (h₁ : IsSubCartierDivisor x T₁) (h₂ : IsSubCartierDivisor x T₂) :
    IsSubCartierDivisor x (T₁ - T₂) :=
  dvd_sub h₁ h₂

/-- `IsSubCartierDivisor x` is an ideal condition: closed under right multiplication. -/
theorem IsSubCartierDivisor.mul_right {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) (Q : Polynomial R) :
    IsSubCartierDivisor x (T * Q) :=
  dvd_mul_of_dvd_left h Q

/-- Transitivity of `IsSubCartierDivisor` along polynomial divisibility `T₁ ∣ T₂`. -/
theorem IsSubCartierDivisor.trans_dvd {x : ι → R} {T₁ T₂ : Polynomial R}
    (h : IsSubCartierDivisor x T₁) (hdvd : T₁ ∣ T₂) :
    IsSubCartierDivisor x T₂ :=
  dvd_trans h hdvd

/-- **Pointwise Schematic Vanishing**: if `IsSubCartierDivisor x T`, then every section `x i`
satisfies `T.eval (x i) = 0`. -/
theorem IsSubCartierDivisor.eval_eq_zero {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) (i : ι) :
    T.eval (x i) = 0 := by
  rcases h with ⟨Q, rfl⟩
  rw [eval_mul, eval_cartierDivisorPoly_self, zero_mul]

/-- Algebra-valued pointwise vanishing: if `IsSubCartierDivisor x T`, then for any `R`-algebra `S`,
`aeval (algebraMap R S (x i)) T = 0`. -/
theorem IsSubCartierDivisor.aeval_eq_zero [Algebra R S] {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) (i : ι) :
    aeval (algebraMap R S (x i)) T = 0 := by
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, h.eval_eq_zero i, map_zero]

/-- Reindexing invariance of `IsSubCartierDivisor` along `e : ι₁ ≃ ι₂`. -/
theorem isSubCartierDivisor_comp_equiv_iff (e : ι₁ ≃ ι₂) (x : ι₂ → R) (T : Polynomial R) :
    IsSubCartierDivisor (x ∘ e) T ↔ IsSubCartierDivisor x T := by
  rw [isSubCartierDivisor_def, isSubCartierDivisor_def, cartierDivisorPoly_comp_equiv]

/-- Reindexing invariance of `IsExactCartierDivisor` along `e : ι₁ ≃ ι₂`. -/
theorem isExactCartierDivisor_comp_equiv_iff (e : ι₁ ≃ ι₂) (x : ι₂ → R) (T : Polynomial R) :
    IsExactCartierDivisor (x ∘ e) T ↔ IsExactCartierDivisor x T := by
  rw [isExactCartierDivisor_def, isExactCartierDivisor_def, cartierDivisorPoly_comp_equiv]

/-- Base-change functoriality of `IsSubCartierDivisor` under any ring homomorphism `φ : R →+* S`. -/
theorem IsSubCartierDivisor.map {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) (φ : R →+* S) :
    IsSubCartierDivisor (φ ∘ x) (T.map φ) := by
  rcases h with ⟨Q, rfl⟩
  rw [isSubCartierDivisor_def, Polynomial.map_mul, map_cartierDivisorPoly]
  exact dvd_mul_right _ _

/-- Base-change functoriality of `IsExactCartierDivisor` under `φ : R →+* S`. -/
theorem IsExactCartierDivisor.map {x : ι → R} {T : Polynomial R}
    (h : IsExactCartierDivisor x T) (φ : R →+* S) :
    IsExactCartierDivisor (φ ∘ x) (T.map φ) := by
  rw [isExactCartierDivisor_def] at h ⊢
  rw [← map_cartierDivisorPoly, h]

/-- Faithful base-change descent for `IsSubCartierDivisor` along an injective ring homomorphism
`φ : R →+* S` (enabled by monicity of `cartierDivisorPoly x`). -/
theorem isSubCartierDivisor_map_iff {φ : R →+* S} (hφ : Function.Injective φ)
    (x : ι → R) (T : Polynomial R) :
    IsSubCartierDivisor (φ ∘ x) (T.map φ) ↔ IsSubCartierDivisor x T := by
  rw [isSubCartierDivisor_def, isSubCartierDivisor_def, ← map_cartierDivisorPoly]
  exact map_dvd_map φ hφ (cartierDivisorPoly_monic x)

/-- Faithful base-change descent for `IsExactCartierDivisor` along an injective `φ : R →+* S`. -/
theorem isExactCartierDivisor_map_iff {φ : R →+* S} (hφ : Function.Injective φ)
    (x : ι → R) (T : Polynomial R) :
    IsExactCartierDivisor (φ ∘ x) (T.map φ) ↔ IsExactCartierDivisor x T := by
  rw [isExactCartierDivisor_def, isExactCartierDivisor_def, ← map_cartierDivisorPoly]
  exact (Polynomial.map_injective φ hφ).eq_iff

/-- Disjoint-union product rule for `IsSubCartierDivisor` over `ι₁ ⊕ ι₂`. -/
theorem IsSubCartierDivisor.sumElim_mul {x : ι₁ → R} {y : ι₂ → R} {T₁ T₂ : Polynomial R}
    (hx : IsSubCartierDivisor x T₁) (hy : IsSubCartierDivisor y T₂) :
    IsSubCartierDivisor (Sum.elim x y) (T₁ * T₂) := by
  rw [isSubCartierDivisor_def, cartierDivisorPoly_sumElim]
  exact mul_dvd_mul hx hy

/-- Disjoint-union product rule for `IsExactCartierDivisor` over `ι₁ ⊕ ι₂`. -/
theorem IsExactCartierDivisor.sumElim_mul {x : ι₁ → R} {y : ι₂ → R} {T₁ T₂ : Polynomial R}
    (hx : IsExactCartierDivisor x T₁) (hy : IsExactCartierDivisor y T₂) :
    IsExactCartierDivisor (Sum.elim x y) (T₁ * T₂) := by
  rw [isExactCartierDivisor_def] at hx hy ⊢
  rw [cartierDivisorPoly_sumElim, hx, hy]

/-- Restriction along an injection `f : ι₁ ↪ ι₂` preserves `IsSubCartierDivisor`. -/
theorem IsSubCartierDivisor.comp_embedding {x : ι₂ → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) (f : ι₁ ↪ ι₂) :
    IsSubCartierDivisor (x ∘ f) T :=
  dvd_trans (cartierDivisorPoly_comp_embedding_dvd f x) h

/-- **Universal Degree-Bound Vanishing**: over *any* commutative ring `R`, if
`IsSubCartierDivisor x T` holds and `T.natDegree < Fintype.card ι`, then `T = 0`. -/
theorem IsSubCartierDivisor.eq_zero_of_natDegree_lt {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) (hdeg : T.natDegree < Fintype.card ι) :
    T = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim T 0
  · by_contra hne
    rcases h with ⟨Q, rfl⟩
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hne
    have hmul : (cartierDivisorPoly x * Q).natDegree = Fintype.card ι + Q.natDegree := by
      rw [(cartierDivisorPoly_monic x).natDegree_mul' hQ, natDegree_cartierDivisorPoly]
    exact (Nat.not_lt_of_ge (hmul ▸ Nat.le_add_right (Fintype.card ι) Q.natDegree)) hdeg

/-- Over *any* commutative ring `R`, if `IsSubCartierDivisor x T` and
`T.natDegree ≤ Fintype.card ι`, then `T = cartierDivisorPoly x * C T.leadingCoeff`. -/
theorem IsSubCartierDivisor.eq_mul_leadingCoeff_of_natDegree_le {x : ι → R} {T : Polynomial R}
    (h : IsSubCartierDivisor x T) (hdeg : T.natDegree ≤ Fintype.card ι) :
    T = cartierDivisorPoly x * C T.leadingCoeff := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · refine eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le (cartierDivisorPoly_monic x) h ?_
    rwa [natDegree_cartierDivisorPoly]

/-- Monic degree-bound rigidity: over *any* commutative ring `R`, if `T` is monic with
`T.natDegree ≤ Fintype.card ι` and `IsSubCartierDivisor x T`, then `IsExactCartierDivisor x T`. -/
theorem IsSubCartierDivisor.isExactCartierDivisor_of_monic_of_natDegree_le {x : ι → R}
    {T : Polynomial R} (h : IsSubCartierDivisor x T) (hT : T.Monic)
    (hdeg : T.natDegree ≤ Fintype.card ι) :
    IsExactCartierDivisor x T := by
  rw [isExactCartierDivisor_def]
  symm
  rw [h.eq_mul_leadingCoeff_of_natDegree_le hdeg, hT.leadingCoeff, map_one, mul_one]

/-- **Katz–Mazur Monic Degree Rigidity** (cf. Katz–Mazur, §1.2 and Theorem 1.10.1): over an
*arbitrary* commutative ring `R`, for any monic polynomial `T : Polynomial R` of degree
`T.natDegree = Fintype.card ι`, schematic sub-divisor inclusion `IsSubCartierDivisor x T` is
equivalent to exact Cartier divisor equality `IsExactCartierDivisor x T`. -/
theorem isSubCartierDivisor_iff_isExactCartierDivisor_of_monic (x : ι → R) {T : Polynomial R}
    (hT : T.Monic) (hdeg : T.natDegree = Fintype.card ι) :
    IsSubCartierDivisor x T ↔ IsExactCartierDivisor x T :=
  ⟨fun h => h.isExactCartierDivisor_of_monic_of_natDegree_le hT hdeg.le,
    fun h => h.isSubCartierDivisor⟩

/-- Vieta norm and trace consequences of `IsExactCartierDivisor` when `ι` is nonempty. -/
theorem IsExactCartierDivisor.coeff_zero_and_card_pred_eq [Nonempty ι] {x : ι → R}
    {T : Polynomial R} (h : IsExactCartierDivisor x T) :
    T.coeff 0 = ∏ i : ι, (-x i) ∧ T.coeff (Fintype.card ι - 1) = -∑ i : ι, x i := by
  rw [← h, coeff_cartierDivisorPoly_zero, coeff_cartierDivisorPoly_card_pred]
  exact ⟨rfl, rfl⟩

end SubAndExactCartierDivisor

-- 3. Regular-difference, étale unit-difference, and integral-domain criteria

section SeparableAndDomainCriteria

variable {R S : Type*} [CommRing R] [CommRing S]
variable {ι : Type*} [Fintype ι]

/-- Finset induction core over an arbitrary commutative ring `R`: if on `s : Finset α` every
distinct pair `i ≠ j` has non-zero-divisor difference `x i - x j ∈ R⁰` and `T` vanishes on `s`,
then `∏ i ∈ s, (X - C (x i))` divides `T`. -/
private theorem prod_X_sub_C_dvd_of_mem_nonZeroDivisors {α : Type*} (s : Finset α) (x : α → R)
    {T : Polynomial R} (hreg : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i - x j ∈ R⁰)
    (hval : ∀ i ∈ s, T.eval (x i) = 0) :
    (∏ i ∈ s, (X - C (x i))) ∣ T := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hreg_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i - x j ∈ R⁰ :=
      fun i hi j hj hij =>
        hreg i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hval_s : ∀ i ∈ s, T.eval (x i) = 0 :=
      fun i hi => hval i (Finset.mem_insert_of_mem hi)
    rcases ih hreg_s hval_s with ⟨Q, hQ⟩
    have hprod_reg : (∏ i ∈ s, (x a - x i)) ∈ R⁰ := by
      refine Submonoid.prod_mem R⁰ (fun i hi => ?_)
      have hne : a ≠ i := fun heq => ha (heq ▸ hi)
      exact hreg a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne
    have heval_a : (∏ i ∈ s, (x a - x i)) * Q.eval (x a) = 0 := by
      have h0 : T.eval (x a) = 0 := hval a (Finset.mem_insert_self a s)
      rw [hQ, eval_mul, eval_prod] at h0
      simpa only [eval_sub, eval_X, eval_C] using h0
    have hQ_root : Q.eval (x a) = 0 := by
      rw [mul_comm] at heval_a
      exact hprod_reg.2 (Q.eval (x a)) heval_a
    rcases dvd_iff_isRoot.mpr hQ_root with ⟨Q', hQ'⟩
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert ha, hQ, hQ']
    ring

/-- **Regular-Difference Cartier Divisor Criterion**: over an *arbitrary* commutative ring `R`, if
every distinct pair `i ≠ j` satisfies `x i - x j ∈ R⁰`, then pointwise vanishing
`∀ i, T.eval (x i) = 0` is equivalent to `IsSubCartierDivisor x T`. -/
theorem isSubCartierDivisor_iff_forall_eval_eq_zero_of_mem_nonZeroDivisors {x : ι → R}
    (hreg : ∀ i j : ι, i ≠ j → x i - x j ∈ R⁰) (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ ∀ i : ι, T.eval (x i) = 0 := by
  refine ⟨fun h i => h.eval_eq_zero i, fun hval => ?_⟩
  rw [isSubCartierDivisor_def, cartierDivisorPoly_def]
  exact prod_X_sub_C_dvd_of_mem_nonZeroDivisors Finset.univ x
    (fun i _ j _ hij => hreg i j hij) (fun i _ => hval i)

/-- Every unit in a commutative ring `R` belongs to `R⁰`. -/
private theorem mem_nonZeroDivisors_of_isUnit {u : R} (hu : IsUnit u) : u ∈ R⁰ := by
  rw [mem_nonZeroDivisors_iff]
  rcases hu with ⟨v, rfl⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : ↑v⁻¹ * (↑v * z) = 0 := by rw [hz, mul_zero]
    rw [← mul_assoc, Units.inv_mul, one_mul] at hz'
    exact hz'
  · have hz' : z * (↑v * ↑v⁻¹) = 0 := by rw [← mul_assoc, hz, zero_mul]
    simpa using hz'

omit [Fintype ι] in
/-- Pairwise coprimality of linear factors `X - C (x i)` and `X - C (x j)` over any commutative
ring `R` whenever `x i - x j` is a unit in `R`. -/
theorem pairwise_isCoprime_X_sub_C_of_isUnit_sub {x : ι → R}
    (hunit : ∀ i j : ι, i ≠ j → IsUnit (x i - x j)) :
    Pairwise (fun i j : ι => IsCoprime (X - C (x i)) (X - C (x j))) :=
  fun i j hij => isCoprime_X_sub_C_of_isUnit_sub (hunit i j hij)

/-- Formal derivative evaluation formula at `x i`: over any commutative ring `R`,
`(cartierDivisorPoly x).derivative.eval (x i) = ∏ j ∈ Finset.univ.erase i, (x i - x j)`. -/
theorem eval_derivative_cartierDivisorPoly [DecidableEq ι] (x : ι → R) (i : ι) :
    (cartierDivisorPoly x).derivative.eval (x i) =
      ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  rw [cartierDivisorPoly_def, derivative_prod_finset, ← coe_evalRingHom, map_sum]
  rw [Finset.sum_eq_single i]
  · simp only [coe_evalRingHom, derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
  · intro a _ hai
    simp only [coe_evalRingHom, derivative_X_sub_C, mul_one, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩)
      (sub_self (x i))
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Differential étaleness of `cartierDivisorPoly x`: when `IsUnit (x i - x j)` for all `i ≠ j`,
`(cartierDivisorPoly x).derivative.eval (x i)` is a unit in `R` at every section `x i`. -/
theorem isUnit_eval_derivative_cartierDivisorPoly {x : ι → R}
    (hunit : ∀ i j : ι, i ≠ j → IsUnit (x i - x j)) (i : ι) :
    IsUnit ((cartierDivisorPoly x).derivative.eval (x i)) := by
  classical
  rw [eval_derivative_cartierDivisorPoly]
  exact Finset.prod_induction (fun j => x i - x j) IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun j hj => hunit i j (Finset.ne_of_mem_erase hj).symm)

/-- **Étale Unit-Difference Criterion** (Katz–Mazur §1.2–1.3): over an *arbitrary* commutative ring
`R`, if every distinct pair of sections has unit difference `IsUnit (x i - x j)`, then pointwise
root vanishing `∀ i, T.eval (x i) = 0` is equivalent to `IsSubCartierDivisor x T`. -/
theorem isSubCartierDivisor_iff_forall_eval_eq_zero_of_isUnit_sub {x : ι → R}
    (hunit : ∀ i j : ι, i ≠ j → IsUnit (x i - x j)) (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ ∀ i : ι, T.eval (x i) = 0 :=
  isSubCartierDivisor_iff_forall_eval_eq_zero_of_mem_nonZeroDivisors
    (fun i j hij => mem_nonZeroDivisors_of_isUnit (hunit i j hij)) T

/-- Étale characterization of `IsExactCartierDivisor` over an arbitrary commutative ring `R` for a
monic polynomial `T` of degree `Fintype.card ι`. -/
theorem isExactCartierDivisor_iff_forall_eval_eq_zero_of_isUnit_sub {x : ι → R}
    (hunit : ∀ i j : ι, i ≠ j → IsUnit (x i - x j)) {T : Polynomial R}
    (hT : T.Monic) (hdeg : T.natDegree = Fintype.card ι) :
    IsExactCartierDivisor x T ↔ ∀ i : ι, T.eval (x i) = 0 := by
  rw [← isSubCartierDivisor_iff_isExactCartierDivisor_of_monic x hT hdeg]
  exact isSubCartierDivisor_iff_forall_eval_eq_zero_of_isUnit_sub hunit T

/-- Lagrange interpolation uniqueness over an arbitrary commutative ring `R` for étale section
families. -/
theorem eq_of_forall_eval_eq_of_isUnit_sub {x : ι → R}
    (hunit : ∀ i j : ι, i ≠ j → IsUnit (x i - x j)) {P Q : Polynomial R}
    (hP : P.natDegree < Fintype.card ι) (hQ : Q.natDegree < Fintype.card ι)
    (heval : ∀ i : ι, P.eval (x i) = Q.eval (x i)) :
    P = Q := by
  have hsub_div : IsSubCartierDivisor x (P - Q) := by
    rw [isSubCartierDivisor_iff_forall_eval_eq_zero_of_isUnit_sub hunit]
    intro i
    rw [eval_sub, heval i, sub_self]
  have hdeg : (P - Q).natDegree < Fintype.card ι :=
    lt_of_le_of_lt (natDegree_sub_le P Q) (max_lt hP hQ)
  exact sub_eq_zero.mp (hsub_div.eq_zero_of_natDegree_lt hdeg)

/-- **Domain Divisor Theorem** (Katz–Mazur §1.3 / §1.8): over an integral domain `R`, for any
injective family of `R`-points `x : ι → R`, schematic Cartier divisor inclusion
`IsSubCartierDivisor x T` is equivalent to naive pointwise vanishing `∀ i : ι, T.eval (x i) = 0`. -/
theorem isSubCartierDivisor_iff_forall_eval_eq_zero_of_injective [IsDomain R] {x : ι → R}
    (hx : Function.Injective x) (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ ∀ i : ι, T.eval (x i) = 0 := by
  refine isSubCartierDivisor_iff_forall_eval_eq_zero_of_mem_nonZeroDivisors (fun i j hij => ?_) T
  exact mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr (hx.ne hij))

/-- Over an integral domain `R`, for an injective family `x : ι → R` and a monic polynomial `T` of
degree `Fintype.card ι`, `IsExactCartierDivisor x T ↔ ∀ i : ι, T.eval (x i) = 0`. -/
theorem isExactCartierDivisor_iff_forall_eval_eq_zero_of_injective [IsDomain R] {x : ι → R}
    (hx : Function.Injective x) {T : Polynomial R}
    (hT : T.Monic) (hdeg : T.natDegree = Fintype.card ι) :
    IsExactCartierDivisor x T ↔ ∀ i : ι, T.eval (x i) = 0 := by
  rw [← isSubCartierDivisor_iff_isExactCartierDivisor_of_monic x hT hdeg]
  exact isSubCartierDivisor_iff_forall_eval_eq_zero_of_injective hx T

/-- Polynomial interpolation uniqueness over an integral domain `R` for injective point families. -/
theorem eq_of_forall_eval_eq_of_injective [IsDomain R] {x : ι → R}
    (hx : Function.Injective x) {P Q : Polynomial R}
    (hP : P.natDegree < Fintype.card ι) (hQ : Q.natDegree < Fintype.card ι)
    (heval : ∀ i : ι, P.eval (x i) = Q.eval (x i)) :
    P = Q := by
  have hsub_div : IsSubCartierDivisor x (P - Q) := by
    rw [isSubCartierDivisor_iff_forall_eval_eq_zero_of_injective hx]
    intro i
    rw [eval_sub, heval i, sub_self]
  have hdeg : (P - Q).natDegree < Fintype.card ι :=
    lt_of_le_of_lt (natDegree_sub_le P Q) (max_lt hP hQ)
  exact sub_eq_zero.mp (hsub_div.eq_zero_of_natDegree_lt hdeg)

/-- Domain-embedding descent: if `R` embeds injectively into an integral domain `S` via
`φ : R →+* S` and `x : ι → R` is injective, then `IsSubCartierDivisor x T` is equivalent to
pointwise vanishing in `R`. -/
theorem isSubCartierDivisor_iff_forall_eval_eq_zero_of_ringHom_domain [IsDomain S]
    {φ : R →+* S} (hφ : Function.Injective φ) {x : ι → R} (hx : Function.Injective x)
    (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ ∀ i : ι, T.eval (x i) = 0 := by
  rw [← isSubCartierDivisor_map_iff hφ x T]
  rw [isSubCartierDivisor_iff_forall_eval_eq_zero_of_injective (hφ.comp hx)]
  refine forall_congr' (fun i => ?_)
  rw [Function.comp_apply, eval_map, eval₂_hom, ← RingHom.map_zero φ, hφ.eq_iff]

end SeparableAndDomainCriteria

-- 4. Two-point Newton remainder and infinitesimal `DualNumber` deformation obstruction

section NewtonTwoPointAndDualNumber

variable {R : Type*} [CommRing R]

/-- **Two-Point Newton Euclidean Remainder Formula**: over an *arbitrary* commutative ring `R`, the
Euclidean remainder of `T : Polynomial R` modulo `cartierDivisorPoly x = (X - x₀)(X - x₁)` for
`x : Fin 2 → R` is `C (T.eval (x 0)) + C ((T /ₘ (X - C (x 0))).eval (x 1)) * (X - C (x 0))`. -/
theorem modByMonic_cartierDivisorPoly_fin_two (x : Fin 2 → R) (T : Polynomial R) :
    T %ₘ cartierDivisorPoly x =
      C (T.eval (x 0)) + C ((T /ₘ (X - C (x 0))).eval (x 1)) * (X - C (x 0)) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · let q0 : Polynomial R := T /ₘ (X - C (x 0))
    let q1 : Polynomial R := q0 /ₘ (X - C (x 1))
    let rem : Polynomial R := C (T.eval (x 0)) + C (q0.eval (x 1)) * (X - C (x 0))
    have hdecomp : rem + cartierDivisorPoly x * q1 = T := by
      have h0 : T %ₘ (X - C (x 0)) + (X - C (x 0)) * q0 = T := modByMonic_add_div T (X - C (x 0))
      have h1 : q0 %ₘ (X - C (x 1)) + (X - C (x 1)) * q1 = q0 :=
        modByMonic_add_div q0 (X - C (x 1))
      rw [modByMonic_X_sub_C_eq_C_eval] at h0 h1
      rw [cartierDivisorPoly_fin_two]
      calc
        rem + (X - C (x 0)) * (X - C (x 1)) * q1
            = C (T.eval (x 0)) + (X - C (x 0)) * (C (q0.eval (x 1)) + (X - C (x 1)) * q1) := by
              ring
        _ = C (T.eval (x 0)) + (X - C (x 0)) * q0 := by rw [h1]
        _ = T := h0
    have hdeg_rem : rem.degree < (cartierDivisorPoly x).degree := by
      rw [degree_cartierDivisorPoly, Fintype.card_fin]
      have hd1 : (C (T.eval (x 0))).degree ≤ (1 : WithBot ℕ) :=
        le_trans degree_C_le (by decide)
      have hd2 : (C (q0.eval (x 1)) * (X - C (x 0))).degree ≤ (1 : WithBot ℕ) := by
        refine le_trans (degree_mul_le _ _) ?_
        rw [degree_X_sub_C]
        exact add_le_of_nonpos_left degree_C_le
      exact lt_of_le_of_lt (degree_add_le _ _)
        (max_lt (lt_of_le_of_lt hd1 (by decide)) (lt_of_le_of_lt hd2 (by decide)))
    exact (div_modByMonic_unique q1 rem (cartierDivisorPoly_monic x) ⟨hdecomp, hdeg_rem⟩).2

/-- Exact two-point Cartier divisor criterion over an arbitrary commutative ring `R`:
`IsSubCartierDivisor x T` holds for `x : Fin 2 → R` if and only if both `T.eval (x 0) = 0` and the
divided difference `(T /ₘ (X - C (x 0))).eval (x 1) = 0` vanish. -/
theorem isSubCartierDivisor_fin_two_iff (x : Fin 2 → R) (T : Polynomial R) :
    IsSubCartierDivisor x T ↔ T.eval (x 0) = 0 ∧ (T /ₘ (X - C (x 0))).eval (x 1) = 0 := by
  rw [isSubCartierDivisor_iff_modByMonic_eq_zero, modByMonic_cartierDivisorPoly_fin_two]
  refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => by simp [h0, h1]⟩
  have heval0 : T.eval (x 0) = 0 := by
    have hev := congr_arg (eval (x 0)) h
    simpa using hev
  rw [heval0, map_zero, zero_add] at h
  have hcoeff1 : (T /ₘ (X - C (x 0))).eval (x 1) = 0 := by
    have hc := congr_arg (fun P : Polynomial R => P.coeff 1) h
    simpa [coeff_C_mul, coeff_X_zero, coeff_X_one, coeff_C_succ] using hc
  exact ⟨heval0, hcoeff1⟩

/-- Divided-difference relation `T.eval (x 1) - T.eval (x 0) = (x 1 - x 0) * q0.eval (x 1)`,
showing why `T(x₀) = T(x₁) = 0` fails to force `q0(x₁) = 0` when `x 1 - x 0` is a zero-divisor. -/
theorem eval_sub_eval_eq_sub_mul_divByMonic (x : Fin 2 → R) (T : Polynomial R) :
    T.eval (x 1) - T.eval (x 0) = (x 1 - x 0) * (T /ₘ (X - C (x 0))).eval (x 1) := by
  have h0 : T %ₘ (X - C (x 0)) + (X - C (x 0)) * (T /ₘ (X - C (x 0))) = T :=
    modByMonic_add_div T (X - C (x 0))
  rw [modByMonic_X_sub_C_eq_C_eval] at h0
  have hev := congr_arg (eval (x 1)) h0
  simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X] at hev
  calc
    T.eval (x 1) - T.eval (x 0)
        = (T.eval (x 0) + (x 1 - x 0) * (T /ₘ (X - C (x 0))).eval (x 1)) - T.eval (x 0) := by
          rw [hev]
    _ = (x 1 - x 0) * (T /ₘ (X - C (x 0))).eval (x 1) := by ring

variable (R) in
/-- The universal infinitesimal two-point family `0, ε` in `DualNumber R = R[ε]` (`ε² = 0`). -/
def dualNilpotentPair : Fin 2 → DualNumber R :=
  fun i => if i = 0 then 0 else DualNumber.eps

/-- Unfolding equation for `dualNilpotentPair`. -/
@[simp]
theorem dualNilpotentPair_apply (i : Fin 2) :
    dualNilpotentPair R i = if i = 0 then 0 else DualNumber.eps :=
  rfl

/-- Over any nontrivial commutative ring `R`, `dualNilpotentPair R` is injective (`0 ≠ ε`). -/
theorem dualNilpotentPair_injective [Nontrivial R] :
    Function.Injective (dualNilpotentPair R) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · rfl
    · have hsnd := congr_arg TrivSqZeroExt.snd hij
      simp at hsnd
  · fin_cases j
    · have hsnd := congr_arg TrivSqZeroExt.snd hij
      simp at hsnd
    · rfl

/-- Both points `0` and `ε` of `dualNilpotentPair R` satisfy pointwise vanishing on `X ^ 2`. -/
theorem eval_sq_dualNilpotentPair (i : Fin 2) :
    (X ^ 2 : Polynomial (DualNumber R)).eval (dualNilpotentPair R i) = 0 := by
  fin_cases i
  · simp
  · simp [DualNumber.eps_pow_two]

/-- Exact formula `cartierDivisorPoly (dualNilpotentPair R) = X ^ 2 - C ε * X` in `R[ε][X]`. -/
theorem cartierDivisorPoly_dualNilpotentPair :
    cartierDivisorPoly (dualNilpotentPair R) = X ^ 2 - C (DualNumber.eps : DualNumber R) * X := by
  rw [cartierDivisorPoly_fin_two_expand]
  have h0 : dualNilpotentPair R 0 = 0 := rfl
  have h1 : dualNilpotentPair R 1 = DualNumber.eps := rfl
  rw [h0, h1, zero_add, zero_mul, map_zero, add_zero]

/-- Non-vanishing first-order tangent remainder `(X ^ 2) %ₘ cartierDivisorPoly {0, ε} = C ε * X`. -/
theorem modByMonic_sq_dualNilpotentPair :
    (X ^ 2 : Polynomial (DualNumber R)) %ₘ cartierDivisorPoly (dualNilpotentPair R) =
      C (DualNumber.eps : DualNumber R) * X := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have hsub_dn : Subsingleton (DualNumber R) :=
      ⟨fun a b => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    exact Subsingleton.elim _ _
  · have hdecomp : C (DualNumber.eps : DualNumber R) * X +
        cartierDivisorPoly (dualNilpotentPair R) * 1 = X ^ 2 := by
      rw [cartierDivisorPoly_dualNilpotentPair]
      ring
    have hdeg : (C (DualNumber.eps : DualNumber R) * X).degree <
        (cartierDivisorPoly (dualNilpotentPair R)).degree := by
      have hnt_dn : Nontrivial (DualNumber R) := inferInstance
      rw [degree_cartierDivisorPoly, Fintype.card_fin]
      refine lt_of_le_of_lt (degree_mul_le _ _) ?_
      rw [degree_X]
      exact lt_of_le_of_lt (add_le_of_nonpos_left degree_C_le) (by decide)
    exact (div_modByMonic_unique 1 (C (DualNumber.eps : DualNumber R) * X)
      (cartierDivisorPoly_monic (dualNilpotentPair R)) ⟨hdecomp, hdeg⟩).2

/-- **Infinitesimal `DualNumber` Obstruction**: over every nontrivial commutative ring `R`, the
injective pair `{0, ε}` in `DualNumber R` satisfies `0² = ε² = 0`, yet `[0] + [ε]` is *not* a
sub-Cartier divisor of `V(X²)`. -/
theorem not_isSubCartierDivisor_dualNilpotentPair_sq [Nontrivial R] :
    ¬ IsSubCartierDivisor (dualNilpotentPair R) (X ^ 2) := by
  rw [isSubCartierDivisor_iff_modByMonic_eq_zero, modByMonic_sq_dualNilpotentPair]
  intro hzero
  have hc1 := congr_arg (fun P : Polynomial (DualNumber R) => (P.coeff 1).snd) hzero
  simp at hc1

/-- After base change along `(TrivSqZeroExt.fstHom R R R).toRingHom : R[ε] →+* R` killing `(ε)`,
`dualNilpotentPair R` collapses to `(0, 0)` and becomes an exact Cartier divisor for `X ^ 2`. -/
theorem isExactCartierDivisor_fst_dualNilpotentPair_sq :
    IsExactCartierDivisor ((TrivSqZeroExt.fstHom R R R).toRingHom ∘ dualNilpotentPair R)
      ((X ^ 2 : Polynomial (DualNumber R)).map (TrivSqZeroExt.fstHom R R R).toRingHom) := by
  rw [isExactCartierDivisor_def, cartierDivisorPoly_fin_two_expand]
  simp [Function.comp_apply]

end NewtonTwoPointAndDualNumber

-- 5. Katz–Mazur's arithmetic `ZMod 4` nilpotent sharpness and concrete positive witnesses

section ZMod4SharpnessAndConcreteWitnesses

/-- Katz–Mazur's arithmetic 2-point family `x : Fin 2 → ZMod 4` with `x 0 = 0` and `x 1 = 2`,
exhibiting torsion nilpotent obstruction in unreduced Artinian bases `ℤ/p²ℤ` (§1.3, §1.9). -/
def zmod4NilpotentPair : Fin 2 → ZMod 4 :=
  fun i => if i = 0 then 0 else 2

/-- Unfolding equation for `zmod4NilpotentPair`. -/
@[simp]
theorem zmod4NilpotentPair_apply (i : Fin 2) :
    zmod4NilpotentPair i = if i = 0 then 0 else 2 :=
  rfl

/-- The second section `zmod4NilpotentPair 1 = 2` is a nonzero square-zero nilpotent in `ZMod 4`. -/
theorem zmod4NilpotentPair_ne_and_sq_eq_zero :
    zmod4NilpotentPair 1 ≠ zmod4NilpotentPair 0 ∧ zmod4NilpotentPair 1 ^ 2 = 0 := by
  decide

/-- The 2-point family `zmod4NilpotentPair` (`0 ↦ 0, 1 ↦ 2`) in `ZMod 4` is injective. -/
theorem zmod4NilpotentPair_injective :
    Function.Injective zmod4NilpotentPair := by
  decide

/-- Both distinct points `0` and `2` of `zmod4NilpotentPair` are roots of `X ^ 2` in `ZMod 4`. -/
theorem eval_sq_zmod4NilpotentPair (i : Fin 2) :
    (X ^ 2 : Polynomial (ZMod 4)).eval (zmod4NilpotentPair i) = 0 := by
  fin_cases i
  · simp
  · change (X ^ 2 : Polynomial (ZMod 4)).eval 2 = 0
    rw [eval_pow, eval_X]
    decide

/-- Exact quadratic expansion `cartierDivisorPoly zmod4NilpotentPair = X ^ 2 - 2 * X` in
`(ZMod 4)[X]`. -/
theorem cartierDivisorPoly_zmod4NilpotentPair :
    cartierDivisorPoly zmod4NilpotentPair = X ^ 2 - 2 * X := by
  rw [cartierDivisorPoly_fin_two_expand]
  have h0 : zmod4NilpotentPair 0 = 0 := rfl
  have h1 : zmod4NilpotentPair 1 = 2 := rfl
  rw [h0, h1, zero_add, zero_mul, map_zero, add_zero]
  have hC2 : (C (2 : ZMod 4) : Polynomial (ZMod 4)) = 2 := map_ofNat C 2
  rw [hC2]

/-- The linear coefficient of `cartierDivisorPoly zmod4NilpotentPair` is `-2 = 2 ≠ 0`, so
`cartierDivisorPoly zmod4NilpotentPair ≠ X ^ 2` in `(ZMod 4)[X]`. -/
theorem cartierDivisorPoly_zmod4NilpotentPair_ne_sq :
    cartierDivisorPoly zmod4NilpotentPair ≠ (X ^ 2 : Polynomial (ZMod 4)) := by
  intro heq
  have hc1 := congr_arg (fun P : Polynomial (ZMod 4) => P.coeff 1) heq
  rw [cartierDivisorPoly_zmod4NilpotentPair] at hc1
  have hleft : (X ^ 2 - 2 * X : Polynomial (ZMod 4)).coeff 1 = -2 := by
    simp [coeff_X_pow]
  have hright : (X ^ 2 : Polynomial (ZMod 4)).coeff 1 = 0 := by
    simp [coeff_X_pow]
  rw [hleft, hright] at hc1
  revert hc1
  decide

/-- Explicit non-zero Euclidean remainder `(X ^ 2) %ₘ (X ^ 2 - 2 * X) = 2 * X` in `(ZMod 4)[X]`. -/
theorem modByMonic_sq_zmod4NilpotentPair :
    (X ^ 2 : Polynomial (ZMod 4)) %ₘ cartierDivisorPoly zmod4NilpotentPair = 2 * X := by
  have hnt4 : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hdecomp :
      (2 * X : Polynomial (ZMod 4)) + cartierDivisorPoly zmod4NilpotentPair * 1 = X ^ 2 := by
    rw [cartierDivisorPoly_zmod4NilpotentPair]
    ring
  have hdeg : (2 * X : Polynomial (ZMod 4)).degree <
      (cartierDivisorPoly zmod4NilpotentPair).degree := by
    rw [degree_cartierDivisorPoly, Fintype.card_fin]
    have h2 : (2 : Polynomial (ZMod 4)) = C (2 : ZMod 4) := (map_ofNat C 2).symm
    rw [h2]
    refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    rw [degree_X]
    exact lt_of_le_of_lt (add_le_of_nonpos_left degree_C_le) (by decide)
  exact (div_modByMonic_unique 1 (2 * X)
    (cartierDivisorPoly_monic zmod4NilpotentPair) ⟨hdecomp, hdeg⟩).2

/-- **Katz–Mazur Arithmetic Nilpotent Sharpness** (§1.3 / §1.9): over `ZMod 4`, the injective
2-point family `zmod4NilpotentPair` (`0, 2`) vanishes pointwise on `X ^ 2`, yet
`¬ IsSubCartierDivisor zmod4NilpotentPair (X ^ 2)` and
`¬ IsExactCartierDivisor zmod4NilpotentPair (X ^ 2)`. -/
theorem not_isSubCartierDivisor_zmod4NilpotentPair_sq :
    ¬ IsSubCartierDivisor zmod4NilpotentPair (X ^ 2) := by
  have hnt4 : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  intro hsub
  have hexact : IsExactCartierDivisor zmod4NilpotentPair (X ^ 2) := by
    refine (isSubCartierDivisor_iff_isExactCartierDivisor_of_monic zmod4NilpotentPair
      (monic_X_pow 2) ?_).mp hsub
    rw [natDegree_X_pow, Fintype.card_fin]
  exact cartierDivisorPoly_zmod4NilpotentPair_ne_sq hexact

/-- Residue-field collapse modulo `(2)`: reducing `ZMod 4 →+* ZMod 2` along `ZMod.castHom`
collapses `zmod4NilpotentPair` to `(0, 0)` in `ZMod 2`, where `IsExactCartierDivisor` *does* hold
on `X ^ 2`, demonstrating that Cartier divisor equality cannot be tested on residue fields alone. -/
theorem isExactCartierDivisor_zmod4NilpotentPair_mod_two :
    IsExactCartierDivisor (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) ∘ zmod4NilpotentPair)
      (X ^ 2 : Polynomial (ZMod 2)) := by
  rw [isExactCartierDivisor_def, cartierDivisorPoly_fin_two_expand]
  have hc2 : (ZMod.cast (2 : ZMod 4) : ZMod 2) = 0 := by decide
  simp [Function.comp_apply, hc2]

/-- Signed three-point family `(-1, 0, 1)` over `ℤ`. -/
def intSignedTriple : Fin 3 → ℤ :=
  fun i => (i.val : ℤ) - 1

/-- Unfolding equation for `intSignedTriple`. -/
@[simp]
theorem intSignedTriple_apply (i : Fin 3) :
    intSignedTriple i = (i.val : ℤ) - 1 :=
  rfl

/-- `intSignedTriple` is injective over `ℤ`. -/
theorem intSignedTriple_injective :
    Function.Injective intSignedTriple := by
  intro i j hij
  simp only [intSignedTriple_apply, sub_left_inj, Nat.cast_inj] at hij
  exact Fin.ext hij

/-- Concrete positive witness 1 (`ℤ`): `(-1, 0, 1)` cuts out the exact cubic Cartier divisor
`X ^ 3 - X` in `ℤ[X]`. -/
theorem isExactCartierDivisor_intSignedTriple :
    IsExactCartierDivisor intSignedTriple (X ^ 3 - X) := by
  have hmonic : (X ^ 3 - X : Polynomial ℤ).Monic := by
    refine monic_X_pow_sub ?_
    rw [degree_X]
    decide
  have hdeg : (X ^ 3 - X : Polynomial ℤ).natDegree = Fintype.card (Fin 3) := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow, Fintype.card_fin]
    rw [natDegree_X, natDegree_X_pow]
    decide
  rw [isExactCartierDivisor_iff_forall_eval_eq_zero_of_injective
    intSignedTriple_injective hmonic hdeg]
  intro i
  fin_cases i
  · norm_num [intSignedTriple]
  · norm_num [intSignedTriple]
  · norm_num [intSignedTriple]

/-- Concrete sub-divisor witness 1a (`ℤ`): `IsSubCartierDivisor intSignedTriple (X ^ 3 - X)`. -/
theorem isSubCartierDivisor_intSignedTriple :
    IsSubCartierDivisor intSignedTriple (X ^ 3 - X) :=
  isExactCartierDivisor_intSignedTriple.isSubCartierDivisor

/-- Concrete strict sub-Cartier divisor witness 1b (`ℤ`): `(-1, 0, 1)` is a proper sub-Cartier
divisor of `X ^ 4 - X ^ 2 = (X ^ 3 - X) * X` without being an exact Cartier divisor. -/
theorem isSubCartierDivisor_intSignedTriple_quartic :
    IsSubCartierDivisor intSignedTriple (X ^ 4 - X ^ 2) ∧
      ¬ IsExactCartierDivisor intSignedTriple (X ^ 4 - X ^ 2) := by
  have hmul : (X ^ 4 - X ^ 2 : Polynomial ℤ) = (X ^ 3 - X) * X := by ring
  refine ⟨?_, ?_⟩
  · rw [hmul]
    exact isSubCartierDivisor_intSignedTriple.mul_right X
  · intro hexact
    have hdeg := congr_arg Polynomial.natDegree hexact
    rw [natDegree_cartierDivisorPoly, Fintype.card_fin] at hdeg
    have hd4 : (X ^ 4 - X ^ 2 : Polynomial ℤ).natDegree = 4 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
      rw [natDegree_X_pow, natDegree_X_pow]
      decide
    omega

/-- Collapsed 4-fold origin family `(0, 0, 0, 0)` over `ZMod 2`. -/
def zmod2CollapsedOrigin : Fin 4 → ZMod 2 :=
  fun _ => 0

/-- Unfolding equation for `zmod2CollapsedOrigin`. -/
@[simp]
theorem zmod2CollapsedOrigin_apply (i : Fin 4) :
    zmod2CollapsedOrigin i = 0 :=
  rfl

/-- Concrete positive witness 2a (collapsed multiplicity-4 origin divisor over `ZMod 2`):
`4 • [0] = V(X ^ 4)` in `(ZMod 2)[X]`. -/
theorem isExactCartierDivisor_zmod2CollapsedOrigin :
    IsExactCartierDivisor zmod2CollapsedOrigin (X ^ 4) := by
  rw [isExactCartierDivisor_def]
  change cartierDivisorPoly (fun _ : Fin 4 => (0 : ZMod 2)) = X ^ 4
  rw [cartierDivisorPoly_const, Fintype.card_fin, map_zero, sub_zero]

/-- Sub-Cartier divisor witness corresponding to `zmod2CollapsedOrigin` on `X ^ 4`. -/
theorem isSubCartierDivisor_zmod2CollapsedOrigin :
    IsSubCartierDivisor zmod2CollapsedOrigin (X ^ 4) :=
  isExactCartierDivisor_zmod2CollapsedOrigin.isSubCartierDivisor

/-- Collapsed 4-fold unit family `(1, 1, 1, 1)` over `ZMod 2` (Frobenius / Igusa inseparable point
collapse in characteristic `2`, Katz–Mazur §1.9–1.10 and Ch. 12). -/
def zmod2CollapsedUnit : Fin 4 → ZMod 2 :=
  fun _ => 1

/-- Unfolding equation for `zmod2CollapsedUnit`. -/
@[simp]
theorem zmod2CollapsedUnit_apply (i : Fin 4) :
    zmod2CollapsedUnit i = 1 :=
  rfl

/-- Concrete positive witness 2b (Frobenius 2-power collapse over `ZMod 2`):
`4 • [1] = V((X - 1)^4) = V(X ^ 4 + 1)` in `(ZMod 2)[X]`. -/
theorem isExactCartierDivisor_zmod2CollapsedUnit :
    IsExactCartierDivisor zmod2CollapsedUnit (X ^ 4 + 1) := by
  rw [isExactCartierDivisor_def]
  change cartierDivisorPoly (fun _ : Fin 4 => (1 : ZMod 2)) = X ^ 4 + 1
  rw [cartierDivisorPoly_const, Fintype.card_fin, map_one]
  have hexpand : ((X - 1 : Polynomial (ZMod 2)) ^ 4) =
      X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 4 * X + 1 := by
    ring
  rw [hexpand]
  have hchar2 : (2 : Polynomial (ZMod 2)) = 0 := by
    rw [← map_ofNat C 2]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, map_zero]
  have h4 : (4 : Polynomial (ZMod 2)) = 0 := by
    calc (4 : Polynomial (ZMod 2)) = 2 * 2 := by ring
      _ = 0 := by rw [hchar2, mul_zero]
  have h6 : (6 : Polynomial (ZMod 2)) = 0 := by
    calc (6 : Polynomial (ZMod 2)) = 2 * 3 := by ring
      _ = 0 := by rw [hchar2, zero_mul]
  rw [h4, h6]
  simp

/-- Étale 2-point family `(0, 1)` over the non-domain ring `ZMod 4`. -/
def zmod4EtalePair : Fin 2 → ZMod 4 :=
  fun i => if i = 0 then 0 else 1

/-- Unfolding equation for `zmod4EtalePair`. -/
@[simp]
theorem zmod4EtalePair_apply (i : Fin 2) :
    zmod4EtalePair i = if i = 0 then 0 else 1 :=
  rfl

/-- Pairwise differences of `zmod4EtalePair` (`±1` in `ZMod 4`) are units, even though `ZMod 4`
is not an integral domain. -/
theorem zmod4EtalePair_isUnit_sub :
    ∀ i j : Fin 2, i ≠ j → IsUnit (zmod4EtalePair i - zmod4EtalePair j) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact absurd rfl hij
    · simp only [zmod4EtalePair_apply]
      exact isUnit_one.neg
  · fin_cases j
    · simp [zmod4EtalePair_apply]
    · exact absurd rfl hij

/-- Concrete positive witness 3 (étale divisor over non-domain `ZMod 4`): by the étale
unit-difference criterion, `[0] + [1] = V(X ^ 2 - X)` in `(ZMod 4)[X]`. -/
theorem isExactCartierDivisor_zmod4EtalePair :
    IsExactCartierDivisor zmod4EtalePair (X ^ 2 - X) := by
  have hnt4 : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have hmonic : (X ^ 2 - X : Polynomial (ZMod 4)).Monic := by
    refine monic_X_pow_sub ?_
    rw [degree_X]
    decide
  have hdeg : (X ^ 2 - X : Polynomial (ZMod 4)).natDegree = Fintype.card (Fin 2) := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow, Fintype.card_fin]
    rw [natDegree_X, natDegree_X_pow]
    decide
  rw [isExactCartierDivisor_iff_forall_eval_eq_zero_of_isUnit_sub
    zmod4EtalePair_isUnit_sub hmonic hdeg]
  intro i
  fin_cases i
  · simp [zmod4EtalePair]
  · simp [zmod4EtalePair]

/-- Sub-Cartier divisor witness on `(ZMod 4)[X]` corresponding to `zmod4EtalePair`. -/
theorem isSubCartierDivisor_zmod4EtalePair :
    IsSubCartierDivisor zmod4EtalePair (X ^ 2 - X) :=
  isExactCartierDivisor_zmod4EtalePair.isSubCartierDivisor

end ZMod4SharpnessAndConcreteWitnesses

end ShimuraVarieties.CartierDivisor
