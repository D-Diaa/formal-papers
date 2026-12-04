module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Separable

import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.FieldTheory.Separable.Adjoin
import TauCeti.FieldTheory.Separable.OfRootCount
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.FieldTheory.Separable.Tower

/-!
# Simple-Root Criteria, Root-Counting Separability, and Commuting Subalgebras

This module develops three foundational criteria and permanence laws for algebraic separability:

1. **Simple-root characterizations in possibly noncommutative domains**: an element `y` of a domain
   `A` (not assumed commutative or finite-dimensional) over a field `K` is separable over `K` if and
   only if `y` is a simple root of some polynomial `p ∈ K[X]` (`aeval y p = 0` and
   `aeval y (derivative p) ≠ 0`), if and only if `y` is integral over `K` and
   `aeval y (derivative (minpoly K y)) ≠ 0`. When `L = K⟮y⟯` is a simple field extension, this is
   equivalent to `L / K` being finite-dimensional and separable.
2. **Distinct-root counting characterizations of polynomial separability**: for any polynomial
   `p ∈ F[X]` and field extension `E / F`, `Fintype.card (p.rootSet E) ≤ p.natDegree` holds
   unconditionally, and for `p ≠ 0` the lower bound `p.natDegree ≤ Fintype.card (p.rootSet E)`, the
   equality `Fintype.card (p.rootSet E) = p.natDegree`, the conjunction
   `(p.map (algebraMap F E)).Splits ∧ p.Separable`, and `Nonempty (p.rootSet E ≃ Fin p.natDegree)`
   are equivalent without any prior splitting hypothesis. In particular, `p` is separable over `F`
   if and only if `p.natDegree ≤ Fintype.card (p.rootSet E)` in some field extension `E / F`.
3. **Tower invariance and commuting generator subalgebras in noncommutative domains**: along a
   separable field extension `L / K` inside a tower `K → L → A` into a domain `A`, separability of
   elements, of `L`-subalgebras, and of `A` itself is invariant between `K` and `L`. Furthermore, a
   pairwise commuting subset `s ⊆ A` of `K`-separable elements generates an integral commutative
   subalgebra `Algebra.adjoin K s` that is a field (and finite-dimensional over `K` when `s` is
   finite).

## Main declarations
- `IsSeparable.of_aeval_derivative_ne_zero`
- `isSeparable_iff_exists_aeval_eq_zero_and_derivative_ne_zero`
- `isSeparable_iff_isIntegral_and_aeval_derivative_minpoly_ne_zero`
- `isSeparable_tfae`
- `Algebra.finiteDimensional_and_isSeparable_iff_exists_aeval_derivative_ne_zero`
- `Polynomial.card_rootSet_le_natDegree`
- `Polynomial.natDegree_le_card_rootSet_iff`
- `Polynomial.card_rootSet_eq_natDegree_iff`
- `Polynomial.rootSet_tfae`
- `Polynomial.separable_iff_exists_natDegree_le_card_rootSet`
- `isSeparable_iff_of_isSeparable_tower`
- `Subalgebra.isSeparable_restrictScalars_iff`
- `Algebra.isSeparable_iff_of_isSeparable_tower`
- `Set.Pairwise.isIntegral_adjoin_of_isSeparable`
- `Set.Pairwise.isField_adjoin_of_isSeparable`
- `Set.Pairwise.finiteDimensional_adjoin_of_isSeparable`
- `Polynomial.rootSet_rat_separable_and_inseparable_witness`
- `isSeparable_and_not_isSeparable_adjoinPthRoots_ratFunc_zmod_two_witness`
-/

public section

universe u

open Polynomial
open scoped IntermediateField IsMulCommutative

/-! ### Simple-root characterizations in possibly noncommutative domains -/

section SimpleRoot

variable {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]

private lemma aeval_derivative_minpoly_ne_zero {y : A} (h : IsSeparable K y) :
    aeval y (derivative (minpoly K y)) ≠ 0 := by
  intro hd
  obtain ⟨a, b, hab⟩ := h
  have he := congr_arg (aeval y) hab
  simp only [map_add, map_mul, minpoly.aeval, hd, mul_zero, add_zero, map_one, zero_ne_one] at he

/-- In a possibly noncommutative domain `A` over a field `K`, any element `y : A` that is a simple
root of a polynomial `p : K[X]` (`aeval y p = 0` and `aeval y (derivative p) ≠ 0`) is separable
over `K`. -/
theorem IsSeparable.of_aeval_derivative_ne_zero {p : K[X]} {y : A} (hp : aeval y p = 0)
    (hd : aeval y (derivative p) ≠ 0) : IsSeparable K y := by
  have hint : IsIntegral K y :=
    IsAlgebraic.isIntegral ⟨p, fun h0 ↦ hd (by rw [h0, derivative_zero, map_zero]), hp⟩
  rw [IsSeparable, separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro h0
  obtain ⟨r, hr⟩ := minpoly.dvd K y hp
  refine hd ?_
  rw [hr, derivative_mul, h0, map_add, map_mul, map_mul, minpoly.aeval]
  simp

/-- In a possibly noncommutative domain `A` over a field `K`, an element `y : A` is separable over
`K` if and only if `y` is a simple root of some polynomial `p : K[X]`. -/
theorem isSeparable_iff_exists_aeval_eq_zero_and_derivative_ne_zero {y : A} :
    IsSeparable K y ↔ ∃ p : K[X], aeval y p = 0 ∧ aeval y (derivative p) ≠ 0 :=
  ⟨fun h ↦ ⟨minpoly K y, minpoly.aeval K y, aeval_derivative_minpoly_ne_zero h⟩,
    fun ⟨_, hp, hd⟩ ↦ IsSeparable.of_aeval_derivative_ne_zero hp hd⟩

/-- In a possibly noncommutative domain `A` over a field `K`, an element `y : A` is separable over
`K` if and only if `y` is integral over `K` and the formal derivative of `minpoly K y` does not
vanish at `y`. -/
theorem isSeparable_iff_isIntegral_and_aeval_derivative_minpoly_ne_zero {y : A} :
    IsSeparable K y ↔ IsIntegral K y ∧ aeval y (derivative (minpoly K y)) ≠ 0 :=
  ⟨fun h ↦ ⟨h.isIntegral, aeval_derivative_minpoly_ne_zero h⟩,
    fun ⟨_, hd⟩ ↦ IsSeparable.of_aeval_derivative_ne_zero (minpoly.aeval K y) hd⟩

/-- Equivalence of separability of an element `y` in a domain `A` over a field `K`, existence of a
polynomial in `K[X]` having `y` as a simple root, and integrality of `y` over `K` with nonvanishing
minimal-polynomial derivative at `y`. -/
theorem isSeparable_tfae {y : A} :
    [IsSeparable K y,
      ∃ p : K[X], aeval y p = 0 ∧ aeval y (derivative p) ≠ 0,
      IsIntegral K y ∧ aeval y (derivative (minpoly K y)) ≠ 0].TFAE := by
  tfae_have 1 ↔ 2 := isSeparable_iff_exists_aeval_eq_zero_and_derivative_ne_zero
  tfae_have 1 ↔ 3 := isSeparable_iff_isIntegral_and_aeval_derivative_minpoly_ne_zero
  tfae_finish

end SimpleRoot

section SimpleExtension

/-- A simple field extension `L = K⟮y⟯` is finite-dimensional and separable over `K` if and only if
`y` is a simple root of some polynomial `p : K[X]`. -/
theorem Algebra.finiteDimensional_and_isSeparable_iff_exists_aeval_derivative_ne_zero
    {K L : Type*} [Field K] [Field L] [Algebra K L] {y : L} (hgen : K⟮y⟯ = ⊤) :
    (FiniteDimensional K L ∧ Algebra.IsSeparable K L) ↔
      ∃ p : K[X], aeval y p = 0 ∧ aeval y (derivative p) ≠ 0 :=
  ⟨fun ⟨_, _⟩ ↦
    isSeparable_iff_exists_aeval_eq_zero_and_derivative_ne_zero.mp
      (Algebra.IsSeparable.isSeparable K y),
    fun ⟨_, hp, hd⟩ ↦
      TauCeti.finiteDimensional_and_isSeparable_of_aeval_derivative_ne_zero hgen hp hd⟩

end SimpleExtension

/-! ### Distinct-root counting criteria for polynomial separability -/

namespace Polynomial

section RootCount

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- For any polynomial `p : F[X]` over a field `F` and any field extension `E / F`, the number of
distinct roots of `p` in `E` is at most `p.natDegree` (including `p = 0`, where `rootSet 0 E = ∅`
and `natDegree 0 = 0`). -/
theorem card_rootSet_le_natDegree (p : F[X]) :
    Fintype.card (p.rootSet E) ≤ p.natDegree := by
  classical
  simpa only [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe] using
    (Multiset.toFinset_card_le (p.map (algebraMap F E)).roots).trans p.card_roots_map_le_natDegree

/-- A nonzero polynomial `p : F[X]` has at least `p.natDegree` distinct roots in a field extension
`E / F` if and only if `p` splits into linear factors over `E` and `p` is separable. -/
theorem natDegree_le_card_rootSet_iff {p : F[X]} (hp : p ≠ 0) :
    p.natDegree ≤ Fintype.card (p.rootSet E) ↔
      (p.map (algebraMap F E)).Splits ∧ p.Separable := by
  refine ⟨fun h ↦ ?_, fun ⟨hsplit, hsep⟩ ↦ (card_rootSet_eq_natDegree hsep hsplit).ge⟩
  have hsep : p.Separable := separable_of_natDegree_le_card_rootSet hp h
  have hcard : (p.map (algebraMap F E)).roots.card = (p.map (algebraMap F E)).natDegree := by
    apply le_antisymm (card_roots' _)
    calc
      (p.map (algebraMap F E)).natDegree = p.natDegree := natDegree_map _
      _ ≤ Fintype.card (p.rootSet E) := h
      _ ≤ (p.map (algebraMap F E)).roots.card := by
        classical
        simpa only [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe] using
          Multiset.toFinset_card_le (p.map (algebraMap F E)).roots
  exact ⟨splits_iff_card_roots.mpr hcard, hsep⟩

/-- A nonzero polynomial `p : F[X]` has `p.natDegree` distinct roots in a field extension `E / F`
if and only if `p` splits into linear factors over `E` and `p` is separable, without assuming
splitting in advance. -/
theorem card_rootSet_eq_natDegree_iff {p : F[X]} (hp : p ≠ 0) :
    Fintype.card (p.rootSet E) = p.natDegree ↔
      (p.map (algebraMap F E)).Splits ∧ p.Separable := by
  rw [← natDegree_le_card_rootSet_iff hp]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (card_rootSet_le_natDegree p) h⟩

/-- For a nonzero polynomial `p : F[X]` and a field extension `E / F`, having at least
`p.natDegree` distinct roots in `E`, having `p.natDegree` distinct roots in `E`, splitting over `E`
with `p` separable, and admitting a bijection `p.rootSet E ≃ Fin p.natDegree` are equivalent. -/
theorem rootSet_tfae {p : F[X]} (hp : p ≠ 0) :
    [p.natDegree ≤ Fintype.card (p.rootSet E),
      Fintype.card (p.rootSet E) = p.natDegree,
      (p.map (algebraMap F E)).Splits ∧ p.Separable,
      Nonempty (p.rootSet E ≃ Fin p.natDegree)].TFAE := by
  tfae_have 1 ↔ 3 := natDegree_le_card_rootSet_iff hp
  tfae_have 2 ↔ 3 := card_rootSet_eq_natDegree_iff hp
  tfae_have 2 ↔ 4 := ⟨fun h ↦ ⟨Fintype.equivFinOfCardEq h⟩,
    fun ⟨e⟩ ↦ (Fintype.card_congr e).trans (Fintype.card_fin p.natDegree)⟩
  tfae_finish

end RootCount

/-- A nonzero polynomial `p : F[X]` over a field `F : Type u` is separable if and only if there
exists a field extension `E : Type u` of `F` in which `p` has at least `p.natDegree` distinct
roots. -/
theorem separable_iff_exists_natDegree_le_card_rootSet {F : Type u} [Field F] {p : F[X]}
    (hp : p ≠ 0) :
    p.Separable ↔
      ∃ (E : Type u) (_ : Field E) (_ : Algebra F E),
        p.natDegree ≤ Fintype.card (p.rootSet E) := by
  refine ⟨fun hsep ↦ ⟨p.SplittingField, inferInstance, inferInstance, ?_⟩,
    fun ⟨E, hField, hAlg, hle⟩ ↦ ?_⟩
  · exact (card_rootSet_eq_natDegree hsep (SplittingField.splits p)).ge
  · let _ : Field E := hField
    let _ : Algebra F E := hAlg
    exact separable_of_natDegree_le_card_rootSet hp hle

end Polynomial

/-! ### Tower invariance and commuting generator subalgebras in noncommutative domains -/

section Tower

variable {K L A : Type*} [Field K] [Field L] [Ring A] [IsDomain A]
  [Algebra K L] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
  [Algebra.IsSeparable K L]

/-- Along a separable field extension `L / K` inside a scalar tower `K → L → A` into a possibly
noncommutative domain `A`, an element `x : A` is separable over `K` if and only if `x` is separable
over `L`. -/
theorem isSeparable_iff_of_isSeparable_tower {x : A} :
    IsSeparable K x ↔ IsSeparable L x :=
  ⟨fun h ↦ h.tower_top L, fun h ↦ h.restrictScalars⟩

/-- Along a separable field extension `L / K` inside a scalar tower `K → L → A` into a possibly
noncommutative domain `A`, an `L`-subalgebra `S` of `A` is separable over `K` (by scalar
restriction) if and only if `S` is separable over `L`. -/
theorem Subalgebra.isSeparable_restrictScalars_iff (S : Subalgebra L A) :
    Algebra.IsSeparable K (S.restrictScalars K) ↔ Algebra.IsSeparable L S := by
  simp_rw [Subalgebra.isSeparable_iff, Subalgebra.mem_restrictScalars,
    isSeparable_iff_of_isSeparable_tower (K := K) (L := L)]

/-- Along a separable field extension `L / K` inside a scalar tower `K → L → A` into a possibly
noncommutative domain `A`, `A` is separable over `K` if and only if `A` is separable over `L`. -/
theorem Algebra.isSeparable_iff_of_isSeparable_tower :
    Algebra.IsSeparable K A ↔ Algebra.IsSeparable L A := by
  simp_rw [Algebra.isSeparable_def,
    _root_.isSeparable_iff_of_isSeparable_tower (K := K) (L := L)]

end Tower

namespace Set.Pairwise

section Domain

variable {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]

/-- In a possibly noncommutative domain `A` over a field `K`, the `K`-subalgebra generated by a
pairwise commuting subset `s ⊆ A` of `K`-separable elements is integral over `K`. -/
theorem isIntegral_adjoin_of_isSeparable {s : Set A} (hcomm : s.Pairwise Commute)
    (hsep : ∀ x ∈ s, IsSeparable K x) :
    Algebra.IsIntegral K (Algebra.adjoin K s) := by
  have : Algebra.IsSeparable K (Algebra.adjoin K s) :=
    (hcomm.isSeparable_adjoin_iff).mpr hsep
  infer_instance

/-- In a possibly noncommutative domain `A` over a field `K`, the `K`-subalgebra generated by a
pairwise commuting subset `s ⊆ A` of `K`-separable elements is a field. -/
theorem isField_adjoin_of_isSeparable {s : Set A} (hcomm : s.Pairwise Commute)
    (hsep : ∀ x ∈ s, IsSeparable K x) :
    IsField (Algebra.adjoin K s) := by
  have : IsMulCommutative (Algebra.adjoin K s) := Algebra.isMulCommutative_adjoin K hcomm
  have : Algebra.IsIntegral K (Algebra.adjoin K s) :=
    hcomm.isIntegral_adjoin_of_isSeparable hsep
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

end Domain

/-- Over a field `K`, the `K`-subalgebra of a ring `A` generated by a finite pairwise commuting
subset `s ⊆ A` of `K`-separable elements is finite-dimensional over `K`. -/
theorem finiteDimensional_adjoin_of_isSeparable {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {s : Set A} (hcomm : s.Pairwise Commute) (hs : s.Finite) (hsep : ∀ x ∈ s, IsSeparable K x) :
    FiniteDimensional K (Algebra.adjoin K s) := by
  have : IsMulCommutative (Algebra.adjoin K s) := Algebra.isMulCommutative_adjoin K hcomm
  let s' : Set (Algebra.adjoin K s) := ((↑) : Algebra.adjoin K s → A) ⁻¹' s
  have hs' : s'.Finite := hs.preimage Subtype.val_injective.injOn
  have hint' : ∀ x ∈ s', IsIntegral K x := fun x hx ↦
    ((isSeparable_map_iff (Algebra.adjoin K s).val Subtype.val_injective).mp
      (hsep x hx)).isIntegral
  have : Module.Finite K (Algebra.adjoin K s') :=
    Algebra.finite_adjoin_of_finite_of_isIntegral hs' hint'
  exact (Subalgebra.equivOfEq _ _ Algebra.adjoin_adjoin_coe_preimage).trans
    Subalgebra.topEquiv |>.toLinearEquiv.finiteDimensional

end Set.Pairwise

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Over `ℚ`, `X ^ 2 - 1` has degree `2` and `2` distinct roots in `ℚ` and is separable, whereas
`(X - 1) ^ 2` has degree `2`, splits over `ℚ`, has strictly fewer than `2` distinct roots in `ℚ`,
and is not separable. -/
theorem Polynomial.rootSet_rat_separable_and_inseparable_witness :
    let p : ℚ[X] := X ^ 2 - 1
    let q : ℚ[X] := (X - 1) ^ 2
    p ≠ 0 ∧ p.natDegree = 2 ∧ Fintype.card (p.rootSet ℚ) = 2 ∧ p.Separable ∧
      q ≠ 0 ∧ q.natDegree = 2 ∧ Fintype.card (q.rootSet ℚ) < q.natDegree ∧ ¬ q.Separable := by
  dsimp only
  have hpfac : (X ^ 2 - 1 : ℚ[X]) = (X - C (1 : ℚ)) * (X - C (-1 : ℚ)) := by
    simp only [map_one, map_neg]
    ring
  have hpdeg : (X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by
    rw [hpfac, (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hp0 : (X ^ 2 - 1 : ℚ[X]) ≠ 0 := by
    rintro h
    simp [h] at hpdeg
  have hpsep : (X ^ 2 - 1 : ℚ[X]).Separable :=
    X_pow_sub_one_separable_iff.mpr (by norm_num)
  have hpsplit : ((X ^ 2 - 1 : ℚ[X]).map (algebraMap ℚ ℚ)).Splits := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, hpfac]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have hpcard : Fintype.card ((X ^ 2 - 1 : ℚ[X]).rootSet ℚ) = 2 :=
    (card_rootSet_eq_natDegree hpsep hpsplit).trans hpdeg
  have h1 : (X - 1 : ℚ[X]) = X - C (1 : ℚ) := by simp
  have hqdeg : ((X - 1 : ℚ[X]) ^ 2).natDegree = 2 := by
    rw [h1, natDegree_pow, natDegree_X_sub_C]
  have hq0 : ((X - 1 : ℚ[X]) ^ 2) ≠ 0 := by
    rintro h
    simp [h] at hqdeg
  have hqnsep : ¬ ((X - 1 : ℚ[X]) ^ 2).Separable := by
    intro hsep
    have := (hsep.of_pow (by rw [h1]; exact not_isUnit_X_sub_C (1 : ℚ)) two_ne_zero).2
    omega
  have hqsplit : (((X - 1 : ℚ[X]) ^ 2).map (algebraMap ℚ ℚ)).Splits := by
    rw [Algebra.algebraMap_self, Polynomial.map_id, sq, h1]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  have hqlt : Fintype.card (((X - 1 : ℚ[X]) ^ 2).rootSet ℚ) < ((X - 1 : ℚ[X]) ^ 2).natDegree :=
    lt_of_le_of_ne (Polynomial.card_rootSet_le_natDegree _) fun heq ↦
      hqnsep ((card_rootSet_eq_natDegree_iff_of_splits hq0 hqsplit).mp heq)
  exact ⟨hp0, hpdeg, hpcard, hpsep, hq0, hqdeg, hqlt, hqnsep⟩

/-- In the purely inseparable characteristic-`2` extension `AdjoinPthRoots (RatFunc (ZMod 2))` over
`RatFunc (ZMod 2)`, `1` is separable over `RatFunc (ZMod 2)` while the square root of `RatFunc.X`
is not separable over `RatFunc (ZMod 2)`. -/
theorem isSeparable_and_not_isSeparable_adjoinPthRoots_ratFunc_zmod_two_witness :
    IsSeparable (RatFunc (ZMod 2)) (1 : AdjoinPthRoots (RatFunc (ZMod 2))) ∧
      ¬ IsSeparable (RatFunc (ZMod 2))
        (AdjoinPthRoots.root (RatFunc (ZMod 2)) RatFunc.X) := by
  refine ⟨?_, ?_⟩
  · simpa using isSeparable_algebraMap (F := RatFunc (ZMod 2))
      (K := AdjoinPthRoots (RatFunc (ZMod 2))) 1
  · intro hsep
    let k := RatFunc (ZMod 2)
    have : ExpChar k 2 := .prime Nat.prime_two
    let y : AdjoinPthRoots k := AdjoinPthRoots.root k RatFunc.X
    obtain ⟨c, hc⟩ := IsPurelyInseparable.inseparable k y hsep
    have hpow : algebraMap k (AdjoinPthRoots k) (c ^ 2) =
        algebraMap k (AdjoinPthRoots k) RatFunc.X := by
      rw [map_pow, hc]
      exact AdjoinPthRoots.root_pow (k := k) 2 RatFunc.X
    have hc2 : c ^ 2 = (RatFunc.X : k) :=
      (algebraMap k (AdjoinPthRoots k)).injective hpow
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hc2
      exact RatFunc.X_ne_zero hc2.symm
    have hdeg := congr_arg RatFunc.intDegree hc2
    rw [sq, RatFunc.intDegree_mul hc0 hc0, RatFunc.intDegree_X] at hdeg
    omega

end Witnesses

end
