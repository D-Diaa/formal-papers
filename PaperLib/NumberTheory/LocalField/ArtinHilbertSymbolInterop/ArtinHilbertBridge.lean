module

public import PaperLib.NumberTheory.LocalField.WeilHilbertCocycle
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Symbol

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.QuadraticAlgebra
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass
import TauCeti.NumberTheory.ClassFieldTheory.Local.HilbertPairing
import TauCeti.NumberTheory.ClassFieldTheory.Local.Quadratic
import TauCeti.NumberTheory.ClassFieldTheory.Local.TameSymbol
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.HilbertSymbol.ExtensionNorm
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Formula
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Symbol
import TauCeti.RingTheory.Norm.Equiv

/-!
# Local Artin, Kummer Cup-Product, Norm-Form Hilbert, and Weil Cocycle Bridge

This module establishes the interoperability bridge between four standard realizations of
quadratic local reciprocity over nonarchimedean local fields under standard Lean axioms:

1. the finite local Artin map and norm-residue isomorphism
   `TauCeti.ClassFieldTheory.localArtinMap` and `TauCeti.ClassFieldTheory.normResidue`;
2. the cohomological Kummer cup-product local symbol `TauCeti.ClassFieldTheory.localSymbol`
   along `TauCeti.ClassFieldTheory.kummerCupPairing`;
3. the quadratic norm-form Hilbert symbol `TauCeti.hilbertSymbol`;
4. the non-dyadic Weil constant cocycle from
   `PaperLib.NumberTheory.LocalField.WeilHilbertCocycle`.

The core algebraic link is an exact identification of the norm group `N_{L/K}(Lˣ)` of any
radical quadratic extension `L = K(s)` (`s² = b`) over a field of characteristic different from
`2` with the norm-form Hilbert kernel `{a ∈ Kˣ | (a, b)_K = 1}` (covering both the split
degree-`1` case and the non-split degree-`2` case). Combined with the symbol–norm criterion,
this yields an unconditional equality between the cohomological mod-`2` Kummer local symbol
(transported to `ℤˣ` via `zmodTwoSignEquiv`) and the norm-form Hilbert symbol, without requiring
an auxiliary field extension in the statement, and ties both to `quadGalSignEquiv ∘ normResidue`
and to Weil's Hilbert-symbol cocycle on non-dyadic local fields and `ℚ_[p]`.

## Main declarations

* `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv`,
  `NumberTheory.ArtinNewformInterop.quadGalSignEquiv`: canonical sign isomorphisms
  `Multiplicative (ZMod 2) ≃* ℤˣ` and `Group.Abelianization Gal(L/K) ≃* ℤˣ` for quadratic
  extensions.
* `NumberTheory.ArtinNewformInterop.localArtinMap_normSubgroup_kernel`: bundled norm-subgroup
  kernel, surjectivity, norm-residue criterion, embedding independence, and abelian norm index.
* `NumberTheory.ArtinNewformInterop.kummerCupPairing_bimultiplicative_skew`: symmetry of
  `kummerCupPairing`, bimultiplicativity, skew-symmetry, and Steinberg vanishing of `localSymbol`.
* `NumberTheory.ArtinNewformInterop.mem_normGroup_quadratic_iff_hilbertSymbol_eq_one`,
  `NumberTheory.ArtinNewformInterop.zmodTwoSign_localSymbol_eq_hilbertSymbol`,
  `NumberTheory.ArtinNewformInterop.normResidue_quad_eq_hilbertSymbol`: exact agreement between
  quadratic norm groups, the quadratic local Artin / norm-residue map, the cohomological Kummer
  local symbol, and the norm-form Hilbert symbol.
* `NumberTheory.ArtinNewformInterop.hilbertSymbol_steinberg_tameUnramified`: non-dyadic
  Steinberg relation, bimultiplicativity, symmetry, tame unramified vanishing for both symbols,
  and non-square unit / uniformizer `-1` evaluation.
* `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_eq_zmodTwoSign_localSymbol`,
  `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_eq_quadGalSign_normResidue`,
  `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_padicNegStdAddChar_eq_localSymbol`,
  `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_padicNegStdAddChar_eq_hilbertSymbol`:
  identification of the Weil constant cocycle with the cohomological local symbol, the quadratic
  norm-residue sign, and the `p`-adic Hilbert symbol, plus concrete non-vacuity witnesses on
  `ℚ_[3]`.

## Source correspondence

* J.-P. Serre, *Local Fields*, GTM 67, Springer (1979), Chapters XI & XIV;
  A. Weil, *Acta Math.* **111** (1964), 143–211 (`\label{sec:lakhb_bridge}`):
  - `\label{def:lakhb_sign_equivs}`:
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_zero`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_one`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_eq_one_iff`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_eq_neg_one_iff`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_symm_one`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_symm_neg_one`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_ofAdd_add`,
    `NumberTheory.ArtinNewformInterop.quadGalSignEquiv`,
    `NumberTheory.ArtinNewformInterop.quadGalSignEquiv_one`,
    `NumberTheory.ArtinNewformInterop.quadGalSignEquiv_of_ne_one`,
    `NumberTheory.ArtinNewformInterop.quadGalSignEquiv_eq_one_iff`,
    `NumberTheory.ArtinNewformInterop.quadGalSignEquiv_eq_neg_one_iff`,
    `NumberTheory.ArtinNewformInterop.isPrimitiveRoot_neg_one_two`.
  - `\label{thm:lakhb_artin_kernel}`:
    `NumberTheory.ArtinNewformInterop.localArtinMap_normSubgroup_kernel`,
    `NumberTheory.ArtinNewformInterop.mem_normGroup_fixedField_of_normResidue`.
  - `\label{thm:lakhb_kummer_pairing}`:
    `NumberTheory.ArtinNewformInterop.kummerCupPairing_bimultiplicative_skew`,
    `NumberTheory.ArtinNewformInterop.localSymbol_kummerClass_neg_self`,
    `NumberTheory.ArtinNewformInterop.localSymbol_kummerClass_nondegenerate`.
  - `\label{thm:lakhb_quad_bridge}`:
    `NumberTheory.ArtinNewformInterop.mem_normGroup_quadratic_iff_hilbertSymbol_eq_one`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSign_localSymbol_eq_hilbertSymbol`,
    `NumberTheory.ArtinNewformInterop.localSymbol_quad_eq_zero_iff_hilbertSymbol_eq_one`,
    `NumberTheory.ArtinNewformInterop.localSymbol_quad_eq_one_iff_hilbertSymbol_eq_neg_one`,
    `NumberTheory.ArtinNewformInterop.normResidue_quad_eq_hilbertSymbol`,
    `NumberTheory.ArtinNewformInterop.quadGalSignEquiv_normResidue_eq_hilbertSymbol`,
    `NumberTheory.ArtinNewformInterop.localArtinMap_quad_nontrivial_iff_hilbertSymbol_neg_one`,
    `NumberTheory.ArtinNewformInterop.exists_quadratic_extension_normResidue_eq_hilbertSymbol`.
  - `\label{thm:lakhb_steinberg_tame}`:
    `NumberTheory.ArtinNewformInterop.hilbertSymbol_eq_one_of_mem_unitFiltration`,
    `NumberTheory.ArtinNewformInterop.localSymbol_quad_eq_zero_of_mem_unitFiltration`,
    `NumberTheory.ArtinNewformInterop.hilbertSymbol_steinberg_tameUnramified`,
    `NumberTheory.ArtinNewformInterop.localSymbol_quad_nonsquare_unit_uniformizer`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSign_localSymbol_uniformizer_self`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSign_localSymbol_oddResidue_formula`,
    `NumberTheory.ArtinNewformInterop.forall_hilbertSymbol_eq_one_iff_isSquare`,
    `NumberTheory.ArtinNewformInterop.normResidue_unramified_unit_and_uniformizer`.
  - `\label{thm:lakhb_weil_bridge}`:
    `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_eq_zmodTwoSign_localSymbol`,
    `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_eq_quadGalSign_normResidue`,
    `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_padicNegStdAddChar_eq_hilbertSymbol`,
    `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_padicNegStdAddChar_eq_localSymbol`,
    `NumberTheory.ArtinNewformInterop.zmodTwoSignEquiv_nontrivial_witness`,
    `NumberTheory.ArtinNewformInterop.hilbertSymbol_padic_three_two_three`,
    `NumberTheory.ArtinNewformInterop.weilConstant_cocycle_padicNegStdAddChar_three_two_three`.

## Formalization notes

None.
-/

public section

namespace NumberTheory.ArtinNewformInterop

open IsLocalRing IsNonarchimedeanLocalField IntermediateField Module Multiplicative TauCeti
  TauCeti.ClassFieldTheory ValuativeRel

/-! ### Canonical Sign Isomorphisms -/

section SignEquivs

/-- The canonical multiplicative isomorphism `Multiplicative (ZMod 2) ≃* ℤˣ` sending `ofAdd 0` to
`1` and `ofAdd 1` to `-1`. -/
def zmodTwoSignEquiv : Multiplicative (ZMod 2) ≃* ℤˣ where
  toFun x := if x.toAdd = 0 then 1 else -1
  invFun u := Multiplicative.ofAdd (if u = 1 then 0 else 1)
  left_inv x := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x.toAdd with h | h
    · rw [← ofAdd_toAdd x, h]; rfl
    · rw [← ofAdd_toAdd x, h]; rfl
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  map_mul' x y := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x.toAdd with hx | hx <;>
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y.toAdd with hy | hy
    · simp only [toAdd_mul, hx, hy, add_zero, ↓reduceIte, mul_one]
    · simp only [toAdd_mul, hx, hy, zero_add, one_ne_zero, ↓reduceIte, one_mul]
    · simp only [toAdd_mul, hx, hy, add_zero, one_ne_zero, ↓reduceIte, mul_one]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [toAdd_mul, hx, hy, h11, one_ne_zero, ↓reduceIte, mul_neg, mul_one, neg_neg]

/-- Evaluation of `zmodTwoSignEquiv` at `ofAdd 0`. -/
theorem zmodTwoSignEquiv_zero :
    zmodTwoSignEquiv (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := by
  change (if (Multiplicative.ofAdd (0 : ZMod 2)).toAdd = 0 then (1 : ℤˣ) else -1) = 1
  simp

/-- Evaluation of `zmodTwoSignEquiv` at `ofAdd 1`. -/
@[simp]
theorem zmodTwoSignEquiv_one :
    zmodTwoSignEquiv (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  change (if (Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 0 then (1 : ℤˣ) else -1) = -1
  simp

/-- `zmodTwoSignEquiv x = 1` if and only if `x.toAdd = 0`. -/
theorem zmodTwoSignEquiv_eq_one_iff (x : Multiplicative (ZMod 2)) :
    zmodTwoSignEquiv x = 1 ↔ x.toAdd = 0 := by
  change (if x.toAdd = 0 then (1 : ℤˣ) else -1) = 1 ↔ x.toAdd = 0
  split_ifs with h <;> simp [h]

/-- `zmodTwoSignEquiv x = -1` if and only if `x.toAdd = 1`. -/
@[simp]
theorem zmodTwoSignEquiv_eq_neg_one_iff (x : Multiplicative (ZMod 2)) :
    zmodTwoSignEquiv x = -1 ↔ x.toAdd = 1 := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x.toAdd with h | h <;>
    change (if x.toAdd = 0 then (1 : ℤˣ) else -1) = -1 ↔ x.toAdd = 1 <;>
    simp [h]

/-- Inverse evaluation of `zmodTwoSignEquiv` at `1`. -/
theorem zmodTwoSignEquiv_symm_one :
    zmodTwoSignEquiv.symm 1 = Multiplicative.ofAdd (0 : ZMod 2) := by
  rw [MulEquiv.symm_apply_eq]
  exact zmodTwoSignEquiv_zero.symm

/-- Inverse evaluation of `zmodTwoSignEquiv` at `-1`. -/
@[simp]
theorem zmodTwoSignEquiv_symm_neg_one :
    zmodTwoSignEquiv.symm (-1) = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [MulEquiv.symm_apply_eq]
  exact zmodTwoSignEquiv_one.symm

/-- Multiplicativity of `zmodTwoSignEquiv` on additive `ZMod 2` inputs. -/
theorem zmodTwoSignEquiv_ofAdd_add (x y : ZMod 2) :
    zmodTwoSignEquiv (Multiplicative.ofAdd (x + y)) =
      zmodTwoSignEquiv (Multiplicative.ofAdd x) * zmodTwoSignEquiv (Multiplicative.ofAdd y) := by
  rw [ofAdd_add, map_mul]

/-- In any field of characteristic different from `2`, `-1` is a primitive square root of unity. -/
theorem isPrimitiveRoot_neg_one_two {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsPrimitiveRoot (-1 : K) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  by_cases hodd : Odd l
  · exfalso
    rw [hodd.neg_one_pow] at hl
    exact h2 (by linear_combination -hl)
  · exact even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)

private lemma zmodTwoSignEquiv_ofAdd_eq_units {x : ZMod 2} {u : ℤˣ}
    (h : x = 0 ↔ u = 1) :
    zmodTwoSignEquiv (Multiplicative.ofAdd x) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [(zmodTwoSignEquiv_eq_one_iff _).mpr (by simpa using h.mpr rfl)]
  · have hx : x ≠ 0 := fun hx0 ↦ absurd (h.mp hx0) (by decide)
    have hx1 : x = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) x hx
    rw [hx1, zmodTwoSignEquiv_one]

/-- The canonical unique multiplicative isomorphism `Group.Abelianization Gal(L/K) ≃* ℤˣ` for any
quadratic Galois extension `L/K`, sending `1` to `1` and the unique nontrivial element to `-1`. -/
noncomputable def quadGalSignEquiv {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = 2) :
    Group.Abelianization Gal(L/K) ≃* ℤˣ := by
  classical
  have hcardG : Nat.card Gal(L/K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : Fact (Nat.card Gal(L/K)).Prime := ⟨hcardG ▸ Nat.prime_two⟩
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card rfl
  let : CommGroup Gal(L/K) := IsCyclic.commGroup
  have hcardA : Nat.card (Group.Abelianization Gal(L/K)) = 2 := by
    rw [← Nat.card_congr (Group.Abelianization.equivOfComm (H := Gal(L/K))).toEquiv, hcardG]
  have huniq := (Nat.card_eq_two_iff' (1 : Group.Abelianization Gal(L/K))).mp hcardA
  let g₀ : Group.Abelianization Gal(L/K) := huniq.choose
  have hg₀_ne : g₀ ≠ 1 := huniq.choose_spec.1
  have hg₀_uniq : ∀ x : Group.Abelianization Gal(L/K), x ≠ 1 → x = g₀ := huniq.choose_spec.2
  have hg₀_sq : g₀ * g₀ = 1 := by
    by_contra hne
    have hself : g₀ * g₀ = g₀ := hg₀_uniq (g₀ * g₀) hne
    exact hg₀_ne (mul_left_cancel (a := g₀) (hself.trans (mul_one g₀).symm))
  exact
    { toFun := fun x ↦ if x = 1 then 1 else -1
      invFun := fun u ↦ if u = 1 then 1 else g₀
      left_inv := fun x ↦ by
        by_cases hx : x = 1
        · simp [hx]
        · simp [hx, (hg₀_uniq x hx).symm]
      right_inv := fun u ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl
        · simp
        · simp [hg₀_ne]
      map_mul' := fun x y ↦ by
        by_cases hx : x = 1 <;> by_cases hy : y = 1
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
        · have hxeq : x = g₀ := hg₀_uniq x hx
          have hyeq : y = g₀ := hg₀_uniq y hy
          simp [hxeq, hyeq, hg₀_sq, hg₀_ne] }

/-- `quadGalSignEquiv` sends `1` to `1`. -/
theorem quadGalSignEquiv_one {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = 2) :
    quadGalSignEquiv hdeg 1 = 1 :=
  map_one (quadGalSignEquiv hdeg)

/-- `quadGalSignEquiv` sends any nontrivial element of `Group.Abelianization Gal(L/K)` to `-1`. -/
@[simp]
theorem quadGalSignEquiv_of_ne_one {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = 2)
    {g : Group.Abelianization Gal(L/K)} (hg : g ≠ 1) :
    quadGalSignEquiv hdeg g = -1 := by
  rcases Int.units_eq_one_or (quadGalSignEquiv hdeg g) with h | h
  · exact absurd ((EmbeddingLike.map_eq_one_iff (f := quadGalSignEquiv hdeg)).mp h) hg
  · exact h

/-- `quadGalSignEquiv hdeg g = 1` if and only if `g = 1`. -/
theorem quadGalSignEquiv_eq_one_iff {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = 2)
    (g : Group.Abelianization Gal(L/K)) :
    quadGalSignEquiv hdeg g = 1 ↔ g = 1 :=
  EmbeddingLike.map_eq_one_iff

/-- `quadGalSignEquiv hdeg g = -1` if and only if `g ≠ 1`. -/
@[simp]
theorem quadGalSignEquiv_eq_neg_one_iff {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (hdeg : Module.finrank K L = 2)
    (g : Group.Abelianization Gal(L/K)) :
    quadGalSignEquiv hdeg g = -1 ↔ g ≠ 1 := by
  refine ⟨fun h hg ↦ ?_, quadGalSignEquiv_of_ne_one hdeg⟩
  rw [hg, map_one] at h
  exact absurd h (by decide)

end SignEquivs

/-! ### Local Artin Reciprocity and Norm-Subgroup Kernel -/

section LocalArtinKernel

open scoped IsMulCommutative

/-- **Local Artin map and norm-subgroup kernel bundle:** for any finite Galois extension `L/K` of
a nonarchimedean local field and any `K`-embedding `ι : L →ₐ[K] SeparableClosure K`, the local
Artin map has kernel `(normGroup K L).toAddSubgroup`, is surjective, agrees with `normResidue`,
is independent of `ι`, and for abelian `L/K` gives `[Kˣ : N_{L/K}(Lˣ)] = [L : K]`. -/
theorem localArtinMap_normSubgroup_kernel (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) :
    (localArtinMap K L ι).ker = (normGroup K L).toAddSubgroup ∧
      Function.Surjective (localArtinMap K L ι) ∧
      (∀ a : Kˣ, normResidue K L (a : Kˣ ⧸ normGroup K L) = 1 ↔ a ∈ normGroup K L) ∧
      (∀ ι' : L →ₐ[K] SeparableClosure K,
        localArtinEquiv K L ι = localArtinEquiv K L ι' ∧
          localArtinMap K L ι = localArtinMap K L ι') ∧
      (∀ a : Kˣ,
        normResidue K L (a : Kˣ ⧸ normGroup K L) =
          (localArtinMap K L ι (Additive.ofMul a)).toMul) ∧
      (IsMulCommutative Gal(L/K) → (normGroup K L).index = Module.finrank K L) := by
  refine ⟨ker_localArtinMap K L ι, surjective_localArtinMap K L ι,
    normResidue_mk_eq_one_iff K L,
    fun ι' ↦ ⟨localArtinEquiv_eq_of_iota K L ι ι', localArtinMap_eq_of_iota K L ι ι'⟩,
    normResidue_mk K L ι, fun hcomm ↦ ?_⟩
  exact index_normGroup_of_isMulCommutative K L

/-- For a finite abelian Galois intermediate field `M/K` inside `AlgebraicClosure K` and any
subgroup `H ≤ Gal(M/K)`, an element `u ∈ Kˣ` whose norm-residue symbol is
`Group.Abelianization.of σ` lies in `N_{M^H/K}((M^H)ˣ)` if and only if `σ ∈ H`. -/
theorem mem_normGroup_fixedField_of_normResidue {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {M : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K M] [IsAbelianGalois K M]
    (H : Subgroup Gal(M/K)) {u : Kˣ} {σ : Gal(M/K)}
    (hσ : Group.Abelianization.of σ = normResidue K M (u : Kˣ ⧸ normGroup K M)) :
    u ∈ normGroup K (IntermediateField.fixedField H) ↔ σ ∈ H :=
  TauCeti.ClassFieldTheory.mem_normGroup_fixedField_iff H hσ

end LocalArtinKernel

/-! ### Kummer Cup Pairing and Cohomological Local Symbol -/

section KummerPairing

/-- **Bimultiplicativity, skew-symmetry, and Steinberg relation for the Kummer local symbol:**
for any field `F`, primitive `n`-th root of unity `ζ ∈ F`, and identification
`tr : H²(G_F, μₙ) ≃+ ZMod n`, the pairing `kummerCupPairing ζ hζ` is symmetric, and
`localSymbol (kummerCupPairing ζ hζ) tr` is bimultiplicative on Kummer classes, skew-symmetric on
all of `H¹(G_F, μₙ)`, and vanishes on Steinberg pairs `a + b = 1`. -/
theorem kummerCupPairing_bimultiplicative_skew {F : Type*} [Field F] {n : ℕ} [NeZero n] {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (hn : IsUnit (n : F)) :
    (kummerCupPairing ζ hζ).flip = kummerCupPairing ζ hζ ∧
      (∀ a a' b : Fˣ,
        localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn (a * a')) (kummerClass F hn b) =
          localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a) (kummerClass F hn b) +
            localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a') (kummerClass F hn b)) ∧
      (∀ a b b' : Fˣ,
        localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a) (kummerClass F hn (b * b')) =
          localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a) (kummerClass F hn b) +
            localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a) (kummerClass F hn b')) ∧
      (∀ x y : continuousCohomology 1 (muNRep n F),
        localSymbol (kummerCupPairing ζ hζ) tr x y =
          -localSymbol (kummerCupPairing ζ hζ) tr y x) ∧
      (∀ {a b : Fˣ}, (a : F) + b = 1 →
        localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a) (kummerClass F hn b) = 0) :=
  ⟨kummerCupPairing_flip ζ hζ,
    localSymbol_kummerClass_mul (kummerCupPairing ζ hζ) tr hn,
    localSymbol_kummerClass_mul_right (kummerCupPairing ζ hζ) tr hn,
    localSymbol_antisymm ζ hζ tr,
    fun hab ↦ localSymbol_kummerClass_eq_zero_of_add_eq_one (kummerCupPairing ζ hζ) tr hn hab⟩

/-- **Self-negation vanishing for the cohomological local symbol:** `(a, -a) = 0` in `ZMod n`
for every `a ∈ Fˣ`, derived directly from bimultiplicativity and the Steinberg relation. -/
theorem localSymbol_kummerClass_neg_self {F : Type*} [Field F] {n : ℕ} [NeZero n] {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (tr : continuousCohomology 2 (muNRep n F) ≃+ ZMod n)
    (hn : IsUnit (n : F)) (a : Fˣ) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a) (kummerClass F hn (-a)) = 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    rw [kummerClass_one, map_zero, LinearMap.zero_apply]
  · have h1a : (1 : F) - a ≠ 0 := sub_ne_zero.mpr (fun h ↦ ha1 (Units.ext h.symm))
    have h1ai : (1 : F) - (a⁻¹ : Fˣ) ≠ 0 := by
      refine sub_ne_zero.mpr (fun h ↦ ha1 ?_)
      have h' : (a⁻¹ : Fˣ) = 1 := Units.ext h.symm
      simpa using congrArg Inv.inv h'
    let u : Fˣ := Units.mk0 ((1 : F) - a) h1a
    let v : Fˣ := Units.mk0 ((1 : F) - (a⁻¹ : Fˣ)) h1ai
    have hu : (a : F) + u = 1 := by simp [u]
    have hv : ((a⁻¹ : Fˣ) : F) + v = 1 := by simp [v]
    have hrel : -a * v = u := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_neg, Units.val_mk0, u, v, Units.val_inv_eq_inv_val]
      field_simp [a.ne_zero]
      ring
    have hst1 := localSymbol_kummerClass_eq_zero_of_add_eq_one (kummerCupPairing ζ hζ) tr hn hu
    have hst2 := localSymbol_kummerClass_eq_zero_of_add_eq_one (kummerCupPairing ζ hζ) tr hn hv
    have hadd := localSymbol_kummerClass_mul_right (kummerCupPairing ζ hζ) tr hn a (-a) v
    rw [hrel, hst1] at hadd
    have hinv : localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn a)
        (kummerClass F hn v) = 0 := by
      have h0 : localSymbol (kummerCupPairing ζ hζ) tr (kummerClass F hn (a * a⁻¹))
          (kummerClass F hn v) = 0 := by
        rw [mul_inv_cancel, kummerClass_one, map_zero, LinearMap.zero_apply]
      rw [localSymbol_kummerClass_mul (kummerCupPairing ζ hζ) tr hn a a⁻¹ v, hst2, add_zero] at h0
      exact h0
    rw [hinv, add_zero] at hadd
    exact hadd.symm

/-- **Nondegeneracy of the local Kummer symbol:** over a nonarchimedean local field `K` containing
a primitive `n`-th root of unity `ζ`, an element `b ∈ Kˣ` pairs trivially with all `a ∈ Kˣ` if and
only if `b ∈ (Kˣ)ⁿ`, and the bilinear map `localSymbol (kummerCupPairing ζ hζ) tr` is separating
in the second variable. -/
theorem localSymbol_kummerClass_nondegenerate {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (tr : continuousCohomology 2 (muNRep n K) ≃+ ZMod n) :
    (∀ b : Kˣ,
      (∀ a : Kˣ,
        localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hζ.neZero'.out.isUnit a)
          (kummerClass K hζ.neZero'.out.isUnit b) = 0) ↔
        b ∈ powerSubgroup Kˣ n) ∧
      (localSymbol (kummerCupPairing ζ hζ) tr).SeparatingRight :=
  ⟨forall_localSymbol_kummerClass_eq_zero_iff hζ tr, separatingRight_localSymbol hζ tr⟩

end KummerPairing

/-! ### Quadratic Norm-Group and Cohomological–Hilbert Bridge -/

section QuadraticBridge

private lemma normGroup_quadratic_eq_quadraticNormSubgroup {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {b : Kˣ} {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] {s : L}
    (hs : s ^ 2 = algebraMap K L b) (hgen : K⟮s⟯ = ⊤) :
    normGroup K L = quadraticNormSubgroup (b : K) := by
  let : Invertible (2 : K) := invertibleOfNonzero h2
  by_cases hb : IsSquare b
  · rcases hb with ⟨c, hbc⟩
    have hsq : (s - algebraMap K L c) * (s + algebraMap K L c) = 0 := by
      have : s ^ 2 = (algebraMap K L c) ^ 2 := by
        rw [hs, hbc, Units.val_mul, map_mul, sq]
      linear_combination this
    have hs_mem : s ∈ (⊥ : IntermediateField K L) := by
      rcases mul_eq_zero.mp hsq with h | h
      · exact IntermediateField.mem_bot.mpr ⟨c, (sub_eq_zero.mp h).symm⟩
      · exact IntermediateField.mem_bot.mpr
          ⟨-c, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h).symm⟩
    have htop_bot : (⊤ : IntermediateField K L) = ⊥ := by
      rw [← hgen]
      exact le_antisymm (IntermediateField.adjoin_le_iff.mpr (by simpa using hs_mem)) bot_le
    have hfin1 : Module.finrank K L = 1 := by
      have h1 : Module.finrank K (⊥ : IntermediateField K L) = 1 := IntermediateField.finrank_bot
      rw [← htop_bot] at h1
      exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm.trans h1
    rw [TauCeti.normGroup_eq_top_of_finrank_eq_one hfin1]
    symm
    rw [eq_top_iff]
    intro a _
    exact (hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup b a).mp
      (hilbertSymbol_eq_one_of_isSquare_left ⟨c, hbc⟩ a)
  · have : Fact (¬ IsSquare (b : K)) := ⟨by rwa [Units.isSquare_coe_iff]⟩
    let φ : QuadraticAlgebra K (b : K) 0 →ₐ[K] L :=
      QuadraticAlgebra.lift ⟨s, by
        rw [← sq, hs, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩
    have hsurj : Function.Surjective φ := by
      have hmem : s ∈ φ.fieldRange := ⟨QuadraticAlgebra.omega, by simp [φ]⟩
      have hrange : φ.fieldRange = ⊤ :=
        eq_top_iff.mpr (hgen ▸ IntermediateField.adjoin_le_iff.mpr (by simpa using hmem))
      intro y
      have hy : y ∈ φ.fieldRange := hrange.symm ▸ trivial
      exact hy
    let e : QuadraticAlgebra K (b : K) 0 ≃ₐ[K] L := AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
    rw [← AlgEquiv.normGroup_eq e]
    ext a
    rw [mem_normGroup_iff, mem_quadraticNormSubgroup_iff]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [← Algebra.norm_quadraticAlgebra_apply, hz]
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [Algebra.norm_quadraticAlgebra_apply, hz]

/-- **Quadratic norm-group bridge:** over any field `K` with `2 ≠ 0` and any finite extension
`L = K(s)` generated by a square root `s` of `b ∈ Kˣ` (covering both the split degree-`1` case
and the non-split degree-`2` case), an element `a ∈ Kˣ` lies in `N_{L/K}(Lˣ)` if and only if
the norm-form Hilbert symbol `hilbertSymbol a b` equals `1`. -/
theorem mem_normGroup_quadratic_iff_hilbertSymbol_eq_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {b : Kˣ} {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] {s : L}
    (hs : s ^ 2 = algebraMap K L b) (hgen : K⟮s⟯ = ⊤) (a : Kˣ) :
    a ∈ normGroup K L ↔ hilbertSymbol a b = 1 := by
  let : Invertible (2 : K) := invertibleOfNonzero h2
  rw [normGroup_quadratic_eq_quadraticNormSubgroup h2 hs hgen,
    ← hilbertSymbol_eq_one_iff_mem_quadraticNormSubgroup b a, hilbertSymbol_comm]

/-- **Unconditional cohomological-to-norm-form Hilbert bridge:** over any field `K : Type`
containing a primitive square root of unity `ζ`, for every identification
`tr : H²(G_K, μ₂) ≃+ ZMod 2` and all `a, b ∈ Kˣ`, the cohomological Kummer local symbol
`(a, b) ∈ ZMod 2` transported via `zmodTwoSignEquiv` equals the norm-form Hilbert symbol
`hilbertSymbol a b`. -/
theorem zmodTwoSign_localSymbol_eq_hilbertSymbol {K : Type} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (h2 : IsUnit ((2 : ℕ) : K)) (a b : Kˣ) :
    zmodTwoSignEquiv (Multiplicative.ofAdd
      (localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K h2 a) (kummerClass K h2 b))) =
      hilbertSymbol a b := by
  have h2ne : (2 : K) ≠ 0 := by simpa using h2.ne_zero
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) b) two_pos
  have : FiniteDimensional K K⟮s⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  have ht : AdjoinSimple.gen K s ^ 2 = algebraMap K K⟮s⟯ b := Subtype.ext (by simpa using hs)
  have htop := adjoin_adjoinSimple_gen_eq_top (F := K) s
  apply zmodTwoSignEquiv_ofAdd_eq_units
  rw [localSymbol_eq_zero_iff_mem_normGroup hζ tr h2 a b ht htop,
    mem_normGroup_quadratic_iff_hilbertSymbol_eq_one h2ne ht htop a]

/-- The cohomological mod-`2` Kummer local symbol vanishes if and only if the norm-form Hilbert
symbol equals `1`. -/
theorem localSymbol_quad_eq_zero_iff_hilbertSymbol_eq_one {K : Type} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (h2 : IsUnit ((2 : ℕ) : K)) (a b : Kˣ) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K h2 a) (kummerClass K h2 b) = 0 ↔
      hilbertSymbol a b = 1 := by
  rw [← zmodTwoSign_localSymbol_eq_hilbertSymbol hζ tr h2 a b, zmodTwoSignEquiv_eq_one_iff,
    toAdd_ofAdd]

/-- The cohomological mod-`2` Kummer local symbol equals `1` in `ZMod 2` if and only if the
norm-form Hilbert symbol equals `-1`. -/
theorem localSymbol_quad_eq_one_iff_hilbertSymbol_eq_neg_one {K : Type} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (h2 : IsUnit ((2 : ℕ) : K)) (a b : Kˣ) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K h2 a) (kummerClass K h2 b) = 1 ↔
      hilbertSymbol a b = -1 := by
  rw [← zmodTwoSign_localSymbol_eq_hilbertSymbol hζ tr h2 a b, zmodTwoSignEquiv_eq_neg_one_iff,
    toAdd_ofAdd]

/-- For a quadratic Galois extension `L = K(s)` (`s² = b`, `[L : K] = 2`) of a nonarchimedean
local field `K` with `2 ≠ 0`, the sign of `normResidue K L a` equals `hilbertSymbol a b`. -/
theorem quadGalSignEquiv_normResidue_eq_hilbertSymbol {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2 : (2 : K) ≠ 0) {b : Kˣ}
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {s : L}
    (hs : s ^ 2 = algebraMap K L b) (hgen : K⟮s⟯ = ⊤) (hdeg : Module.finrank K L = 2) (a : Kˣ) :
    quadGalSignEquiv hdeg (normResidue K L (a : Kˣ ⧸ normGroup K L)) = hilbertSymbol a b := by
  have hiff : quadGalSignEquiv hdeg (normResidue K L (a : Kˣ ⧸ normGroup K L)) = 1 ↔
      hilbertSymbol a b = 1 := by
    rw [quadGalSignEquiv_eq_one_iff, normResidue_mk_eq_one_iff,
      mem_normGroup_quadratic_iff_hilbertSymbol_eq_one h2 hs hgen a]
  rcases Int.units_eq_one_or (hilbertSymbol a b) with h | h
  · rw [h, hiff.mpr h]
  · rw [h]
    rcases Int.units_eq_one_or (quadGalSignEquiv hdeg (normResidue K L (a : Kˣ ⧸ normGroup K L)))
      with h1 | h1
    · exact absurd (hiff.mp h1) (by rw [h]; decide)
    · exact h1

/-- **Three-way quadratic reciprocity bridge (`normResidue`, `localSymbol`, `hilbertSymbol`):**
for a quadratic Galois extension `L = K(s)` (`s² = b`, `K⟮s⟯ = ⊤`, `[L : K] = 2`) of a
nonarchimedean local field `K`, the sign of `normResidue K L a`, the sign of
`localArtinMap K L ι a`, the sign of the cohomological Kummer
`localSymbol (kummerCupPairing ζ hζ) tr (a) (b)`, and `hilbertSymbol a b` all agree identically. -/
theorem normResidue_quad_eq_hilbertSymbol {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →ₐ[K] SeparableClosure K) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (h2 : IsUnit ((2 : ℕ) : K)) {b : Kˣ} {s : L} (hs : s ^ 2 = algebraMap K L b)
    (hgen : K⟮s⟯ = ⊤) (hdeg : Module.finrank K L = 2) (a : Kˣ) :
    quadGalSignEquiv hdeg (normResidue K L (a : Kˣ ⧸ normGroup K L)) =
        zmodTwoSignEquiv (Multiplicative.ofAdd
          (localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K h2 a) (kummerClass K h2 b))) ∧
      quadGalSignEquiv hdeg (normResidue K L (a : Kˣ ⧸ normGroup K L)) = hilbertSymbol a b ∧
      quadGalSignEquiv hdeg (localArtinMap K L ι (Additive.ofMul a)).toMul = hilbertSymbol a b := by
  have h2ne : (2 : K) ≠ 0 := by simpa using h2.ne_zero
  have hnr := quadGalSignEquiv_normResidue_eq_hilbertSymbol h2ne hs hgen hdeg a
  have hls := zmodTwoSign_localSymbol_eq_hilbertSymbol hζ tr h2 a b
  refine ⟨hnr.trans hls.symm, hnr, ?_⟩
  rw [← normResidue_mk K L ι a]
  exact hnr

/-- For `L = K(s)` with `s² = b` quadratic Galois over a nonarchimedean local field `K` with
`2 ≠ 0` and nontrivial automorphism `τ ∈ Gal(L/K)`, the local Artin symbol of `a ∈ Kˣ` equals
`τ` if and only if `hilbertSymbol a b = -1`. -/
theorem localArtinMap_quad_nontrivial_iff_hilbertSymbol_neg_one {K : Type} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2 : (2 : K) ≠ 0)
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) {b : Kˣ} {s : L} (hs : s ^ 2 = algebraMap K L b)
    (hgen : K⟮s⟯ = ⊤) {τ : Gal(L/K)} (hτ : τ ≠ 1) (a : Kˣ) :
    localArtinMap K L ι (Additive.ofMul a) = Additive.ofMul (Group.Abelianization.of τ) ↔
      hilbertSymbol a b = -1 := by
  have hζ : IsPrimitiveRoot (-1 : K) 2 := isPrimitiveRoot_neg_one_two h2
  obtain ⟨-, -, hdvd, -⟩ := exists_forall_mem_zpowers_apply_eq hζ hs hgen
  have hdeg : Module.finrank K L = 2 := by
    refine ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left fun h1 ↦ hτ ?_
    have hcard1 : Nat.card Gal(L/K) ≤ 1 := by
      rw [IsGalois.card_aut_eq_finrank, h1]
    exact (Finite.card_le_one_iff_subsingleton.mp hcard1).elim τ 1
  have hcardG : Nat.card Gal(L/K) = 2 := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : Fact (Nat.card Gal(L/K)).Prime := ⟨hcardG ▸ Nat.prime_two⟩
  have : IsCyclic Gal(L/K) := isCyclic_of_prime_card rfl
  have hτ_ab : Group.Abelianization.of τ ≠ (1 : Group.Abelianization Gal(L/K)) := by
    intro h1
    have hker : τ ∈ (Group.Abelianization.of (G := Gal(L/K))).ker := h1
    rw [Group.Abelianization.ker_of, (commutator_eq_bot_iff Gal(L/K)).mpr inferInstance] at hker
    exact hτ hker
  rw [← Additive.toMul.injective.eq_iff, toMul_ofMul, ← normResidue_mk K L ι a,
    ← (quadGalSignEquiv hdeg).injective.eq_iff,
    quadGalSignEquiv_normResidue_eq_hilbertSymbol h2 hs hgen hdeg a,
    quadGalSignEquiv_of_ne_one hdeg hτ_ab]

/-- Every non-square `b ∈ Kˣ` in a nonarchimedean local field `K` with `2 ≠ 0` determines an
explicit quadratic Galois extension `L/K` inside `AlgebraicClosure K` (carrying its canonical
nonarchimedean local field structure) whose norm-residue sign character equals
`a ↦ hilbertSymbol a b`, and every norm from `L` has trivial Hilbert symbol with `b`. -/
theorem exists_quadratic_extension_normResidue_eq_hilbertSymbol {K : Type} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2 : (2 : K) ≠ 0)
    {b : Kˣ} (hb : ¬ IsSquare b) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (hdeg : Module.finrank K L = 2),
      (∀ a : Kˣ,
        quadGalSignEquiv hdeg (normResidue K L (a : Kˣ ⧸ normGroup K L)) = hilbertSymbol a b) ∧
      (∀ c : Lˣ, hilbertSymbol b (Algebra.normUnits K c) = 1) := by
  let : Invertible (2 : K) := invertibleOfNonzero h2
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) b) two_pos
  have hfin : FiniteDimensional K K⟮s⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  have ht : AdjoinSimple.gen K s ^ 2 = algebraMap K K⟮s⟯ b := Subtype.ext (by simpa using hs)
  have htop := adjoin_adjoinSimple_gen_eq_top (F := K) s
  let _ := algebraicExtensionValuativeRel K K⟮s⟯
  let _ := algebraicExtensionNormedFieldTopology K K⟮s⟯
  have _ := finiteExtension_isNonarchimedeanLocalField K K⟮s⟯
  have hζ : IsPrimitiveRoot (-1 : K) 2 := isPrimitiveRoot_neg_one_two h2
  have hgal : IsGalois K K⟮s⟯ := isGalois_of_pow_eq_of_adjoin_eq_top hζ ht htop
  obtain ⟨-, -, hdvd, -⟩ := exists_forall_mem_zpowers_apply_eq hζ ht htop
  have hdeg : Module.finrank K K⟮s⟯ = 2 := by
    refine ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left fun h1 ↦ hb ?_
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
      (IntermediateField.adjoin_simple_eq_bot_iff.mp (IntermediateField.finrank_eq_one_iff.mp h1))
    have hcb : c ^ 2 = b :=
      (algebraMap K (AlgebraicClosure K)).injective (by rw [map_pow, hc, hs])
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact b.ne_zero (by simpa using hcb.symm)
    exact ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hcb.symm)⟩
  refine ⟨K⟮s⟯, hfin, hgal, hdeg, fun a ↦
    quadGalSignEquiv_normResidue_eq_hilbertSymbol h2 ht htop hdeg a, fun c ↦ ?_⟩
  exact TauCeti.hilbertSymbol_normUnits_eq_one ⟨AdjoinSimple.gen K s, by simpa [sq] using ht.symm⟩ c

end QuadraticBridge

/-! ### Non-Dyadic Steinberg, Tame Unramified Vanishing, and Odd-Residue Formulas -/

section NonDyadicTame

private lemma not_ringChar_dvd_two_of_isUnit_two {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2u : IsUnit (2 : 𝒪[K])) :
    ¬ ringChar 𝓀[K] ∣ 2 := by
  have h2res : (2 : 𝓀[K]) ≠ 0 := by exact_mod_cast (h2u.map (residue 𝒪[K])).ne_zero
  intro hdvd
  let : Fintype 𝓀[K] := instFintypeResidueField
  have hchar_pos : 0 < ringChar 𝓀[K] :=
    Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite 𝓀[K] (ringChar 𝓀[K]))
  have hchar_le : ringChar 𝓀[K] ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hchar_ne1 : ringChar 𝓀[K] ≠ 1 := by
    intro h1
    have := ringChar.Nat.cast_ringChar (R := 𝓀[K])
    rw [h1, Nat.cast_one] at this
    exact one_ne_zero this
  have hchar2 : ringChar 𝓀[K] = 2 := by omega
  have hcast := ringChar.Nat.cast_ringChar (R := 𝓀[K])
  rw [hchar2, Nat.cast_ofNat] at hcast
  exact h2res hcast

/-- On a non-dyadic nonarchimedean local field (`2 ∈ 𝒪_Kˣ`), the norm-form Hilbert symbol of any
two valuation-ring units `u, v ∈ unitFiltration K 0` equals `1`. -/
theorem hilbertSymbol_eq_one_of_mem_unitFiltration {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2u : IsUnit (2 : 𝒪[K]))
    {u v : Kˣ} (hu : u ∈ unitFiltration K 0) (hv : v ∈ unitFiltration K 0) :
    hilbertSymbol u v = 1 := by
  let u₀ : 𝒪[K]ˣ := unitFiltrationZeroEquivIntegerUnits ⟨u, hu⟩
  let v₀ : 𝒪[K]ˣ := unitFiltrationZeroEquivIntegerUnits ⟨v, hv⟩
  have hu' : Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) u₀ = u :=
    Units.ext (coe_unitFiltrationZeroEquivIntegerUnits ⟨u, hu⟩)
  have hv' : Units.map (algebraMap 𝒪[K] K : 𝒪[K] →* K) v₀ = v :=
    Units.ext (coe_unitFiltrationZeroEquivIntegerUnits ⟨v, hv⟩)
  rw [← hu', ← hv']
  exact TauCeti.hilbertSymbol_units_map_eq_one h2u u₀ v₀

/-- On a non-dyadic nonarchimedean local field (`2 ∈ 𝒪_Kˣ`), the cohomological mod-`2` Kummer
local symbol of any two valuation-ring units `u, v ∈ unitFiltration K 0` vanishes. -/
theorem localSymbol_quad_eq_zero_of_mem_unitFiltration {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2u : IsUnit (2 : 𝒪[K])) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    {u v : Kˣ} (hu : u ∈ unitFiltration K 0) (hv : v ∈ unitFiltration K 0) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hζ.neZero'.out.isUnit u)
      (kummerClass K hζ.neZero'.out.isUnit v) = 0 :=
  localSymbol_kummerClass_eq_zero_of_mem_unitFiltration hζ tr
    (not_ringChar_dvd_two_of_isUnit_two h2u) hu hv

/-- **Non-dyadic Hilbert symbol Steinberg, bimultiplicativity, tame unramified vanishing, and
non-square unit / uniformizer bundle:** on any non-dyadic nonarchimedean local field `K`
(`2 ∈ 𝒪_Kˣ`), establishes the Steinberg relation `(a, 1 - a)_K = 1`, bimultiplicativity,
symmetry, `(a, -a)_K = 1`, tame unramified vanishing on `unitFiltration K 0` for both
`hilbertSymbol` and cohomological `localSymbol`, and `(δ, ϖ)_K = -1` for every non-square unit
`δ ∈ 𝒪_Kˣ` and uniformizer `ϖ`. -/
theorem hilbertSymbol_steinberg_tameUnramified {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2u : IsUnit (2 : 𝒪[K])) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2) :
    (∀ (a : Kˣ) (h : (1 : K) - a ≠ 0), hilbertSymbol a (Units.mk0 ((1 : K) - a) h) = 1) ∧
      (∀ a₁ a₂ b : Kˣ, hilbertSymbol (a₁ * a₂) b = hilbertSymbol a₁ b * hilbertSymbol a₂ b) ∧
      (∀ a b₁ b₂ : Kˣ, hilbertSymbol a (b₁ * b₂) = hilbertSymbol a b₁ * hilbertSymbol a b₂) ∧
      (∀ a b : Kˣ, hilbertSymbol a b = hilbertSymbol b a) ∧
      (∀ a : Kˣ, hilbertSymbol a (-a) = 1) ∧
      (∀ {u v : Kˣ}, u ∈ unitFiltration K 0 → v ∈ unitFiltration K 0 → hilbertSymbol u v = 1) ∧
      (∀ {u v : Kˣ}, u ∈ unitFiltration K 0 → v ∈ unitFiltration K 0 →
        localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hζ.neZero'.out.isUnit u)
          (kummerClass K hζ.neZero'.out.isUnit v) = 0) ∧
      (∀ {δ : 𝒪[K]ˣ}, ¬ IsSquare δ → ∀ {ϖ : Kˣ}, IsUniformizer K ϖ →
        hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) δ) ϖ = -1) := by
  have h2ne : (2 : K) ≠ 0 := two_ne_zero_of_isUnit_two h2u
  let : Invertible (2 : K) := invertibleOfNonzero h2ne
  refine ⟨fun a h ↦ hilbertSymbol_one_sub a h,
    fun a₁ a₂ b ↦ TauCeti.hilbertSymbol_mul_left h2ne b a₁ a₂,
    fun a b₁ b₂ ↦ TauCeti.hilbertSymbol_mul_right h2ne a b₁ b₂,
    hilbertSymbol_comm, hilbertSymbol_neg_self,
    fun hu hv ↦ hilbertSymbol_eq_one_of_mem_unitFiltration h2u hu hv,
    fun hu hv ↦ localSymbol_quad_eq_zero_of_mem_unitFiltration h2u hζ tr hu hv,
    fun {δ} hδ {ϖ} hϖ ↦ hilbertSymbol_nonsquare_unit_uniformizer h2u hδ
      ((isUniformizer_def ϖ).mp hϖ)⟩

/-- On a non-dyadic local field, the cohomological mod-`2` local symbol of a non-square integer
unit `δ` and a uniformizer `ϖ` equals `1 ∈ ZMod 2`. -/
theorem localSymbol_quad_nonsquare_unit_uniformizer {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2u : IsUnit (2 : 𝒪[K])) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (h2 : IsUnit ((2 : ℕ) : K)) {δ : 𝒪[K]ˣ} (hδ : ¬ IsSquare δ) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    localSymbol (kummerCupPairing ζ hζ) tr
      (kummerClass K h2 (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) δ))
      (kummerClass K h2 ϖ) = 1 :=
  (localSymbol_quad_eq_one_iff_hilbertSymbol_eq_neg_one hζ tr h2 _ _).mpr
    (hilbertSymbol_nonsquare_unit_uniformizer h2u hδ ((isUniformizer_def ϖ).mp hϖ))

/-- On a non-dyadic local field with residue field `𝓀[K]`, the cohomological mod-`2` local symbol
of a uniformizer `ϖ` with itself transforms under `zmodTwoSignEquiv` to
`(-1) ^ ((Nat.card 𝓀[K] - 1) / 2)`. -/
theorem zmodTwoSign_localSymbol_uniformizer_self {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2u : IsUnit (2 : 𝒪[K])) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (h2 : IsUnit ((2 : ℕ) : K)) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    zmodTwoSignEquiv (Multiplicative.ofAdd
      (localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K h2 ϖ) (kummerClass K h2 ϖ))) =
      (-1 : ℤˣ) ^ ((Nat.card 𝓀[K] - 1) / 2) := by
  let : Fintype 𝓀[K] := instFintypeResidueField
  rw [zmodTwoSign_localSymbol_eq_hilbertSymbol hζ tr h2 ϖ ϖ,
    hilbertSymbol_uniformizer_self h2u hϖ, oddResidueSign_neg_one h2u,
    Nat.card_eq_fintype_card]

/-- **Tame odd-residue product formula for the cohomological local symbol:** on a non-dyadic
local field with uniformizer `ϖ`, for any exponents `α, β : ℤ` and integer units `u, v ∈ 𝒪_Kˣ`,
the sign of the cohomological local symbol `(ϖ^α u, ϖ^β v)` obeys the classical tame Hilbert
formula. -/
theorem zmodTwoSign_localSymbol_oddResidue_formula {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2u : IsUnit (2 : 𝒪[K])) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 2) (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (h2 : IsUnit ((2 : ℕ) : K)) {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) (α β : ℤ) (u v : 𝒪[K]ˣ) :
    zmodTwoSignEquiv (Multiplicative.ofAdd
      (localSymbol (kummerCupPairing ζ hζ) tr
        (kummerClass K h2 (ϖ ^ α * Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u))
        (kummerClass K h2 (ϖ ^ β * Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) v)))) =
      ((-1 : ℤˣ) ^ ((Nat.card 𝓀[K] - 1) / 2)) ^ (α * β) *
        hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u) ϖ ^ β *
        hilbertSymbol (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) v) ϖ ^ α := by
  let : Fintype 𝓀[K] := instFintypeResidueField
  rw [zmodTwoSign_localSymbol_eq_hilbertSymbol hζ tr h2,
    hilbertSymbol_oddResidue_formula h2u hϖ α β u v,
    oddResidueSign_eq_hilbertSymbol h2u u hϖ,
    oddResidueSign_eq_hilbertSymbol h2u v hϖ, Nat.card_eq_fintype_card]

/-- **Nondegeneracy of the norm-form Hilbert symbol:** over any nonarchimedean local field `K`
with `2 ≠ 0`, an element `b ∈ Kˣ` satisfies `hilbertSymbol a b = 1` for all `a ∈ Kˣ` if and only
if `b` is a square in `Kˣ`. -/
theorem forall_hilbertSymbol_eq_one_iff_isSquare {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (h2 : (2 : K) ≠ 0) (b : Kˣ) :
    (∀ a : Kˣ, hilbertSymbol a b = 1) ↔ IsSquare b := by
  let : Invertible (2 : K) := invertibleOfNonzero h2
  refine ⟨fun h ↦ ?_, fun hb a ↦ hilbertSymbol_eq_one_of_isSquare_right a hb⟩
  by_contra hns
  obtain ⟨a, ha⟩ := TauCeti.exists_hilbertSymbol_eq_neg_one h2 hns
  rw [hilbertSymbol_comm] at ha
  exact absurd (ha.symm.trans (h a)) (by decide)

/-- In a finite unramified extension `L/K` of a nonarchimedean local field, every valuation-ring
unit has trivial norm-residue symbol, while a uniformizer maps to the Frobenius generator of
`Group.Abelianization Gal(L/K)`. -/
theorem normResidue_unramified_unit_and_uniformizer {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (L : Type) [Field L] [Algebra K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsGalois K L] [IsUnramified K L] {u ϖ : Kˣ}
    (hu : u ∈ unitFiltration K 0) (hϖ : IsUniformizer K ϖ) :
    normResidue K L (u : Kˣ ⧸ normGroup K L) = 1 ∧
      normResidue K L (ϖ : Kˣ ⧸ normGroup K L) =
        Group.Abelianization.of (frobeniusAlgEquiv (K := K) (L := L)) ∧
      ∀ g : Group.Abelianization Gal(L/K),
        g ∈ Subgroup.zpowers
          (Group.Abelianization.of (frobeniusAlgEquiv (K := K) (L := L))) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  refine ⟨?_, normResidue_uniformizer K L hϖ, ?_⟩
  · rw [normResidue_mk K L ι u,
      localArtinMap_unit_of_unramified K L ι ((mem_unitFiltration_zero u).mp hu)]
    rfl
  · intro g
    obtain ⟨x, hx⟩ := (normResidue K L).surjective g
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have hval := localArtinMap_eq_frobenius_pow_valuation K L ι a
    rw [← hx, normResidue_mk K L ι a, hval]
    refine ⟨(normalizedValuation K a).toAdd, ?_⟩
    exact (map_zpow (Group.Abelianization.of : Gal(L/K) →* Group.Abelianization Gal(L/K))
      (frobeniusAlgEquiv (K := K) (L := L)) (normalizedValuation K a).toAdd).symm

end NonDyadicTame

/-! ### Weil Cocycle Bridge and `ℚ_[p]` Concrete Witnesses -/

section WeilBridge

/-- **Weil cocycle equals the cohomological Kummer local symbol:** on any non-dyadic
nonarchimedean local field `K` (`2 ∈ 𝒪_Kˣ`), for every smooth unitary additive character `ψ`,
primitive square root of unity `ζ`, identification `tr : H²(G_K, μ₂) ≃+ ZMod 2`, and units
`a, b ∈ Kˣ`, the Weil constant cocycle equals the complex cast of
`zmodTwoSignEquiv (ofAdd (localSymbol ...))`. -/
theorem weilConstant_cocycle_eq_zmodTwoSign_localSymbol {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (h2u : IsUnit (2 : 𝒪[K])) {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
    (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2) (h2 : IsUnit ((2 : ℕ) : K)) (a b : Kˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
      ((zmodTwoSignEquiv (Multiplicative.ofAdd
        (localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K h2 a) (kummerClass K h2 b))) :
          ℤ) : ℂ) := by
  rw [weilConstant_cocycle_eq_hilbertSymbol hψ h2u a b,
    zmodTwoSign_localSymbol_eq_hilbertSymbol hζ tr h2 a b]

/-- **Weil cocycle equals the quadratic norm-residue sign:** on a non-dyadic nonarchimedean local
field `K` (`2 ∈ 𝒪_Kˣ`) with quadratic Galois extension `L = K(s)` (`s² = b`, `[L : K] = 2`),
the Weil cocycle at `(a, b)` equals the complex cast of
`quadGalSignEquiv hdeg (normResidue K L a)`. -/
theorem weilConstant_cocycle_eq_quadGalSign_normResidue {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ψ : AddChar K ℂ}
    (hψ : IsSmoothUnitaryAddChar ψ) (h2u : IsUnit (2 : 𝒪[K])) {b : Kˣ} {L : Type*} [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {s : L} (hs : s ^ 2 = algebraMap K L b)
    (hgen : K⟮s⟯ = ⊤) (hdeg : Module.finrank K L = 2) (a : Kˣ) :
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
      ((quadGalSignEquiv hdeg (normResidue K L (a : Kˣ ⧸ normGroup K L)) : ℤ) : ℂ) := by
  rw [weilConstant_cocycle_eq_hilbertSymbol hψ h2u a b,
    quadGalSignEquiv_normResidue_eq_hilbertSymbol (two_ne_zero_of_isUnit_two h2u) hs hgen hdeg a]

/-- **Weil cocycle on `ℚ_[p]` (`p ≠ 2`) with `padicNegStdAddChar p` equals the Hilbert symbol.** -/
theorem weilConstant_cocycle_padicNegStdAddChar_eq_hilbertSymbol (p : ℕ) [Fact p.Prime]
    (hp : p ≠ 2) (a b : ℚ_[p]ˣ) :
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar p
    let h2u : IsUnit (2 : 𝒪[ℚ_[p]]) := Padic.isUnit_two_integerRing hp
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
      (hilbertSymbol a b : ℤ) :=
  weilConstant_cocycle_eq_hilbertSymbol (isSmoothUnitaryAddChar_padicNegStdAddChar p)
    (Padic.isUnit_two_integerRing hp) a b

/-- **Weil cocycle on `ℚ_[p]` (`p ≠ 2`) with `padicNegStdAddChar p` equals the cohomological
Kummer local symbol.** -/
theorem weilConstant_cocycle_padicNegStdAddChar_eq_localSymbol (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {ζ : ℚ_[p]} (hζ : IsPrimitiveRoot ζ 2)
    (tr : continuousCohomology 2 (muNRep 2 ℚ_[p]) ≃+ ZMod 2) (h2 : IsUnit ((2 : ℕ) : ℚ_[p]))
    (a b : ℚ_[p]ˣ) :
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar p
    let h2u : IsUnit (2 : 𝒪[ℚ_[p]]) := Padic.isUnit_two_integerRing hp
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) a *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) b /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (a * b) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) =
      ((zmodTwoSignEquiv (Multiplicative.ofAdd
        (localSymbol (kummerCupPairing ζ hζ) tr (kummerClass ℚ_[p] h2 a)
          (kummerClass ℚ_[p] h2 b))) : ℤ) : ℂ) :=
  weilConstant_cocycle_eq_zmodTwoSign_localSymbol (isSmoothUnitaryAddChar_padicNegStdAddChar p)
    (Padic.isUnit_two_integerRing hp) hζ tr h2 a b

/-- Concrete non-vacuity witness for `zmodTwoSignEquiv`: `ofAdd 0 ↦ 1`, `ofAdd 1 ↦ -1`, and the
two values are distinct in `ℤˣ`. -/
theorem zmodTwoSignEquiv_nontrivial_witness :
    zmodTwoSignEquiv (Multiplicative.ofAdd (0 : ZMod 2)) = 1 ∧
      zmodTwoSignEquiv (Multiplicative.ofAdd (1 : ZMod 2)) = -1 ∧
      zmodTwoSignEquiv (Multiplicative.ofAdd (0 : ZMod 2)) ≠
        zmodTwoSignEquiv (Multiplicative.ofAdd (1 : ZMod 2)) := by
  refine ⟨zmodTwoSignEquiv_zero, zmodTwoSignEquiv_one, ?_⟩
  rw [zmodTwoSignEquiv_zero, zmodTwoSignEquiv_one]
  decide

/-- Concrete non-vacuity evaluation on `ℚ_[3]`: `(2, 3)_{ℚ_[3]} = -1` (since `2` is a non-square
unit and `3` is a uniformizer) while `(2, 2)_{ℚ_[3]} = 1` (since both arguments are units). -/
theorem hilbertSymbol_padic_three_two_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    hilbertSymbol (Units.mk0 (2 : ℚ_[3]) (by norm_num))
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) = -1 ∧
      hilbertSymbol (Units.mk0 (2 : ℚ_[3]) (by norm_num))
        (Units.mk0 (2 : ℚ_[3]) (by norm_num)) = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  have h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
  have hδ_ns : ¬ IsSquare h2u.unit := by
    rintro ⟨y, hy⟩
    have hsq2 : IsSquare (2 : ℚ_[3]) := by
      refine ⟨((y : 𝒪[ℚ_[3]]) : ℚ_[3]), ?_⟩
      have hcast := congrArg (fun z : 𝒪[ℚ_[3]] ↦ (z : ℚ_[3])) (congrArg Units.val hy)
      simpa using hcast
    have hnot : ¬ IsSquare ((2 : ℤ) : ZMod (3 ^ 1)) := by decide
    exact Padic.not_isSquare_intCast_of_not_isSquare_zmod (p := 3) (a := 2) (k := 1) hnot
      (by simpa using hsq2)
  have hϖ : normalizedValuation ℚ_[3] (Units.mk0 (3 : ℚ_[3]) (by norm_num)) = .ofAdd 1 :=
    (isUniformizer_def _).mp (TauCeti.Padic.isUniformizer_natCast_self 3)
  have h2map : Units.map (Subring.subtype 𝒪[ℚ_[3]] : 𝒪[ℚ_[3]] →* ℚ_[3]) h2u.unit =
      Units.mk0 (2 : ℚ_[3]) (by norm_num) := Units.ext rfl
  refine ⟨?_, ?_⟩
  · rw [← h2map]
    exact hilbertSymbol_nonsquare_unit_uniformizer h2u hδ_ns hϖ
  · rw [← h2map]
    exact TauCeti.hilbertSymbol_units_map_eq_one h2u h2u.unit h2u.unit

/-- Concrete non-vacuity evaluation of the Weil cocycle and cohomological local symbol on `ℚ_[3]`
with `padicNegStdAddChar 3` at `(2, 3)`: the Weil cocycle equals `-1`, and the cohomological
local symbol `(2, 3)` equals `1 ∈ ZMod 2` for every identification
`tr : H²(G_{ℚ_[3]}, μ₂) ≃+ ZMod 2`. -/
theorem weilConstant_cocycle_padicNegStdAddChar_three_two_three
    (tr :
      let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      continuousCohomology 2 (muNRep 2 ℚ_[3]) ≃+ ZMod 2) :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
    let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
    let u2 : ℚ_[3]ˣ := Units.mk0 (2 : ℚ_[3]) (by norm_num)
    let u3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let hζ : IsPrimitiveRoot (-1 : ℚ_[3]) 2 :=
      isPrimitiveRoot_neg_one_two (two_ne_zero_of_isUnit_two h2u)
    let h2 : IsUnit ((2 : ℕ) : ℚ_[3]) := (two_ne_zero_of_isUnit_two h2u).isUnit
    weilConstant hψ (two_ne_zero_of_isUnit_two h2u) u2 *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) u3 /
      (weilConstant hψ (two_ne_zero_of_isUnit_two h2u) (u2 * u3) *
        weilConstant hψ (two_ne_zero_of_isUnit_two h2u) 1) = -1 ∧
      localSymbol (kummerCupPairing (-1 : ℚ_[3]) hζ) tr (kummerClass ℚ_[3] h2 u2)
        (kummerClass ℚ_[3] h2 u3) = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  dsimp only
  have h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
  have hζ : IsPrimitiveRoot (-1 : ℚ_[3]) 2 :=
    isPrimitiveRoot_neg_one_two (two_ne_zero_of_isUnit_two h2u)
  have h2 : IsUnit ((2 : ℕ) : ℚ_[3]) := (two_ne_zero_of_isUnit_two h2u).isUnit
  have hhs := hilbertSymbol_padic_three_two_three.1
  refine ⟨?_, ?_⟩
  · rw [weilConstant_cocycle_padicNegStdAddChar_eq_hilbertSymbol 3 (by decide), hhs]
    norm_num
  · exact (localSymbol_quad_eq_one_iff_hilbertSymbol_eq_neg_one hζ tr h2 _ _).mpr hhs

end WeilBridge

end NumberTheory.ArtinNewformInterop
