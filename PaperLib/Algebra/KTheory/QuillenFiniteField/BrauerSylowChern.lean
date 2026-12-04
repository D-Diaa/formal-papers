/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import PaperLib.Algebra.KTheory.QuillenFiniteField.BrauerInductionLift
public import PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology
public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Sylow `ℓ`-Wreath Subgroups, Mod-`ℓ` Chern Classes, Concrete Realizations, and Sharpness

Following Quillen (1972, *Annals of Math.* 96, §§2 and 5), this module establishes:

1. **Wreath-Product Sylow `ℓ`-Subgroups of `GL_N(𝔽_q)`**: constructs the explicit monomial
   wreath-product subgroup `C_{ℓ^a} ≀ sylowWreathSubgroup ℓ m ≤ GL_N(𝔽_q)` via
   `weilRestrictGL` and `TauCeti.stabilizeGL`, computes the exact `ℓ`-adic
   valuation `v_ℓ(|GL_N(𝔽_q)|) = ⌊N/r⌋ · v_ℓ(q^r - 1) + v_ℓ(⌊N/r⌋!)` for odd primes `ℓ ∤ q`
   with `r = adamsMulOrder q ℓ`, and proves that the image is a genuine `Sylow ℓ (GL (Fin N) F)`.
2. **Mod-`ℓ` Chern Class Formula on Elementary Abelian & Iterated Wreath-Product Sylow Subgroups**:
   reusing `AlgebraicTopology.{totalChernPoly, chernClass, firstChernClass, topChernClass}` and
   `PaperLib.PermutationWreathProduct.{sylowWreathSubgroup, iteratedCyclicWreath}`, proves the exact
   Frobenius-orbit polynomial identity
   `∏_{j=0}^{r-1} (1 + q^j x t) = 1 - (-x)^r t^r` in characteristic `ℓ`, deduces vanishing of
   `c_k(β_N)` for `r ∤ k`, exact degree-`kr` evaluation
   `c_{kr}(β_N) = ((-1)^(r-1))^k · c_k(x_1^r, ..., x_m^r)`, Adams annihilation
   `(q^k - 1) c_k = 0`, and invariance under `sylowWreathSubgroup ℓ m` and
   `iteratedCyclicWreath ℓ d`.
3. **Concrete Non-Vacuity Realizations**: explicit ground verifications over `ZMod 3` and `ZMod 5`
   at `ℓ = 2, 3` and ranks `N = 1, 2, 3, 4, 6`.
4. **Drop-One-Hypothesis Sharpness Counterexamples**: failure of `ψ^m(β_N) = β_N` at `m = 2` over
   `ZMod 5` (`N = 1, 2`), failure of `ℓ ∤ q` coprimality at `ℓ = p` (unipotent shear in
   `GL_2(ZMod 3)` and Frobenius mod-`p` collapse), and failure of injectivity of `σ`.

## Main definitions

* `PaperLib.Algebra.KTheory.QuillenFiniteField.monomialWreathSubgroup`: monomial wreath subgroup
  `C ≀ P ≤ GL (Fin m) E` of matrices `diagGL t * permutationGL π`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.wreathBlockGLHom`: injective block embedding
  `GL (Fin m) E →* GL (Fin N) F` via `weilRestrictGL` and `stabilizeGL`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.glSylowWreathSubgroup` and `glSylowWreath`:
  the explicit wreath-product Sylow `ℓ`-subgroup of `GL (Fin N) F`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.brauerWreathChernRoots`: formal Chern roots of
  `β_N` restricted to the base elementary abelian `ℓ`-subgroup `(ℤ/ℓ)^m ≤ GL_N(𝔽_q)`.

## Main results

* `PaperLib.Algebra.KTheory.QuillenFiniteField.padicValNat_card_GL_eq`: exact `ℓ`-adic valuation
  of `|GL_N(𝔽_q)|` for odd prime `ℓ ∤ q`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.isSylow_glSylowWreathSubgroup`:
  `glSylowWreathSubgroup` is a genuine Sylow `ℓ`-subgroup of `GL (Fin N) F`.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.totalChernPoly_brauerWreathChernRoots`,
  `chernClass_brauerWreathChernRoots_eq_zero_of_not_dvd`,
  `chernClass_brauerWreathChernRoots_mul`, and
  `chernClass_brauerWreathChernRoots_sylowWreath_invariant`: explicit mod-`ℓ` Chern class formulas
  and wreath-product invariance.
* `PaperLib.Algebra.KTheory.QuillenFiniteField.adamsOp_two_ne_quillenBrauerLift_zmod5_rank1`,
  `adamsOp_two_ne_quillenBrauerLift_zmod5_rank2`,
  `unipotentShear_zmod3_not_isPRegular_and_char_eq_two`, and
  `definingBrauerChar_trivial_sigma_eq_one_zmod5`: sharpness counterexamples.

## References

* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Annals of Mathematics 96 (1972), no. 3, 552–586, §§2 and 5.
* R. Brauer, *On Artin's L-series with general group characters*, Annals of Mathematics 48 (1947),
  no. 2, 502–514.
* A. J. Weir, *Sylow `p`-subgroups of the general linear group over finite fields of
  characteristic `p`*, Proc. Amer. Math. Soc. 6 (1955), 454–464.
-/

public section

open CategoryTheory Polynomial
open scoped BigOperators

namespace PaperLib.Algebra.KTheory.QuillenFiniteField

/-! ### Monomial Wreath-Product Sylow `ℓ`-Subgroups of `GL_N(𝔽_q)` -/

section SylowWreathGL

/-- Identification of `LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd` with
`orderOf (q : (ZMod ℓ)ˣ)`, derived purely from
`LangFrobeniusCohomology.adamsOrder_zmod_eq_zero_iff`. -/
private theorem adamsMulOrder_eq_orderOf {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    (hndvd : ¬ ℓ ∣ q) :
    LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd =
      orderOf (Units.mk0 (q : ZMod ℓ) fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)) := by
  let u : (ZMod ℓ)ˣ :=
    Units.mk0 (q : ZMod ℓ) fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)
  have hiff : ∀ k : ℕ, 1 ≤ k →
      (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd ∣ k ↔ orderOf u ∣ k) := by
    intro k hk
    rw [← LangFrobeniusCohomology.adamsOrder_zmod_eq_zero_iff hq hk hndvd]
    have hnat : AdamsOrder.adamsOrder q k + 1 = q ^ k :=
      (AdamsOrder.one_le_adamsOrder hq hk).2.2
    have hcast : ((AdamsOrder.adamsOrder q k : ℕ) : ZMod ℓ) =
        (u : ZMod ℓ) ^ k - 1 := by
      have hadd : ((AdamsOrder.adamsOrder q k : ℕ) : ZMod ℓ) + 1 =
          (u : ZMod ℓ) ^ k := by
        simpa [Nat.cast_add, Nat.cast_pow, u] using congrArg (Nat.cast (R := ZMod ℓ)) hnat
      rw [← hadd, add_sub_cancel_right]
    rw [hcast, sub_eq_zero]
    change ((u ^ k : (ZMod ℓ)ˣ) : ZMod ℓ) = ((1 : (ZMod ℓ)ˣ) : ZMod ℓ) ↔ orderOf u ∣ k
    rw [Units.val_inj, orderOf_dvd_iff_pow_eq_one]
  exact Nat.dvd_antisymm
    ((hiff _ (orderOf_pos u)).mpr dvd_rfl)
    ((hiff _ (LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd)).mp dvd_rfl)

/-- The monomial wreath-product subgroup `C ≀ P ≤ GL (Fin m) E`, consisting of all matrices
`TauCeti.diagGL t * TauCeti.permutationGL π` with `t i ∈ C` and `π ∈ P`. -/
def monomialWreathSubgroup (E : Type*) [Field E] {m : ℕ}
    (C : Subgroup Eˣ) (P : Subgroup (Equiv.Perm (Fin m))) : Subgroup (GL (Fin m) E) where
  carrier := {g | ∃ (t : Fin m → C) (π : P),
    g = TauCeti.diagGL (fun i ↦ (t i : Eˣ)) * TauCeti.permutationGL (π : Equiv.Perm (Fin m))}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, π₁, rfl⟩ ⟨t₂, π₂, rfl⟩
    refine ⟨fun i ↦ t₁ i * t₂ ((π₁ : Equiv.Perm (Fin m))⁻¹ i), π₁ * π₂, ?_⟩
    have hconj := TauCeti.permutationGL_mul_diagGL_mul_inv (k := E)
      (π₁ : Equiv.Perm (Fin m)) (fun i ↦ (t₂ i : Eˣ))
    have hswap : TauCeti.permutationGL (k := E) (π₁ : Equiv.Perm (Fin m)) *
        TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)) =
        TauCeti.diagGL (fun i ↦ (t₂ ((π₁ : Equiv.Perm (Fin m))⁻¹ i) : Eˣ)) *
          TauCeti.permutationGL (k := E) (π₁ : Equiv.Perm (Fin m)) := by
      rw [← hconj, inv_mul_cancel_right]
    calc TauCeti.diagGL (fun i ↦ (t₁ i : Eˣ)) * TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)) *
          (TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)) * TauCeti.permutationGL (π₂ : Equiv.Perm (Fin m)))
        = TauCeti.diagGL (fun i ↦ (t₁ i : Eˣ)) *
          (TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)) *
            TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ))) *
          TauCeti.permutationGL (π₂ : Equiv.Perm (Fin m)) := by group
      _ = TauCeti.diagGL (fun i ↦ (t₁ i : Eˣ)) *
          TauCeti.diagGL (fun i ↦ (t₂ ((π₁ : Equiv.Perm (Fin m))⁻¹ i) : Eˣ)) *
          (TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)) *
            TauCeti.permutationGL (π₂ : Equiv.Perm (Fin m))) := by rw [hswap]; group
      _ = TauCeti.diagGL (fun i ↦ ((t₁ i * t₂ ((π₁ : Equiv.Perm (Fin m))⁻¹ i) : C) : Eˣ)) *
          TauCeti.permutationGL ((π₁ * π₂ : P) : Equiv.Perm (Fin m)) := by
        rw [← map_mul, ← map_mul]
        rfl
  inv_mem' := by
    rintro _ ⟨t, π, rfl⟩
    refine ⟨fun i ↦ (t ((π : Equiv.Perm (Fin m)) i))⁻¹, π⁻¹, ?_⟩
    have hconj := TauCeti.permutationGL_mul_diagGL_mul_inv (k := E)
      (π : Equiv.Perm (Fin m))⁻¹ (fun i ↦ ((t i : Eˣ)⁻¹))
    rw [inv_inv] at hconj
    rw [mul_inv_rev, ← map_inv, ← map_inv]
    calc TauCeti.permutationGL (π : Equiv.Perm (Fin m))⁻¹ *
          TauCeti.diagGL (fun i ↦ (t i : Eˣ)⁻¹)
        = (TauCeti.permutationGL (π : Equiv.Perm (Fin m))⁻¹ *
            TauCeti.diagGL (fun i ↦ (t i : Eˣ)⁻¹) *
            (TauCeti.permutationGL (π : Equiv.Perm (Fin m))⁻¹)⁻¹) *
          TauCeti.permutationGL (π : Equiv.Perm (Fin m))⁻¹ := by group
      _ = TauCeti.diagGL (fun i ↦ (((t ((π : Equiv.Perm (Fin m)) i))⁻¹ : C) : Eˣ)) *
          TauCeti.permutationGL ((π⁻¹ : P) : Equiv.Perm (Fin m)) := by
        rw [hconj]; rfl

/-- Exact cardinality of the monomial wreath subgroup `C ≀ P ≤ GL (Fin m) E`:
`|C ≀ P| = |C|^m · |P|`. -/
theorem natCard_monomialWreathSubgroup (E : Type*) [Field E] {m : ℕ}
    (C : Subgroup Eˣ) (P : Subgroup (Equiv.Perm (Fin m))) :
    Nat.card (monomialWreathSubgroup E C P) = Nat.card C ^ m * Nat.card P := by
  let f : (Fin m → C) × P → monomialWreathSubgroup E C P := fun p ↦
    ⟨TauCeti.diagGL (fun i ↦ (p.1 i : Eˣ)) * TauCeti.permutationGL (p.2 : Equiv.Perm (Fin m)),
      ⟨p.1, p.2, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, fun ⟨g, t, π, hg⟩ ↦ ⟨(t, π), Subtype.ext hg.symm⟩⟩
    rintro ⟨t₁, π₁⟩ ⟨t₂, π₂⟩ h
    have hval : TauCeti.diagGL (fun i ↦ (t₁ i : Eˣ)) *
          TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)) =
        TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)) *
          TauCeti.permutationGL (π₂ : Equiv.Perm (Fin m)) := congrArg Subtype.val h
    have hdiag_perm : TauCeti.diagGL (fun i ↦ ((t₂ i : Eˣ)⁻¹ * (t₁ i : Eˣ))) =
        TauCeti.permutationGL ((π₂ * π₁⁻¹ : P) : Equiv.Perm (Fin m)) := by
      have h1 : (TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)))⁻¹ *
          TauCeti.diagGL (fun i ↦ (t₁ i : Eˣ)) =
          TauCeti.permutationGL (π₂ : Equiv.Perm (Fin m)) *
            (TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)))⁻¹ := by
        calc (TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)))⁻¹ * TauCeti.diagGL (fun i ↦ (t₁ i : Eˣ))
            = (TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)))⁻¹ *
              (TauCeti.diagGL (fun i ↦ (t₁ i : Eˣ)) *
                TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m))) *
              (TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)))⁻¹ := by group
          _ = (TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)))⁻¹ *
              (TauCeti.diagGL (fun i ↦ (t₂ i : Eˣ)) *
                TauCeti.permutationGL (π₂ : Equiv.Perm (Fin m))) *
              (TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)))⁻¹ := by rw [hval]
          _ = TauCeti.permutationGL (π₂ : Equiv.Perm (Fin m)) *
              (TauCeti.permutationGL (π₁ : Equiv.Perm (Fin m)))⁻¹ := by group
      rw [← map_inv, ← map_mul, ← map_inv, ← map_mul] at h1
      exact h1
    have hπ : π₁ = π₂ := by
      have hinv_eq : ∀ j : Fin m,
          (π₁ : Equiv.Perm (Fin m))⁻¹ j = (π₂ : Equiv.Perm (Fin m))⁻¹ j := by
        intro j
        have hj := congrArg (fun M : GL (Fin m) E ↦ (M : Matrix (Fin m) (Fin m) E) j j) hdiag_perm
        have hjL : (TauCeti.diagGL (fun k ↦ ((t₂ k : Eˣ)⁻¹ * (t₁ k : Eˣ))) :
            Matrix (Fin m) (Fin m) E) j j ≠ 0 := by
          simp [TauCeti.diagGL_apply]
        rw [hj, TauCeti.permutationGL_coe, Equiv.Perm.permMatrix,
          PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at hjL
        have hfj : ((π₂ * π₁⁻¹ : P) : Equiv.Perm (Fin m))⁻¹ j = j := by
          by_contra hne
          apply hjL
          simp only [Option.mem_def, Option.some.injEq, hne, ↓reduceIte]
        have hfj' : (π₁ : Equiv.Perm (Fin m)) ((π₂ : Equiv.Perm (Fin m))⁻¹ j) = j := by
          simpa using hfj
        have h2 := congrArg (fun x ↦ (π₁ : Equiv.Perm (Fin m))⁻¹ x) hfj'
        simpa using h2.symm
      apply Subtype.ext
      exact inv_injective (Equiv.ext hinv_eq)
    subst hπ
    have ht : t₁ = t₂ := by
      have hd := mul_right_cancel hval
      funext i
      have hi := congrArg (fun M : GL (Fin m) E ↦ (M : Matrix (Fin m) (Fin m) E) i i) hd
      simp only [TauCeti.diagGL_coe, Matrix.diagonal_apply_eq] at hi
      exact Subtype.ext (Units.ext hi)
    subst ht
    rfl
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_prod, Nat.card_fun, Nat.card_fin]

/-- Block embedding `GL (Fin m) E →* GL (Fin N) F` obtained by composing Weil restriction of
scalars `weilRestrictGL b m` with `TauCeti.stabilizeGL F hrm`. -/
noncomputable def wreathBlockGLHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r m N : ℕ} (b : Module.Basis (Fin r) F E) (hrm : r * m ≤ N) :
    GL (Fin m) E →* GL (Fin N) F :=
  (TauCeti.stabilizeGL F hrm).comp (weilRestrictGL b m)

/-- Evaluation of `wreathBlockGLHom` as `stabilizeGL` applied to `weilRestrictGL`. -/
@[simp]
theorem wreathBlockGLHom_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r m N : ℕ} (b : Module.Basis (Fin r) F E) (hrm : r * m ≤ N) (g : GL (Fin m) E) :
    wreathBlockGLHom b hrm g = TauCeti.stabilizeGL F hrm (weilRestrictGL b m g) := by
  rw [wreathBlockGLHom, MonoidHom.comp_apply]

/-- `wreathBlockGLHom b hrm` is injective. -/
theorem wreathBlockGLHom_injective {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r m N : ℕ} (b : Module.Basis (Fin r) F E) (hrm : r * m ≤ N) :
    Function.Injective (wreathBlockGLHom b hrm) := by
  refine (TauCeti.stabilizeGL_injective hrm).comp ?_
  intro A B hAB
  apply Units.ext
  ext i k
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
    subst hr0
    have : Module.Finite F E := Module.Finite.of_basis b
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp (by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin])
    exact one_ne_zero (Subsingleton.elim (1 : E) 0)
  let c0 : Fin r := ⟨0, hr_pos⟩
  have hmul_eq : (A : Matrix (Fin m) (Fin m) E) i k * b c0 =
      (B : Matrix (Fin m) (Fin m) E) i k * b c0 := by
    apply b.repr.injective
    ext c'
    have h0 := congrArg (fun M : GL (Fin (r * m)) F ↦
      (M : Matrix (Fin (r * m)) (Fin (r * m)) F)
        (finProdFinEquiv (c', i)) (finProdFinEquiv (c0, k))) hAB
    rwa [weilRestrictGL_apply, weilRestrictGL_apply] at h0
  exact mul_right_cancel₀ (b.ne_zero c0) hmul_eq

/-- The explicit wreath-product `ℓ`-subgroup `C ≀ sylowWreathSubgroup ℓ m ≤ GL (Fin N) F`. -/
noncomputable def glSylowWreathSubgroup {F E : Type} [Field F] [Field E] [Algebra F E]
    {r m N ℓ : ℕ} [NeZero ℓ] (b : Module.Basis (Fin r) F E) (hrm : r * m ≤ N)
    (C : Sylow ℓ Eˣ) : Subgroup (GL (Fin N) F) :=
  (monomialWreathSubgroup E (C : Subgroup Eˣ)
    (PaperLib.PermutationWreathProduct.sylowWreathSubgroup ℓ m)).map (wreathBlockGLHom b hrm)

/-- Cardinality of `glSylowWreathSubgroup b hrm C` for a prime `ℓ` and finite field `E`. -/
theorem natCard_glSylowWreathSubgroup {F E : Type} [Field F] [Field E] [Fintype E] [Algebra F E]
    {r m N ℓ : ℕ} [hℓ : Fact ℓ.Prime] (b : Module.Basis (Fin r) F E) (hrm : r * m ≤ N)
    (C : Sylow ℓ Eˣ) :
    Nat.card (glSylowWreathSubgroup b hrm C) =
      ℓ ^ (m * padicValNat ℓ (Fintype.card E - 1) + padicValNat ℓ m.factorial) := by
  have hcard_map : Nat.card (glSylowWreathSubgroup b hrm C) =
      Nat.card (monomialWreathSubgroup E (C : Subgroup Eˣ)
        (PaperLib.PermutationWreathProduct.sylowWreathSubgroup ℓ m)) := by
    have hinj := wreathBlockGLHom_injective b hrm
    exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _ hinj).toEquiv).symm
  rw [hcard_map, natCard_monomialWreathSubgroup,
    PaperLib.PermutationWreathProduct.card_sylowWreathSubgroup ℓ m]
  have hC : Nat.card (C : Subgroup Eˣ) = ℓ ^ padicValNat ℓ (Fintype.card E - 1) := by
    rw [C.card_eq_multiplicity, Nat.card_units, Nat.card_eq_fintype_card,
      Nat.factorization_def _ hℓ.out, ← Nat.padicValNat_def]
  rw [hC, ← pow_mul, mul_comm (padicValNat ℓ (Fintype.card E - 1)) m, ← pow_add]

/-- **Exact `ℓ`-adic Valuation of `|GL_N(𝔽_q)|`** (Quillen 1972, §5; Weir 1955): for an odd prime
`ℓ ∤ q` and `r = adamsMulOrder q ℓ`,
`v_ℓ(|GL_N(𝔽_q)|) = ⌊N/r⌋ · v_ℓ(q^r - 1) + v_ℓ(⌊N/r⌋!)`. -/
theorem padicValNat_card_GL_eq (F : Type*) [Field F] [Fintype F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hodd : Odd ℓ) (hndvd : ¬ ℓ ∣ Fintype.card F) (N : ℕ) :
    padicValNat ℓ (Nat.card (GL (Fin N) F)) =
      (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd) *
        padicValNat ℓ (Fintype.card F ^
          LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd - 1) +
      padicValNat ℓ
        (N / LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd).factorial := by
  simp_rw [Nat.padicValNat_def]
  let q := Fintype.card F
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hq1 : 1 < q := Fintype.one_lt_card
  have hr_pos : 0 < r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  have hcard : Nat.card (GL (Fin N) F) = ∏ i : Fin N, (q ^ N - q ^ (i : ℕ)) :=
    Matrix.card_GL_field N
  have hfactor : ∀ i : Fin N, q ^ N - q ^ (i : ℕ) = q ^ (i : ℕ) * (q ^ (N - i.1) - 1) := by
    intro i
    have hle : i.1 ≤ N := le_of_lt i.2
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_of_le hle]
  have hne0 : ∀ i : Fin N, q ^ N - q ^ (i : ℕ) ≠ 0 := fun i ↦
    Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hq1 i.2)
  have hmul_prod : ∀ s : Finset (Fin N),
      multiplicity ℓ (∏ i ∈ s, (q ^ N - q ^ (i : ℕ))) =
        ∑ i ∈ s, multiplicity ℓ (q ^ N - q ^ (i : ℕ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact multiplicity_eq_zero_of_not_dvd (Nat.Prime.not_dvd_one hℓ.out)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Nat.multiplicity_mul (hne0 a) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne0 i), ih]
  rw [hcard, hmul_prod Finset.univ]
  have hval_term : ∀ i : Fin N,
      multiplicity ℓ (q ^ N - q ^ (i : ℕ)) = multiplicity ℓ (q ^ (N - i.1) - 1) := by
    intro i
    have hqi_ne : q ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt (Nat.zero_lt_of_lt hq1))
    have hsub_ne : q ^ (N - i.1) - 1 ≠ 0 :=
      Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (Nat.sub_ne_zero_of_lt i.2) hq1)
    have hqpow_ndvd : ¬ ℓ ∣ q ^ (i : ℕ) := fun h ↦ hndvd (hℓ.out.dvd_of_dvd_pow h)
    rw [hfactor i, Nat.multiplicity_mul hqi_ne hsub_ne,
      multiplicity_eq_zero_of_not_dvd hqpow_ndvd, zero_add]
  simp_rw [hval_term]
  have hreindex : ∑ i : Fin N, multiplicity ℓ (q ^ (N - i.1) - 1) =
      ∑ k ∈ Finset.Icc 1 N, multiplicity ℓ (q ^ k - 1) := by
    let e : Fin N → ℕ := fun i ↦ N - i.1
    have hinj : Set.InjOn e (Finset.univ : Finset (Fin N)) := by
      intro i _ j _ hij
      exact Fin.ext (by dsimp only [e] at hij; omega)
    have himg : Finset.univ.image e = Finset.Icc 1 N := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc, e]
      constructor
      · rintro ⟨i, rfl⟩; have := i.2; omega
      · rintro ⟨hk1, hkN⟩
        exact ⟨⟨N - k, by omega⟩, by dsimp; omega⟩
    rw [← himg, Finset.sum_image hinj]
  rw [hreindex]
  have hzero_not_dvd : ∀ k : ℕ, ¬ r ∣ k → multiplicity ℓ (q ^ k - 1) = 0 := by
    intro k hk
    refine multiplicity_eq_zero_of_not_dvd fun hdvd ↦ hk ?_
    have hqmod : ((q : ZMod ℓ) ^ k) = 1 := by
      have h2 : ((q ^ k - 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hle : 1 ≤ q ^ k := Nat.one_le_pow k q (Nat.zero_lt_of_lt hq1)
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h2
      exact h2
    let qu : (ZMod ℓ)ˣ := Units.mk0 (q : ZMod ℓ)
      fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)
    have hquk : qu ^ k = 1 := Units.ext (by simpa [qu] using hqmod)
    have hr_ord : r = orderOf qu := adamsMulOrder_eq_orderOf (Nat.succ_le_of_lt hq1) hndvd
    rw [hr_ord]
    exact orderOf_dvd_of_pow_eq_one hquk
  have hqr_dvd : ℓ ∣ q ^ r - 1 := by
    let qu : (ZMod ℓ)ˣ := Units.mk0 (q : ZMod ℓ)
      fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)
    have hr_ord : r = orderOf qu := adamsMulOrder_eq_orderOf (Nat.succ_le_of_lt hq1) hndvd
    have hpow1 : qu ^ r = 1 := by rw [hr_ord]; exact pow_orderOf_eq_one qu
    have hmod : ((q : ZMod ℓ) ^ r) = 1 := congrArg Units.val hpow1
    have hle : 1 ≤ q ^ r := Nat.one_le_pow r q (Nat.zero_lt_of_lt hq1)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, hmod, sub_self]
  have hqr_ndvd : ¬ ℓ ∣ q ^ r := fun h ↦ hndvd (hℓ.out.dvd_of_dvd_pow h)
  have hlte : ∀ j : ℕ, 1 ≤ j →
      multiplicity ℓ (q ^ (r * j) - 1) = multiplicity ℓ (q ^ r - 1) + multiplicity ℓ j := by
    intro j hj
    have h1 : emultiplicity ℓ ((q ^ r) ^ j - 1 ^ j) =
        emultiplicity ℓ (q ^ r - 1) + emultiplicity ℓ j :=
      Nat.emultiplicity_pow_sub_pow hℓ.out hodd hqr_dvd hqr_ndvd j
    have hfin1 : FiniteMultiplicity ℓ ((q ^ r) ^ j - 1 ^ j) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hℓ.out.ne_one, by
        rw [one_pow, ← pow_mul]
        exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.mul_pos hr_pos hj).ne' hq1)⟩
    have hfin2 : FiniteMultiplicity ℓ (q ^ r - 1) :=
      Nat.finiteMultiplicity_iff.mpr ⟨hℓ.out.ne_one,
        Nat.sub_pos_of_lt (Nat.one_lt_pow hr_pos.ne' hq1)⟩
    have hfin3 : FiniteMultiplicity ℓ j :=
      Nat.finiteMultiplicity_iff.mpr ⟨hℓ.out.ne_one, hj⟩
    rw [hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
      hfin3.emultiplicity_eq_multiplicity, ← Nat.cast_add] at h1
    have hmul_eq : multiplicity ℓ ((q ^ r) ^ j - 1 ^ j) =
        multiplicity ℓ (q ^ r - 1) + multiplicity ℓ j := ENat.natCast_inj.mp h1
    rw [one_pow, ← pow_mul] at hmul_eq
    exact hmul_eq
  have hsum_eq : ∑ k ∈ Finset.Icc 1 N, multiplicity ℓ (q ^ k - 1) =
      ∑ j ∈ Finset.Icc 1 (N / r), multiplicity ℓ (q ^ (r * j) - 1) := by
    let mults := (Finset.Icc 1 (N / r)).image (fun j ↦ r * j)
    have hsub : mults ⊆ Finset.Icc 1 N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hr_pos.ne' (by omega)),
        (Nat.mul_le_mul_left r hj.2).trans (Nat.mul_div_le N r)⟩
    have hsum1 : ∑ k ∈ Finset.Icc 1 N, multiplicity ℓ (q ^ k - 1) =
        ∑ k ∈ mults, multiplicity ℓ (q ^ k - 1) := by
      symm
      refine Finset.sum_subset hsub fun k hk hknot ↦ hzero_not_dvd k fun hdvd ↦ hknot ?_
      rcases hdvd with ⟨j, rfl⟩
      rw [Finset.mem_Icc] at hk
      refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hj0
        have : j = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hr_pos).mpr (mul_comm j r ▸ hk.2)
    rw [hsum1, Finset.sum_image (fun a _ b _ hab ↦ Nat.eq_of_mul_eq_mul_left hr_pos hab)]
  rw [hsum_eq]
  calc ∑ j ∈ Finset.Icc 1 (N / r), multiplicity ℓ (q ^ (r * j) - 1)
      = ∑ j ∈ Finset.Icc 1 (N / r), (multiplicity ℓ (q ^ r - 1) + multiplicity ℓ j) :=
        Finset.sum_congr rfl fun j hj ↦ hlte j (Finset.mem_Icc.mp hj).1
    _ = (N / r) * multiplicity ℓ (q ^ r - 1) + ∑ j ∈ Finset.Icc 1 (N / r), multiplicity ℓ j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
        simp
    _ = (N / r) * multiplicity ℓ (q ^ r - 1) + multiplicity ℓ (N / r).factorial := by
        congr 1
        have hfac : ∀ m : ℕ,
            ∑ j ∈ Finset.Icc 1 m, multiplicity ℓ j = multiplicity ℓ m.factorial := by
          intro m
          induction m with
          | zero =>
            simp only [Nat.factorial_zero, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
              Finset.sum_empty]
            exact (multiplicity_eq_zero_of_not_dvd (Nat.Prime.not_dvd_one hℓ.out)).symm
          | succ m ihm =>
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ihm, Nat.factorial_succ,
              Nat.multiplicity_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)]
        exact hfac (N / r)

/-- Bundled `Sylow ℓ (GL (Fin N) F)` realized explicitly by the wreath-product subgroup
`C_{ℓ^a} ≀ sylowWreathSubgroup ℓ (N / r) ≤ GL (Fin N) F` for an odd prime `ℓ ∤ |F|`. -/
noncomputable def glSylowWreath {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] {N ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : Odd ℓ)
    (hndvd : ¬ ℓ ∣ Fintype.card F)
    (b : Module.Basis (Fin (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) F E)
    (C : Sylow ℓ Eˣ) : Sylow ℓ (GL (Fin N) F) :=
  let r := LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd
  let m := N / r
  let hrm : r * m ≤ N := Nat.mul_div_le N r
  Sylow.ofCard (glSylowWreathSubgroup b hrm C) <| by
    have hcardE : Fintype.card E = Fintype.card F ^ r := by
      have h1 := Module.card_eq_pow_finrank (K := F) (V := E)
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin] at h1
      exact h1
    rw [natCard_glSylowWreathSubgroup b hrm C, hcardE,
      ← padicValNat_card_GL_eq F ℓ hodd hndvd N, Nat.factorization_def _ hℓ.out,
      ← Nat.padicValNat_def]

/-- `glSylowWreathSubgroup` is a genuine Sylow `ℓ`-subgroup of `GL (Fin N) F`. -/
theorem isSylow_glSylowWreathSubgroup {F E : Type} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] {N ℓ : ℕ} [Fact ℓ.Prime] (hodd : Odd ℓ) (hndvd : ¬ ℓ ∣ Fintype.card F)
    (b : Module.Basis (Fin (LangFrobeniusCohomology.adamsMulOrder (Fintype.card F) ℓ hndvd)) F E)
    (C : Sylow ℓ Eˣ) :
    ∃ P : Sylow ℓ (GL (Fin N) F),
      (P : Subgroup (GL (Fin N) F)) =
        glSylowWreathSubgroup b (Nat.mul_div_le N _) C := by
  let _ : Fintype E := Fintype.ofFinite E
  exact ⟨glSylowWreath hodd hndvd b C, rfl⟩

/-- Reusing `SylowSymmetric.exists_int_linear_comb_sylow_index`: for `m ≥ 2`, the wreath-product
Sylow `ℓ`-subgroups of `Equiv.Perm (Fin m)` have coprime indices spanning `1` over `ℤ`. -/
theorem exists_int_linear_comb_glWreath_perm_index {m : ℕ} (hm : 2 ≤ m) :
    ∃ b : ℕ → ℤ,
      ∑ ℓ ∈ (Fintype.card (Equiv.Perm (Fin m))).primeFactors.attach,
        b ℓ.1 * ((@PaperLib.PermutationWreathProduct.sylowWreathSubgroup ℓ.1
          ⟨(Nat.prime_of_mem_primeFactors ℓ.2).ne_zero⟩ m).index : ℤ) = 1 := by
  have hcard : 1 < Fintype.card (Equiv.Perm (Fin m)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact lt_of_lt_of_le (by decide : 1 < Nat.factorial 2) (Nat.factorial_le hm)
  let P : ∀ ℓ, ℓ ∈ (Fintype.card (Equiv.Perm (Fin m))).primeFactors →
      Sylow ℓ (Equiv.Perm (Fin m)) := fun ℓ hℓ ↦
    let _ : Fact ℓ.Prime := ⟨Nat.prime_of_mem_primeFactors hℓ⟩
    PaperLib.PermutationWreathProduct.sylowWreath ℓ m
  simpa [P] using PaperLib.PermutationWreathProduct.exists_int_linear_comb_sylow_index hcard P

end SylowWreathGL

/-! ### Mod-`ℓ` Chern Class Formula on Elementary Abelian & Iterated Wreath Subgroups -/

section ModPrimeChernClasses

/-- Base torus embedding `(Fin m → Eˣ) →* GL (Fin N) F` inside `wreathBlockGLHom b hrm`. -/
noncomputable def wreathBaseTorusHom {F E : Type*} [Field F] [Field E] [Algebra F E]
    {r m N : ℕ} (b : Module.Basis (Fin r) F E) (hrm : r * m ≤ N) :
    (Fin m → Eˣ) →* GL (Fin N) F :=
  (wreathBlockGLHom b hrm).comp (TauCeti.diagGL (k := E) (ι := Fin m))

/-- **Exact Decomposition of `β_N` on the Wreath Base Torus `(Eˣ)^m ≤ GL_N(𝔽_q)`**:
restricting `quillenBrauerLift F K hσ N` along `wreathBaseTorusHom b hrm` yields the sum of the
`r * m` Frobenius-orbit lifted coordinate characters plus `N - r * m` trivial summands. -/
theorem repRingRes_wreathBaseTorusHom_quillenBrauerLift (F E K : Type*) [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] [Field K] [Algebra F K] [Algebra E K]
    [IsScalarTower F E K] [IsAlgClosed K] {σ : Kˣ →* ℂˣ} (hσ : Function.Injective σ)
    {r m N : ℕ} (b : Module.Basis (Fin r) F E) (hrm : r * m ≤ N) :
    TauCeti.repRingRes ℂ (wreathBaseTorusHom b hrm) (quillenBrauerLift F K hσ N) =
      (∑ i : Fin m, ∑ j : Fin r,
        TauCeti.SplitK0.of (FDRep.ofLinearCharacter
          (σ.comp ((Units.map (frobeniusAlgHom F E K j.1 : E →* K)).comp
            (Pi.evalMonoidHom (fun _ : Fin m ↦ Eˣ) i))))) +
      ((N - r * m : ℕ) : TauCeti.repRing ℂ (Fin m → Eˣ)) := by
  apply TauCeti.repRingCharacter_injective
  funext t
  rw [wreathBaseTorusHom, wreathBlockGLHom, TauCeti.repRingRes_comp, TauCeti.repRingRes_comp,
    RingHom.comp_apply, RingHom.comp_apply,
    repRingRes_stabilizeGL_quillenBrauerLift F K hσ hrm, map_add, map_natCast, map_add, map_natCast,
    repRingRes_weilRestrictGL_quillenBrauerLift F E K hσ b m, map_sum, map_add, map_natCast,
    map_sum, Pi.add_apply, Pi.natCast_apply, Finset.sum_apply, map_add, map_natCast, Pi.add_apply,
    Pi.natCast_apply]
  congr 1
  rw [Finset.sum_comm]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos : 1 ≤ Fintype.card F ^ (j : ℕ) := Nat.one_le_pow _ _ Fintype.card_pos
  rw [TauCeti.repRingRes_adamsOp, TauCeti.repRingCharacter_adamsOp_apply hpos,
    TauCeti.repRingCharacter_repRingRes_apply, repRingCharacter_quillenBrauerLift,
    definingBrauerChar_diagGL]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.repRingCharacter_of, FDRep.char_ofLinearCharacter]
  change (σ (Units.map (algebraMap E K : E →* K) ((t ^ Fintype.card F ^ j.1) i)) : ℂ) =
    (σ (Units.map (frobeniusAlgHom F E K j.1 : E →* K) (t i)) : ℂ)
  congr 2
  apply Units.ext
  simp [frobeniusAlgHom_apply]

/-- Scaling all formal Chern roots by `q` multiplies the `k`-th Chern class by `q ^ k`. -/
theorem chernClass_scale {ι R : Type*} [Fintype ι] [CommRing R] (q : R) (x : ι → R) (k : ℕ) :
    AlgebraicTopology.chernClass (fun i ↦ q * x i) k =
      q ^ k * AlgebraicTopology.chernClass x k := by
  rw [AlgebraicTopology.chernClass_eq_sum_powersetCard,
    AlgebraicTopology.chernClass_eq_sum_powersetCard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

/-- **Adams Annihilation of Mod-`ℓ` Chern Classes**: if a family of formal Chern roots `x : ι → R`
over a characteristic-`ℓ` ring has `q`-Adams-invariant `k`-th Chern class
(`c_k(q · x) = c_k(x)`), then `((q : R) ^ k - 1) * c_k(x) = 0`, and in particular `c_k(x) = 0`
whenever `¬ adamsMulOrder q ℓ hndvd ∣ k`. -/
theorem chernClass_eq_zero_of_adams_fixed_of_not_dvd {ι R : Type*} [Fintype ι] [CommRing R]
    {q ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q) {x : ι → R} {k : ℕ}
    (hfix : AlgebraicTopology.chernClass (fun i ↦ (q : R) * x i) k =
      AlgebraicTopology.chernClass x k)
    (hk : ¬ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd ∣ k) :
    AlgebraicTopology.chernClass x k = 0 := by
  have hmul : ((q : R) ^ k - 1) * AlgebraicTopology.chernClass x k = 0 := by
    rw [sub_mul, one_mul, ← chernClass_scale, hfix, sub_self]
  let qu : (ZMod ℓ)ˣ := Units.mk0 (q : ZMod ℓ) fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)
  have hne : (q : ZMod ℓ) ^ k - 1 ≠ 0 := by
    intro h0
    apply hk
    have hpow : qu ^ k = 1 := Units.ext (by simpa [qu, sub_eq_zero] using h0)
    rw [adamsMulOrder_eq_orderOf hq hndvd]
    exact orderOf_dvd_of_pow_eq_one hpow
  let u : (ZMod ℓ)ˣ := Units.mk0 ((q : ZMod ℓ) ^ k - 1) hne
  let f : ZMod ℓ →+* R := ZMod.castHom dvd_rfl R
  have hf : f ((q : ZMod ℓ) ^ k - 1) = (q : R) ^ k - 1 := by simp [f]
  have hinv : f (u⁻¹ : (ZMod ℓ)ˣ) * ((q : R) ^ k - 1) = 1 := by
    rw [← hf, ← map_mul]
    have : ((u⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * ((q : ZMod ℓ) ^ k - 1) = 1 := by
      change (u⁻¹ : (ZMod ℓ)ˣ).1 * (u : (ZMod ℓ)ˣ).1 = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [this, map_one]
  calc AlgebraicTopology.chernClass x k
      = (f (u⁻¹ : (ZMod ℓ)ˣ) * ((q : R) ^ k - 1)) * AlgebraicTopology.chernClass x k := by
        rw [hinv, one_mul]
    _ = f (u⁻¹ : (ZMod ℓ)ˣ) * (((q : R) ^ k - 1) * AlgebraicTopology.chernClass x k) :=
        mul_assoc _ _ _
    _ = 0 := by rw [hmul, mul_zero]

/-- Key univariate polynomial identity in `(ZMod ℓ)[X]`: for `r = adamsMulOrder q ℓ`,
`∏_{j=0}^{r-1} (1 + q^j X) = 1 - (-1)^r X^r`. -/
theorem prod_one_add_pow_mul_X_zmod (q ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q) :
    ∏ j : Fin (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd),
      (1 + C ((q : ZMod ℓ) ^ (j : ℕ)) * X) =
      1 - C ((-1 : ZMod ℓ) ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) *
        X ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd := by
  classical
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hr_pos : 0 < r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  let qu : (ZMod ℓ)ˣ := Units.mk0 (q : ZMod ℓ) fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)
  have hord : orderOf qu = r := (adamsMulOrder_eq_orderOf hq hndvd).symm
  -- Step 1: `∏ j : Fin r, (X - C (qu ^ j)⁻¹) = X ^ r - 1`.
  have hmonic_prod : ∏ j : Fin r, (X - C (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)) =
      X ^ r - 1 := by
    let P : Polynomial (ZMod ℓ) := X ^ r - 1
    let Q : Polynomial (ZMod ℓ) := ∏ j : Fin r, (X - C (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ))
    have hPmonic : P.Monic := monic_X_pow_sub_C (1 : ZMod ℓ) hr_pos.ne'
    have hQmonic : Q.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _
    have hPdeg : P.natDegree = r := by
      have : P = X ^ r - C (1 : ZMod ℓ) := by simp [P]
      rw [this, natDegree_X_pow_sub_C]
    have hQdeg : Q.natDegree = r := by
      rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _]
      have h1 : ∀ j : Fin r, (X - C (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)).natDegree = 1 :=
        fun _ ↦ natDegree_X_sub_C _
      calc ∑ j : Fin r, (X - C (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)).natDegree
          = ∑ _j : Fin r, 1 := Finset.sum_congr rfl fun j _ ↦ h1 j
        _ = r := by simp
    have hinj : Set.InjOn (fun j : Fin r ↦ (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ))
        (Finset.univ : Finset (Fin r)) := by
      intro i _ j _ hij
      have h1 : qu ^ (i : ℕ) = qu ^ (j : ℕ) := inv_injective (Units.ext hij)
      exact Fin.ext (pow_injOn_Iio_orderOf (hord.symm ▸ i.2) (hord.symm ▸ j.2) h1)
    let img : Finset (ZMod ℓ) :=
      Finset.univ.image (fun j : Fin r ↦ (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ))
    have hQdvdP : Q ∣ P := by
      rw [show Q = img.prod (fun a ↦ X - C a) by rw [Finset.prod_image hinj],
        Finset.prod_eq_multiset_prod, Multiset.prod_X_sub_C_dvd_iff_le_roots hPmonic.ne_zero]
      refine Multiset.le_iff_count.mpr fun a ↦ ?_
      by_cases ha : a ∈ img
      · rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
        rw [Multiset.count_eq_one_of_mem img.nodup ha]
        refine Multiset.one_le_count_iff_mem.mpr ((mem_roots hPmonic.ne_zero).mpr ?_)
        have hqur : qu ^ r = 1 := by rw [← hord]; exact pow_orderOf_eq_one qu
        have hpow : (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) ^ r = 1 := by
          rw [← Units.val_pow_eq_pow_val, inv_pow, ← pow_mul, mul_comm (j : ℕ) r, pow_mul,
            hqur, one_pow, inv_one, Units.val_one]
        rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, hpow, sub_self]
      · have ha' : a ∉ img.val := ha
        rw [Multiset.count_eq_zero_of_notMem ha']
        exact Nat.zero_le _
    rcases hQdvdP with ⟨R, hR⟩
    have hRne : R ≠ 0 := fun h0 ↦ hPmonic.ne_zero (by rw [hR, h0, mul_zero])
    have hRdeg : R.natDegree = 0 := by
      have hd := congrArg Polynomial.natDegree hR
      rw [hPdeg, natDegree_mul hQmonic.ne_zero hRne, hQdeg] at hd
      omega
    have hRmonic : R.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hR
      rw [hPmonic.leadingCoeff, leadingCoeff_mul, hQmonic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hR1 : R = 1 := eq_one_of_monic_natDegree_zero hRmonic hRdeg
    exact (hR.trans (by rw [hR1, mul_one])).symm
  -- Step 2: `∏ j : Fin r, (1 - C (q^j) * X) = 1 - X^r`.
  have hminus : ∏ j : Fin r, (1 - C ((q : ZMod ℓ) ^ (j : ℕ)) * X) = 1 - X ^ r := by
    let c : ZMod ℓ := ∏ j : Fin r, (-((q : ZMod ℓ) ^ (j : ℕ)))
    have hrew : ∏ j : Fin r, (1 - C ((q : ZMod ℓ) ^ (j : ℕ)) * X) =
        C c * ∏ j : Fin r, (X - C (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ)) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hqinv : ((q : ZMod ℓ) ^ (j : ℕ)) * (((qu ^ (j : ℕ))⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) = 1 := by
        have h1 : ((q : ZMod ℓ) ^ (j : ℕ)) = ((qu ^ (j : ℕ) : (ZMod ℓ)ˣ) : ZMod ℓ) := by
          simp [qu]
        rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [mul_sub, map_neg, neg_mul, neg_mul, sub_neg_eq_add, ← C_mul, hqinv, map_one]
      ring
    rw [hrew, hmonic_prod]
    have hc : c = -1 := by
      have hev := congrArg (Polynomial.eval 0) hrew
      rw [hmonic_prod] at hev
      simp only [eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero,
        Finset.prod_const_one, eval_pow, zero_pow hr_pos.ne', zero_sub, mul_neg, mul_one] at hev
      exact neg_eq_iff_eq_neg.mp hev.symm
    rw [hc, map_neg, map_one]
    ring
  -- Step 3: Substitute `X ↦ -X`.
  have hcomp := congrArg (Polynomial.comp · (-X)) hminus
  simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, Polynomial.pow_comp, mul_neg, sub_neg_eq_add] at hcomp
  rw [hcomp, neg_eq_neg_one_mul (X : Polynomial (ZMod ℓ)), mul_pow,
    show (-1 : Polynomial (ZMod ℓ)) = C (-1 : ZMod ℓ) by simp, ← C_pow]

/-- **Frobenius-Orbit Total Chern Polynomial Formula** over any commutative ring `R` of prime
characteristic `ℓ` (`ℓ ∤ q`): for `r = adamsMulOrder q ℓ`,
`c_t(x, qx, ..., q^{r-1} x) = 1 - (-x)^r t^r`. -/
theorem totalChernPoly_frobeniusOrbit {R : Type*} [CommRing R] {q ℓ : ℕ} [Fact ℓ.Prime]
    [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q) (x : R) :
    AlgebraicTopology.totalChernPoly
        (fun j : Fin (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) ↦
          (q : R) ^ (j : ℕ) * x) =
      1 - C ((-x) ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) *
        X ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd := by
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  let φ : ZMod ℓ →+* R := ZMod.castHom dvd_rfl R
  let ev : Polynomial (ZMod ℓ) →+* Polynomial R :=
    Polynomial.eval₂RingHom (Polynomial.C.comp φ) (C x * X)
  have hev := congrArg ev (prod_one_add_pow_mul_X_zmod q ℓ hq hndvd)
  simp only [map_prod, map_add, map_sub, map_one, map_mul, map_pow, map_neg] at hev
  simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, map_natCast] at hev
  rw [AlgebraicTopology.totalChernPoly_def]
  have hL : ∏ j : Fin r, (1 + C ((q : R) ^ (j : ℕ) * x) * X) =
      ∏ j : Fin r, (1 + (q : Polynomial R) ^ (j : ℕ) * (C x * X)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_natCast, mul_assoc]
  have hR : (-1 : Polynomial R) ^ r * (C x * X) ^ r = C ((-x) ^ r) * X ^ r := by
    rw [mul_pow, ← mul_assoc, show (-1 : Polynomial R) = C (-1) by simp, ← C_pow, ← C_pow,
      ← C_mul, ← mul_pow, neg_one_mul]
  rw [hL, hev, hR]

/-- Formal Chern roots of the Quillen–Brauer lift `β_N` restricted to the base elementary abelian
`ℓ`-subgroup `(ℤ/ℓ)^m ≤ C_{ℓ^a}^m ≤ GL_N(𝔽_q)` (`r * m` Frobenius-orbit roots plus `N - r * m`
trivial stabilization roots). -/
def brauerWreathChernRoots {R : Type*} [CommRing R] (q r m N : ℕ) (_hrm : r * m ≤ N)
    (x : Fin m → R) : Fin N → R :=
  fun idx ↦
    if h : idx.1 < r * m then
      let p := finProdFinEquiv.symm ⟨idx.1, h⟩
      (q : R) ^ (p.1 : ℕ) * x p.2
    else 0

/-- Outside the active `r * m` wreath coordinates, `brauerWreathChernRoots` vanishes. -/
@[simp]
theorem brauerWreathChernRoots_of_not_lt {R : Type*} [CommRing R] (q r m N : ℕ)
    (hrm : r * m ≤ N) (x : Fin m → R) (idx : Fin N) (h : ¬ idx.1 < r * m) :
    brauerWreathChernRoots q r m N hrm x idx = 0 := by
  rw [brauerWreathChernRoots, dite_eq_right h]

/-- **Total Chern Polynomial on the Base Elementary Abelian `ℓ`-Subgroup of the Sylow Wreath
Subgroup**: in any characteristic-`ℓ` ring `R` (`ℓ ∤ q`, `r = adamsMulOrder q ℓ`),
`c_t(β_N |_{(ℤ/ℓ)^m}) = ∏_{i=1}^m (1 - (-x_i)^r t^r)`. -/
theorem totalChernPoly_brauerWreathChernRoots {R : Type*} [CommRing R] {q ℓ m N : ℕ}
    [Fact ℓ.Prime] [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q)
    (hrm : LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd * m ≤ N) (x : Fin m → R) :
    AlgebraicTopology.totalChernPoly (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) m N hrm x) =
      ∏ i : Fin m, (1 - C ((-x i) ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) *
        X ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) := by
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  let eSplit : (Fin r × Fin m) ⊕ Fin (N - r * m) ≃ Fin N :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrm)))
  have hcomp : (brauerWreathChernRoots q r m N hrm x) ∘ eSplit =
      Sum.elim (fun p : Fin r × Fin m ↦ (q : R) ^ (p.1 : ℕ) * x p.2)
        (0 : Fin (N - r * m) → R) := by
    funext u
    rcases u with ⟨j, i⟩ | k
    · simp only [Function.comp_apply, Sum.elim_inl, brauerWreathChernRoots]
      have hlt : (eSplit (Sum.inl (j, i))).1 < r * m := by
        simp only [eSplit, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
        exact (finProdFinEquiv (j, i)).isLt
      rw [dite_eq_left hlt]
      have hidx : (⟨(eSplit (Sum.inl (j, i))).1, hlt⟩ : Fin (r * m)) = finProdFinEquiv (j, i) := by
        apply Fin.ext
        simp only [eSplit, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [hidx, Equiv.symm_apply_apply]
    · simp only [Function.comp_apply, Sum.elim_inr, brauerWreathChernRoots, Pi.zero_apply]
      have hnot : ¬ (eSplit (Sum.inr k)).1 < r * m := by
        simp only [eSplit, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
          finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        omega
      rw [dite_eq_right hnot]
  rw [← AlgebraicTopology.totalChernPoly_comp_equiv eSplit, hcomp,
    AlgebraicTopology.totalChernPoly_sumElim_zero_right, AlgebraicTopology.totalChernPoly_def,
    Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact totalChernPoly_frobeniusOrbit hq hndvd (x i)

/-- Helper: substituting `X ^ r` into `totalChernPoly y` equals `∏ i, (1 + C (y i) * X ^ r)`. -/
private theorem totalChernPoly_comp_X_pow {ι R : Type*} [Fintype ι] [CommRing R]
    (y : ι → R) (r : ℕ) :
    (AlgebraicTopology.totalChernPoly y).comp (X ^ r) =
      ∏ i : ι, (1 + C (y i) * X ^ r) := by
  simp [AlgebraicTopology.totalChernPoly_def, Polynomial.prod_comp, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]

/-- Coefficient of `P.comp (X ^ r)` at degree `k`: vanishes when `¬ r ∣ k` and equals
`P.coeff (k / r)` when `r ∣ k` (`r ≥ 1`). -/
private theorem coeff_comp_X_pow {R : Type*} [CommRing R] (P : Polynomial R) {r : ℕ}
    (hr : 0 < r) (k : ℕ) :
    (P.comp (X ^ r)).coeff k = if r ∣ k then P.coeff (k / r) else 0 := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
  change (Polynomial.lcoeff R k) (∑ i ∈ P.support, C (P.coeff i) * (X ^ r) ^ i) = _
  rw [map_sum]
  have hterm : ∀ i : ℕ, (Polynomial.lcoeff R k) (C (P.coeff i) * (X ^ r) ^ i) =
      if r * i = k then P.coeff i else 0 := fun i ↦ by
    change (C (P.coeff i) * (X ^ r) ^ i).coeff k = _
    rw [← pow_mul, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hterm]
  by_cases hdvd : r ∣ k
  · rw [ite_eq_left hdvd]
    rcases hdvd with ⟨d, rfl⟩
    rw [Nat.mul_div_cancel_left d hr]
    by_cases hd : d ∈ P.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro i _ hid
        rw [ite_eq_right]
        intro h
        exact hid (Nat.eq_of_mul_eq_mul_left hr h)
      · intro h; exact (h hd).elim
    · have h0 : P.coeff d = 0 := Polynomial.notMem_support_iff.mp hd
      rw [h0]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [ite_eq_right]
      intro h
      have hid : i = d := Nat.eq_of_mul_eq_mul_left hr h
      exact hd (hid ▸ hi)
  · rw [ite_eq_right hdvd]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right]
    intro h
    exact hdvd ⟨i, h.symm⟩

/-- **Mod-`ℓ` Chern Class Vanishing** (Quillen 1972, §5): on the base elementary abelian
`ℓ`-subgroup of the Sylow `ℓ`-subgroup of `GL_N(𝔽_q)`, `c_k(β_N) = 0` whenever
`adamsMulOrder q ℓ ∤ k`. -/
theorem chernClass_brauerWreathChernRoots_eq_zero_of_not_dvd {R : Type*} [CommRing R]
    {q ℓ m N : ℕ} [Fact ℓ.Prime] [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q)
    (hrm : LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd * m ≤ N) (x : Fin m → R)
    {k : ℕ} (hk : ¬ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd ∣ k) :
    AlgebraicTopology.chernClass (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) m N hrm x) k = 0 := by
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hr_pos : 0 < r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  rw [AlgebraicTopology.chernClass_def, totalChernPoly_brauerWreathChernRoots hq hndvd hrm x]
  have hrew : ∏ i : Fin m, (1 - C ((-x i) ^ r) * X ^ r) =
      (AlgebraicTopology.totalChernPoly (fun i : Fin m ↦ -((-x i) ^ r))).comp (X ^ r) := by
    rw [totalChernPoly_comp_X_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [sub_eq_add_neg]
  rw [hrew, coeff_comp_X_pow _ hr_pos, ite_eq_right hk]

/-- **Exact Degree-`kr` Mod-`ℓ` Chern Class Formula** (Quillen 1972, §5):
`c_{kr}(β_N) = ((-1)^{r-1})^k · c_k(x_1^r, ..., x_m^r)` in characteristic `ℓ`. -/
theorem chernClass_brauerWreathChernRoots_mul {R : Type*} [CommRing R] {q ℓ m N : ℕ}
    [Fact ℓ.Prime] [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q)
    (hrm : LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd * m ≤ N) (x : Fin m → R) (k : ℕ) :
    AlgebraicTopology.chernClass (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) m N hrm x)
        (k * LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) =
      ((-1 : R) ^ (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd - 1)) ^ k *
        AlgebraicTopology.chernClass (fun i : Fin m ↦ x i ^
          LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) k := by
  let r := LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd
  have hr_pos : 0 < r := LangFrobeniusCohomology.one_le_adamsMulOrder q ℓ hndvd
  rw [AlgebraicTopology.chernClass_def, totalChernPoly_brauerWreathChernRoots hq hndvd hrm x]
  have hrew : ∏ i : Fin m, (1 - C ((-x i) ^ r) * X ^ r) =
      (AlgebraicTopology.totalChernPoly (fun i : Fin m ↦
        (-1 : R) ^ (r - 1) * x i ^ r)).comp (X ^ r) := by
    rw [totalChernPoly_comp_X_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsign : -((-x i) ^ r) = (-1 : R) ^ (r - 1) * x i ^ r := by
      rw [neg_eq_neg_one_mul (x i), mul_pow, ← neg_mul]
      congr 1
      have hr1 : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr1]
      rw [pow_succ]
      ring
    rw [← hsign, map_neg, neg_mul, sub_eq_add_neg]
  rw [hrew, coeff_comp_X_pow _ hr_pos, ite_eq_left (dvd_mul_left r k),
    Nat.mul_div_cancel k hr_pos, ← AlgebraicTopology.chernClass_def, chernClass_scale]

/-- **Sylow Wreath-Product Invariance of Total Chern Polynomial**: every permutation
`π ∈ sylowWreathSubgroup ℓ m` preserves `totalChernPoly (brauerWreathChernRoots ...)`. -/
theorem totalChernPoly_brauerWreathChernRoots_sylowWreath_invariant {R : Type*} [CommRing R]
    {q ℓ m N : ℕ} [Fact ℓ.Prime] [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q)
    (hrm : LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd * m ≤ N) (x : Fin m → R)
    (π : PaperLib.PermutationWreathProduct.sylowWreathSubgroup ℓ m) :
    AlgebraicTopology.totalChernPoly (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) m N hrm
        (x ∘ (π : Equiv.Perm (Fin m)))) =
      AlgebraicTopology.totalChernPoly (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) m N hrm x) := by
  rw [totalChernPoly_brauerWreathChernRoots hq hndvd hrm,
    totalChernPoly_brauerWreathChernRoots hq hndvd hrm]
  exact Equiv.prod_comp (π : Equiv.Perm (Fin m))
    (fun i : Fin m ↦ 1 - C ((-x i) ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) *
      X ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd)

/-- **Sylow Wreath-Product Invariance of Individual Chern Classes**: every
`π ∈ sylowWreathSubgroup ℓ m` preserves `c_k(β_N)` for all `k : ℕ`. -/
theorem chernClass_brauerWreathChernRoots_sylowWreath_invariant {R : Type*} [CommRing R]
    {q ℓ m N : ℕ} [Fact ℓ.Prime] [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q)
    (hrm : LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd * m ≤ N) (x : Fin m → R)
    (π : PaperLib.PermutationWreathProduct.sylowWreathSubgroup ℓ m) (k : ℕ) :
    AlgebraicTopology.chernClass (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) m N hrm
        (x ∘ (π : Equiv.Perm (Fin m)))) k =
      AlgebraicTopology.chernClass (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) m N hrm x) k := by
  rw [AlgebraicTopology.chernClass_def, AlgebraicTopology.chernClass_def,
    totalChernPoly_brauerWreathChernRoots_sylowWreath_invariant hq hndvd hrm x π]

/-- **Iterated Cyclic Wreath-Product Invariance**: on `m = ℓ ^ d` blocks of size `r`, every element
`g : iteratedCyclicWreath ℓ d` acting via `iteratedCyclicWreathToPerm ℓ d` preserves every Chern
class `c_k(β_N)`. -/
theorem chernClass_brauerWreathChernRoots_iteratedCyclicWreath_invariant {R : Type*} [CommRing R]
    {q ℓ d N : ℕ} [Fact ℓ.Prime] [CharP R ℓ] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q)
    (hrm : LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd * ℓ ^ d ≤ N) (x : Fin (ℓ ^ d) → R)
    (g : PaperLib.PermutationWreathProduct.iteratedCyclicWreath ℓ d) (k : ℕ) :
    AlgebraicTopology.chernClass (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) (ℓ ^ d) N hrm
        (x ∘ PaperLib.PermutationWreathProduct.iteratedCyclicWreathToPerm ℓ d g)) k =
      AlgebraicTopology.chernClass (brauerWreathChernRoots q
        (LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) (ℓ ^ d) N hrm x) k := by
  rw [AlgebraicTopology.chernClass_def, AlgebraicTopology.chernClass_def,
    totalChernPoly_brauerWreathChernRoots hq hndvd hrm,
    totalChernPoly_brauerWreathChernRoots hq hndvd hrm]
  exact congrArg (fun P : Polynomial R ↦ P.coeff k)
    (Equiv.prod_comp (PaperLib.PermutationWreathProduct.iteratedCyclicWreathToPerm ℓ d g)
      (fun i : Fin (ℓ ^ d) ↦ 1 - C ((-x i) ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd) *
        X ^ LangFrobeniusCohomology.adamsMulOrder q ℓ hndvd))

end ModPrimeChernClasses

/-! ### Concrete Non-Vacuity Realizations (`𝔽_3`, `𝔽_5`, `ℓ = 2, 3`, `N = 1, 2, 3, 4, 6`) -/

/-- Primality fact `Fact (Nat.Prime 5)` providing `Field (ZMod 5)` for concrete `𝔽_5`
realizations and sharpness counterexamples within this module. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

section ConcreteRealizations

/-- Concrete multiplicative order `adamsMulOrder 3 2 = 1`. -/
theorem adamsMulOrder_three_two :
    LangFrobeniusCohomology.adamsMulOrder 3 2 (by decide) = 1 :=
  LangFrobeniusCohomology.adamsMulOrder_eq_one_of_dvd_sub_one (by decide) (by decide) (by decide)

/-- Concrete multiplicative order `adamsMulOrder 5 2 = 1`. -/
theorem adamsMulOrder_five_two :
    LangFrobeniusCohomology.adamsMulOrder 5 2 (by decide) = 1 :=
  LangFrobeniusCohomology.adamsMulOrder_eq_one_of_dvd_sub_one (by decide) (by decide) (by decide)

/-- Concrete multiplicative order `adamsMulOrder 5 3 = 2` (`5 ≡ -1 (mod 3)`). -/
theorem adamsMulOrder_five_three :
    LangFrobeniusCohomology.adamsMulOrder 5 3 (by decide) = 2 := by
  rw [adamsMulOrder_eq_orderOf (by decide)]
  have hdvd : orderOf (Units.mk0 (5 : ZMod 3) (by decide)) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (Units.ext (by decide))
  have hne1 : orderOf (Units.mk0 (5 : ZMod 3) (by decide)) ≠ 1 := by
    intro h
    rw [orderOf_eq_one_iff] at h
    exact absurd (congrArg Units.val h) (by decide)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd h1 hne1
  · exact h2

/-- Concrete non-vacuity realization over `𝔽_3 = ZMod 3` at ranks `N = 1, 2, 3`: existence of an
injective embedding `σ : (AlgebraicClosure (ZMod 3))ˣ →* ℂˣ`, Adams–Frobenius invariance
`ψ^3(β_N) = β_N`, virtual rank `N`, and rank stabilization `Res(β_3) = β_2 + 1`. -/
theorem concrete_realization_zmod3 :
    ∃ (σ : (AlgebraicClosure (ZMod 3))ˣ →* ℂˣ) (hσ : Function.Injective σ),
      TauCeti.repRingRank ℂ (GL (Fin 2) (ZMod 3))
          (quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2) = 2 ∧
      PreLambdaRing.adamsOp 3
          (quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2) =
        quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2 ∧
      TauCeti.repRingRes ℂ (TauCeti.glBlockSucc (ZMod 3) 2)
          (quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 3) =
        quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2 + 1 := by
  obtain ⟨σ, hσ⟩ := exists_injective_units_algebraicClosure_to_complex (ZMod 3)
  refine ⟨σ, hσ, repRingRank_quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2, ?_,
    repRingRes_glBlockSucc_quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2⟩
  simpa [ZMod.card] using adamsOp_card_quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2

/-- Concrete non-vacuity realization over `𝔽_5 = ZMod 5` at ranks `N = 1, 2, 3`: existence of
`σ : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ`, Adams–Frobenius invariance `ψ^5(β_2) = β_2`, rank
stabilization `Res(β_2) = β_1 + 1`, and exact `3`-adic valuation `v_3(|GL_6(𝔽_5)|) = 4` (including
the `v_3(3!) = 1` iterated wreath contribution). -/
theorem concrete_realization_zmod5 :
    ∃ (σ : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ) (hσ : Function.Injective σ),
      PreLambdaRing.adamsOp 5
          (quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 2) =
        quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 2 ∧
      TauCeti.repRingRes ℂ (TauCeti.glBlockSucc (ZMod 5) 1)
          (quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 2) =
        quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 1 + 1 ∧
      padicValNat 3 (Nat.card (GL (Fin 2) (ZMod 5))) = 1 ∧
      padicValNat 3 (Nat.card (GL (Fin 6) (ZMod 5))) = 4 := by
  obtain ⟨σ, hσ⟩ := exists_injective_units_algebraicClosure_to_complex (ZMod 5)
  have hndvd5 : ¬ 3 ∣ Fintype.card (ZMod 5) := by rw [ZMod.card]; decide
  have hr2 : LangFrobeniusCohomology.adamsMulOrder (Fintype.card (ZMod 5)) 3 hndvd5 = 2 := by
    rw [adamsMulOrder_eq_orderOf (by rw [ZMod.card]; decide) hndvd5]
    let u5 : (ZMod 3)ˣ := Units.mk0 ((Fintype.card (ZMod 5) : ℕ) : ZMod 3)
      fun h0 ↦ hndvd5 ((ZMod.natCast_eq_zero_iff _ 3).mp h0)
    have hu5_val : (u5 : ZMod 3) = (2 : ZMod 3) := by
      change ((Fintype.card (ZMod 5) : ℕ) : ZMod 3) = 2
      rw [ZMod.card]; decide
    have hdvd : orderOf u5 ∣ 2 := orderOf_dvd_of_pow_eq_one (Units.ext (by
      rw [Units.val_pow_eq_pow_val, hu5_val, Units.val_one]; decide))
    have hne1 : orderOf u5 ≠ 1 := by
      intro h
      rw [orderOf_eq_one_iff] at h
      have h1 : (u5 : ZMod 3) = 1 := congrArg Units.val h
      rw [hu5_val] at h1
      exact absurd h1 (by decide)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne1
    · exact h2
  have hv24 : padicValNat 3 24 = 1 := by
    rw [Nat.padicValNat_def, show (24 : ℕ) = 3 * 8 by decide,
      Nat.multiplicity_mul (by decide) (by decide),
      multiplicity_self (Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩),
      multiplicity_eq_zero_of_not_dvd (by decide)]
  have hv1 : padicValNat 3 1 = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by decide)
  have hv6 : padicValNat 3 (3 : ℕ).factorial = 1 := by
    rw [Nat.padicValNat_def, show (3 : ℕ).factorial = 3 * 2 by decide,
      Nat.multiplicity_mul (by decide) (by decide),
      multiplicity_self (Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩),
      multiplicity_eq_zero_of_not_dvd (by decide)]
  refine ⟨σ, hσ, ?_,
    repRingRes_glBlockSucc_quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 1, ?_, ?_⟩
  · simpa [ZMod.card] using adamsOp_card_quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 2
  · have h := padicValNat_card_GL_eq (ZMod 5) 3 (by decide) hndvd5 2
    rw [hr2, ZMod.card] at h
    simpa [hv24, hv1] using h
  · have h := padicValNat_card_GL_eq (ZMod 5) 3 (by decide) hndvd5 6
    rw [hr2, ZMod.card] at h
    simpa [hv24, hv6] using h

/-- Concrete mod-`3` Chern class evaluation on `GL_4(𝔽_5)` (`q = 5, ℓ = 3, r = 2, m = 2`):
`c_1 = 0`, `c_2 = -(x_0^2 + x_1^2)`, `c_3 = 0`, and `c_4 = x_0^2 * x_1^2` in any characteristic-`3`
ring `R`. -/
theorem concrete_mod3_chern_gl4_zmod5 {R : Type*} [CommRing R] [CharP R 3] (x : Fin 2 → R) :
    let hrm : LangFrobeniusCohomology.adamsMulOrder 5 3 (by decide) * 2 ≤ 4 := by
      rw [adamsMulOrder_five_three]
    let roots := brauerWreathChernRoots 5
      (LangFrobeniusCohomology.adamsMulOrder 5 3 (by decide)) 2 4 hrm x
    AlgebraicTopology.chernClass roots 1 = 0 ∧
    AlgebraicTopology.chernClass roots 2 = -(x 0 ^ 2 + x 1 ^ 2) ∧
    AlgebraicTopology.chernClass roots 3 = 0 ∧
    AlgebraicTopology.chernClass roots 4 = x 0 ^ 2 * x 1 ^ 2 := by
  intro hrm roots
  have h1 : AlgebraicTopology.chernClass roots 1 = 0 :=
    chernClass_brauerWreathChernRoots_eq_zero_of_not_dvd (by decide) (by decide) hrm x
      (by rw [adamsMulOrder_five_three]; decide)
  have h3 : AlgebraicTopology.chernClass roots 3 = 0 :=
    chernClass_brauerWreathChernRoots_eq_zero_of_not_dvd (by decide) (by decide) hrm x
      (by rw [adamsMulOrder_five_three]; decide)
  have h2 : AlgebraicTopology.chernClass roots 2 = -(x 0 ^ 2 + x 1 ^ 2) := by
    have hm := chernClass_brauerWreathChernRoots_mul (by decide) (by decide) hrm x 1
    have hidx : 1 * LangFrobeniusCohomology.adamsMulOrder 5 3 (by decide) = 2 := by
      rw [adamsMulOrder_five_three]
    conv_rhs at hm => rw [adamsMulOrder_five_three]
    rw [hidx] at hm
    rw [AlgebraicTopology.chernClass_one, AlgebraicTopology.firstChernClass_def,
      Fin.sum_univ_two] at hm
    exact hm.trans (by ring)
  have h4 : AlgebraicTopology.chernClass roots 4 = x 0 ^ 2 * x 1 ^ 2 := by
    have hm := chernClass_brauerWreathChernRoots_mul (by decide) (by decide) hrm x 2
    have hidx : 2 * LangFrobeniusCohomology.adamsMulOrder 5 3 (by decide) = 4 := by
      rw [adamsMulOrder_five_three]
    conv_rhs at hm => rw [adamsMulOrder_five_three]
    rw [hidx] at hm
    have hcard : AlgebraicTopology.chernClass (fun i : Fin 2 ↦ x i ^ 2) 2 =
        AlgebraicTopology.topChernClass (fun i : Fin 2 ↦ x i ^ 2) :=
      AlgebraicTopology.chernClass_card _
    rw [hcard, AlgebraicTopology.topChernClass_def, Fin.prod_univ_two] at hm
    simpa [roots] using hm
  exact ⟨h1, h2, h3, h4⟩

end ConcreteRealizations

/-! ### Drop-One-Hypothesis Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- **Adams Exponent Sharpness (Rank 1)**: over `𝔽_5 = ZMod 5` (`q = 5`), the non-`q`-power Adams
operation `ψ^2` does NOT fix `β_1` for any injective `σ : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ`. -/
theorem adamsOp_two_ne_quillenBrauerLift_zmod5_rank1
    {σ : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ} (hσ : Function.Injective σ) :
    PreLambdaRing.adamsOp 2 (quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 1) ≠
      quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 1 := by
  intro heq
  let u : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
  let g : GL (Fin 1) (ZMod 5) := TauCeti.diagGL (fun _ : Fin 1 ↦ u)
  have hch := congrFun (congrArg (TauCeti.repRingCharacter ℂ (GL (Fin 1) (ZMod 5))) heq) g
  rw [TauCeti.repRingCharacter_adamsOp_apply (by norm_num : 1 ≤ 2),
    repRingCharacter_quillenBrauerLift] at hch
  have hg2 : g ^ 2 = TauCeti.diagGL (fun _ : Fin 1 ↦ u ^ 2) := by
    rw [← map_pow]; rfl
  rw [hg2, definingBrauerChar_diagGL, definingBrauerChar_diagGL, Fin.sum_univ_one,
    Fin.sum_univ_one] at hch
  have hu_eq : Units.map (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)) :
      ZMod 5 →* AlgebraicClosure (ZMod 5)) (u ^ 2) =
      Units.map (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)) :
      ZMod 5 →* AlgebraicClosure (ZMod 5)) u := hσ (Units.ext hch)
  have hval : (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))) ((u ^ 2 : (ZMod 5)ˣ) : ZMod 5) =
      (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))) (u : ZMod 5) := congrArg Units.val hu_eq
  have h24 : ((u ^ 2 : (ZMod 5)ˣ) : ZMod 5) = (u : ZMod 5) :=
    (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))).injective hval
  exact absurd h24 (by decide)

/-- **Adams Exponent Sharpness (Rank 2)**: over `𝔽_5 = ZMod 5` (`q = 5`), `ψ^2(β_2) ≠ β_2` for
any injective `σ : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ`. -/
theorem adamsOp_two_ne_quillenBrauerLift_zmod5_rank2
    {σ : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ} (hσ : Function.Injective σ) :
    PreLambdaRing.adamsOp 2 (quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 2) ≠
      quillenBrauerLift (ZMod 5) (AlgebraicClosure (ZMod 5)) hσ 2 := by
  intro heq
  have hres := congrArg (TauCeti.repRingRes ℂ (TauCeti.glBlockSucc (ZMod 5) 1)) heq
  rw [TauCeti.repRingRes_adamsOp, repRingRes_glBlockSucc_quillenBrauerLift,
    PreLambdaRing.adamsOp_add, IsAdamsLambdaRing.adamsOp_one_right (by norm_num : 1 ≤ 2)] at hres
  exact adamsOp_two_ne_quillenBrauerLift_zmod5_rank1 hσ (add_right_cancel hres)

/-- Explicit nontrivial unipotent shear matrix `!![1, 1; 0, 1]` in `GL_2(𝔽_3)`. -/
def unipotentShearZMod3 : GL (Fin 2) (ZMod 3) where
  val := !![1, 1; 0, 1]
  inv := !![1, 2; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide

/-- Underlying matrix of `unipotentShearZMod3`. -/
@[simp]
theorem unipotentShearZMod3_val :
    (unipotentShearZMod3 : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, 1; 0, 1] := by
  rw [unipotentShearZMod3]

/-- **Coprimality `ℓ ∤ q` Sharpness (Unipotent Collapse at `ℓ = p = 3`)**: the nontrivial
unipotent shear `u = !![1, 1; 0, 1] ∈ GL_2(𝔽_3)` has `u ≠ 1`, `orderOf u = 3`, is NOT `3`-regular,
has `pFreePart 3 u = 1`, and satisfies `χ(β_2)(u) = 2 = χ(β_2)(1)`. -/
theorem unipotentShear_zmod3_not_isPRegular_and_char_eq_two
    {σ : (AlgebraicClosure (ZMod 3))ˣ →* ℂˣ} (hσ : Function.Injective σ) :
    unipotentShearZMod3 ≠ 1 ∧
    orderOf unipotentShearZMod3 = 3 ∧
    ¬ MonoidAlgebra.IsPRegularElem 3 unipotentShearZMod3 ∧
    TauCeti.pFreePart 3 unipotentShearZMod3 = 1 ∧
    TauCeti.repRingCharacter ℂ (GL (Fin 2) (ZMod 3))
        (quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2) unipotentShearZMod3 = 2 := by
  have hne1 : unipotentShearZMod3 ≠ 1 := by
    intro h
    have h01 := congrArg (fun M : GL (Fin 2) (ZMod 3) ↦ (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1) h
    exact absurd h01 (by decide)
  have hpow3 : unipotentShearZMod3 ^ 3 = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hord : orderOf unipotentShearZMod3 = 3 := by
    have hdvd : orderOf unipotentShearZMod3 ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact h3
  have hnotreg : ¬ MonoidAlgebra.IsPRegularElem 3 unipotentShearZMod3 := by
    intro hreg
    have hndvd := ((MonoidAlgebra.isPRegularElem_of_prime_iff Nat.prime_three
      unipotentShearZMod3).mp hreg).2
    rw [hord] at hndvd
    exact hndvd dvd_rfl
  have hpfree : TauCeti.pFreePart 3 unipotentShearZMod3 = 1 :=
    (TauCeti.eq_pFreePart Nat.prime_three (Commute.one_left unipotentShearZMod3)
      (one_mul unipotentShearZMod3) (by simp) (k := 1) (by simpa using hord)).symm
  have hchar : TauCeti.repRingCharacter ℂ (GL (Fin 2) (ZMod 3))
      (quillenBrauerLift (ZMod 3) (AlgebraicClosure (ZMod 3)) hσ 2) unipotentShearZMod3 = 2 := by
    have hrc : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
    rw [repRingCharacter_quillenBrauerLift_pFreePart, hrc, hpfree,
      TauCeti.repRingCharacter_apply_one, repRingRank_quillenBrauerLift]
    norm_num
  exact ⟨hne1, hord, hnotreg, hpfree, hchar⟩

/-- **Coprimality `ℓ ∤ q` Sharpness (Mod-`p` Adams Collapse)**: at `ℓ = p = ringChar F`, for every
`k ≥ 1`, `(Fintype.card F : ZMod p) ^ k - 1 = -1 ≠ 0`, so the mod-`ℓ` Chern-class survival equation
`q^k ≡ 1 (mod ℓ)` has no positive solutions. -/
theorem card_pow_sub_one_ne_zero_mod_ringChar (F : Type*) [Field F] [Fintype F]
    {k : ℕ} (hk : 1 ≤ k) :
    ((Fintype.card F : ZMod (ringChar F)) ^ k - 1) ≠ 0 := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  rcases FiniteField.card F (ringChar F) with ⟨⟨n, hn⟩, _, hq⟩
  have h0 : (Fintype.card F : ZMod (ringChar F)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, hq]
    exact dvd_pow_self _ hn.ne'
  rw [h0, zero_pow (by omega), zero_sub, neg_ne_zero]
  exact one_ne_zero

/-- **Injectivity of `σ` Sharpness**: dropping injectivity of `σ` by taking the trivial
homomorphism `1 : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ` collapses `definingBrauerChar` on
`GL (Fin 1) (ZMod 5)` to the constant function `1`, failing to separate `diagGL ![2]` from `1`,
whereas any injective `σ` separates them. -/
theorem definingBrauerChar_trivial_sigma_eq_one_zmod5 :
    let u : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) (by decide)
    let g : GL (Fin 1) (ZMod 5) := TauCeti.diagGL (fun _ : Fin 1 ↦ u)
    definingBrauerChar (ZMod 5) (AlgebraicClosure (ZMod 5)) 1 1 g =
      definingBrauerChar (ZMod 5) (AlgebraicClosure (ZMod 5)) 1 1 1 ∧
    ∀ {σ : (AlgebraicClosure (ZMod 5))ˣ →* ℂˣ}, Function.Injective σ →
      definingBrauerChar (ZMod 5) (AlgebraicClosure (ZMod 5)) σ 1 g ≠
        definingBrauerChar (ZMod 5) (AlgebraicClosure (ZMod 5)) σ 1 1 := by
  intro u g
  have hg1 : (1 : GL (Fin 1) (ZMod 5)) = TauCeti.diagGL (fun _ : Fin 1 ↦ (1 : (ZMod 5)ˣ)) := by
    simp
  refine ⟨?_, fun {σ} hσ hEq ↦ ?_⟩
  · rw [hg1, definingBrauerChar_diagGL, definingBrauerChar_diagGL]
    simp
  · rw [hg1, definingBrauerChar_diagGL, definingBrauerChar_diagGL, Fin.sum_univ_one,
      Fin.sum_univ_one] at hEq
    have hu : Units.map (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5)) :
        ZMod 5 →* AlgebraicClosure (ZMod 5)) u = 1 := by
      apply hσ
      apply Units.ext
      simpa using hEq
    have hv : (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))) (u : ZMod 5) =
        (algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))) 1 := by
      simpa using congrArg Units.val hu
    exact absurd ((algebraMap (ZMod 5) (AlgebraicClosure (ZMod 5))).injective hv) (by decide)

end SharpnessCounterexamples

end PaperLib.Algebra.KTheory.QuillenFiniteField
