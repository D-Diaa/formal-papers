/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.MilnorSymbolMod
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.GaloisSymbolMap
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.LocalGlobalBrauer
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.LocalSymbolImage
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.RationalSymbolIso
public import PaperLib.NumberTheory.ClassFieldTheory.TateGaloisSymbol.RationalSymbolBijection
public import TauCeti.FieldTheory.GaloisCohomology.FiniteField
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Local.TameSymbol

import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

/-!
# Local Surjectivity, Global Kernel Reduction, and Rational Bijectivity of Tate's Galois Symbol

For a field $F$ and an integer $n \ge 1$ invertible in $F$, Tate's mod-$n$ Galois symbol
$$h_{F, n} : K_2^{\mathrm{M}}(F) / n K_2^{\mathrm{M}}(F) \longrightarrow
  H^2(G_F, \mu_n^{\otimes 2})$$
couples Milnor's algebraic $K_2$ modulo $n$ to continuous degree-$2$ Galois cohomology with
coefficients in the twisted roots-of-unity tensor square $\mu_n^{\otimes 2}(F)$. Following
J. Tate (*Relations between $K_2$ and Galois cohomology*, Invent. Math. **36**, 1976, 257--274),
A. S. Merkurjev and A. A. Suslin (*$K$-cohomology of Severi--Brauer varieties and the norm residue
homomorphism*, Math. USSR Izv. **21**, 1983, 307--340), J. Milnor (*Introduction to Algebraic
K-Theory*, Princeton University Press, 1971, §11), and J.-P. Serre (*Local Fields*, Springer, 1979,
Chapter XIV), this module establishes the headline local, finite-field, local-global number-field,
and global rational theorems for $h_{F, n}$:

1. **Cyclotomic cohomology comparison, nonarchimedean prime-power surjectivity, tame unit
   annihilation, and finite-field bijectivity**: over any field containing a primitive $n$-th root
   of unity $\zeta$, `h2TwistedMuTrivialEquivMuNRep` intertwines `SymbolMap.tateGaloisSymbol` with
   `LocalImage.cyclotomicMilnorCupModHom`
   (`muNRepH2Equiv_twistedMuTrivialHom_comp_tateGaloisSymbol`),
   yielding prime-power surjectivity `tateGaloisSymbol_nonarchimedean_surjective` over
   nonarchimedean local fields containing $\mu_{p^n}$, root-free quadratic surjectivity
   `tateGaloisSymbol_nonarchimedean_two_surjective`, tame unit vanishing
   `tateGaloisSymbol_modSymbol_eq_zero_of_mem_unitFiltration`, and complete bijectivity
   `tateGaloisSymbol_finiteField_bijective` (`finiteFieldTateGaloisSymbolEquiv`) over every finite
   field.
2. **Global Brauer localization compatibility, Tate's local-global kernel reduction, archimedean
   bijectivity, and Moore--Brauer reciprocity**: over any number field $K$ containing $\zeta_n$,
   base change of `tateGaloisSymbol` commutes with `MilnorMod.milnorK2ModMap` into every finite and
   infinite completion (`brBaseChange_tateGaloisSymbol`, `brLocalization_fst_tateGaloisSymbol`,
   `brLocalization_snd_tateGaloisSymbol`), reducing $\ker(h_{K, n})$ to simultaneous local kernel
   membership across all places (`tateGaloisSymbol_eq_zero_iff_forall_places`), proving
   unconditional local-to-global Milnor kernel containment and local determination of $h_{K, n}$
   (`ker_milnorLocalMap_le_ker_tateGaloisSymbol`, `tateGaloisSymbol_eq_of_milnorLocalMap_eq`,
   `ker_milnorLocalMap_two_le_ker_tateGaloisSymbol`, with automatic archimedean bijectivity at
   $n = 2$ via `tateGaloisSymbol_infiniteCompletion_two_bijective`), and establishing the global
   reciprocity law `sum_localInv_tateGaloisSymbol_eq_zero` together with impossibility of
   single-place ramification (`not_exists_tateGaloisSymbol_single_finitePlace`).
3. **Unconditional global bijectivity of $h_{\mathbb{Q}, 2}$**: combining
   `RationalIso.ratMilnorK2ModTwoEquiv` with `RationalBijection.ratH2TwistedMuTwoCoordEquiv` and
   upper-triangular generator diagonalization across `RationalIso.OddPrime`, we prove
   unconditionally that $h_{\mathbb{Q}, 2} : K_2^{\mathrm{M}}(\mathbb{Q}) / 2 \xrightarrow{\sim}
   H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$ is bijective (`ratTateGaloisSymbolTwo_bijective`,
   `ratTateGaloisSymbolTwoEquiv`), deduce the global-to-local Hasse principle on
   $K_2^{\mathrm{M}}(\mathbb{Q}) / 2$ (`milnorK2Mod_rat_two_eq_zero_iff_forall_places`), and prove
   global prescribed-invariant exactness (`existsUnique_milnorK2Mod_rat_two_of_sum_eq_zero`).
4. **Concrete global witnesses and unquotiented non-injectivity sharpness**: explicit nonvanishing
   on $\{-1, -1\}_2$, $\{2, 3\}_2$, and $\{-1, 3\}_2$, vanishing on $\{-1, 2\}_2$ and $\{4, 3\}_2$,
   and non-injectivity of the unreduced homomorphism `SymbolMap.tateGaloisSymbolHom ℚ 2 _` witnessed
   by the order-$4$ symbol $2 \cdot \{2, 5\} \neq 0$ (`not_injective_tateGaloisSymbolHom_rat_two`).

## Main declarations

- `PaperLib.TateGaloisSymbol.SymbolInjectivity.h2TwistedMuTrivialEquivMuNRep`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.h2TwistedMuTrivialEquivMuNRep_tateGaloisSymbol`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_nonarchimedean_surjective`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_nonarchimedean_two_surjective`.
- `PaperLib.TateGaloisSymbol.SymbolInjectivity.subsingleton_h2_twistedMuSquare_of_finite`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_finiteField_bijective`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.finiteFieldTateGaloisSymbolEquiv`.
- `PaperLib.TateGaloisSymbol.SymbolInjectivity.brBaseChange_tateGaloisSymbol`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.brLocalization_fst_tateGaloisSymbol`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.brLocalization_snd_tateGaloisSymbol`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_eq_zero_iff_forall_places`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_infiniteCompletion_two_bijective`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.ker_milnorLocalMap_le_ker_tateGaloisSymbol`.
- `PaperLib.TateGaloisSymbol.SymbolInjectivity.finiteSymbolInvAt`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.infiniteSymbolInvAt`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.sum_localInv_tateGaloisSymbol_eq_zero`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.not_exists_tateGaloisSymbol_single_finitePlace`.
- `PaperLib.TateGaloisSymbol.SymbolInjectivity.ratTateGaloisSymbolTwo_bijective`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.ratTateGaloisSymbolTwoEquiv`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.milnorK2Mod_rat_two_eq_zero_iff_forall_places`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.existsUnique_milnorK2Mod_rat_two_of_sum_eq_zero`.
- `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_rat_two_neg_one_neg_one_ne_zero`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_rat_two_two_three_ne_zero`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.tateGaloisSymbol_rat_two_neg_one_three_ne_zero`,
  `PaperLib.TateGaloisSymbol.SymbolInjectivity.not_injective_tateGaloisSymbolHom_rat_two`.

## References

- J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. **36** (1976), 257--274.
- A. S. Merkurjev and A. A. Suslin, *$K$-cohomology of Severi--Brauer varieties and the norm
  residue homomorphism*, Math. USSR Izv. **21** (1983), 307--340.
- J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971).
- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979).
-/

public section

noncomputable section

open scoped DirectSum Pointwise

namespace PaperLib.TateGaloisSymbol.SymbolInjectivity

attribute [local instance] MilnorMod.zmodModuleMilnorK2Mod MilnorMod.galoisMilnorK2ModAction
attribute [local instance] SymbolMap.subsingleton_h2_twistedMuSquare_of_isSepClosed
attribute [local instance] SymbolMap.nontrivial_h2_twistedMuSquare_real_two

open TauCeti TauCeti.ClassFieldTheory
open ContCohomology IsDedekindDomain _root_.NumberField _root_.ValuativeRel

universe u

/-! ### 1. Cyclotomic Bridge, Nonarchimedean Surjectivity, and Finite-Field Bijectivity -/

section LocalAndFiniteField

private lemma modSymbol_eq_quotMilnorKTwoMk (F : Type*) [Field F] (n : ℕ) (a b : Fˣ) :
    MilnorMod.modSymbol F n a b = LocalImage.quotMilnorKTwoMk F n (milnorSymbolTwo F a b) :=
  rfl

/-- Evaluating `SymbolMap.tateGaloisSymbol` on a pure mod-$n$ Milnor symbol $\{a, b\}_n$ recovers
`SymbolMap.tateGaloisSymbolHom` on $\{a, b\}$. -/
@[simp]
theorem tateGaloisSymbol_modSymbol (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (a b : Fˣ) :
    SymbolMap.tateGaloisSymbol F n hn (MilnorMod.modSymbol F n a b) =
      SymbolMap.tateGaloisSymbolHom F n hn (milnorSymbolTwo F a b) :=
  rfl

/-- Given a primitive $n$-th root of unity $\zeta \in K$, the canonical additive equivalence
$H^2(G_K, \mu_n^{\otimes 2}) \simeq_+ H^2(G_K, \mu_n)$ induced by
`SymbolMap.twistedMuTrivialEquiv ζ hζ` and `muNRepH2Equiv n K`. -/
@[expose]
def h2TwistedMuTrivialEquivMuNRep {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    H2 (AbsoluteGaloisGroup K) (SymbolMap.TwistedMuSquare K n) ≃+
      continuousCohomology 2 (muNRep n K) :=
  (explicitCoeff2Equiv (AbsoluteGaloisGroup K) (SymbolMap.TwistedMuSquare K n)
    (SymbolMap.twistedMuTrivialEquiv ζ hζ) continuous_of_discreteTopology
    continuous_of_discreteTopology (SymbolMap.twistedMuTrivialEquiv_smul ζ hζ)).trans
    (muNRepH2Equiv n K)

/-- Pointwise formula for `h2TwistedMuTrivialEquivMuNRep ζ hζ` via `explicitCoeff2`. -/
theorem h2TwistedMuTrivialEquivMuNRep_apply {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (c : H2 (AbsoluteGaloisGroup K) (SymbolMap.TwistedMuSquare K n)) :
    h2TwistedMuTrivialEquivMuNRep ζ hζ c =
      muNRepH2Equiv n K
        (explicitCoeff2 (AbsoluteGaloisGroup K) (SymbolMap.TwistedMuSquare K n)
          (SymbolMap.twistedMuTrivialHom ζ hζ) continuous_of_discreteTopology c) := by
  rw [h2TwistedMuTrivialEquivMuNRep, AddEquiv.trans_apply, explicitCoeff2Equiv_apply]
  rfl

/-- Applying `h2MuToBr n K` after `h2TwistedMuTrivialEquivMuNRep ζ hζ` recovers the underlying
Brauer class of `SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ`. -/
@[simp]
theorem h2MuToBr_h2TwistedMuTrivialEquivMuNRep {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (c : H2 (AbsoluteGaloisGroup K) (SymbolMap.TwistedMuSquare K n)) :
    h2MuToBr n K (h2TwistedMuTrivialEquivMuNRep ζ hζ c) =
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ c : Br K) := by
  rw [SymbolMap.coe_h2TwistedMuTrivialEquivBrTorsion, h2TwistedMuTrivialEquivMuNRep_apply]

/-- Over a number field $K$ containing $\zeta_n$, `BrauerGlobal.h2MuNEquivBrTorsion K n` composed
with `h2TwistedMuTrivialEquivMuNRep ζ hζ` agrees with
`SymbolMap.h2TwistedMuTrivialEquivBrTorsion`. -/
@[simp]
theorem h2MuNEquivBrTorsion_h2TwistedMuTrivialEquivMuNRep
    {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (c : H2 (AbsoluteGaloisGroup K) (SymbolMap.TwistedMuSquare K n)) :
    BrauerGlobal.h2MuNEquivBrTorsion K n (h2TwistedMuTrivialEquivMuNRep ζ hζ c) =
      SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ c := by
  apply Subtype.ext
  rw [BrauerGlobal.coe_h2MuNEquivBrTorsion_apply, h2MuToBr_h2TwistedMuTrivialEquivMuNRep]

/-- Zero evaluation witness for `h2TwistedMuTrivialEquivMuNRep`. -/
theorem h2TwistedMuTrivialEquivMuNRep_zero {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) :
    h2TwistedMuTrivialEquivMuNRep ζ hζ 0 = 0 :=
  (h2TwistedMuTrivialEquivMuNRep ζ hζ).map_zero

/-- Nonvanishing witness for `h2TwistedMuTrivialEquivMuNRep` over $\mathbb{R}$ on
$h_{\mathbb{R}, 2}(\{-1, -1\})$. -/
theorem h2TwistedMuTrivialEquivMuNRep_real_neg_one_ne_zero :
    h2TwistedMuTrivialEquivMuNRep (-1 : ℝ)
      (SymbolMap.isPrimitiveRoot_neg_one_of_ringChar_ne_two ℝ (by simp))
      (SymbolMap.tateGaloisSymbolHom ℝ 2 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit
        (milnorSymbolTwo ℝ (-1) (-1))) ≠ 0 :=
  (h2TwistedMuTrivialEquivMuNRep (-1 : ℝ)
    (SymbolMap.isPrimitiveRoot_neg_one_of_ringChar_ne_two ℝ (by simp))).map_ne_zero_iff.mpr
    SymbolMap.tateGaloisSymbolHom_real_neg_one_ne_zero

/-- **Cyclotomic Cohomology Bridge**: over any field $K$ containing a primitive $n$-th root of
unity $\zeta$, composing `SymbolMap.tateGaloisSymbol K n hn` with `SymbolMap.twistedMuTrivialHom`
and `muNRepH2Equiv n K` equals `LocalImage.cyclotomicMilnorCupModHom ζ hζ`. -/
theorem muNRepH2Equiv_twistedMuTrivialHom_comp_tateGaloisSymbol {K : Type} [Field K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (hn : IsUnit (n : K) := hζ.neZero'.out.isUnit) :
    (muNRepH2Equiv n K).toAddMonoidHom.comp
      ((explicitCoeff2 (AbsoluteGaloisGroup K) (SymbolMap.TwistedMuSquare K n)
          (SymbolMap.twistedMuTrivialHom ζ hζ) continuous_of_discreteTopology).comp
        (SymbolMap.tateGaloisSymbol K n hn)) =
      LocalImage.cyclotomicMilnorCupModHom ζ hζ := by
  refine MilnorMod.milnorK2Mod_hom_ext fun a b ↦ ?_
  apply h2MuToBr_injective n K hζ.neZero'.out.isUnit
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    tateGaloisSymbol_modSymbol, SymbolMap.h2MuToBr_tateGaloisSymbolHom_symbol,
    modSymbol_eq_quotMilnorKTwoMk, LocalImage.cyclotomicMilnorCupModHom_milnorSymbolTwo,
    ← kummerBrauerClass_def]

/-- Pointwise form of the cyclotomic cohomology bridge via `h2TwistedMuTrivialEquivMuNRep`. -/
@[simp]
theorem h2TwistedMuTrivialEquivMuNRep_tateGaloisSymbol {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K)) (x : MilnorMod.MilnorK2Mod K n) :
    h2TwistedMuTrivialEquivMuNRep ζ hζ (SymbolMap.tateGaloisSymbol K n hn x) =
      LocalImage.cyclotomicMilnorCupModHom ζ hζ x := by
  rw [h2TwistedMuTrivialEquivMuNRep_apply]
  exact DFunLike.congr_fun (muNRepH2Equiv_twistedMuTrivialHom_comp_tateGaloisSymbol ζ hζ hn) x

/-- **Prime-Power Surjectivity of Tate's Local Galois Symbol**: over any nonarchimedean local
field $K$ containing a primitive $p^n$-th root of unity $\zeta$, the twisted-coefficient Galois
symbol $h_{K, p^n} : K_2^{\mathrm{M}}(K) / p^n \to H^2(G_K, \mu_{p^n}^{\otimes 2})$ is
surjective. -/
theorem tateGaloisSymbol_nonarchimedean_surjective
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {p : ℕ} [Fact p.Prime] {n : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (hn : IsUnit (((p ^ n : ℕ) : K)) := hζ.neZero'.out.isUnit) :
    Function.Surjective (SymbolMap.tateGaloisSymbol K (p ^ n) hn) := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
  intro y
  obtain ⟨x, hx⟩ :=
    LocalImage.cyclotomicMilnorCupModHom_surjective ζ hζ
      (h2TwistedMuTrivialEquivMuNRep ζ hζ y)
  refine ⟨x, (h2TwistedMuTrivialEquivMuNRep ζ hζ).injective ?_⟩
  rw [h2TwistedMuTrivialEquivMuNRep_tateGaloisSymbol ζ hζ hn x, hx]

/-- **Root-Free Quadratic Local Surjectivity**: over any nonarchimedean local field $K$ with
$2 \neq 0$ in $K$, the mod-$2$ Galois symbol
$h_{K, 2} : K_2^{\mathrm{M}}(K) / 2 \to H^2(G_K, \mu_2^{\otimes 2})$ is surjective with no
root-of-unity assumption. -/
theorem tateGaloisSymbol_nonarchimedean_two_surjective
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [NeZero (2 : K)] (hn : IsUnit ((2 : ℕ) : K)) :
    Function.Surjective (SymbolMap.tateGaloisSymbol K 2 hn) := by
  let hζ := LocalImage.isPrimitiveRoot_neg_one_two (K := K)
  intro y
  obtain ⟨x, hx⟩ :=
    LocalImage.cyclotomicMilnorCupModHom_two_surjective K
      (h2TwistedMuTrivialEquivMuNRep (-1 : K) hζ y)
  refine ⟨x, (h2TwistedMuTrivialEquivMuNRep (-1 : K) hζ).injective ?_⟩
  rw [h2TwistedMuTrivialEquivMuNRep_tateGaloisSymbol (-1 : K) hζ hn x, hx]

/-- Characteristic-zero specialization of `tateGaloisSymbol_nonarchimedean_two_surjective`. -/
theorem tateGaloisSymbol_nonarchimedean_two_surjective_of_charZero
    (K : Type) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hn : IsUnit ((2 : ℕ) : K)) :
    Function.Surjective (SymbolMap.tateGaloisSymbol K 2 hn) :=
  tateGaloisSymbol_nonarchimedean_two_surjective K hn

/-- **Local Tame Unit Vanishing of Tate's Galois Symbol**: over any nonarchimedean local field $K$
containing a primitive $n$-th root of unity $\zeta$ with $\mathrm{char}(\kappa_K) \nmid n$, the
mod-$n$ Galois symbol vanishes on $\{a, b\}_n$ whenever $a, b \in \mathcal{O}_K^\times$. -/
theorem tateGaloisSymbol_modSymbol_eq_zero_of_mem_unitFiltration
    {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K))
    (hp : ¬ ringChar 𝓀[K] ∣ n) {a b : Kˣ}
    (ha : a ∈ unitFiltration K 0) (hb : b ∈ unitFiltration K 0) :
    SymbolMap.tateGaloisSymbol K n hn (MilnorMod.modSymbol K n a b) = 0 := by
  apply (h2TwistedMuTrivialEquivMuNRep ζ hζ).injective
  rw [h2TwistedMuTrivialEquivMuNRep_zero, h2TwistedMuTrivialEquivMuNRep_tateGaloisSymbol,
    modSymbol_eq_quotMilnorKTwoMk, LocalImage.cyclotomicMilnorCupModHom_milnorSymbolTwo]
  apply (h2MuEquivZMod K hζ.neZero'.out.isUnit).injective
  rw [(h2MuEquivZMod K hζ.neZero'.out.isUnit).map_zero, ← localSymbol_apply]
  exact localSymbol_kummerClass_eq_zero_of_mem_unitFiltration hζ
    (h2MuEquivZMod K hζ.neZero'.out.isUnit) hp ha hb

private lemma sum_fiber_surjective_eq_nsmul {Q R A : Type*} [Group Q] [Group R] [Fintype Q]
    [Fintype R] [AddCommGroup A] (π : Q →* R) (hsurj : Function.Surjective π) {n : ℕ}
    (hcard : Fintype.card Q = n * Fintype.card R) (f : R → A) :
    ∑ q : Q, f (π q) = ∑ r : R, n • f r := by
  classical
  have hker_card : Fintype.card π.ker * Fintype.card R = n * Fintype.card R := by
    have hmul := Subgroup.card_mul_index π.ker
    have hind : π.ker.index = Fintype.card R := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_eq_fintype_card.trans
        (Fintype.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hsurj).toEquiv)
    simp only [Nat.card_eq_fintype_card, hind, hcard] at hmul
    exact hmul
  have hk : Fintype.card π.ker = n := Nat.eq_of_mul_eq_mul_right Fintype.card_pos hker_card
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨q₀, rfl⟩ := hsurj r
  have hfib_card : (Finset.univ.filter fun q : Q ↦ π q = π q₀).card = n := by
    rw [← hk, ← Finset.card_univ]
    refine Finset.card_bij (fun q _ ↦ ⟨q₀⁻¹ * q, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun q₁ _ q₂ _ h ↦ mul_left_cancel (congrArg Subtype.val h)) fun u _ ↦ ?_
    · next _ hq =>
      rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact (Finset.mem_filter.mp hq).2.symm
    · refine ⟨q₀ * u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [map_mul, MonoidHom.mem_ker.mp u.2, mul_one]
      · exact Subtype.ext (inv_mul_cancel_left q₀ u.1)
  rw [Finset.sum_congr rfl fun q hq ↦ congrArg f (Finset.mem_filter.mp hq).2,
    Finset.sum_const, hfib_card]

private lemma descendZ2_eq_zero_of_openNormal
    {F : Type u} [Field F] {n : ℕ}
    (U V : OpenNormalSubgroup (AbsoluteGaloisGroup F))
    (hVU : V.toSubgroup ≤ U.toSubgroup)
    [IsCyclic (AbsoluteGaloisGroup F ⧸ V.toSubgroup)]
    (hcard : Nat.card (AbsoluteGaloisGroup F ⧸ V.toSubgroup) =
      n * Nat.card (AbsoluteGaloisGroup F ⧸ U.toSubgroup))
    (z : Z2 (AbsoluteGaloisGroup F) (SymbolMap.TwistedMuSquare F n))
    (c : Z2 (AbsoluteGaloisGroup F ⧸ U.toSubgroup)
      (FixedPoints.addSubgroup U.toSubgroup (SymbolMap.TwistedMuSquare F n)))
    (hc : ∀ g h : AbsoluteGaloisGroup F,
      (c.val (g, h) : SymbolMap.TwistedMuSquare F n) = z.val (g, h))
    (hrightV : ∀ (g h : AbsoluteGaloisGroup F) (v v' : V.toSubgroup),
      z.val (g * v, h * v') = z.val (g, h))
    (hfixedV : ∀ (v : V.toSubgroup) (g h : AbsoluteGaloisGroup F),
      v • z.val (g, h) = z.val (g, h)) :
    (descendZ2 (N := V.toSubgroup) z hrightV hfixedV :
      H2 (AbsoluteGaloisGroup F ⧸ V.toSubgroup)
        (FixedPoints.addSubgroup V.toSubgroup (SymbolMap.TwistedMuSquare F n))) = 0 := by
  classical
  let _ : Fintype (AbsoluteGaloisGroup F ⧸ V.toSubgroup) := Fintype.ofFinite _
  let _ : Fintype (AbsoluteGaloisGroup F ⧸ U.toSubgroup) := Fintype.ofFinite _
  let cV := descendZ2 (N := V.toSubgroup) z hrightV hfixedV
  obtain ⟨gV, hgV⟩ := IsCyclic.exists_generator (α := AbsoluteGaloisGroup F ⧸ V.toSubgroup)
  let eCyc := explicitH2CyclicEquiv (AbsoluteGaloisGroup F ⧸ V.toSubgroup)
    (FixedPoints.addSubgroup V.toSubgroup (SymbolMap.TwistedMuSquare F n)) gV hgV
  apply eCyc.injective
  rw [eCyc.map_zero, explicitH2CyclicEquiv_mk]
  suffices hsum0 : (∑ q : AbsoluteGaloisGroup F ⧸ V.toSubgroup,
      (cV.val (q, gV) : SymbolMap.TwistedMuSquare F n)) = 0 by
    have hsub0 : (⟨∑ x : AbsoluteGaloisGroup F ⧸ V.toSubgroup, cV.val (x, gV),
        sumCocycle_val gV cV ▸ (sumCocycle gV cV).property⟩ :
        H0 (AbsoluteGaloisGroup F ⧸ V.toSubgroup)
          (FixedPoints.addSubgroup V.toSubgroup (SymbolMap.TwistedMuSquare F n))) = 0 := by
      refine Subtype.ext (Subtype.ext ?_)
      simpa only [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] using hsum0
    rw [hsub0]
    rfl
  let π : (AbsoluteGaloisGroup F ⧸ V.toSubgroup) →* (AbsoluteGaloisGroup F ⧸ U.toSubgroup) :=
    QuotientGroup.map V.toSubgroup U.toSubgroup (MonoidHom.id _) hVU
  have hπ_surj : Function.Surjective π := by
    intro qU
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective qU
    exact ⟨(g : AbsoluteGaloisGroup F ⧸ V.toSubgroup), rfl⟩
  have hcard' : Fintype.card (AbsoluteGaloisGroup F ⧸ V.toSubgroup) =
      n * Fintype.card (AbsoluteGaloisGroup F ⧸ U.toSubgroup) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hcV_eq : ∀ q₁ q₂ : AbsoluteGaloisGroup F ⧸ V.toSubgroup,
      (cV.val (q₁, q₂) : SymbolMap.TwistedMuSquare F n) =
        (c.val (π q₁, π q₂) : SymbolMap.TwistedMuSquare F n) := by
    intro q₁ q₂
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    exact (coe_descendZ2_apply_mk z hrightV hfixedV g₁ g₂).trans (hc g₁ g₂).symm
  simp_rw [hcV_eq _ gV]
  rw [sum_fiber_surjective_eq_nsmul π hπ_surj hcard'
    (fun r ↦ (c.val (r, π gV) : SymbolMap.TwistedMuSquare F n))]
  exact Finset.sum_eq_zero fun r _ ↦ SymbolMap.nsmul_eq_zero F n _

/-- **Degree-$2$ Vanishing of $\mu_n^{\otimes 2}$ over Finite Fields**: for every finite field $F$
and every positive integer $n$, $H^2(G_F, \mu_n^{\otimes 2})$ is a subsingleton. Every continuous
$2$-cocycle descends to a finite quotient $G_F / U$ and inflates along a degree-$n$ Frobenius
refinement $G_F / V \twoheadrightarrow G_F / U$ whose cyclic $H^2$ invariant multiplies fiberwise
by $n$, annihilating the $n$-torsion module $\mu_n^{\otimes 2}(F)$. -/
theorem subsingleton_h2_twistedMuSquare_of_finite (F : Type u) [Field F] [Finite F]
    (n : ℕ) [NeZero n] :
    Subsingleton (H2 (AbsoluteGaloisGroup F) (SymbolMap.TwistedMuSquare F n)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  apply subsingleton_of_forall_eq 0
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    obtain ⟨U, c, hc⟩ := exists_openNormalSubgroup_descendZ2 z
    let HU : ClosedSubgroup Gal(SeparableClosure F / F) := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
    let E : IntermediateField F (SeparableClosure F) := IntermediateField.fixedField U.toSubgroup
    have hU_fix : E.fixingSubgroup = U.toSubgroup :=
      InfiniteGalois.fixingSubgroup_fixedField HU
    have _ : FiniteDimensional F E := (InfiniteGalois.isOpen_iff_finite E).mp (hU_fix ▸ U.isOpen)
    let _ : Finite E := Finite.of_injective _ (Module.finBasis F E).equivFun.injective
    let _ : Fintype E := Fintype.ofFinite E
    let d : ℕ := Module.finrank F E
    have hd_pos : 0 < d := Module.finrank_pos
    let φ : Gal(SeparableClosure F / F) :=
      FiniteField.frobeniusAlgEquivOfAlgebraic F (SeparableClosure F)
    let r : ℕ := n * d
    have hr_ne : r ≠ 0 := mul_ne_zero (NeZero.ne n) hd_pos.ne'
    let E' : IntermediateField F (SeparableClosure F) :=
      IntermediateField.fixedField (Subgroup.zpowers (φ ^ r))
    have hfin_E' : Module.finrank F E' = r :=
      finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow F (SeparableClosure F) hr_ne
    have _ : FiniteDimensional F E' :=
      FiniteDimensional.of_finrank_pos (hfin_E' ▸ Nat.mul_pos (Nat.pos_of_neZero n) hd_pos)
    have hEE' : E ≤ E' := by
      intro a ha
      rw [IntermediateField.mem_fixedField_zpowers_iff]
      have ha_pow : a ^ (Fintype.card F ^ d) = a := by
        have hE_card : Fintype.card E = Fintype.card F ^ d := Module.card_eq_pow_finrank
        let aE : E := ⟨a, ha⟩
        have haE : aE ^ Fintype.card E = aE := FiniteField.pow_card aE
        exact (SubmonoidClass.coe_pow aE (Fintype.card F ^ d)).symm.trans
          (hE_card ▸ congrArg Subtype.val haE)
      have hφd : (φ ^ d) a = a := by
        rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
        exact ha_pow
      have hiter : ∀ k : ℕ, ((φ ^ d) ^ k) a = a := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hφd]
      have hr_eq : φ ^ r = (φ ^ d) ^ n := by rw [show r = d * n from mul_comm n d, pow_mul]
      rw [hr_eq]
      exact hiter n
    have hV_norm : E'.fixingSubgroup.Normal := by
      refine ⟨fun τ hτ σ ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun a ha ↦ ?_⟩
      have hσ_inv_a : σ⁻¹ a ∈ E' := by
        rw [IntermediateField.mem_fixedField_zpowers_iff] at ha ⊢
        rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at ha ⊢
        dsimp only at ha ⊢
        rw [← map_pow, ha]
      have hfix := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ (σ⁻¹ a) hσ_inv_a
      change σ (τ (σ⁻¹ a)) = a
      rw [hfix]
      exact σ.apply_symm_apply a
    let V : OpenNormalSubgroup (AbsoluteGaloisGroup F) :=
      { toSubgroup := E'.fixingSubgroup
        isOpen' := (InfiniteGalois.isOpen_iff_finite E').mpr inferInstance
        isNormal' := hV_norm }
    have hVU : V.toSubgroup ≤ U.toSubgroup :=
      hU_fix ▸ IntermediateField.fixingSubgroup_antitone hEE'
    have hrightV : ∀ (g h : AbsoluteGaloisGroup F) (v v' : V.toSubgroup),
        z.val (g * v, h * v') = z.val (g, h) := by
      intro g h v v'
      rw [← hc (g * v) (h * v'), ← hc g h,
        QuotientGroup.mk_mul_of_mem g (hVU v.2), QuotientGroup.mk_mul_of_mem h (hVU v'.2)]
    have hfixedV : ∀ (v : V.toSubgroup) (g h : AbsoluteGaloisGroup F),
        v • z.val (g, h) = z.val (g, h) := by
      intro v g h
      change (v : AbsoluteGaloisGroup F) • z.val (g, h) = z.val (g, h)
      rw [← hc g h]
      exact (c.val ((g : AbsoluteGaloisGroup F ⧸ U.toSubgroup),
        (h : AbsoluteGaloisGroup F ⧸ U.toSubgroup))).2 ⟨(v : AbsoluteGaloisGroup F), hVU v.2⟩
    rw [← explicitInfl2_descendZ2 z hrightV hfixedV]
    let HV : ClosedSubgroup Gal(SeparableClosure F / F) := ⟨V.toSubgroup, V.toOpenSubgroup.isClosed⟩
    let FV := IntermediateField.fixedField V.toSubgroup
    have _ : FiniteDimensional F FV :=
      (InfiniteGalois.isOpen_iff_finite FV).mp
        ((InfiniteGalois.fixingSubgroup_fixedField HV).symm ▸ V.isOpen)
    let _ : Finite FV := Finite.of_injective _ (Module.finBasis F FV).equivFun.injective
    let eV : (AbsoluteGaloisGroup F ⧸ V.toSubgroup) ≃* Gal(FV/F) :=
      InfiniteGalois.normalAutEquivQuotient HV
    have _ : IsCyclic (AbsoluteGaloisGroup F ⧸ V.toSubgroup) := eV.isCyclic.mpr inferInstance
    have hcardU : Nat.card (AbsoluteGaloisGroup F ⧸ U.toSubgroup) = d := by
      rw [← Subgroup.index_eq_card, ← hU_fix,
        ← IntermediateField.finrank_eq_fixingSubgroup_index]
    have hcardV : Nat.card (AbsoluteGaloisGroup F ⧸ V.toSubgroup) =
        n * Nat.card (AbsoluteGaloisGroup F ⧸ U.toSubgroup) := by
      rw [hcardU]
      change Nat.card (AbsoluteGaloisGroup F ⧸ V.toSubgroup) = r
      rw [← hfin_E', ← Subgroup.index_eq_card, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    rw [descendZ2_eq_zero_of_openNormal U V hVU hcardV z c hc hrightV hfixedV,
      AddMonoidHom.map_zero]

/-- Variant of `subsingleton_h2_twistedMuSquare_of_finite` deriving `NeZero n` from
`hn : IsUnit (n : F)`. -/
theorem subsingleton_h2_twistedMuSquare_of_isUnit (F : Type u) [Field F] [Finite F]
    (n : ℕ) (hn : IsUnit (n : F)) :
    Subsingleton (H2 (AbsoluteGaloisGroup F) (SymbolMap.TwistedMuSquare F n)) := by
  let _ : NeZero n := ⟨by
    rintro rfl
    exact not_isUnit_zero (by simpa only [Nat.cast_zero] using hn)⟩
  exact subsingleton_h2_twistedMuSquare_of_finite F n

/-- **Bijectivity of Tate's Galois Symbol over Finite Fields**: for every finite field $F$ and
every $n \in \mathbb{N}$ invertible in $F$, both $K_2^{\mathrm{M}}(F) / n$ and
$H^2(G_F, \mu_n^{\otimes 2})$ vanish, so `SymbolMap.tateGaloisSymbol F n hn` is bijective. -/
theorem tateGaloisSymbol_finiteField_bijective (F : Type u) [Field F] [Finite F]
    (n : ℕ) (hn : IsUnit (n : F)) :
    Function.Bijective (SymbolMap.tateGaloisSymbol F n hn) := by
  have _ : Subsingleton (MilnorMod.MilnorK2Mod F n) :=
    MilnorMod.subsingleton_milnorK2Mod_of_fintype F n
  have _ : Subsingleton (H2 (AbsoluteGaloisGroup F) (SymbolMap.TwistedMuSquare F n)) :=
    subsingleton_h2_twistedMuSquare_of_isUnit F n hn
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- **Finite-Field Tate Galois Symbol Equivalence**: canonical additive isomorphism
$K_2^{\mathrm{M}}(F) / n K_2^{\mathrm{M}}(F) \simeq_+ H^2(G_F, \mu_n^{\otimes 2})$ over any finite
field $F$ with $n$ invertible in $F$. -/
@[expose]
def finiteFieldTateGaloisSymbolEquiv (F : Type u) [Field F] [Finite F]
    (n : ℕ) (hn : IsUnit (n : F)) :
    MilnorMod.MilnorK2Mod F n ≃+
      H2 (AbsoluteGaloisGroup F) (SymbolMap.TwistedMuSquare F n) :=
  AddEquiv.ofBijective (SymbolMap.tateGaloisSymbol F n hn)
    (tateGaloisSymbol_finiteField_bijective F n hn)

/-- Coercion of `finiteFieldTateGaloisSymbolEquiv F n hn` equals `SymbolMap.tateGaloisSymbol`. -/
@[simp]
theorem finiteFieldTateGaloisSymbolEquiv_apply (F : Type u) [Field F] [Finite F]
    (n : ℕ) (hn : IsUnit (n : F)) (x : MilnorMod.MilnorK2Mod F n) :
    finiteFieldTateGaloisSymbolEquiv F n hn x = SymbolMap.tateGaloisSymbol F n hn x :=
  rfl

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete finite-field witness over $\mathbb{F}_5$ at $n = 2$:
`finiteFieldTateGaloisSymbolEquiv (ZMod 5) 2` evaluates to $0$ on every class. -/
theorem finiteFieldTateGaloisSymbolEquiv_zmod_five_eq_zero
    (x : MilnorMod.MilnorK2Mod (ZMod 5) 2) :
    finiteFieldTateGaloisSymbolEquiv (ZMod 5) 2
      (by decide : IsUnit ((2 : ℕ) : ZMod 5)) x = 0 := by
  have _ : Subsingleton (H2 (AbsoluteGaloisGroup (ZMod 5))
      (SymbolMap.TwistedMuSquare (ZMod 5) 2)) :=
    subsingleton_h2_twistedMuSquare_of_finite (ZMod 5) 2
  exact Subsingleton.elim _ _

/-- Concrete finite-field inverse witness over $\mathbb{F}_7$ at $n = 3$:
`(finiteFieldTateGaloisSymbolEquiv (ZMod 7) 3 _).symm` evaluates to $0$ on every class. -/
theorem finiteFieldTateGaloisSymbolEquiv_symm_zmod_seven_eq_zero
    (y : H2 (AbsoluteGaloisGroup (ZMod 7)) (SymbolMap.TwistedMuSquare (ZMod 7) 3)) :
    (finiteFieldTateGaloisSymbolEquiv (ZMod 7) 3
      (by decide : IsUnit ((3 : ℕ) : ZMod 7))).symm y = 0 := by
  have _ : Subsingleton (MilnorMod.MilnorK2Mod (ZMod 7) 3) :=
    MilnorMod.subsingleton_milnorK2Mod_of_fintype (ZMod 7) 3
  exact Subsingleton.elim _ _

end LocalAndFiniteField

/-! ### 2. Global Brauer Localization, Tate's Kernel Reduction, and Reciprocity -/

section GlobalLocalizationAndReciprocity

/-- Any integer $n$ invertible in a commutative semiring $K$ remains invertible in every
$K$-algebra $L$. -/
theorem isUnit_natCast_of_algebra (L : Type*) {K : Type*} [CommSemiring K] [CommSemiring L]
    [Algebra K L] {n : ℕ} (hn : IsUnit (n : K)) : IsUnit (n : L) := by
  rw [← map_natCast (algebraMap K L) n]
  exact hn.map (algebraMap K L)

/-- **Base-Change Compatibility of Tate's Galois Symbol**: for any extension of fields $L / K$ and
any primitive $n$-th root of unity $\zeta \in K$, Brauer base change $\mathrm{Br}(K) \to
\mathrm{Br}(L)$ intertwines `SymbolMap.tateGaloisSymbol K n` with `SymbolMap.tateGaloisSymbol L n`
composed with `MilnorMod.milnorK2ModMap (algebraMap K L) n`. -/
theorem brBaseChange_tateGaloisSymbol {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (hnK : IsUnit (n : K)) (hnL : IsUnit (n : L) := isUnit_natCast_of_algebra L hnK)
    (x : MilnorMod.MilnorK2Mod K n) :
    brBaseChange K L
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
        (SymbolMap.tateGaloisSymbol K n hnK x) : Br K) =
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion (algebraMap K L ζ)
        (hζ.map_of_injective (algebraMap K L).injective)
        (SymbolMap.tateGaloisSymbol L n hnL
          (MilnorMod.milnorK2ModMap (algebraMap K L) n x)) : Br L) := by
  let hζL := hζ.map_of_injective (algebraMap K L).injective
  let lhs : MilnorMod.MilnorK2Mod K n →+ Br L :=
    (brBaseChange K L).comp
      ((AddSubgroup.torsionBy (Br K) (n : ℤ)).subtype.comp
        ((SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ).toAddMonoidHom.comp
          (SymbolMap.tateGaloisSymbol K n hnK)))
  let rhs : MilnorMod.MilnorK2Mod K n →+ Br L :=
    (AddSubgroup.torsionBy (Br L) (n : ℤ)).subtype.comp
      ((SymbolMap.h2TwistedMuTrivialEquivBrTorsion (algebraMap K L ζ) hζL).toAddMonoidHom.comp
        ((SymbolMap.tateGaloisSymbol L n hnL).comp
          (MilnorMod.milnorK2ModMap (algebraMap K L) n)))
  suffices h : lhs = rhs from DFunLike.congr_fun h x
  refine MilnorMod.milnorK2Mod_hom_ext fun a b ↦ ?_
  change brBaseChange K L
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
        (SymbolMap.tateGaloisSymbol K n hnK (MilnorMod.modSymbol K n a b)) : Br K) =
    (SymbolMap.h2TwistedMuTrivialEquivBrTorsion (algebraMap K L ζ) hζL
      (SymbolMap.tateGaloisSymbol L n hnL
        (MilnorMod.milnorK2ModMap (algebraMap K L) n (MilnorMod.modSymbol K n a b))) : Br L)
  rw [MilnorMod.milnorK2ModMap_modSymbol, tateGaloisSymbol_modSymbol, tateGaloisSymbol_modSymbol,
    SymbolMap.h2TwistedMuTrivialEquivBrTorsion_tateGaloisSymbolHom_symbol,
    SymbolMap.h2TwistedMuTrivialEquivBrTorsion_tateGaloisSymbolHom_symbol,
    brBaseChange_kummerBrauerClass]
  rfl

/-- **Global-to-Local Commutativity at Finite Places**: for a number field $K$ containing $\zeta_n$
and any height-one prime $v$ of $\mathcal{O}_K$, the $v$-component of `brLocalization K` on
`tateGaloisSymbol K n hn x` equals the local Galois symbol of `milnorK2ModMap` in $K_v$. -/
theorem brLocalization_fst_tateGaloisSymbol (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K))
    (v : HeightOneSpectrum (𝓞 K)) (hn_v : IsUnit (n : v.adicCompletion K))
    (x : MilnorMod.MilnorK2Mod K n) :
    (brLocalization K
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
        (SymbolMap.tateGaloisSymbol K n hn x) : Br K)).1 v =
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion (algebraMap K (v.adicCompletion K) ζ)
        (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective)
        (SymbolMap.tateGaloisSymbol (v.adicCompletion K) n hn_v
          (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x)) :
        Br (v.adicCompletion K)) := by
  rw [brLocalization_fst_apply]
  exact brBaseChange_tateGaloisSymbol ζ hζ hn hn_v x

/-- **Global-to-Local Commutativity at Infinite Places**: for a number field $K$ containing
$\zeta_n$ and any infinite place $w$ of $K$, the $w$-component of `brLocalization K` on
`tateGaloisSymbol K n hn x` equals the local Galois symbol of `milnorK2ModMap` in $K_w$. -/
theorem brLocalization_snd_tateGaloisSymbol (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K))
    (w : InfinitePlace K) (hn_w : IsUnit (n : w.Completion))
    (x : MilnorMod.MilnorK2Mod K n) :
    (brLocalization K
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
        (SymbolMap.tateGaloisSymbol K n hn x) : Br K)).2 w =
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion (algebraMap K w.Completion ζ)
        (hζ.map_of_injective (algebraMap K w.Completion).injective)
        (SymbolMap.tateGaloisSymbol w.Completion n hn_w
          (MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x)) : Br w.Completion) := by
  rw [brLocalization_snd_apply]
  exact brBaseChange_tateGaloisSymbol ζ hζ hn hn_w x

private theorem tateGaloisSymbol_places_zero_of_global_zero (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K))
    (hn_v : ∀ v : HeightOneSpectrum (𝓞 K), IsUnit (n : v.adicCompletion K))
    (hn_w : ∀ w : InfinitePlace K, IsUnit (n : w.Completion))
    {x : MilnorMod.MilnorK2Mod K n}
    (hx0 : SymbolMap.tateGaloisSymbol K n hn x = 0) :
    (∀ v : HeightOneSpectrum (𝓞 K),
      SymbolMap.tateGaloisSymbol (v.adicCompletion K) n (hn_v v)
        (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x) = 0) ∧
    ∀ w : InfinitePlace K,
      SymbolMap.tateGaloisSymbol w.Completion n (hn_w w)
        (MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x) = 0 := by
  let eqK := SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
  have hbr0 : brLocalization K (eqK (SymbolMap.tateGaloisSymbol K n hn x) : Br K) = 0 := by
    rw [hx0, eqK.map_zero, ZeroMemClass.coe_zero, map_zero]
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · let eqv := SymbolMap.h2TwistedMuTrivialEquivBrTorsion
      (algebraMap K (v.adicCompletion K) ζ)
      (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective)
    have hfst0 : (brLocalization K (eqK (SymbolMap.tateGaloisSymbol K n hn x) : Br K)).1 v = 0 :=
      (congrArg (fun p ↦ p.1 v) hbr0).trans (DFinsupp.zero_apply (i := v))
    have hloc := brLocalization_fst_tateGaloisSymbol K ζ hζ hn v (hn_v v) x
    exact eqv.injective (Subtype.ext
      ((hloc.symm.trans hfst0).trans (congrArg Subtype.val eqv.map_zero.symm)))
  · let eqw := SymbolMap.h2TwistedMuTrivialEquivBrTorsion
      (algebraMap K w.Completion ζ)
      (hζ.map_of_injective (algebraMap K w.Completion).injective)
    have hsnd0 : (brLocalization K (eqK (SymbolMap.tateGaloisSymbol K n hn x) : Br K)).2 w = 0 :=
      congrArg (fun p ↦ p.2 w) hbr0
    have hloc := brLocalization_snd_tateGaloisSymbol K ζ hζ hn w (hn_w w) x
    exact eqw.injective (Subtype.ext
      ((hloc.symm.trans hsnd0).trans (congrArg Subtype.val eqw.map_zero.symm)))

/-- **Tate's Local-Global Kernel Reduction** (Tate 1976, §3 & §6): over a number field $K$
containing a primitive $n$-th root of unity $\zeta$, a class $x \in K_2^{\mathrm{M}}(K) / n$ maps
to $0$ under `SymbolMap.tateGaloisSymbol K n hn` if and only if its localizations vanish under the
local Galois symbols at all finite places $v$ and all infinite places $w$. -/
theorem tateGaloisSymbol_eq_zero_iff_forall_places (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K))
    (hn_v : ∀ v : HeightOneSpectrum (𝓞 K), IsUnit (n : v.adicCompletion K))
    (hn_w : ∀ w : InfinitePlace K, IsUnit (n : w.Completion))
    (x : MilnorMod.MilnorK2Mod K n) :
    SymbolMap.tateGaloisSymbol K n hn x = 0 ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
        SymbolMap.tateGaloisSymbol (v.adicCompletion K) n (hn_v v)
          (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x) = 0) ∧
      ∀ w : InfinitePlace K,
        SymbolMap.tateGaloisSymbol w.Completion n (hn_w w)
          (MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x) = 0 := by
  refine ⟨tateGaloisSymbol_places_zero_of_global_zero K hζ hn hn_v hn_w, ?_⟩
  rintro ⟨hv, hw⟩
  let eqK := SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
  refine eqK.injective (Subtype.ext (brLocalization_injective K ?_))
  rw [eqK.map_zero, ZeroMemClass.coe_zero, AddMonoidHom.map_zero]
  refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
  · let eqv := SymbolMap.h2TwistedMuTrivialEquivBrTorsion
      (algebraMap K (v.adicCompletion K) ζ)
      (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective)
    have hloc := brLocalization_fst_tateGaloisSymbol K ζ hζ hn v (hn_v v) x
    have hrhs0 : (eqv (SymbolMap.tateGaloisSymbol (v.adicCompletion K) n (hn_v v)
        (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x)) :
        Br (v.adicCompletion K)) = 0 :=
      (congrArg (fun z ↦ (eqv z : Br (v.adicCompletion K))) (hv v)).trans
        (congrArg Subtype.val eqv.map_zero)
    exact (hloc.trans hrhs0).trans (by rw [Prod.fst_zero, DFinsupp.zero_apply])
  · let eqw := SymbolMap.h2TwistedMuTrivialEquivBrTorsion
      (algebraMap K w.Completion ζ)
      (hζ.map_of_injective (algebraMap K w.Completion).injective)
    have hloc := brLocalization_snd_tateGaloisSymbol K ζ hζ hn w (hn_w w) x
    have hrhs0 : (eqw (SymbolMap.tateGaloisSymbol w.Completion n (hn_w w)
        (MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x)) : Br w.Completion) = 0 :=
      (congrArg (fun z ↦ (eqw z : Br w.Completion)) (hw w)).trans
        (congrArg Subtype.val eqw.map_zero)
    exact hloc.trans hrhs0

/-- Kernel-membership formulation of `tateGaloisSymbol_eq_zero_iff_forall_places`. -/
theorem mem_ker_tateGaloisSymbol_iff_forall_places (K : Type) [Field K] [NumberField K]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K))
    (hn_v : ∀ v : HeightOneSpectrum (𝓞 K), IsUnit (n : v.adicCompletion K))
    (hn_w : ∀ w : InfinitePlace K, IsUnit (n : w.Completion))
    (x : MilnorMod.MilnorK2Mod K n) :
    x ∈ (SymbolMap.tateGaloisSymbol K n hn).ker ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
        SymbolMap.tateGaloisSymbol (v.adicCompletion K) n (hn_v v)
          (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x) = 0) ∧
      ∀ w : InfinitePlace K,
        SymbolMap.tateGaloisSymbol w.Completion n (hn_w w)
          (MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x) = 0 :=
  tateGaloisSymbol_eq_zero_iff_forall_places K hζ hn hn_v hn_w x

/-- **Unconditional Quadratic Local-Global Kernel Reduction**: for every number field $K$ (with no
root-of-unity assumption), $\ker(h_{K, 2})$ consists precisely of classes in
$K_2^{\mathrm{M}}(K) / 2$ vanishing under $h_{K_v, 2}$ at all finite and infinite places. -/
theorem tateGaloisSymbol_two_eq_zero_iff_forall_places (K : Type) [Field K] [NumberField K]
    (hn : IsUnit ((2 : ℕ) : K))
    (hn_v : ∀ v : HeightOneSpectrum (𝓞 K), IsUnit ((2 : ℕ) : v.adicCompletion K))
    (hn_w : ∀ w : InfinitePlace K, IsUnit ((2 : ℕ) : w.Completion))
    (x : MilnorMod.MilnorK2Mod K 2) :
    SymbolMap.tateGaloisSymbol K 2 hn x = 0 ↔
      (∀ v : HeightOneSpectrum (𝓞 K),
        SymbolMap.tateGaloisSymbol (v.adicCompletion K) 2 (hn_v v)
          (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) 2 x) = 0) ∧
      ∀ w : InfinitePlace K,
        SymbolMap.tateGaloisSymbol w.Completion 2 (hn_w w)
          (MilnorMod.milnorK2ModMap (algebraMap K w.Completion) 2 x) = 0 :=
  tateGaloisSymbol_eq_zero_iff_forall_places K (IsPrimitiveRoot.neg_one (R := K) 0 (by decide))
    hn hn_v hn_w x

/-- For odd $n$, archimedean localizations of $h_{K, n}(x)$ vanish automatically, so
$h_{K, n}(x) = 0$ holds if and only if all finite-place localizations vanish. -/
theorem tateGaloisSymbol_eq_zero_iff_forall_finitePlaces_of_odd
    (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n] (hodd : Odd n)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : K))
    (hn_v : ∀ v : HeightOneSpectrum (𝓞 K), IsUnit (n : v.adicCompletion K))
    (x : MilnorMod.MilnorK2Mod K n) :
    SymbolMap.tateGaloisSymbol K n hn x = 0 ↔
      ∀ v : HeightOneSpectrum (𝓞 K),
        SymbolMap.tateGaloisSymbol (v.adicCompletion K) n (hn_v v)
          (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x) = 0 := by
  let hn_w : ∀ w : InfinitePlace K, IsUnit (n : w.Completion) :=
    fun w ↦ isUnit_natCast_of_algebra w.Completion hn
  rw [tateGaloisSymbol_eq_zero_iff_forall_places K hζ hn hn_v hn_w x]
  refine ⟨And.left, fun hf ↦ ⟨hf, fun w ↦ ?_⟩⟩
  let hζw := hζ.map_of_injective (algebraMap K w.Completion).injective
  let eqBr := SymbolMap.h2TwistedMuTrivialEquivBrTorsion (algebraMap K w.Completion ζ) hζw
  have hloc := brLocalization_snd_tateGaloisSymbol K ζ hζ hn w (hn_w w) x
  have hsnd0 : (brLocalization K
      (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
        (SymbolMap.tateGaloisSymbol K n hn x) : Br K)).2 w = 0 := by
    rw [brLocalization_snd_apply, ← infiniteInvAt_eq_zero_iff,
      ← h2MuToBr_h2TwistedMuTrivialEquivMuNRep]
    exact BrauerGlobal.infiniteH2InvAt_eq_zero_of_odd K hodd w _
  exact eqBr.injective (Subtype.ext
    ((hloc.symm.trans hsnd0).trans (congrArg Subtype.val eqBr.map_zero.symm)))

/-- **Unconditional Archimedean Completion Bijectivity at $n = 2$**: for every number field $K$ and
every infinite place $w$ of $K$ (real or complex), the local quadratic Galois symbol
$h_{K_w, 2} : K_2^{\mathrm{M}}(K_w) / 2 \to H^2(G_{K_w}, \mu_2^{\otimes 2})$ is bijective. -/
theorem tateGaloisSymbol_infiniteCompletion_two_bijective
    (K : Type) [Field K] [NumberField K] (w : InfinitePlace K)
    (hn : IsUnit ((2 : ℕ) : w.Completion)) :
    Function.Bijective (SymbolMap.tateGaloisSymbol w.Completion 2 hn) := by
  rcases w.isReal_or_isComplex with hw | hw
  · exact RationalBijection.tateGaloisSymbol_bijective_of_ringEquiv_real
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw) hn
  · exact RationalBijection.tateGaloisSymbol_bijective_of_ringEquiv_complex
      (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
      ((IsPrimitiveRoot.neg_one (R := K) 0 (by decide)).map_of_injective
        (algebraMap K w.Completion).injective) hn

/-- Global-to-local Milnor $K_2$ localization homomorphism sending $x \in K_2^{\mathrm{M}}(K) / n$
to its family of finite-place and infinite-place completion images. -/
@[expose]
def milnorLocalMap (K : Type) [Field K] [NumberField K] (n : ℕ) :
    MilnorMod.MilnorK2Mod K n →+
      (∀ v : HeightOneSpectrum (𝓞 K), MilnorMod.MilnorK2Mod (v.adicCompletion K) n) ×
        (∀ w : InfinitePlace K, MilnorMod.MilnorK2Mod w.Completion n) where
  toFun x :=
    (fun v ↦ MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x,
      fun w ↦ MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x)
  map_zero' := Prod.ext
    (funext fun _ ↦ AddMonoidHom.map_zero _)
    (funext fun _ ↦ AddMonoidHom.map_zero _)
  map_add' x y := Prod.ext
    (funext fun _ ↦ AddMonoidHom.map_add _ x y)
    (funext fun _ ↦ AddMonoidHom.map_add _ x y)

/-- Finite-place projection of `milnorLocalMap K n`. -/
theorem milnorLocalMap_fst_apply (K : Type) [Field K] [NumberField K] (n : ℕ)
    (x : MilnorMod.MilnorK2Mod K n) (v : HeightOneSpectrum (𝓞 K)) :
    (milnorLocalMap K n x).1 v =
      MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x := rfl

/-- Infinite-place projection of `milnorLocalMap K n`. -/
theorem milnorLocalMap_snd_apply (K : Type) [Field K] [NumberField K] (n : ℕ)
    (x : MilnorMod.MilnorK2Mod K n) (w : InfinitePlace K) :
    (milnorLocalMap K n x).2 w =
      MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x := rfl

/-- Zero evaluation witness for `milnorLocalMap`. -/
theorem milnorLocalMap_zero (K : Type) [Field K] [NumberField K] (n : ℕ) :
    milnorLocalMap K n 0 = 0 := AddMonoidHom.map_zero _

/-- **Unconditional Local-to-Global Milnor Kernel Containment**: for every number field $K$
containing a primitive $n$-th root of unity $\zeta$, any class in $K_2^{\mathrm{M}}(K) / n$
vanishing under `milnorLocalMap K n` across all finite and infinite completions lies in
$\ker(h_{K, n})$, proved unconditionally via Albert--Brauer--Hasse--Noether reciprocity. -/
theorem ker_milnorLocalMap_le_ker_tateGaloisSymbol
    (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : IsUnit (n : K)) :
    (milnorLocalMap K n).ker ≤ (SymbolMap.tateGaloisSymbol K n hn).ker := by
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx ⊢
  rw [tateGaloisSymbol_eq_zero_iff_forall_places K hζ hn
    (fun v ↦ isUnit_natCast_of_algebra (v.adicCompletion K) hn)
    (fun w ↦ isUnit_natCast_of_algebra w.Completion hn) x]
  refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
  · have hv : MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x = 0 := by
      rw [← milnorLocalMap_fst_apply K n x v, hx]
      rfl
    rw [hv, map_zero]
  · have hw : MilnorMod.milnorK2ModMap (algebraMap K w.Completion) n x = 0 := by
      rw [← milnorLocalMap_snd_apply K n x w, hx]
      rfl
    rw [hw, map_zero]

/-- **Unconditional Local Determination of Tate's Global Galois Symbol**: over any number field $K$
containing a primitive $n$-th root of unity $\zeta$, `SymbolMap.tateGaloisSymbol K n hn` is
uniquely determined on $x \in K_2^{\mathrm{M}}(K) / n$ by `milnorLocalMap K n x`. -/
theorem tateGaloisSymbol_eq_of_milnorLocalMap_eq
    (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hn : IsUnit (n : K)) {x₁ x₂ : MilnorMod.MilnorK2Mod K n}
    (h : milnorLocalMap K n x₁ = milnorLocalMap K n x₂) :
    SymbolMap.tateGaloisSymbol K n hn x₁ = SymbolMap.tateGaloisSymbol K n hn x₂ := by
  rw [← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker]
  refine ker_milnorLocalMap_le_ker_tateGaloisSymbol K hζ hn ?_
  rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]

/-- **Unconditional Quadratic Milnor Kernel Containment**: for every number field $K$ (with no
root-of-unity assumption), `(milnorLocalMap K 2).ker ≤ (SymbolMap.tateGaloisSymbol K 2 hn).ker`. -/
theorem ker_milnorLocalMap_two_le_ker_tateGaloisSymbol
    (K : Type) [Field K] [NumberField K] (hn : IsUnit ((2 : ℕ) : K)) :
    (milnorLocalMap K 2).ker ≤ (SymbolMap.tateGaloisSymbol K 2 hn).ker :=
  ker_milnorLocalMap_le_ker_tateGaloisSymbol K
    (IsPrimitiveRoot.neg_one (R := K) 0 (by decide)) hn

/-- Finite-place Brauer invariant homomorphism $K_2^{\mathrm{M}}(K) / n \to \mathbb{Q}/\mathbb{Z}$
of `SymbolMap.tateGaloisSymbol K n` normalized by a primitive $n$-th root of unity $\zeta \in K$. -/
@[expose]
def finiteSymbolInvAt {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (v : HeightOneSpectrum (𝓞 K)) :
    MilnorMod.MilnorK2Mod K n →+ AddCircle (1 : ℚ) :=
  (BrauerGlobal.finiteH2InvAt K n v).comp
    ((h2TwistedMuTrivialEquivMuNRep ζ hζ).toAddMonoidHom.comp
      (SymbolMap.tateGaloisSymbol K n hζ.neZero'.out.isUnit))

/-- Infinite-place Brauer invariant homomorphism $K_2^{\mathrm{M}}(K) / n \to
\mathbb{Q}/\mathbb{Z}$ of `SymbolMap.tateGaloisSymbol K n` normalized by $\zeta \in K$. -/
@[expose]
def infiniteSymbolInvAt {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (w : InfinitePlace K) :
    MilnorMod.MilnorK2Mod K n →+ AddCircle (1 : ℚ) :=
  (BrauerGlobal.infiniteH2InvAt K n w).comp
    ((h2TwistedMuTrivialEquivMuNRep ζ hζ).toAddMonoidHom.comp
      (SymbolMap.tateGaloisSymbol K n hζ.neZero'.out.isUnit))

/-- Explicit evaluation of `finiteSymbolInvAt` via `finiteInvAt` and
`h2TwistedMuTrivialEquivBrTorsion`. -/
theorem finiteSymbolInvAt_apply {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (v : HeightOneSpectrum (𝓞 K))
    (x : MilnorMod.MilnorK2Mod K n) :
    finiteSymbolInvAt ζ hζ v x =
      finiteInvAt K v
        (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
          (SymbolMap.tateGaloisSymbol K n hζ.neZero'.out.isUnit x) : Br K) := by
  change BrauerGlobal.finiteH2InvAt K n v (h2TwistedMuTrivialEquivMuNRep ζ hζ _) = _
  rw [BrauerGlobal.finiteH2InvAt_apply, h2MuToBr_h2TwistedMuTrivialEquivMuNRep]

/-- Explicit evaluation of `infiniteSymbolInvAt` via `infiniteInvAt` and
`h2TwistedMuTrivialEquivBrTorsion`. -/
theorem infiniteSymbolInvAt_apply {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (w : InfinitePlace K) (x : MilnorMod.MilnorK2Mod K n) :
    infiniteSymbolInvAt ζ hζ w x =
      infiniteInvAt K w
        (SymbolMap.h2TwistedMuTrivialEquivBrTorsion ζ hζ
          (SymbolMap.tateGaloisSymbol K n hζ.neZero'.out.isUnit x) : Br K) := by
  change BrauerGlobal.infiniteH2InvAt K n w (h2TwistedMuTrivialEquivMuNRep ζ hζ _) = _
  rw [BrauerGlobal.infiniteH2InvAt_apply, h2MuToBr_h2TwistedMuTrivialEquivMuNRep]

/-- Zero evaluation witness for `finiteSymbolInvAt`. -/
theorem finiteSymbolInvAt_zero {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (v : HeightOneSpectrum (𝓞 K)) :
    finiteSymbolInvAt ζ hζ v 0 = 0 := AddMonoidHom.map_zero _

/-- Zero evaluation witness for `infiniteSymbolInvAt`. -/
theorem infiniteSymbolInvAt_zero {K : Type} [Field K] {n : ℕ} [NeZero n]
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (w : InfinitePlace K) :
    infiniteSymbolInvAt ζ hζ w 0 = 0 := AddMonoidHom.map_zero _

/-- Concrete nonvanishing witness for `finiteSymbolInvAt` at the ternary prime $(3)$ of
$\mathbb{Q}$ on $\{-1, 3\}_2$. -/
theorem finiteSymbolInvAt_rat_two_three_ne_zero :
    finiteSymbolInvAt (-1 : ℚ) (IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide))
      BrauerGlobal.ratPrimeThree
      (MilnorMod.modSymbol ℚ 2 (-1) (Units.mk0 (3 : ℚ) (by norm_num))) ≠ 0 := by
  let hζ := IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)
  rw [finiteSymbolInvAt_apply]
  have heq : (SymbolMap.h2TwistedMuTrivialEquivBrTorsion (-1 : ℚ) hζ
      (SymbolMap.tateGaloisSymbol ℚ 2 hζ.neZero'.out.isUnit
        (MilnorMod.modSymbol ℚ 2 (-1) (Units.mk0 (3 : ℚ) (by norm_num)))) : Br ℚ) =
      (SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ (by simp)
        (SymbolMap.tateGaloisSymbol ℚ 2 hζ.neZero'.out.isUnit
          (MilnorMod.modSymbol ℚ 2 (-1) (Units.mk0 (3 : ℚ) (by norm_num)))) : Br ℚ) :=
    rfl
  rw [heq, ← RationalBijection.oddRatPlaceEquiv_symm_three,
    ← RationalBijection.toRatAddCircle_ratH2TwistedMuTwoCoordEquiv_snd,
    RationalBijection.ratH2CoordEquiv_modSymbol_snd,
    RationalBijection.oddRatPlaceEquiv_symm_three,
    RationalBijection.finiteHilbertInvariantAt_oddPrime_neg_one_three, Ne,
    ZMod.toRatAddCircle_eq_zero]
  exact one_ne_zero

/-- Concrete nonvanishing witness for `infiniteSymbolInvAt` at `Rat.infinitePlace` on
$\{-1, -1\}_2$. -/
theorem infiniteSymbolInvAt_rat_neg_one_ne_zero :
    infiniteSymbolInvAt (-1 : ℚ) (IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide))
      Rat.infinitePlace (MilnorMod.modSymbol ℚ 2 (-1) (-1)) ≠ 0 := by
  let hζ := IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)
  rw [infiniteSymbolInvAt_apply]
  have heq : (SymbolMap.h2TwistedMuTrivialEquivBrTorsion (-1 : ℚ) hζ
      (SymbolMap.tateGaloisSymbol ℚ 2 hζ.neZero'.out.isUnit
        (MilnorMod.modSymbol ℚ 2 (-1) (-1))) : Br ℚ) =
      (SymbolMap.h2TwistedMuTwoEquivBrTorsion ℚ (by simp)
        (SymbolMap.tateGaloisSymbol ℚ 2 hζ.neZero'.out.isUnit
          (MilnorMod.modSymbol ℚ 2 (-1) (-1))) : Br ℚ) :=
    rfl
  rw [heq, ← RationalBijection.toRatAddCircle_ratH2TwistedMuTwoCoordEquiv_fst,
    RationalBijection.ratH2CoordEquiv_neg_one_neg_one, Ne,
    ZMod.toRatAddCircle_eq_zero]
  exact one_ne_zero

/-- Finite support of the local invariants of `SymbolMap.tateGaloisSymbol K n` across all finite
places of $K$. -/
theorem hasFiniteSupport_finiteSymbolInvAt {K : Type} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) (x : MilnorMod.MilnorK2Mod K n) :
    (fun v : HeightOneSpectrum (𝓞 K) ↦ finiteSymbolInvAt ζ hζ v x).HasFiniteSupport :=
  BrauerGlobal.hasFiniteSupport_finiteH2InvAt K n
    (h2TwistedMuTrivialEquivMuNRep ζ hζ
      (SymbolMap.tateGaloisSymbol K n hζ.neZero'.out.isUnit x))

/-- **Global Galois Symbol Reciprocity Law**: over any number field $K$ containing $\zeta_n$ and
any finite set $S$ of finite places outside which `finiteSymbolInvAt` vanishes, the local
invariants of $h_{K, n}(x)$ sum to $0$ in $\mathbb{Q}/\mathbb{Z}$. -/
theorem sum_localInv_tateGaloisSymbol_eq_zero {K : Type} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) (x : MilnorMod.MilnorK2Mod K n)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v ∉ S, finiteSymbolInvAt ζ hζ v x = 0) :
    ∑ v ∈ S, finiteSymbolInvAt ζ hζ v x + ∑ w, infiniteSymbolInvAt ζ hζ w x = 0 :=
  BrauerGlobal.sum_finiteH2InvAt_add_sum_infiniteH2InvAt_eq_zero K n
    (h2TwistedMuTrivialEquivMuNRep ζ hζ
      (SymbolMap.tateGaloisSymbol K n hζ.neZero'.out.isUnit x)) hS

/-- If $h_{K, n}(x)$ has trivial archimedean invariants and vanishes away from a single finite
place $v_0$, then both its local invariant at $v_0$ and the global class $h_{K, n}(x)$ vanish. -/
theorem finiteSymbolInvAt_eq_zero_of_forall_ne {K : Type} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n) {x : MilnorMod.MilnorK2Mod K n}
    (v₀ : HeightOneSpectrum (𝓞 K))
    (hf : ∀ v ≠ v₀, finiteSymbolInvAt ζ hζ v x = 0)
    (hg : ∀ w, infiniteSymbolInvAt ζ hζ w x = 0) :
    finiteSymbolInvAt ζ hζ v₀ x = 0 ∧
      SymbolMap.tateGaloisSymbol K n hζ.neZero'.out.isUnit x = 0 := by
  obtain ⟨hv₀, hy0⟩ :=
    BrauerGlobal.finiteH2InvAt_eq_zero_of_forall_ne K n v₀ hf hg
  exact ⟨hv₀, (h2TwistedMuTrivialEquivMuNRep ζ hζ).map_eq_zero_iff.mp hy0⟩

/-- **Moore--Brauer Reciprocity Obstruction on Tate's Galois Symbol**: no nonzero
single-place-ramified family `Finsupp.single v₀ r` in $\bigoplus_v \mathbb{Z}/n\mathbb{Z}$ lies in
the localized finite-place invariant image of `SymbolMap.tateGaloisSymbol` with trivial archimedean
invariants. -/
theorem not_exists_tateGaloisSymbol_single_finitePlace
    {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] (ζ : K) (hζ : IsPrimitiveRoot ζ n)
    (v₀ : HeightOneSpectrum (𝓞 K)) {r : ZMod n} (hr : r ≠ 0) :
    ¬ ∃ x : MilnorMod.MilnorK2Mod K n,
      (∀ v : HeightOneSpectrum (𝓞 K),
        LocalImage.localMilnorInvariantHom
          (algebraMap K (v.adicCompletion K) ζ)
          (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective)
          (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x) =
        Finsupp.single v₀ r v) ∧
      ∀ w : InfinitePlace K, infiniteSymbolInvAt ζ hζ w x = 0 := by
  rintro ⟨x, hloc, hinf⟩
  have hbridge : ∀ v : HeightOneSpectrum (𝓞 K),
      finiteSymbolInvAt ζ hζ v x =
        ZMod.toRatAddCircle n
          (LocalImage.localMilnorInvariantHom
            (algebraMap K (v.adicCompletion K) ζ)
            (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective)
            (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x)) := by
    intro v
    let hζv := hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective
    rw [LocalImage.toRatAddCircle_localMilnorInvariantHom,
      ← h2TwistedMuTrivialEquivMuNRep_tateGaloisSymbol _ hζv hζv.neZero'.out.isUnit,
      h2MuToBr_h2TwistedMuTrivialEquivMuNRep, finiteSymbolInvAt_apply, finiteInvAt_apply,
      ← brLocalization_fst_apply,
      brLocalization_fst_tateGaloisSymbol K ζ hζ hζ.neZero'.out.isUnit v hζv.neZero'.out.isUnit x]
  have hf_ne : ∀ v ≠ v₀, finiteSymbolInvAt ζ hζ v x = 0 := by
    intro v hv
    rw [hbridge v, hloc v, Finsupp.single_eq_of_ne hv, map_zero]
  have hv₀_zero := (finiteSymbolInvAt_eq_zero_of_forall_ne ζ hζ v₀ hf_ne hinf).1
  rw [hbridge v₀, hloc v₀, Finsupp.single_eq_same, ZMod.toRatAddCircle_eq_zero] at hv₀_zero
  exact hr hv₀_zero

/-- For odd $n$, no nonzero single-place-ramified family `Finsupp.single v₀ r` in
$\bigoplus_v \mathbb{Z}/n\mathbb{Z}$ lies in the localized finite-place invariant image of
`SymbolMap.tateGaloisSymbol`, with zero archimedean hypotheses required. -/
theorem not_exists_tateGaloisSymbol_single_finitePlace_of_odd
    {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] (hodd : Odd n)
    (ζ : K) (hζ : IsPrimitiveRoot ζ n) (v₀ : HeightOneSpectrum (𝓞 K)) {r : ZMod n} (hr : r ≠ 0) :
    ¬ ∃ x : MilnorMod.MilnorK2Mod K n,
      ∀ v : HeightOneSpectrum (𝓞 K),
        LocalImage.localMilnorInvariantHom
          (algebraMap K (v.adicCompletion K) ζ)
          (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective)
          (MilnorMod.milnorK2ModMap (algebraMap K (v.adicCompletion K)) n x) =
        Finsupp.single v₀ r v := by
  rintro ⟨x, hloc⟩
  exact not_exists_tateGaloisSymbol_single_finitePlace ζ hζ v₀ hr
    ⟨x, hloc, fun w ↦ BrauerGlobal.infiniteH2InvAt_eq_zero_of_odd K hodd w _⟩

end GlobalLocalizationAndReciprocity

/-! ### 3. Unconditional Global Bijectivity of $h_{\mathbb{Q}, 2}$ (Tate 1976, §1–§2) -/

section RationalGlobalBijectivity

/-- **Unconditional Global Bijectivity of Tate's Galois Symbol $h_{\mathbb{Q}, 2}$** (Tate 1976,
§1--§2): the mod-$2$ Galois symbol
$h_{\mathbb{Q}, 2} : K_2^{\mathrm{M}}(\mathbb{Q}) / 2 K_2^{\mathrm{M}}(\mathbb{Q}) \to
H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$ is bijective. -/
theorem ratTateGaloisSymbolTwo_bijective
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    Function.Bijective (SymbolMap.tateGaloisSymbol ℚ 2 hn) := by
  let Ψ : ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2) →+
      ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2) :=
    RationalBijection.ratH2TwistedMuTwoCoordEquiv.toAddMonoidHom.comp
      ((SymbolMap.tateGaloisSymbol ℚ 2 hn).comp
        RationalIso.ratMilnorK2ModTwoEquiv.symm.toAddMonoidHom)
  have hΨ_inf :
      Ψ ((1 : ZMod 2), (0 : Π₀ _ : RationalIso.OddPrime, ZMod 2)) = (1, 0) := by
    have hsymm : RationalIso.ratMilnorK2ModTwoEquiv.symm (1, 0) =
        MilnorMod.modSymbol ℚ 2 (-1) (-1) := by
      apply RationalIso.ratMilnorK2ModTwoEquiv.injective
      rw [AddEquiv.apply_symm_apply]
      exact RationalIso.ratMilnorK2ModTwoEquiv_neg_one_neg_one.symm
    change RationalBijection.ratH2TwistedMuTwoCoordEquiv
      (SymbolMap.tateGaloisSymbol ℚ 2 hn
        (RationalIso.ratMilnorK2ModTwoEquiv.symm (1, 0))) = (1, 0)
    rw [hsymm]
    exact RationalBijection.ratH2CoordEquiv_neg_one_neg_one hn
  choose eGen hx1 hxp hx_gt hy1 hyp hy_gt using
    RationalBijection.exists_oddPrime_upperTriangular_modSymbol hn
  let xGen : RationalIso.OddPrime → ZMod 2 × (Π₀ _ : RationalIso.OddPrime, ZMod 2) :=
    fun p ↦ RationalIso.ratMilnorK2ModTwoEquiv (eGen p)
  have hΨ_xGen : ∀ p, Ψ (xGen p) =
      RationalBijection.ratH2TwistedMuTwoCoordEquiv
        (SymbolMap.tateGaloisSymbol ℚ 2 hn (eGen p)) := by
    intro p
    change RationalBijection.ratH2TwistedMuTwoCoordEquiv
      (SymbolMap.tateGaloisSymbol ℚ 2 hn
        (RationalIso.ratMilnorK2ModTwoEquiv.symm
          (RationalIso.ratMilnorK2ModTwoEquiv (eGen p)))) = _
    rw [AddEquiv.symm_apply_apply]
  have hΨ_bij : Function.Bijective Ψ :=
    RationalBijection.bijective_of_upperTriangular_generators Ψ hΨ_inf xGen hx1 hxp hx_gt
      (fun p ↦ (hΨ_xGen p).symm ▸ hy1 p)
      (fun p ↦ (hΨ_xGen p).symm ▸ hyp p)
      (fun p q hlt ↦ (hΨ_xGen p).symm ▸ hy_gt p q hlt)
  have h_eq : (SymbolMap.tateGaloisSymbol ℚ 2 hn : _ → _) =
      RationalBijection.ratH2TwistedMuTwoCoordEquiv.symm ∘ Ψ ∘
        RationalIso.ratMilnorK2ModTwoEquiv := by
    funext x
    change _ = RationalBijection.ratH2TwistedMuTwoCoordEquiv.symm
      (RationalBijection.ratH2TwistedMuTwoCoordEquiv
        (SymbolMap.tateGaloisSymbol ℚ 2 hn
          (RationalIso.ratMilnorK2ModTwoEquiv.symm
            (RationalIso.ratMilnorK2ModTwoEquiv x))))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rw [h_eq]
  exact RationalBijection.ratH2TwistedMuTwoCoordEquiv.symm.bijective.comp
    (hΨ_bij.comp RationalIso.ratMilnorK2ModTwoEquiv.bijective)

/-- **Tate's Global Rational Galois Symbol Isomorphism**:
$K_2^{\mathrm{M}}(\mathbb{Q}) / 2 K_2^{\mathrm{M}}(\mathbb{Q}) \simeq_+
H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$. -/
@[expose]
def ratTateGaloisSymbolTwoEquiv :
    MilnorMod.MilnorK2Mod ℚ 2 ≃+
      H2 (AbsoluteGaloisGroup ℚ) (SymbolMap.TwistedMuSquare ℚ 2) :=
  AddEquiv.ofBijective
    (SymbolMap.tateGaloisSymbol ℚ 2 (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit)
    ratTateGaloisSymbolTwo_bijective

/-- Underlying map of `ratTateGaloisSymbolTwoEquiv` equals `SymbolMap.tateGaloisSymbol ℚ 2`. -/
@[simp]
theorem ratTateGaloisSymbolTwoEquiv_apply (x : MilnorMod.MilnorK2Mod ℚ 2) :
    ratTateGaloisSymbolTwoEquiv x =
      SymbolMap.tateGaloisSymbol ℚ 2 (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit x :=
  rfl

/-- Zero evaluation witness for `ratTateGaloisSymbolTwoEquiv`. -/
theorem ratTateGaloisSymbolTwoEquiv_zero :
    ratTateGaloisSymbolTwoEquiv 0 = 0 := ratTateGaloisSymbolTwoEquiv.map_zero

/-- Unconditional injectivity of `milnorLocalMap ℚ 2`. -/
theorem milnorLocalMap_rat_two_injective :
    Function.Injective (milnorLocalMap ℚ 2) := by
  intro x₁ x₂ h
  apply ratTateGaloisSymbolTwoEquiv.injective
  rw [ratTateGaloisSymbolTwoEquiv_apply, ratTateGaloisSymbolTwoEquiv_apply]
  let hζ := IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)
  let hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit
  refine (SymbolMap.h2TwistedMuTrivialEquivBrTorsion (-1 : ℚ) hζ).injective
    (Subtype.ext (brLocalization_injective ℚ ?_))
  have hrat_hom : ∀ {L : Type} [Field L] (φ ψ : ℚ →+* L), φ = ψ := fun φ ψ ↦
    RingHom.ext fun q ↦ by
      simpa only [Rat.cast_id] using (map_ratCast φ q).trans (map_ratCast ψ q).symm
  refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
  · have hv0 := (milnorLocalMap_fst_apply ℚ 2 x₁ v).symm.trans
      ((congrFun (congrArg Prod.fst h) v).trans (milnorLocalMap_fst_apply ℚ 2 x₂ v))
    have hv : ∀ φ : ℚ →+* v.adicCompletion ℚ,
        MilnorMod.milnorK2ModMap φ 2 x₁ = MilnorMod.milnorK2ModMap φ 2 x₂ := fun φ ↦ by
      rw [hrat_hom φ _]
      exact hv0
    refine (brLocalization_fst_tateGaloisSymbol ℚ (-1 : ℚ) hζ hn v
        (isUnit_natCast_of_algebra (v.adicCompletion ℚ) hn) x₁).trans
      (Eq.trans ?_ (brLocalization_fst_tateGaloisSymbol ℚ (-1 : ℚ) hζ hn v
        (isUnit_natCast_of_algebra (v.adicCompletion ℚ) hn) x₂).symm)
    rw [hv]
  · have hw0 := (milnorLocalMap_snd_apply ℚ 2 x₁ w).symm.trans
      ((congrFun (congrArg Prod.snd h) w).trans (milnorLocalMap_snd_apply ℚ 2 x₂ w))
    have hw : ∀ φ : ℚ →+* w.Completion,
        MilnorMod.milnorK2ModMap φ 2 x₁ = MilnorMod.milnorK2ModMap φ 2 x₂ := fun φ ↦ by
      rw [hrat_hom φ _]
      exact hw0
    refine (brLocalization_snd_tateGaloisSymbol ℚ (-1 : ℚ) hζ hn w
        (isUnit_natCast_of_algebra w.Completion hn) x₁).trans
      (Eq.trans ?_ (brLocalization_snd_tateGaloisSymbol ℚ (-1 : ℚ) hζ hn w
        (isUnit_natCast_of_algebra w.Completion hn) x₂).symm)
    rw [hw]

/-- **Unconditional Hasse Local-Global Principle on $K_2^{\mathrm{M}}(\mathbb{Q}) / 2$**: a rational
mod-$2$ Milnor class vanishes globally if and only if its images in
$K_2^{\mathrm{M}}(\mathbb{Q}_v) / 2$ vanish at every finite prime $v$ and at the real place. -/
theorem milnorK2Mod_rat_two_eq_zero_iff_forall_places (x : MilnorMod.MilnorK2Mod ℚ 2) :
    x = 0 ↔
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        MilnorMod.milnorK2ModMap (algebraMap ℚ (v.adicCompletion ℚ)) 2 x = 0) ∧
      ∀ w : InfinitePlace ℚ,
        MilnorMod.milnorK2ModMap (algebraMap ℚ w.Completion) 2 x = 0 := by
  constructor
  · rintro rfl
    exact ⟨fun _ ↦ AddMonoidHom.map_zero _, fun _ ↦ AddMonoidHom.map_zero _⟩
  · rintro ⟨hv, hw⟩
    apply ratTateGaloisSymbolTwoEquiv.injective
    let hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit
    rw [ratTateGaloisSymbolTwoEquiv.map_zero, ratTateGaloisSymbolTwoEquiv_apply,
      tateGaloisSymbol_two_eq_zero_iff_forall_places ℚ hn
        (fun v ↦ isUnit_natCast_of_algebra (v.adicCompletion ℚ) hn)
        (fun w ↦ isUnit_natCast_of_algebra w.Completion hn)]
    have hrat_hom : ∀ {L : Type} [Field L] (φ ψ : ℚ →+* L), φ = ψ := fun φ ψ ↦
      RingHom.ext fun q ↦ by
        simpa only [Rat.cast_id] using (map_ratCast φ q).trans (map_ratCast ψ q).symm
    refine ⟨fun v ↦ ?_, fun w ↦ ?_⟩
    · suffices h0 : ∀ φ : ℚ →+* v.adicCompletion ℚ,
          MilnorMod.milnorK2ModMap φ 2 x = 0 by
        rw [h0 _, AddMonoidHom.map_zero]
      intro φ
      rw [hrat_hom φ (algebraMap ℚ (v.adicCompletion ℚ))]
      exact hv v
    · suffices h0 : ∀ φ : ℚ →+* w.Completion,
          MilnorMod.milnorK2ModMap φ 2 x = 0 by
        rw [h0 _, AddMonoidHom.map_zero]
      intro φ
      rw [hrat_hom φ (algebraMap ℚ w.Completion)]
      exact hw w

/-- **Moore--Tate Global Prescribed-Invariant Realization on $K_2^{\mathrm{M}}(\mathbb{Q}) / 2$**:
every finitely supported family of $2$-torsion invariants at the rational primes and $2$-torsion
archimedean invariant summing to $0$ in $\mathbb{Q}/\mathbb{Z}$ is realized by a unique global
mod-$2$ Milnor class $x \in K_2^{\mathrm{M}}(\mathbb{Q}) / 2$. -/
theorem existsUnique_milnorK2Mod_rat_two_of_sum_eq_zero
    (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
    (f : HeightOneSpectrum (𝓞 ℚ) → AddCircle (1 : ℚ))
    (hS : ∀ v ∉ S, f v = 0)
    (hf2 : ∀ v, 2 • f v = 0)
    (g : InfinitePlace ℚ → AddCircle (1 : ℚ))
    (hg2 : ∀ w, 2 • g w = 0)
    (hsum : ∑ v ∈ S, f v + ∑ w, g w = 0) :
    ∃! x : MilnorMod.MilnorK2Mod ℚ 2,
      (∀ v, finiteSymbolInvAt (-1 : ℚ) (IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)) v x =
          f v) ∧
      ∀ w, infiniteSymbolInvAt (-1 : ℚ) (IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)) w x =
          g w := by
  let hζ := IsPrimitiveRoot.neg_one (R := ℚ) 0 (by decide)
  have hgc : ∀ w : InfinitePlace ℚ, w.IsComplex → g w = 0 := fun w hw ↦ by
    rw [Subsingleton.elim w Rat.infinitePlace] at hw
    exact False.elim ((InfinitePlace.not_isReal_iff_isComplex.mpr hw) Rat.isReal_infinitePlace)
  obtain ⟨y, ⟨hyf, hyg⟩, huniq⟩ :=
    BrauerGlobal.existsUnique_h2MuN_of_sum_eq_zero ℚ 2 S f hS hf2 g hg2
      (fun w _ ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (hg2 w)) hgc hsum
  let eTot : MilnorMod.MilnorK2Mod ℚ 2 ≃+ continuousCohomology 2 (muNRep 2 ℚ) :=
    ratTateGaloisSymbolTwoEquiv.trans (h2TwistedMuTrivialEquivMuNRep (-1 : ℚ) hζ)
  refine ⟨eTot.symm y, ⟨fun v ↦ ?_, fun w ↦ ?_⟩, fun x' ⟨hx'f, hx'g⟩ ↦ ?_⟩
  · change BrauerGlobal.finiteH2InvAt ℚ 2 v (eTot (eTot.symm y)) = f v
    rw [AddEquiv.apply_symm_apply]
    exact hyf v
  · change BrauerGlobal.infiniteH2InvAt ℚ 2 w (eTot (eTot.symm y)) = g w
    rw [AddEquiv.apply_symm_apply]
    exact hyg w
  · apply eTot.injective
    rw [AddEquiv.apply_symm_apply]
    exact huniq (eTot x') ⟨hx'f, hx'g⟩

end RationalGlobalBijectivity

/-! ### 4. Concrete Global Witnesses and Unquotiented Non-Injectivity Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Global nonvanishing witness ramified at $(2)$ and $\infty$:
$h_{\mathbb{Q}, 2}(\{-1, -1\}_2) \neq 0$ in $H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$. -/
theorem tateGaloisSymbol_rat_two_neg_one_neg_one_ne_zero
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    SymbolMap.tateGaloisSymbol ℚ 2 hn (MilnorMod.modSymbol ℚ 2 (-1) (-1)) ≠ 0 := by
  intro h0
  have h1 :=
    congrArg Prod.fst (congrArg RationalBijection.ratH2TwistedMuTwoCoordEquiv h0)
  rw [RationalBijection.ratH2TwistedMuTwoCoordEquiv_zero, Prod.fst_zero,
    RationalBijection.ratH2CoordEquiv_neg_one_neg_one] at h1
  exact one_ne_zero h1

/-- Global nonvanishing witness ramified at $(2)$ and $(3)$:
$h_{\mathbb{Q}, 2}(\{2, 3\}_2) \neq 0$ in $H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$. -/
theorem tateGaloisSymbol_rat_two_two_three_ne_zero
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    SymbolMap.tateGaloisSymbol ℚ 2 hn
      (MilnorMod.modSymbol ℚ 2 (Units.mk0 (2 : ℚ) two_ne_zero)
        (Units.mk0 (3 : ℚ) (by norm_num))) ≠ 0 := by
  let p₃ : RationalIso.OddPrime := ⟨3, Nat.prime_three, by decide⟩
  intro h0
  have h3 := congrArg (fun u ↦ u.2 p₃) (congrArg RationalBijection.ratH2TwistedMuTwoCoordEquiv h0)
  rw [RationalBijection.ratH2TwistedMuTwoCoordEquiv_zero, Prod.snd_zero, DFinsupp.zero_apply,
    RationalBijection.ratH2CoordEquiv_modSymbol_snd] at h3
  have hu2 : Units.mk0 (2 : ℚ) two_ne_zero = Units.mk0 (((2 : ℕ) : ℤ) : ℚ) (by norm_num) :=
    Units.ext (by norm_num)
  have hu3 : Units.mk0 (3 : ℚ) (by norm_num) = Units.mk0 ((3 : ℕ) : ℚ) (by norm_num) :=
    Units.ext (by norm_num)
  rw [hu2, hu3,
    RationalBijection.finiteHilbertInvariantAt_oddPrime_of_not_isSquare p₃
      (by norm_num) (by decide)
      (by
        rintro ⟨c, hc⟩
        revert c hc
        decide)] at h3
  exact one_ne_zero h3

/-- Global nonvanishing witness ramified at $(2)$ and $(3)$ with negative first entry:
$h_{\mathbb{Q}, 2}(\{-1, 3\}_2) \neq 0$ in $H^2(G_{\mathbb{Q}}, \mu_2^{\otimes 2})$. -/
theorem tateGaloisSymbol_rat_two_neg_one_three_ne_zero
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    SymbolMap.tateGaloisSymbol ℚ 2 hn
      (MilnorMod.modSymbol ℚ 2 (-1) (Units.mk0 (3 : ℚ) (by norm_num))) ≠ 0 := by
  let p₃ : RationalIso.OddPrime := ⟨3, Nat.prime_three, by decide⟩
  intro h0
  have h3 := congrArg (fun u ↦ u.2 p₃) (congrArg RationalBijection.ratH2TwistedMuTwoCoordEquiv h0)
  rw [RationalBijection.ratH2TwistedMuTwoCoordEquiv_zero, Prod.snd_zero, DFinsupp.zero_apply,
    RationalBijection.ratH2CoordEquiv_modSymbol_snd,
    RationalBijection.oddRatPlaceEquiv_symm_three,
    RationalBijection.finiteHilbertInvariantAt_oddPrime_neg_one_three] at h3
  exact one_ne_zero h3

/-- Global Steinberg vanishing witness: $h_{\mathbb{Q}, 2}(\{-1, 2\}_2) = 0$ because
$-1 + 2 = 1$ in $\mathbb{Q}$. -/
theorem tateGaloisSymbol_rat_two_neg_one_two_eq_zero
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    SymbolMap.tateGaloisSymbol ℚ 2 hn
      (MilnorMod.modSymbol ℚ 2 (-1) (Units.mk0 (2 : ℚ) two_ne_zero)) = 0 := by
  rw [tateGaloisSymbol_modSymbol, SymbolMap.tateGaloisSymbolHom_symbol]
  exact SymbolMap.kummerCupTwo_eq_zero_of_add_eq_one hn (by norm_num)

/-- Global square-power vanishing witness: $h_{\mathbb{Q}, 2}(\{4, 3\}_2) = 0$ because
$4 = 2^2 \in (\mathbb{Q}^\times)^2$. -/
theorem tateGaloisSymbol_rat_two_four_three_eq_zero
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    SymbolMap.tateGaloisSymbol ℚ 2 hn
      (MilnorMod.modSymbol ℚ 2 (Units.mk0 (4 : ℚ) (by norm_num))
        (Units.mk0 (3 : ℚ) (by norm_num))) = 0 := by
  have hsq : Units.mk0 (4 : ℚ) (by norm_num) = Units.mk0 (2 : ℚ) two_ne_zero ^ 2 :=
    Units.ext (by norm_num)
  rw [hsq, MilnorMod.modSymbol_pow_left, AddMonoidHom.map_zero]

/-- In unquotiented $K_2^{\mathrm{M}}(\mathbb{Q})$, the nonzero element $2 \cdot \{2, 5\}$ lies in
the kernel of `SymbolMap.tateGaloisSymbolHom ℚ 2`. -/
theorem tateGaloisSymbolHom_rat_two_double_two_five_eq_zero
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    SymbolMap.tateGaloisSymbolHom ℚ 2 hn
      ((2 : ℕ) • milnorSymbolTwo ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
        (Units.mk0 (5 : ℚ) (by norm_num))) = 0 := by
  rw [map_nsmul, SymbolMap.nsmul_h2_twistedMuSquare_eq_zero]

/-- **Sharpness of Mod-$2$ Quotienting on $K_2^{\mathrm{M}}(\mathbb{Q})$**: before passing to the
quotient $K_2^{\mathrm{M}}(\mathbb{Q}) / 2 K_2^{\mathrm{M}}(\mathbb{Q})$, the unreduced Galois
symbol `SymbolMap.tateGaloisSymbolHom ℚ 2` is *not* injective because $\{2, 5\}$ has additive
order $4$ in $K_2^{\mathrm{M}}(\mathbb{Q})$, so $2 \cdot \{2, 5\} \neq 0$ maps to $0$. -/
theorem not_injective_tateGaloisSymbolHom_rat_two
    (hn : IsUnit ((2 : ℕ) : ℚ) := (by norm_num : ((2 : ℕ) : ℚ) ≠ 0).isUnit) :
    ¬ Function.Injective (SymbolMap.tateGaloisSymbolHom ℚ 2 hn) := by
  intro hinj
  apply RationalIso.two_smul_milnorSymbolTwo_two_five_ne_zero
  exact hinj ((tateGaloisSymbolHom_rat_two_double_two_five_eq_zero hn).trans
    (AddMonoidHom.map_zero (SymbolMap.tateGaloisSymbolHom ℚ 2 hn)).symm)

end ConcreteWitnessesAndSharpness

end PaperLib.TateGaloisSymbol.SymbolInjectivity
