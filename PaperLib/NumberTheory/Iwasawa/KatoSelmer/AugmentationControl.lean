/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
public import TauCeti.NumberTheory.Padics.Basic
public import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.Finiteness.Cardinality
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Augmentation Coinvariants, Mazur–Greenberg Control, and Rational Selmer Vanishing

Over a complete discrete valuation ring $\mathcal{O}$ with fraction field $K$ and uniformizer
$\varpi$, let $\Lambda = \mathcal{O}\llbracket X \rrbracket$ be the one-variable Iwasawa algebra.
This module formalizes the commutative-algebraic and cohomological control bridge from an
Euler-system characteristic-ideal divisibility in $\Lambda[1/\varpi]$ and nonvanishing at the
augmentation specialization $X = 0$ to the vanishing of the finite-level rational Bloch–Kato
Selmer space, following K. Kato (2004), *Astérisque* 295, §14, Theorem 14.2(3), B. Mazur (1972),
and R. Greenberg (1999):

1. **Augmentation ideal and $\Gamma$-coinvariants**: the augmentation ideal
   $\mathfrak{I}_{\mathcal{O}} = (X) \subset \mathcal{O}\llbracket X \rrbracket$, the ring
   isomorphism $\mathcal{O}\llbracket X \rrbracket / (X) \simeq \mathcal{O}$ induced by
   `PowerSeries.constantCoeff`, the $\mathcal{O}$-module of coinvariants
   $M_{\Gamma} = M / X M$, its finite generation over $\mathcal{O}$, and the canonical isomorphism
   $(\mathcal{O}\llbracket X \rrbracket / (g))_{\Gamma} \simeq \mathcal{O} / (g(0))$.
2. **Unconditional structure-theorem torsion and finiteness of coinvariants**: using the Iwasawa
   structure theorem `TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary` and height-one prime
   avoidance at $(X)$ for pseudo-null kernels, if $M$ is a finitely generated torsion
   $\mathcal{O}\llbracket X \rrbracket$-module with $(F_M)(0) \neq 0$, then $M_{\Gamma}$ is
   uniformly annihilated by a nonzero element of $\mathcal{O}$ (hence $\mathcal{O}$-torsion, finite
   when $\mathcal{O}$ has finite residue field, and vanishing upon $K \otimes_{\mathcal{O}} -$).
3. **Divisibility transfer in $\Lambda[1/\varpi]$**: if $L_p \in \mathcal{O}\llbracket X \rrbracket$
   satisfies $L_p(0) \neq 0$ and $F_M \mid L_p$ (or $(L_p) \subseteq \mathrm{char}_{\Lambda}(M)$)
   in $\mathcal{O}\llbracket X \rrbracket[1/\varpi]$, then $F_M(0) \neq 0$.
4. **Mazur–Greenberg control descent and explicit $p$-adic Euler multiplier**: the Pontryagin/Tate
   rational control embedding `MazurGreenbergControlDatum`, its canonical finite-dimensional and
   integral-restriction constructors, the unconditional deduction $\mathrm{Sel}_V = 0$ under
   $F_{X_{\mathrm{Iw}}}(0) \neq 0$ or $e_p(f, j) L^{\mathrm{alg}}(f, j) \neq 0$, two explicit
   $\mathbb{Z}_p\llbracket X \rrbracket$-realizations (with $\mu = 0, \lambda = 1$ and
   $\mu = 1, \lambda = 1$), and two sharpness obstructions (augmentation order of vanishing $\ge 1$
   and Mazur–Tate–Teitelbaum exceptional $p$-adic zeros).

## Main declarations

* `NumberTheory.Iwasawa.KatoSelmer.augmentationIdeal`,
  `NumberTheory.Iwasawa.KatoSelmer.augmentationQuotientEquiv`,
  `NumberTheory.Iwasawa.KatoSelmer.iwasawaCoinvariants`,
  `NumberTheory.Iwasawa.KatoSelmer.iwasawaCoinvariantsQuotientSpanEquiv`.
* `NumberTheory.Iwasawa.KatoSelmer.isTorsion_coinvariants_of_charPoly_eval_zero_ne_zero`,
  `NumberTheory.Iwasawa.KatoSelmer.finite_coinvariants_of_charPoly_eval_zero_ne_zero`,
  `augmentationControl_fractionRing_tensor_coinvariants_subsingleton`.
* `NumberTheory.Iwasawa.KatoSelmer.charPoly_eval_zero_ne_zero_of_mul_C_pow_eq`,
  `NumberTheory.Iwasawa.KatoSelmer.charPoly_eval_zero_ne_zero_of_dvd_localizationAway`,
  `charPoly_eval_zero_ne_zero_of_span_le_charIdeal_localizationAway`.
* `NumberTheory.Iwasawa.KatoSelmer.MazurGreenbergControlEmbedding`,
  `NumberTheory.Iwasawa.KatoSelmer.MazurGreenbergControlDatum`,
  `NumberTheory.Iwasawa.KatoSelmer.blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero`,
  `NumberTheory.Iwasawa.KatoSelmer.exceptionalEulerFactor`,
  `NumberTheory.Iwasawa.KatoSelmer.blochKatoSelmer_subsingleton_of_lAlg_ne_zero`.
* `NumberTheory.Iwasawa.KatoSelmer.augmentationControl_linear_witness`,
  `NumberTheory.Iwasawa.KatoSelmer.augmentationControl_positiveMu_witness`,
  `NumberTheory.Iwasawa.KatoSelmer.augmentationControl_rankOne_obstruction`,
  `NumberTheory.Iwasawa.KatoSelmer.augmentationControl_exceptionalZero_obstruction`.
-/

public section

open IsLocalRing Polynomial PowerSeries Submodule
open scoped Pointwise Polynomial PowerSeries TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

/-! ### 1. Augmentation Ideal and Constant-Coefficient Quotient -/

/-- The augmentation ideal `(X)` of the formal power series Iwasawa algebra `O⟦X⟧`
(`def:augmentation-ideal-coinvariants`). -/
@[expose] noncomputable def augmentationIdeal (O : Type*) [CommRing O] : Ideal O⟦X⟧ :=
  Ideal.span {PowerSeries.X}

/-- A formal power series belongs to `augmentationIdeal O` if and only if its constant coefficient
vanishes (`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem mem_augmentationIdeal_iff {O : Type*} [CommRing O] {f : O⟦X⟧} :
    f ∈ augmentationIdeal O ↔ PowerSeries.constantCoeff f = 0 := by
  rw [augmentationIdeal, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- The kernel of `PowerSeries.constantCoeff` on `O⟦X⟧` is `augmentationIdeal O`
(`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem ker_constantCoeff_eq_augmentationIdeal (O : Type*) [CommRing O] :
    RingHom.ker (PowerSeries.constantCoeff (R := O)) = augmentationIdeal O := by
  ext f
  rw [RingHom.mem_ker, mem_augmentationIdeal_iff]

/-- The indeterminate `X` lies in `augmentationIdeal O`
(`prop:augmentation-coinvariants-cyclic`). -/
theorem X_mem_augmentationIdeal (O : Type*) [CommRing O] :
    (PowerSeries.X : O⟦X⟧) ∈ augmentationIdeal O := by
  rw [mem_augmentationIdeal_iff, PowerSeries.constantCoeff_X]

/-- Every power series differs from its constant-coefficient scalar series by an element of
`augmentationIdeal O` (`prop:augmentation-coinvariants-cyclic`). -/
theorem sub_C_constantCoeff_mem_augmentationIdeal {O : Type*} [CommRing O] (f : O⟦X⟧) :
    f - PowerSeries.C (PowerSeries.constantCoeff f) ∈ augmentationIdeal O := by
  rw [mem_augmentationIdeal_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]

/-- The canonical ring isomorphism `(O⟦X⟧ ⧸ augmentationIdeal O) ≃+* O` induced by
`PowerSeries.constantCoeff` (`prop:augmentation-coinvariants-cyclic`). -/
@[expose] noncomputable def augmentationQuotientEquiv (O : Type*) [CommRing O] :
    (O⟦X⟧ ⧸ augmentationIdeal O) ≃+* O :=
  (Ideal.quotEquivOfEq (ker_constantCoeff_eq_augmentationIdeal O).symm).trans
    (RingHom.quotientKerEquivOfSurjective (PowerSeries.constantCoeff_surj (R := O)))

/-- Applying `augmentationQuotientEquiv O` to the residue class of `f` extracts its constant
coefficient (`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem augmentationQuotientEquiv_mk (O : Type*) [CommRing O] (f : O⟦X⟧) :
    augmentationQuotientEquiv O (Ideal.Quotient.mk (augmentationIdeal O) f) =
      PowerSeries.constantCoeff f :=
  rfl

/-- The inverse of `augmentationQuotientEquiv O` embeds `a : O` as the class of `C a`
(`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem augmentationQuotientEquiv_symm_apply (O : Type*) [CommRing O] (a : O) :
    (augmentationQuotientEquiv O).symm a =
      Ideal.Quotient.mk (augmentationIdeal O) (PowerSeries.C a) := by
  apply (augmentationQuotientEquiv O).injective
  rw [RingEquiv.apply_symm_apply, augmentationQuotientEquiv_mk, PowerSeries.constantCoeff_C]

/-- On a coerced polynomial `(P : O⟦X⟧)`, `PowerSeries.constantCoeff` agrees with `P.eval 0`
(`prop:augmentation-coinvariants-cyclic`). -/
theorem constantCoeff_coe_polynomial {O : Type*} [CommRing O] (P : O[X]) :
    PowerSeries.constantCoeff (P : O⟦X⟧) = P.eval 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
    Polynomial.coeff_zero_eq_eval_zero]

/-- Evaluating a polynomial `P : O[X]` at `PowerSeries.X : O⟦X⟧` coincides with its coercion to
`O⟦X⟧` (`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem aeval_X_eq_coe {O : Type*} [CommRing O] (P : O[X]) :
    Polynomial.aeval (PowerSeries.X : O⟦X⟧) P = (P : O⟦X⟧) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coe_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.coe_monomial]
    ext k
    change PowerSeries.coeff k (PowerSeries.C a * PowerSeries.X ^ n) =
      PowerSeries.coeff k ((PowerSeries.monomial n) a)
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial]
    split_ifs with hkn
    · exact mul_one a
    · exact mul_zero a

/-- Over an integral domain `O`, `augmentationIdeal O` is a prime ideal of `O⟦X⟧`
(`lem:pseudo-null-augmentation-annihilator`). -/
theorem augmentationIdeal_isPrime (O : Type*) [CommRing O] [IsDomain O] :
    (augmentationIdeal O).IsPrime := by
  rw [← ker_constantCoeff_eq_augmentationIdeal O]
  exact RingHom.ker_isPrime _

/-- Over a Noetherian integral domain `O`, `augmentationIdeal O = (X)` has height `1` in `O⟦X⟧`
(`lem:pseudo-null-augmentation-annihilator`). -/
theorem height_augmentationIdeal (O : Type*) [CommRing O] [IsDomain O] [IsNoetherianRing O] :
    (augmentationIdeal O).height = 1 := by
  have _ : (augmentationIdeal O).IsPrime := augmentationIdeal_isPrime O
  rw [augmentationIdeal]
  refine Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors ?_ ?_
  · exact mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero
  · intro hu
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at hu
    exact not_isUnit_zero hu

/-! ### 2. Augmentation Coinvariants `M_Γ = M / X · M` -/

/-- The augmentation submodule `(augmentationIdeal O) • ⊤` equals the `O⟦X⟧`-submodule spanned by
the image `{X • m | m : M}` (`prop:augmentation-coinvariants-cyclic`). -/
theorem augmentationIdeal_smul_top_eq_span_range_X_smul (O : Type*) [CommRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M)) =
      Submodule.span O⟦X⟧ (Set.range fun m : M ↦ (PowerSeries.X : O⟦X⟧) • m) := by
  rw [augmentationIdeal, Submodule.ideal_span_singleton_smul]
  apply le_antisymm
  · rintro _ ⟨m, -, rfl⟩
    exact Submodule.subset_span ⟨m, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact ⟨m, trivial, rfl⟩

/-- The `Γ`-coinvariants `M_Γ = M ⧸ (augmentationIdeal O • ⊤)` of an `O⟦X⟧`-module `M`, equipped
with its induced `O`-module structure via `PowerSeries.C : O →+* O⟦X⟧`
(`def:augmentation-ideal-coinvariants`). -/
@[expose]
def iwasawaCoinvariants (O : Type*) [CommRing O] (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    Type _ :=
  M ⧸ (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M))

noncomputable instance instAddCommGroupIwasawaCoinvariants (O : Type*) [CommRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    AddCommGroup (iwasawaCoinvariants O M) :=
  Submodule.Quotient.addCommGroup (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M))

noncomputable instance instModulePowerSeriesIwasawaCoinvariants (O : Type*) [CommRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    Module O⟦X⟧ (iwasawaCoinvariants O M) :=
  Submodule.Quotient.module' (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M))

noncomputable instance instModuleBaseIwasawaCoinvariants (O : Type*) [CommRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    Module O (iwasawaCoinvariants O M) :=
  Module.compHom (iwasawaCoinvariants O M) (PowerSeries.C : O →+* O⟦X⟧)

instance instIsScalarTowerIwasawaCoinvariants (O : Type*) [CommRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    IsScalarTower O O⟦X⟧ (iwasawaCoinvariants O M) :=
  ⟨fun a f x ↦ by
    change (a • f) • x = (PowerSeries.C a : O⟦X⟧) • (f • x)
    rw [Algebra.smul_def, mul_smul]
    rfl⟩

/-- The canonical surjective `O⟦X⟧`-linear projection `M →ₗ[O⟦X⟧] iwasawaCoinvariants O M`
(`def:augmentation-ideal-coinvariants`). -/
@[expose] noncomputable def iwasawaCoinvariantsMk (O : Type*) [CommRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] :
    M →ₗ[O⟦X⟧] iwasawaCoinvariants O M :=
  (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M)).mkQ

/-- Surjectivity of `iwasawaCoinvariantsMk` (`prop:augmentation-coinvariants-cyclic`). -/
theorem iwasawaCoinvariantsMk_surjective (O : Type*) [CommRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] :
    Function.Surjective (iwasawaCoinvariantsMk O (M := M)) :=
  Submodule.mkQ_surjective (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M))

/-- The indeterminate `X` acts as zero on `iwasawaCoinvariants O M`
(`prop:augmentation-coinvariants-cyclic`). -/
theorem iwasawaCoinvariants_X_smul {O : Type*} [CommRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (x : iwasawaCoinvariants O M) :
    (PowerSeries.X : O⟦X⟧) • x = 0 := by
  obtain ⟨m, rfl⟩ := iwasawaCoinvariantsMk_surjective O x
  rw [← map_smul]
  change Submodule.Quotient.mk ((PowerSeries.X : O⟦X⟧) • m) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (X_mem_augmentationIdeal O) trivial

/-- A constant power series `C a` acts on `iwasawaCoinvariants O M` via the base `O`-action
(`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem iwasawaCoinvariants_C_smul {O : Type*} [CommRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (a : O) (x : iwasawaCoinvariants O M) :
    (PowerSeries.C a : O⟦X⟧) • x = a • x :=
  rfl

/-- Every power series `f : O⟦X⟧` acts on `iwasawaCoinvariants O M` through its constant
coefficient `PowerSeries.constantCoeff f` (`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem iwasawaCoinvariants_smul_eq_constantCoeff_smul {O : Type*} [CommRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (f : O⟦X⟧) (x : iwasawaCoinvariants O M) :
    f • x = (PowerSeries.constantCoeff f) • x := by
  obtain ⟨m, rfl⟩ := iwasawaCoinvariantsMk_surjective O x
  rw [← iwasawaCoinvariants_C_smul, ← sub_eq_zero, ← sub_smul, ← map_smul]
  change Submodule.Quotient.mk ((f - PowerSeries.C (PowerSeries.constantCoeff f)) • m) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul (sub_C_constantCoeff_mem_augmentationIdeal f) trivial

/-- A coerced polynomial `(P : O⟦X⟧)` acts on `iwasawaCoinvariants O M` as multiplication by
`P.eval 0` (`prop:augmentation-coinvariants-cyclic`). -/
theorem iwasawaCoinvariants_coe_polynomial_smul {O : Type*} [CommRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] (P : O[X]) (x : iwasawaCoinvariants O M) :
    (P : O⟦X⟧) • x = (P.eval 0) • x := by
  rw [iwasawaCoinvariants_smul_eq_constantCoeff_smul, constantCoeff_coe_polynomial]

/-- Functorial `O`-linear map induced on `iwasawaCoinvariants` by an `O⟦X⟧`-linear map
(`def:augmentation-ideal-coinvariants`). -/
@[expose] noncomputable def iwasawaCoinvariantsMap {O : Type*} [CommRing O]
    {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    (φ : M →ₗ[O⟦X⟧] N) :
    iwasawaCoinvariants O M →ₗ[O] iwasawaCoinvariants O N :=
  let mapΛ : iwasawaCoinvariants O M →ₗ[O⟦X⟧] iwasawaCoinvariants O N :=
    Submodule.mapQ (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M))
      (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ N)) φ
      (Submodule.smul_top_le_comap_smul_top (augmentationIdeal O) φ)
  mapΛ.restrictScalars O

/-- Functoriality action of `iwasawaCoinvariantsMap` on quotient classes
(`prop:augmentation-coinvariants-cyclic`). -/
@[simp]
theorem iwasawaCoinvariantsMap_mk {O : Type*} [CommRing O]
    {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    (φ : M →ₗ[O⟦X⟧] N) (m : M) :
    iwasawaCoinvariantsMap φ (iwasawaCoinvariantsMk O m) = iwasawaCoinvariantsMk O (φ m) :=
  rfl

/-- Canonical `O⟦X⟧`-linear identification between `iwasawaCoinvariants O M` and Mathlib's
`QuotSMulTop (PowerSeries.X : O⟦X⟧) M` (`prop:augmentation-coinvariants-cyclic`). -/
@[expose] noncomputable def iwasawaCoinvariantsEquivQuotSMulTop (O : Type*) [CommRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    iwasawaCoinvariants O M ≃ₗ[O⟦X⟧] QuotSMulTop (PowerSeries.X : O⟦X⟧) M :=
  Submodule.quotEquivOfEq (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ M))
    ((PowerSeries.X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M))
    (Submodule.ideal_span_singleton_smul (PowerSeries.X : O⟦X⟧) ⊤)

/-- If `M` is finitely generated over `O⟦X⟧`, then its augmentation coinvariants
`iwasawaCoinvariants O M` are finitely generated over `O`
(`prop:augmentation-coinvariants-cyclic`). -/
theorem iwasawaCoinvariants_finite_of_finite (O : Type*) [CommRing O]
    (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    Module.Finite O (iwasawaCoinvariants O M) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := O⟦X⟧) (M := M)
  refine ⟨⟨S.image (iwasawaCoinvariantsMk O), ?_⟩⟩
  rw [Finset.coe_image, eq_top_iff]
  intro y _
  obtain ⟨m, rfl⟩ := iwasawaCoinvariantsMk_surjective O y
  have hm : m ∈ Submodule.span O⟦X⟧ (S : Set M) := by
    rw [hS]
    exact trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · intro s hs
    exact Submodule.subset_span ⟨s, hs, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro m₁ m₂ _ _ ih₁ ih₂
    rw [map_add]
    exact Submodule.add_mem _ ih₁ ih₂
  · intro f m' _ ih
    rw [map_smul, iwasawaCoinvariants_smul_eq_constantCoeff_smul]
    exact Submodule.smul_mem _ (PowerSeries.constantCoeff f) ih

/-- For any `g : O⟦X⟧`, the coinvariants of the cyclic module `O⟦X⟧ ⧸ Ideal.span {g}` are
canonically `O`-linearly isomorphic to `O ⧸ Ideal.span {PowerSeries.constantCoeff g}`
(`prop:augmentation-coinvariants-cyclic`). -/
@[expose]
noncomputable def iwasawaCoinvariantsQuotientSpanEquiv (O : Type*) [CommRing O] (g : O⟦X⟧) :
    iwasawaCoinvariants O (O⟦X⟧ ⧸ Ideal.span {g}) ≃ₗ[O]
      O ⧸ Ideal.span {PowerSeries.constantCoeff g} := by
  let φRing : O⟦X⟧ →+* O ⧸ Ideal.span {PowerSeries.constantCoeff g} :=
    (Ideal.Quotient.mk (Ideal.span {PowerSeries.constantCoeff g})).comp PowerSeries.constantCoeff
  have hkerG : ∀ h ∈ Ideal.span {g}, φRing h = 0 := by
    intro h hh
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hh
    change Ideal.Quotient.mk (Ideal.span {PowerSeries.constantCoeff g})
      (PowerSeries.constantCoeff (g * q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul]
    exact Ideal.mem_span_singleton.mpr ⟨PowerSeries.constantCoeff q, rfl⟩
  let ψAdd : (O⟦X⟧ ⧸ Ideal.span {g}) →+ O ⧸ Ideal.span {PowerSeries.constantCoeff g} :=
    (Ideal.Quotient.lift (Ideal.span {g}) φRing hkerG).toAddMonoidHom
  have hkerAug : (augmentationIdeal O • (⊤ : Submodule O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {g}))).toAddSubgroup
      ≤ ψAdd.ker := by
    intro u hu
    change ψAdd u = 0
    refine Submodule.smul_induction_on hu ?_ ?_
    · intro f hf q _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      change φRing (f * r) = 0
      simp only [φRing, RingHom.comp_apply, map_mul]
      rw [mem_augmentationIdeal_iff.mp hf, map_zero, zero_mul]
    · intro u₁ u₂ hu₁ hu₂
      rw [map_add, hu₁, hu₂, add_zero]
  let fwdAdd : iwasawaCoinvariants O (O⟦X⟧ ⧸ Ideal.span {g}) →+
      O ⧸ Ideal.span {PowerSeries.constantCoeff g} :=
    QuotientAddGroup.lift _ ψAdd hkerAug
  let bwdLin : O →ₗ[O] iwasawaCoinvariants O (O⟦X⟧ ⧸ Ideal.span {g}) :=
    { toFun := fun a ↦
        iwasawaCoinvariantsMk O (Ideal.Quotient.mk (Ideal.span {g}) (PowerSeries.C a))
      map_add' := fun a b ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun a b ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [← iwasawaCoinvariants_C_smul, ← map_smul, map_mul]
        rfl }
  have hbwdKer : Ideal.span {PowerSeries.constantCoeff g} ≤ LinearMap.ker bwdLin := by
    rw [Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker]
    have hmul : bwdLin (PowerSeries.constantCoeff g) =
        (PowerSeries.constantCoeff g) • bwdLin 1 := by
      rw [← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hmul, ← iwasawaCoinvariants_smul_eq_constantCoeff_smul]
    change g • iwasawaCoinvariantsMk O (Ideal.Quotient.mk (Ideal.span {g}) 1) = 0
    rw [← map_smul]
    have hg0 : g • (Ideal.Quotient.mk (Ideal.span {g}) 1) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {g}) (g * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self g
    rw [hg0, map_zero]
  let bwd : (O ⧸ Ideal.span {PowerSeries.constantCoeff g}) →ₗ[O]
      iwasawaCoinvariants O (O⟦X⟧ ⧸ Ideal.span {g}) :=
    Submodule.liftQ (Ideal.span {PowerSeries.constantCoeff g}) bwdLin hbwdKer
  refine
    { toFun := fwdAdd
      map_add' := map_add fwdAdd
      map_smul' := fun a x ↦ by
        obtain ⟨q, rfl⟩ := iwasawaCoinvariantsMk_surjective O x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [RingHom.id_apply, ← iwasawaCoinvariants_C_smul, ← map_smul]
        change φRing (PowerSeries.C a * r) = a • φRing r
        simp only [φRing, RingHom.comp_apply, map_mul, PowerSeries.constantCoeff_C]
        rfl
      invFun := bwd
      left_inv := fun x ↦ by
        obtain ⟨q, rfl⟩ := iwasawaCoinvariantsMk_surjective O x
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change bwdLin (PowerSeries.constantCoeff r) =
          iwasawaCoinvariantsMk O (Ideal.Quotient.mk (Ideal.span {g}) r)
        have hr1 : Ideal.Quotient.mk (Ideal.span {g}) r =
            r • Ideal.Quotient.mk (Ideal.span {g}) 1 := by
          change Ideal.Quotient.mk (Ideal.span {g}) r =
            Ideal.Quotient.mk (Ideal.span {g}) (r * 1)
          rw [mul_one]
        rw [hr1, map_smul, iwasawaCoinvariants_smul_eq_constantCoeff_smul]
        have h1 : bwdLin 1 = iwasawaCoinvariantsMk O (Ideal.Quotient.mk (Ideal.span {g}) 1) := by
          simp [bwdLin]
        rw [← h1, ← LinearMap.map_smul, smul_eq_mul, mul_one]
      right_inv := fun x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        change φRing (PowerSeries.C a) = Ideal.Quotient.mk _ a
        simp [φRing] }

/-- Coinvariants of the augmentation quotient `O⟦X⟧ ⧸ Ideal.span {X}` are canonically `O`-linearly
isomorphic to `O` (`prop:augmentation-coinvariants-cyclic`). -/
@[expose] noncomputable def iwasawaCoinvariantsQuotientXEquiv (O : Type*) [CommRing O] :
    iwasawaCoinvariants O (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)}) ≃ₗ[O] O :=
  (iwasawaCoinvariantsQuotientSpanEquiv O PowerSeries.X).trans
    ((Submodule.quotEquivOfEq _ (⊥ : Ideal O) (by
      rw [PowerSeries.constantCoeff_X, Ideal.span_singleton_eq_bot])).trans
      (Submodule.quotEquivOfEqBot ⊥ rfl))

/-! ### 3. Structure-Theorem Coinvariant Torsion, Finiteness, and Divisibility Transfer -/

/-- Every pseudo-null `O⟦X⟧`-module over a Noetherian domain `O` admits an annihilating power series
with nonzero constant coefficient (`lem:pseudo-null-augmentation-annihilator`). -/
theorem exists_annihilator_constantCoeff_ne_zero_of_isPseudoNull
    {O : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N]
    (hN : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) :
    ∃ g ∈ Module.annihilator O⟦X⟧ N, PowerSeries.constantCoeff g ≠ 0 := by
  have _ : Module.Finite O⟦X⟧ N := hN.finite
  have _ : (augmentationIdeal O).IsPrime := augmentationIdeal_isPrime O
  have hnotle : ¬ Module.annihilator O⟦X⟧ N ≤ augmentationIdeal O := by
    intro hle
    have hlt := (TauCeti.Iwasawa.isPseudoNull_iff_annihilator (A := O⟦X⟧) (M := N)).mp hN
      ⟨augmentationIdeal O, inferInstance⟩ hle
    rw [height_augmentationIdeal O] at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨g, hgAnn, hgNotAug⟩ := Set.not_subset.mp hnotle
  refine ⟨g, hgAnn, ?_⟩
  intro h0
  exact hgNotAug (mem_augmentationIdeal_iff.mpr h0)

/-- The augmentation coinvariants of any pseudo-null `O⟦X⟧`-module over a Noetherian domain `O` are
`O`-torsion (`lem:pseudo-null-augmentation-annihilator`). -/
theorem isTorsion_coinvariants_of_isPseudoNull
    {O : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O]
    {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N]
    (hN : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N) :
    Module.IsTorsion O (iwasawaCoinvariants O N) := by
  obtain ⟨g, hgAnn, hg0⟩ := exists_annihilator_constantCoeff_ne_zero_of_isPseudoNull hN
  intro x
  refine ⟨⟨PowerSeries.constantCoeff g, mem_nonZeroDivisors_of_ne_zero hg0⟩, ?_⟩
  change (PowerSeries.constantCoeff g) • x = 0
  obtain ⟨n, rfl⟩ := iwasawaCoinvariantsMk_surjective O x
  rw [← iwasawaCoinvariants_smul_eq_constantCoeff_smul, ← map_smul,
    Module.mem_annihilator.mp hgAnn n, map_zero]

/-- If a torsion `O⟦X⟧`-module `M` is pseudo-isomorphic to an elementary module
`Elementary O ϖ r m F n`, then its free rank `r` vanishes
(`thm:coinvariants-torsion-of-charpoly-eval-ne-zero`). -/
theorem elementary_freeRank_eq_zero_of_isTorsion
    {O : Type*} [CommRing O] [IsDomain O] {ϖ : O}
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {r a b : ℕ} {m : Fin a → ℕ}
    {F : Fin b → O[X]} {n : Fin b → ℕ}
    {f : M →ₗ[O⟦X⟧] TauCeti.Iwasawa.Elementary O ϖ r m F n}
    (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) :
    r = 0 := by
  by_contra hr
  let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  let e₀ : TauCeti.Iwasawa.Elementary O ϖ r m F n := (Pi.single i₀ 1, 0, 0)
  have hcokerTor : Module.IsTorsion O⟦X⟧
      (TauCeti.Iwasawa.Elementary O ϖ r m F n ⧸ LinearMap.range f) :=
    hf.isPseudoNull_coker.isTorsion
  obtain ⟨s, hs⟩ := @hcokerTor ((LinearMap.range f).mkQ e₀)
  change (s : O⟦X⟧) • (LinearMap.range f).mkQ e₀ = 0 at hs
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hs
  obtain ⟨x, hx⟩ := hs
  obtain ⟨t, ht⟩ := @hM x
  change (t : O⟦X⟧) • x = 0 at ht
  have hzero : (t : O⟦X⟧) • ((s : O⟦X⟧) • e₀) = 0 := by
    rw [← hx, ← map_smul, ht, map_zero]
  have hcoord : ((t : O⟦X⟧) * (s : O⟦X⟧)) = 0 := by
    have h1 := congrArg (fun u : TauCeti.Iwasawa.Elementary O ϖ r m F n ↦ u.1 i₀) hzero
    simp [e₀] at h1
  exact mul_ne_zero (nonZeroDivisors.ne_zero t.2) (nonZeroDivisors.ne_zero s.2) hcoord

private lemma elementary_zero_annihilator
    {O : Type*} [CommRing O] (ϖ : O) {a b : ℕ} (m : Fin a → ℕ)
    (F : Fin b → O[X]) (n : Fin b → ℕ)
    (u : TauCeti.Iwasawa.Elementary O ϖ 0 m F n) :
    (PowerSeries.C (∏ i, ϖ ^ m i) * ∏ j, ((F j ^ n j : O[X]) : O⟦X⟧)) • u = 0 := by
  let A : O⟦X⟧ := PowerSeries.C (∏ i, ϖ ^ m i) * ∏ j, ((F j ^ n j : O[X]) : O⟦X⟧)
  change A • u = 0
  rcases u with ⟨uFree, uVert, uHor⟩
  rw [Prod.smul_mk, Prod.smul_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    exact Fin.elim0 i
  · ext i
    change A • uVert i = 0
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (uVert i)
    rw [← hr]
    change Ideal.Quotient.mk _ (A * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdvdProd : ϖ ^ m i ∣ ∏ i', ϖ ^ m i' :=
      Finset.dvd_prod_of_mem (fun i' ↦ ϖ ^ m i') (Finset.mem_univ i)
    obtain ⟨q, hq⟩ := hdvdProd
    refine ⟨PowerSeries.C q * (∏ j, ((F j ^ n j : O[X]) : O⟦X⟧)) * r, ?_⟩
    simp only [A]
    rw [hq, map_mul]
    ring
  · ext j
    change A • uHor j = 0
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (uHor j)
    rw [← hr]
    change Ideal.Quotient.mk _ (A * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have hdvdProd : ((F j ^ n j : O[X]) : O⟦X⟧) ∣ ∏ j', ((F j' ^ n j' : O[X]) : O⟦X⟧) :=
      Finset.dvd_prod_of_mem (fun j' ↦ ((F j' ^ n j' : O[X]) : O⟦X⟧)) (Finset.mem_univ j)
    obtain ⟨q, hq⟩ := hdvdProd
    refine ⟨PowerSeries.C (∏ i, ϖ ^ m i) * q * r, ?_⟩
    simp only [A]
    rw [hq]
    ring

/-- **Uniform nonzero coinvariant annihilator from `(charPoly O M).eval 0 ≠ 0`.**
Over a complete discrete valuation ring `O`, if `M` is a finitely generated torsion `O⟦X⟧`-module
whose characteristic polynomial has nonzero constant term `(charPoly O M).eval 0 ≠ 0`, then there
exists a nonzero scalar `c ∈ nonZeroDivisors O` uniformly annihilating `iwasawaCoinvariants O M`
(`thm:coinvariants-torsion-of-charpoly-eval-ne-zero`). -/
theorem exists_constantCoeff_ne_zero_annihilating_coinvariants_of_charPoly_eval_zero_ne_zero
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    (heval : (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0) :
    ∃ c : nonZeroDivisors O, ∀ x : iwasawaCoinvariants O M, c • x = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨r, a, b, m, F, n, -, hFn, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary hϖ (M := M)
  have hr0 : r = 0 := elementary_freeRank_eq_zero_of_isTorsion hM hf
  subst hr0
  have hFdist : ∀ j, (F j).IsDistinguishedAt (maximalIdeal O) := fun j ↦ (hFn j).1
  have hFirr : ∀ j, Irreducible (F j) := fun j ↦ (hFn j).2.1
  have hchar : TauCeti.Iwasawa.charPoly O M = ∏ j, F j ^ n j :=
    hf.charPoly_eq_prod hϖ hFdist hFirr
  obtain ⟨g, hgKer, hg0⟩ :=
    exists_annihilator_constantCoeff_ne_zero_of_isPseudoNull hf.isPseudoNull_ker
  let A : O⟦X⟧ := PowerSeries.C (∏ i, ϖ ^ m i) * ∏ j, ((F j ^ n j : O[X]) : O⟦X⟧)
  have hA0 : PowerSeries.constantCoeff A ≠ 0 := by
    have hcoeffA : PowerSeries.constantCoeff A =
        (∏ i, ϖ ^ m i) * (TauCeti.Iwasawa.charPoly O M).eval 0 := by
      simp only [A, map_mul, PowerSeries.constantCoeff_C, map_prod,
        constantCoeff_coe_polynomial, hchar, Polynomial.eval_prod]
    rw [hcoeffA]
    refine mul_ne_zero ?_ heval
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (m i) hϖ.ne_zero
  have hc0 : PowerSeries.constantCoeff (g * A) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hg0 hA0
  refine ⟨⟨PowerSeries.constantCoeff (g * A), mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
  intro x
  change (PowerSeries.constantCoeff (g * A)) • x = 0
  obtain ⟨y, rfl⟩ := iwasawaCoinvariantsMk_surjective O x
  rw [← iwasawaCoinvariants_smul_eq_constantCoeff_smul, ← map_smul]
  have hyKer : A • y ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_smul]
    exact elementary_zero_annihilator ϖ m F n (f y)
  have hgy : (g * A) • y = 0 := by
    rw [mul_smul]
    exact congrArg Subtype.val (Module.mem_annihilator.mp hgKer ⟨A • y, hyKer⟩)
  rw [hgy, map_zero]

/-- **Unconditional coinvariant torsion when `(charPoly O M).eval 0 ≠ 0`.**
For a finitely generated torsion `O⟦X⟧`-module `M` over a complete discrete valuation ring `O`,
if `(TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0`, then `iwasawaCoinvariants O M` is `O`-torsion
(`thm:coinvariants-torsion-of-charpoly-eval-ne-zero`). -/
theorem isTorsion_coinvariants_of_charPoly_eval_zero_ne_zero
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    (heval : (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0) :
    Module.IsTorsion O (iwasawaCoinvariants O M) := by
  obtain ⟨c, hc⟩ :=
    exists_constantCoeff_ne_zero_annihilating_coinvariants_of_charPoly_eval_zero_ne_zero hM heval
  exact fun x ↦ ⟨c, hc x⟩

/-- **Unconditional finiteness of coinvariants when `(charPoly O M).eval 0 ≠ 0`.**
When `O` also has finite residue field (such as `ℤ_[p]` or the ring of integers of any finite
extension of `ℚ_[p]`), `(charPoly O M).eval 0 ≠ 0` implies that `iwasawaCoinvariants O M` is finite
(`thm:coinvariants-torsion-of-charpoly-eval-ne-zero`). -/
theorem finite_coinvariants_of_charPoly_eval_zero_ne_zero
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    (heval : (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0) :
    Finite (iwasawaCoinvariants O M) := by
  have _ : Module.Finite O (iwasawaCoinvariants O M) := iwasawaCoinvariants_finite_of_finite O M
  obtain ⟨c, hc⟩ :=
    exists_constantCoeff_ne_zero_annihilating_coinvariants_of_charPoly_eval_zero_ne_zero hM heval
  have hannNeBot : Module.annihilator O (iwasawaCoinvariants O M) ≠ ⊥ := by
    intro hbot
    have hcMem : (c : O) ∈ Module.annihilator O (iwasawaCoinvariants O M) :=
      Module.mem_annihilator.mpr fun x ↦ hc x
    rw [hbot, Submodule.mem_bot] at hcMem
    exact nonZeroDivisors.ne_zero c.2 hcMem
  have _ : Finite (O ⧸ Module.annihilator O (iwasawaCoinvariants O M)) :=
    Ring.HasFiniteQuotients.finiteQuotient hannNeBot
  exact (Module.finite_iff_finite_quotient_annihilator (A := O)
    (M := iwasawaCoinvariants O M)).mpr inferInstance

/-- Base-changing any `O`-torsion module `N` to a field `K` along an injective algebra map
`O →+* K` yields a `Subsingleton` `K`-vector space
(`thm:coinvariants-torsion-of-charpoly-eval-ne-zero`). -/
theorem tensorProduct_subsingleton_of_isTorsion
    {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K))
    {N : Type*} [AddCommGroup N] [Module O N] (hN : Module.IsTorsion O N) :
    Subsingleton (TensorProduct O K N) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  refine TensorProduct.inductionOn (motive := fun w ↦ w = 0) z (fun k x ↦ ?_) (fun u v hu hv ↦ ?_)
  · obtain ⟨c, hc⟩ := @hN x
    change (c : O) • x = 0 at hc
    have hcK : algebraMap O K (c : O) ≠ 0 :=
      (map_ne_zero_iff (algebraMap O K) hinj).mpr (nonZeroDivisors.ne_zero c.2)
    have hk : k = (c : O) • (k * (algebraMap O K (c : O))⁻¹) := by
      rw [Algebra.smul_def, mul_comm (algebraMap O K (c : O)), mul_assoc,
        inv_mul_cancel₀ hcK, mul_one]
    rw [hk, TensorProduct.smul_tmul, hc, TensorProduct.tmul_zero]
  · rw [hu, hv, add_zero]

/-- Rationalizing `iwasawaCoinvariants O M` against any field `K` into which `O` injects produces a
`Subsingleton` whenever `(charPoly O M).eval 0 ≠ 0`
(`thm:coinvariants-torsion-of-charpoly-eval-ne-zero`). -/
theorem augmentationControl_tensor_coinvariants_subsingleton
    {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K))
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    (heval : (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0) :
    Subsingleton (TensorProduct O K (iwasawaCoinvariants O M)) :=
  tensorProduct_subsingleton_of_isTorsion hinj
    (isTorsion_coinvariants_of_charPoly_eval_zero_ne_zero hM heval)

/-- Over `FractionRing O`, `TensorProduct O (FractionRing O) (iwasawaCoinvariants O M)` is
`Subsingleton` whenever `M` is finitely generated `O⟦X⟧`-torsion and `(charPoly O M).eval 0 ≠ 0`
(`thm:coinvariants-torsion-of-charpoly-eval-ne-zero`). -/
theorem augmentationControl_fractionRing_tensor_coinvariants_subsingleton
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M)
    (heval : (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0) :
    Subsingleton (TensorProduct O (FractionRing O) (iwasawaCoinvariants O M)) :=
  augmentationControl_tensor_coinvariants_subsingleton
    (IsFractionRing.injective O (FractionRing O)) hM heval

/-- **Cleared divisibility transfer**: if `L_p * (C ϖ)^m = Q * (charPoly O M)` in `O⟦X⟧` with
`constantCoeff L_p ≠ 0` and `ϖ ≠ 0`, then `(charPoly O M).eval 0 ≠ 0`
(`prop:charpoly-eval-ne-zero-of-dvd-away`). -/
theorem charPoly_eval_zero_ne_zero_of_mul_C_pow_eq
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    {L_p Q : O⟦X⟧} {ϖ : O} {m : ℕ}
    (hL0 : PowerSeries.constantCoeff L_p ≠ 0) (hϖ : ϖ ≠ 0)
    (hdiv : L_p * PowerSeries.C ϖ ^ m = Q * (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)) :
    (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0 := by
  intro heval0
  have hcc := congrArg PowerSeries.constantCoeff hdiv
  simp only [map_mul, map_pow, PowerSeries.constantCoeff_C,
    constantCoeff_coe_polynomial, heval0, mul_zero] at hcc
  exact mul_ne_zero hL0 (pow_ne_zero m hϖ) hcc

/-- Variant of `charPoly_eval_zero_ne_zero_of_mul_C_pow_eq` phrased with
`Polynomial.aeval PowerSeries.X (charPoly O M)` (`prop:charpoly-eval-ne-zero-of-dvd-away`). -/
theorem charPoly_eval_zero_ne_zero_of_mul_C_pow_eq_aeval
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    {L_p Q : O⟦X⟧} {ϖ : O} {m : ℕ}
    (hL0 : PowerSeries.constantCoeff L_p ≠ 0) (hϖ : ϖ ≠ 0)
    (hdiv : L_p * PowerSeries.C ϖ ^ m =
      Q * Polynomial.aeval (PowerSeries.X : O⟦X⟧) (TauCeti.Iwasawa.charPoly O M)) :
    (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0 := by
  rw [aeval_X_eq_coe] at hdiv
  exact charPoly_eval_zero_ne_zero_of_mul_C_pow_eq hL0 hϖ hdiv

/-- **Divisibility transfer in `Localization.Away (PowerSeries.C ϖ)`**: if `L_p(0) ≠ 0` and
`charPoly O M` divides `L_p` in `O⟦X⟧[1/ϖ]`, then `(charPoly O M).eval 0 ≠ 0`
(`prop:charpoly-eval-ne-zero-of-dvd-away`). -/
theorem charPoly_eval_zero_ne_zero_of_dvd_localizationAway
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    {L_p : O⟦X⟧} {ϖ : O}
    (hL0 : PowerSeries.constantCoeff L_p ≠ 0) (hϖ : ϖ ≠ 0)
    (hdiv : algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
        (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) ∣
      algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) L_p) :
    (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0 := by
  obtain ⟨qLoc, hqLoc⟩ := hdiv
  obtain ⟨⟨Q, s⟩, hsEq⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.C ϖ)) qLoc
  dsimp only at hsEq
  obtain ⟨m, hm⟩ := s.2
  dsimp only at hm
  have hCϖ : (PowerSeries.C ϖ : O⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hϖ
  have hsub : Submonoid.powers (PowerSeries.C ϖ) ≤ nonZeroDivisors O⟦X⟧ := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k hCϖ)
  have hinjLoc : Function.Injective (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))) :=
    IsLocalization.injective (Localization.Away (PowerSeries.C ϖ)) hsub
  have heqLoc :
      algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) (L_p * PowerSeries.C ϖ ^ m) =
        algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
          (Q * (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)) := by
    calc
      algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) (L_p * PowerSeries.C ϖ ^ m)
          = algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) L_p *
              algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) (s : O⟦X⟧) := by
            rw [map_mul, hm]
      _ = algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
            (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) *
            (qLoc * algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) (s : O⟦X⟧)) := by
          rw [hqLoc, mul_assoc]
      _ = algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
            (Q * (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)) := by
          rw [hsEq, ← map_mul, mul_comm]
  exact charPoly_eval_zero_ne_zero_of_mul_C_pow_eq hL0 hϖ (hinjLoc heqLoc)

/-- **Characteristic-ideal containment transfer in `Localization.Away (PowerSeries.C ϖ)`**: if
`(L_p) ⊆ charIdeal O⟦X⟧ M · O⟦X⟧[1/ϖ]` with `L_p(0) ≠ 0`, then `(charPoly O M).eval 0 ≠ 0`
(`prop:charpoly-eval-ne-zero-of-dvd-away`). -/
theorem charPoly_eval_zero_ne_zero_of_span_le_charIdeal_localizationAway
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    {L_p : O⟦X⟧} {ϖ : O} (hϖ : Irreducible ϖ)
    (hM : Module.IsTorsion O⟦X⟧ M)
    (hL0 : PowerSeries.constantCoeff L_p ≠ 0)
    (hle : Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))) (Ideal.span {L_p}) ≤
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ M)) :
    (TauCeti.Iwasawa.charPoly O M).eval 0 ≠ 0 := by
  rw [TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hM,
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hle
  obtain ⟨uLoc, huLoc⟩ := hle
  refine charPoly_eval_zero_ne_zero_of_dvd_localizationAway hL0 hϖ.ne_zero ?_
  refine ⟨algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
    (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M)) * uLoc, ?_⟩
  rw [huLoc, map_mul]
  ring

/-! ### 4. Mazur–Greenberg Control Descent to Finite-Level Bloch–Kato Selmer Vanishing -/

/-- A `K`-vector space whose algebraic dual `Module.Dual K V` is `Subsingleton` is itself
`Subsingleton` (`thm:kato-bloch-kato-selmer-vanishing`). -/
theorem subsingleton_of_dual_subsingleton
    (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Subsingleton (Module.Dual K V)] :
    Subsingleton V := by
  refine subsingleton_of_forall_eq 0 fun v ↦ ?_
  by_contra hv
  let B := Module.Basis.ofVectorSpace K V
  have hrepr : B.repr v ≠ 0 := fun h0 ↦ hv (B.repr.map_eq_zero_iff.mp h0)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  let φ : Module.Dual K V := (Finsupp.lapply i).comp B.repr.toLinearMap
  have hφ0 : φ = 0 := Subsingleton.elim φ 0
  exact hi (congrFun (congrArg DFunLike.coe hφ0) v)

/-- **Mazur–Greenberg rational control embedding** for an `O⟦X⟧`-module `X_Iw` (representing the
Pontryagin dual Iwasawa Selmer group) and a `K`-vector space `Sel_V` (representing the finite-level
rational Bloch–Kato Selmer space `H¹_f(ℚ, V_{f,p}(j))`): an injective `K`-linear Pontryagin/Tate
control map `Module.Dual K Sel_V →ₗ[K] TensorProduct O K (iwasawaCoinvariants O X_Iw)`
(`def:mazur-greenberg-control`). -/
structure MazurGreenbergControlEmbedding
    (O K : Type*) [CommRing O] [Field K] [Algebra O K]
    (X_Iw Sel_V : Type*) [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw]
    [AddCommGroup Sel_V] [Module K Sel_V] where
  /-- Rationalized Pontryagin/Tate control map from the algebraic dual of `Sel_V` into the
  rationalized augmentation coinvariants `K ⊗_O (X_Iw)_Γ`. -/
  controlDual :
    Module.Dual K Sel_V →ₗ[K] TensorProduct O K (iwasawaCoinvariants O X_Iw)
  /-- Injectivity of `controlDual`, reflecting bounded/`O`-torsion control kernel in Galois
  cohomology. -/
  injective_controlDual : Function.Injective controlDual

/-- Canonical alias `MazurGreenbergControlDatum` for `MazurGreenbergControlEmbedding`
(`def:mazur-greenberg-control`). -/
abbrev MazurGreenbergControlDatum := MazurGreenbergControlEmbedding

/-- The canonical rational invariant Selmer space
`Hom_K(K ⊗_O (X_Iw)_Γ, K) = Module.Dual K (TensorProduct O K (iwasawaCoinvariants O X_Iw))`
associated to an Iwasawa module `X_Iw` (`def:mazur-greenberg-control`). -/
abbrev canonicalSelmerSpace (O K : Type*) [CommRing O] [Field K] [Algebra O K]
    (X_Iw : Type*) [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw] : Type _ :=
  Module.Dual K (TensorProduct O K (iwasawaCoinvariants O X_Iw))

/-- **Canonical unconditional producer for `MazurGreenbergControlDatum`**: for any finitely
generated `O⟦X⟧`-module `X_Iw` (torsion or non-torsion), `iwasawaCoinvariants O X_Iw` is finitely
generated over `O`, hence `TensorProduct O K (iwasawaCoinvariants O X_Iw)` is finite-dimensional
over `K`, so `(Module.evalEquiv K _).symm` supplies an isomorphism (in particular an injective
control map) on `canonicalSelmerSpace O K X_Iw` (`def:mazur-greenberg-control`). -/
@[expose] noncomputable def MazurGreenbergControlEmbedding.canonical
    (O K : Type*) [CommRing O] [Field K] [Algebra O K]
    (X_Iw : Type*) [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw] [Module.Finite O⟦X⟧ X_Iw] :
    MazurGreenbergControlDatum O K X_Iw (canonicalSelmerSpace O K X_Iw) :=
  let _ : Module.Finite O (iwasawaCoinvariants O X_Iw) :=
    iwasawaCoinvariants_finite_of_finite O X_Iw
  let eEval := Module.evalEquiv K (TensorProduct O K (iwasawaCoinvariants O X_Iw))
  { controlDual := eEval.symm.toLinearMap
    injective_controlDual := eEval.symm.injective }

/-- **Integral-restriction producer for `MazurGreenbergControlDatum`**: given an integral `O`-module
`P` (such as the Pontryagin dual discrete Selmer group), an `O`-linear restriction dual map
`resDual : P →ₗ[O] iwasawaCoinvariants O X_Iw` whose kernel is `O`-torsion, and an identification
`Module.Dual K Sel_V ≃ₗ[K] TensorProduct O K P` over a fraction field `[IsFractionRing O K]`,
base-changing `resDual` to `K` produces a `MazurGreenbergControlDatum`
(`def:mazur-greenberg-control`). -/
@[expose] noncomputable def MazurGreenbergControlEmbedding.ofIntegralControl
    {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
    {X_Iw Sel_V P : Type*} [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw]
    [AddCommGroup Sel_V] [Module K Sel_V] [AddCommGroup P] [Module O P]
    (resDual : P →ₗ[O] iwasawaCoinvariants O X_Iw)
    (hker : Module.IsTorsion O (LinearMap.ker resDual))
    (eDual : Module.Dual K Sel_V ≃ₗ[K] TensorProduct O K P) :
    MazurGreenbergControlDatum O K X_Iw Sel_V where
  controlDual := (LinearMap.baseChange K resDual).comp eDual.toLinearMap
  injective_controlDual := by
    have hinjL : Function.Injective (LinearMap.baseChange K resDual) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨s, p, hsp⟩ : ∃ (s : nonZeroDivisors O) (p : P), (s : O) • z = 1 ⊗ₜ[O] p := by
        refine TensorProduct.inductionOn
          (motive := fun w ↦ ∃ (s : nonZeroDivisors O) (p : P), (s : O) • w = 1 ⊗ₜ[O] p)
          z ?_ ?_
        · intro k p
          obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (nonZeroDivisors O) k
          dsimp only at has
          refine ⟨s, a • p, ?_⟩
          have hks : (s : O) • k = a • (1 : K) := by
            rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]
            exact has
          rw [TensorProduct.smul_tmul', hks, TensorProduct.smul_tmul]
        · rintro u v ⟨s₁, p₁, h₁⟩ ⟨s₂, p₂, h₂⟩
          refine ⟨s₁ * s₂, (s₂ : O) • p₁ + (s₁ : O) • p₂, ?_⟩
          calc
            ((s₁ * s₂ : nonZeroDivisors O) : O) • (u + v)
                = (s₂ : O) • ((s₁ : O) • u) + (s₁ : O) • ((s₂ : O) • v) := by
                  rw [Submonoid.coe_mul, smul_add, mul_comm (s₁ : O) (s₂ : O), mul_smul,
                    mul_comm (s₂ : O) (s₁ : O), mul_smul]
            _ = 1 ⊗ₜ[O] ((s₂ : O) • p₁ + (s₁ : O) • p₂) := by
                  rw [h₁, h₂, TensorProduct.smul_tmul', TensorProduct.smul_tmul,
                    TensorProduct.smul_tmul', TensorProduct.smul_tmul,
                    TensorProduct.tmul_add]
      have himg0 : (1 : K) ⊗ₜ[O] (resDual p) = 0 := by
        have h1 : LinearMap.baseChange K resDual ((s : O) • z) = 0 := by
          have hsmul : (s : O) • z = (algebraMap O K (s : O)) • z :=
            (IsScalarTower.algebraMap_smul K (s : O) z).symm
          rw [hsmul, map_smul, hz, smul_zero]
        rwa [hsp, LinearMap.baseChange_tmul] at h1
      let eK : K ≃ₗ[O] Localization (nonZeroDivisors O) :=
        (IsLocalization.algEquiv (nonZeroDivisors O) K
          (Localization (nonZeroDivisors O))).toLinearEquiv
      have himgLoc : (1 : Localization (nonZeroDivisors O)) ⊗ₜ[O] (resDual p) = 0 := by
        have he1 : eK 1 = 1 :=
          map_one (IsLocalization.algEquiv (nonZeroDivisors O) K (Localization (nonZeroDivisors O)))
        have hr0 := congrArg (eK.rTensor (iwasawaCoinvariants O X_Iw)) himg0
        rw [map_zero, LinearEquiv.rTensor_tmul, he1] at hr0
        exact hr0
      have hloc := (LocalizedModule.equivTensorProduct (nonZeroDivisors O)
        (iwasawaCoinvariants O X_Iw)).symm.map_eq_zero_iff.mpr himgLoc
      rw [LocalizedModule.equivTensorProduct_symm_apply_tmul_one,
        ← LocalizedModule.zero_mk (1 : nonZeroDivisors O), LocalizedModule.mk_eq] at hloc
      obtain ⟨t, htp⟩ := hloc
      simp only [one_smul, smul_zero, Submonoid.smul_def] at htp
      have hkerMem : (t : O) • p ∈ LinearMap.ker resDual := by
        rw [LinearMap.mem_ker, map_smul]
        exact htp
      obtain ⟨r, hrp⟩ := @hker ⟨(t : O) • p, hkerMem⟩
      have hkill : ((r * t : nonZeroDivisors O) : O) • p = 0 := by
        rw [Submonoid.coe_mul, mul_smul]
        exact congrArg Subtype.val hrp
      have hsK : algebraMap O K (s : O) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
      have hrtK : algebraMap O K ((r * t : nonZeroDivisors O) : O) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (r * t).2
      have h1p : (1 : K) ⊗ₜ[O] p = 0 := by
        have h1 : (1 : K) =
            ((r * t : nonZeroDivisors O) : O) •
              (algebraMap O K ((r * t : nonZeroDivisors O) : O))⁻¹ := by
          rw [Algebra.smul_def, mul_inv_cancel₀ hrtK]
        rw [h1, TensorProduct.smul_tmul, hkill, TensorProduct.tmul_zero]
      have hsz : (algebraMap O K (s : O)) • z = 0 := by
        rw [IsScalarTower.algebraMap_smul, hsp, h1p]
      exact (smul_eq_zero_iff_right hsK).mp hsz
    exact hinjL.comp eDual.injective

/-- **Mazur–Greenberg control descent to Bloch–Kato Selmer vanishing (Kato 2004, Theorem 14.2(3)).**
Given a `MazurGreenbergControlDatum O K X_Iw Sel_V` with `O ↪ K` injective, if `X_Iw` is finitely
generated `O⟦X⟧`-torsion and `(charPoly O X_Iw).eval 0 ≠ 0`, then `Sel_V` is `Subsingleton`
(`H¹_f(ℚ, V_{f,p}(j)) = 0`) (`thm:kato-bloch-kato-selmer-vanishing`). -/
theorem blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero
    {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K))
    {X_Iw Sel_V : Type*} [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw] [Module.Finite O⟦X⟧ X_Iw]
    [AddCommGroup Sel_V] [Module K Sel_V]
    (D : MazurGreenbergControlDatum O K X_Iw Sel_V)
    (hX : Module.IsTorsion O⟦X⟧ X_Iw)
    (heval : (TauCeti.Iwasawa.charPoly O X_Iw).eval 0 ≠ 0) :
    Subsingleton Sel_V := by
  have _ : Subsingleton (TensorProduct O K (iwasawaCoinvariants O X_Iw)) :=
    augmentationControl_tensor_coinvariants_subsingleton hinj hX heval
  have _ : Subsingleton (Module.Dual K Sel_V) :=
    D.injective_controlDual.subsingleton
  exact subsingleton_of_dual_subsingleton K

/-- Specialization of `blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero` to
`K = FractionRing O` (`thm:kato-bloch-kato-selmer-vanishing`). -/
theorem blochKatoSelmer_fractionRing_subsingleton_of_charPoly_eval_zero_ne_zero
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    {X_Iw Sel_V : Type*} [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw] [Module.Finite O⟦X⟧ X_Iw]
    [AddCommGroup Sel_V] [Module (FractionRing O) Sel_V]
    (D : MazurGreenbergControlDatum O (FractionRing O) X_Iw Sel_V)
    (hX : Module.IsTorsion O⟦X⟧ X_Iw)
    (heval : (TauCeti.Iwasawa.charPoly O X_Iw).eval 0 ≠ 0) :
    Subsingleton Sel_V :=
  blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero
    (IsFractionRing.injective O (FractionRing O)) D hX heval

/-- **Selmer vanishing from `L_p(0) ≠ 0` and divisibility in `O⟦X⟧[1/ϖ]`.**
If `L_p : O⟦X⟧` has `constantCoeff L_p ≠ 0` and `charPoly O X_Iw` divides `L_p` in
`Localization.Away (PowerSeries.C ϖ)`, then `Sel_V` is `Subsingleton`
(`thm:kato-bloch-kato-selmer-vanishing`). -/
theorem blochKatoSelmer_subsingleton_of_pAdicL_constantCoeff_ne_zero
    {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K))
    {X_Iw Sel_V : Type*} [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw] [Module.Finite O⟦X⟧ X_Iw]
    [AddCommGroup Sel_V] [Module K Sel_V]
    (D : MazurGreenbergControlDatum O K X_Iw Sel_V)
    (hX : Module.IsTorsion O⟦X⟧ X_Iw)
    {L_p : O⟦X⟧} {ϖ : O} (hL0 : PowerSeries.constantCoeff L_p ≠ 0) (hϖ : ϖ ≠ 0)
    (hdiv : algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
        (TauCeti.Iwasawa.charPoly O X_Iw : O⟦X⟧) ∣
      algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) L_p) :
    Subsingleton Sel_V :=
  blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero hinj D hX
    (charPoly_eval_zero_ne_zero_of_dvd_localizationAway hL0 hϖ hdiv)

/-- **Selmer vanishing from `(L_p) ⊆ charIdeal O⟦X⟧ X_Iw` in `O⟦X⟧[1/ϖ]` and `L_p(0) ≠ 0`**
(`thm:kato-bloch-kato-selmer-vanishing`). -/
theorem blochKatoSelmer_subsingleton_of_span_le_charIdeal_localizationAway
    {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K))
    {X_Iw Sel_V : Type*} [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw] [Module.Finite O⟦X⟧ X_Iw]
    [AddCommGroup Sel_V] [Module K Sel_V]
    (D : MazurGreenbergControlDatum O K X_Iw Sel_V)
    (hX : Module.IsTorsion O⟦X⟧ X_Iw)
    {L_p : O⟦X⟧} {ϖ : O} (hϖ : Irreducible ϖ)
    (hL0 : PowerSeries.constantCoeff L_p ≠ 0)
    (hle : Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))) (Ideal.span {L_p}) ≤
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_Iw)) :
    Subsingleton Sel_V :=
  blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero hinj D hX
    (charPoly_eval_zero_ne_zero_of_span_le_charIdeal_localizationAway hϖ hX hL0 hle)

/-! ### 5. Explicit `p`-Adic Euler Multiplier and Kato §16.6 Interpolation -/

/-- Explicit `p`-adic Euler multiplier
`e_p(f, j) = (1 - α_p⁻¹ * p_val ^ (j - 1)) * (1 - χ_p * α_p⁻¹ * p_val ^ (k - j - 1))`
at a critical integer `1 ≤ j ≤ k - 1` (`j + 1 ≤ k`) for an allowable Hecke root `α_p ≠ 0` and
nebentypus value `χ_p = ε(p)` (Kato 2004, §16.6; Mazur–Tate–Teitelbaum 1986, §14)
(`def:exceptional-euler-factor`). -/
@[expose] def exceptionalEulerFactor {K : Type*} [Field K] (α_p χ_p p_val : K) (k j : ℕ) : K :=
  (1 - α_p⁻¹ * p_val ^ (j - 1)) * (1 - χ_p * α_p⁻¹ * p_val ^ (k - j - 1))

/-- For a weight-`2` modular form with trivial nebentypus (`χ_p = 1`) at the central critical point
`j = 1`, `exceptionalEulerFactor α_p 1 p_val 2 1 = (1 - α_p⁻¹) ^ 2`
(`cor:exceptional-euler-factor-nonvanishing`). -/
@[simp]
theorem exceptionalEulerFactor_weightTwo_central {K : Type*} [Field K] (α_p p_val : K) :
    exceptionalEulerFactor α_p 1 p_val 2 1 = (1 - α_p⁻¹) ^ 2 := by
  simp [exceptionalEulerFactor, sq]

/-- Cleared-denominator polynomial form of `exceptionalEulerFactor` when `α_p ≠ 0`
(`cor:exceptional-euler-factor-nonvanishing`). -/
theorem mul_sq_exceptionalEulerFactor {K : Type*} [Field K]
    {α_p : K} (hα : α_p ≠ 0) (χ_p p_val : K) (k j : ℕ) :
    α_p ^ 2 * exceptionalEulerFactor α_p χ_p p_val k j =
      (α_p - p_val ^ (j - 1)) * (α_p - χ_p * p_val ^ (k - j - 1)) := by
  rw [exceptionalEulerFactor]
  have hαinv : α_p * α_p⁻¹ = 1 := mul_inv_cancel₀ hα
  have h1 : α_p * (1 - α_p⁻¹ * p_val ^ (j - 1)) = α_p - p_val ^ (j - 1) := by
    linear_combination -p_val ^ (j - 1) * hαinv
  have h2 : α_p * (1 - χ_p * α_p⁻¹ * p_val ^ (k - j - 1)) =
      α_p - χ_p * p_val ^ (k - j - 1) := by
    linear_combination -χ_p * p_val ^ (k - j - 1) * hαinv
  calc
    α_p ^ 2 * ((1 - α_p⁻¹ * p_val ^ (j - 1)) * (1 - χ_p * α_p⁻¹ * p_val ^ (k - j - 1)))
        = (α_p * (1 - α_p⁻¹ * p_val ^ (j - 1))) *
            (α_p * (1 - χ_p * α_p⁻¹ * p_val ^ (k - j - 1))) := by
          ring
    _ = (α_p - p_val ^ (j - 1)) * (α_p - χ_p * p_val ^ (k - j - 1)) := by
          rw [h1, h2]

/-- Nonvanishing criterion for `exceptionalEulerFactor` when `α_p ≠ 0`: it is nonzero if and only if
neither `α_p = p_val ^ (j - 1)` nor `α_p = χ_p * p_val ^ (k - j - 1)` occurs
(`cor:exceptional-euler-factor-nonvanishing`). -/
theorem exceptionalEulerFactor_ne_zero_iff {K : Type*} [Field K]
    {α_p : K} (hα : α_p ≠ 0) (χ_p p_val : K) (k j : ℕ) :
    exceptionalEulerFactor α_p χ_p p_val k j ≠ 0 ↔
      α_p ≠ p_val ^ (j - 1) ∧ α_p ≠ χ_p * p_val ^ (k - j - 1) := by
  have hsq : α_p ^ 2 ≠ 0 := pow_ne_zero 2 hα
  rw [← mul_ne_zero_iff_right hsq, mul_comm _ (α_p ^ 2), mul_sq_exceptionalEulerFactor hα,
    mul_ne_zero_iff, sub_ne_zero, sub_ne_zero]

/-- Interpolation equivalence at `X = 0`: when `algebraMap O K (constantCoeff L_p) =
exceptionalEulerFactor α_p χ_p p_val k j * L_alg` along an injective `algebraMap O K`, one has
`constantCoeff L_p ≠ 0 ↔ exceptionalEulerFactor α_p χ_p p_val k j ≠ 0 ∧ L_alg ≠ 0`
(`cor:exceptional-euler-factor-nonvanishing`). -/
theorem augmentationControl_pAdicL_eval_zero_ne_zero_iff
    {O K : Type*} [CommRing O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K))
    {L_p : O⟦X⟧} {α_p χ_p p_val L_alg : K} {k j : ℕ}
    (hinterp : algebraMap O K (PowerSeries.constantCoeff L_p) =
      exceptionalEulerFactor α_p χ_p p_val k j * L_alg) :
    PowerSeries.constantCoeff L_p ≠ 0 ↔
      exceptionalEulerFactor α_p χ_p p_val k j ≠ 0 ∧ L_alg ≠ 0 := by
  rw [← map_ne_zero_iff (algebraMap O K) hinj, hinterp, mul_ne_zero_iff]

/-- **End-to-end Kato Theorem 14.2(3) Selmer vanishing from `e_p(f, j) ≠ 0` and `L_alg ≠ 0`.**
Combining `MazurGreenbergControlDatum`, `(L_p) ⊆ charIdeal O⟦X⟧ X_Iw` in `O⟦X⟧[1/ϖ]`, and the
`p`-adic interpolation specialization `L_p(0) = e_p(f, j) L_alg` with `e_p(f, j) ≠ 0` and
`L_alg ≠ 0` yields `Subsingleton Sel_V` (`cor:exceptional-euler-factor-nonvanishing`). -/
theorem blochKatoSelmer_subsingleton_of_lAlg_ne_zero
    {O K : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Field K] [Algebra O K]
    (hinj : Function.Injective (algebraMap O K))
    {X_Iw Sel_V : Type*} [AddCommGroup X_Iw] [Module O⟦X⟧ X_Iw] [Module.Finite O⟦X⟧ X_Iw]
    [AddCommGroup Sel_V] [Module K Sel_V]
    (D : MazurGreenbergControlDatum O K X_Iw Sel_V)
    (hX : Module.IsTorsion O⟦X⟧ X_Iw)
    {L_p : O⟦X⟧} {ϖ : O} (hϖ : Irreducible ϖ)
    {α_p χ_p p_val L_alg : K} {k j : ℕ}
    (hinterp : algebraMap O K (PowerSeries.constantCoeff L_p) =
      exceptionalEulerFactor α_p χ_p p_val k j * L_alg)
    (heuler : exceptionalEulerFactor α_p χ_p p_val k j ≠ 0)
    (hLalg : L_alg ≠ 0)
    (hle : Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))) (Ideal.span {L_p}) ≤
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_Iw)) :
    Subsingleton Sel_V := by
  have hL0 : PowerSeries.constantCoeff L_p ≠ 0 :=
    (augmentationControl_pAdicL_eval_zero_ne_zero_iff hinj hinterp).mpr ⟨heuler, hLalg⟩
  exact blochKatoSelmer_subsingleton_of_span_le_charIdeal_localizationAway hinj D hX hϖ hL0 hle

/-! ### 6. Concrete Unconditional `ℤ_[p]` Producers and Two Sharpness Obstructions -/

private lemma isDistinguishedAt_X_sub_C {O : Type*} [CommRing O] [IsLocalRing O]
    {c : O} (hc : c ∈ maximalIdeal O) :
    (Polynomial.X - Polynomial.C c : O[X]).IsDistinguishedAt (maximalIdeal O) := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C c⟩
  rw [Polynomial.natDegree_X_sub_C] at hk
  have hk0 : k = 0 := Nat.lt_one_iff.mp hk
  subst hk0
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  exact neg_mem hc

private lemma coe_X_sub_C_eq {O : Type*} [CommRing O] (c : O) :
    ((Polynomial.X - Polynomial.C c : O[X]) : O⟦X⟧) = PowerSeries.X - PowerSeries.C c := by
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]

private lemma X_sub_C_ne_zero {O : Type*} [CommRing O] [Nontrivial O] (c : O) :
    (PowerSeries.X - PowerSeries.C c : O⟦X⟧) ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) h0
  simp at h1

private lemma charPoly_quotient_X_sub_C {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {c : O} (hc : c ∈ maximalIdeal O) :
    TauCeti.Iwasawa.charPoly O (O⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C c}) =
      Polynomial.X - Polynomial.C c := by
  have hdist := isDistinguishedAt_X_sub_C hc
  have hirr : Irreducible (Polynomial.X - Polynomial.C c : O[X]) :=
    Polynomial.irreducible_X_sub_C c
  have h := TauCeti.Iwasawa.charPoly_quotient_span_pow hdist hirr 1
  rw [pow_one, coe_X_sub_C_eq] at h
  exact h

private lemma algebraMap_padicInt_padic_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap ℤ_[p] ℚ_[p]) := by
  rw [PadicInt.algebraMap_eq_coe_ringHom]
  exact PadicInt.isEmbedding_coe_ringHom.injective

/-- **Producer 1 carrier (`X - p` in `ℤ_[p]⟦X⟧`)**: cyclic torsion Iwasawa module with `μ = 0`,
`λ = 1`, non-zero finite coinvariants `≃ ℤ_[p] ⧸ (p)`, and vanishing rational Selmer space
(`prop:augmentation-control-producers`). -/
abbrev augmentationControlLinearModule (p : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}

/-- **Producer 1 `MazurGreenbergControlDatum`** on `augmentationControlLinearModule p`
(`prop:augmentation-control-producers`). -/
@[expose] noncomputable def augmentationControlLinearControlDatum (p : ℕ) [Fact p.Prime] :
    MazurGreenbergControlDatum ℤ_[p] ℚ_[p] (augmentationControlLinearModule p)
      (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlLinearModule p)) :=
  MazurGreenbergControlEmbedding.canonical ℤ_[p] ℚ_[p] (augmentationControlLinearModule p)

/-- **Producer 1 theorem (`X - p` in `ℤ_[p]⟦X⟧`)**: `augmentationControlLinearModule p` is finitely
generated `ℤ_[p]⟦X⟧`-torsion with `charPoly = X - p`, `(charPoly).eval 0 = -p ≠ 0`, non-trivial
finite coinvariants of cardinality `p`, `Subsingleton` rationalized coinvariants, and `Subsingleton`
rational Selmer space (`prop:augmentation-control-producers`). -/
private theorem augmentationControl_linear_witness (p : ℕ) [Fact p.Prime] :
    Module.IsTorsion ℤ_[p]⟦X⟧ (augmentationControlLinearModule p) ∧
      (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlLinearModule p)).eval 0 = -(p : ℤ_[p]) ∧
      -(p : ℤ_[p]) ≠ 0 ∧
      Nat.card (iwasawaCoinvariants ℤ_[p] (augmentationControlLinearModule p)) = p ∧
      Subsingleton (TensorProduct ℤ_[p] ℚ_[p]
        (iwasawaCoinvariants ℤ_[p] (augmentationControlLinearModule p))) ∧
      Subsingleton (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlLinearModule p)) := by
  have hpMem : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have htor : Module.IsTorsion ℤ_[p]⟦X⟧ (augmentationControlLinearModule p) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero (p : ℤ_[p])))
  have hchar : TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlLinearModule p) =
      Polynomial.X - Polynomial.C (p : ℤ_[p]) :=
    charPoly_quotient_X_sub_C hpMem
  have hevalEq : (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlLinearModule p)).eval 0 =
      -(p : ℤ_[p]) := by
    rw [hchar, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have hnegP : -(p : ℤ_[p]) ≠ 0 :=
    neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hevalNe : (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlLinearModule p)).eval 0 ≠ 0 :=
    hevalEq ▸ hnegP
  have hcard : Nat.card (iwasawaCoinvariants ℤ_[p] (augmentationControlLinearModule p)) = p := by
    rw [Nat.card_congr (iwasawaCoinvariantsQuotientSpanEquiv ℤ_[p]
      (PowerSeries.X - PowerSeries.C (p : ℤ_[p]))).toEquiv]
    have hcc : PowerSeries.constantCoeff
        (PowerSeries.X - PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) = -(p : ℤ_[p]) := by
      rw [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub]
    have hspan : Ideal.span {-(p : ℤ_[p])} = maximalIdeal ℤ_[p] ^ 1 := by
      rw [pow_one, Ideal.span_singleton_neg, PadicInt.maximalIdeal_eq_span_p]
    rw [hcc, Nat.card_congr (Submodule.quotEquivOfEq _ _ hspan).toEquiv,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow 1,
      PadicInt.card_residueField, pow_one]
  refine ⟨htor, hevalEq, hnegP, hcard, ?_, ?_⟩
  · exact augmentationControl_tensor_coinvariants_subsingleton
      (algebraMap_padicInt_padic_injective p) htor hevalNe
  · exact blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero
      (algebraMap_padicInt_padic_injective p) (augmentationControlLinearControlDatum p) htor hevalNe

/-- **Producer 2 carrier (`p * (X - p^2)` in `ℤ_[p]⟦X⟧`)**: higher-length cyclic torsion Iwasawa
module with positive vertical invariant `μ = 1`, horizontal invariant `λ = 1`, coinvariants of
cardinality `p ^ 3`, and vanishing rational Selmer space (`prop:augmentation-control-producers`). -/
abbrev augmentationControlPositiveMuModule (p : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p]⟦X⟧ ⧸ Ideal.span
    {PowerSeries.C (p : ℤ_[p]) * (PowerSeries.X - PowerSeries.C ((p : ℤ_[p]) ^ 2))}

/-- **Producer 2 `MazurGreenbergControlDatum`** on `augmentationControlPositiveMuModule p`
(`prop:augmentation-control-producers`). -/
@[expose] noncomputable def augmentationControlPositiveMuControlDatum (p : ℕ) [Fact p.Prime] :
    MazurGreenbergControlDatum ℤ_[p] ℚ_[p] (augmentationControlPositiveMuModule p)
      (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlPositiveMuModule p)) :=
  MazurGreenbergControlEmbedding.canonical ℤ_[p] ℚ_[p] (augmentationControlPositiveMuModule p)

/-- **Producer 2 theorem (`p * (X - p^2)` in `ℤ_[p]⟦X⟧`)**: `augmentationControlPositiveMuModule p`
has `muInvariant = 1`, `charPoly = X - p^2` (`eval 0 = -p^2 ≠ 0`), coinvariants of cardinality
`p ^ 3`, and `Subsingleton` rational Selmer space (`prop:augmentation-control-producers`). -/
private theorem augmentationControl_positiveMu_witness (p : ℕ) [Fact p.Prime] :
    Module.IsTorsion ℤ_[p]⟦X⟧ (augmentationControlPositiveMuModule p) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (augmentationControlPositiveMuModule p) = 1 ∧
      (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlPositiveMuModule p)).eval 0 =
        -((p : ℤ_[p]) ^ 2) ∧
      Nat.card (iwasawaCoinvariants ℤ_[p] (augmentationControlPositiveMuModule p)) = p ^ 3 ∧
      Subsingleton (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlPositiveMuModule p)) := by
  let a : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p])
  let b : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C ((p : ℤ_[p]) ^ 2)
  have hpNe : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have ha0 : a ∈ nonZeroDivisors ℤ_[p]⟦X⟧ :=
    mem_nonZeroDivisors_of_ne_zero
      ((map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr hpNe)
  have hb0 : b ∈ nonZeroDivisors ℤ_[p]⟦X⟧ :=
    mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero ((p : ℤ_[p]) ^ 2))
  have htor : Module.IsTorsion ℤ_[p]⟦X⟧ (augmentationControlPositiveMuModule p) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self (a * b)) (mul_mem ha0 hb0)
  have htorA : Module.IsTorsion ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {a}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self a) ha0
  have htorB : Module.IsTorsion ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {b}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self b) hb0
  have hp2Mem : ((p : ℤ_[p]) ^ 2) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, sq]
    exact dvd_mul_right (p : ℤ_[p]) (p : ℤ_[p])
  have hmu : TauCeti.Iwasawa.muInvariant ℤ_[p] (augmentationControlPositiveMuModule p) = 1 := by
    rw [TauCeti.Iwasawa.muInvariant_eq_charDivisor htor,
      TauCeti.Iwasawa.charDivisor_quotient_span_singleton_mul ha0 hb0, Finsupp.add_apply,
      ← TauCeti.Iwasawa.muInvariant_eq_charDivisor htorA,
      ← TauCeti.Iwasawa.muInvariant_eq_charDivisor htorB]
    have hmuA : TauCeti.Iwasawa.muInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {a}) = 1 := by
      have h1 := TauCeti.Iwasawa.muInvariant_quotient_span_C_pow (PadicInt.irreducible_p (p := p)) 1
      rwa [pow_one] at h1
    have hmuB : TauCeti.Iwasawa.muInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {b}) = 0 := by
      refine TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun hle ↦ ?_
      have hmem := TauCeti.Iwasawa.mem_verticalPrime_iff.mp
        (hle (Ideal.mem_span_singleton_self b)) 1
      have hcoeff1 : PowerSeries.coeff 1 b = 1 := by
        change PowerSeries.coeff 1 (PowerSeries.X - PowerSeries.C ((p : ℤ_[p]) ^ 2)) = 1
        rw [map_sub, PowerSeries.coeff_one_X, PowerSeries.coeff_C,
          ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, sub_zero]
      rw [hcoeff1] at hmem
      exact (maximalIdeal.isMaximal ℤ_[p]).ne_top (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
    rw [hmuA, hmuB, add_zero]
  have hchar : TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlPositiveMuModule p) =
      Polynomial.X - Polynomial.C ((p : ℤ_[p]) ^ 2) := by
    rw [TauCeti.Iwasawa.charPoly_eq_prod_charDivisor htor,
      TauCeti.Iwasawa.charDivisor_quotient_span_singleton_mul ha0 hb0,
      Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
      ← TauCeti.Iwasawa.charPoly_eq_prod_charDivisor htorA,
      ← TauCeti.Iwasawa.charPoly_eq_prod_charDivisor htorB]
    have hcharA : TauCeti.Iwasawa.charPoly ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {a}) = 1 := by
      have h1 := TauCeti.Iwasawa.charPoly_quotient_span_C_pow (PadicInt.irreducible_p (p := p)) 1
      rwa [pow_one] at h1
    have hcharB : TauCeti.Iwasawa.charPoly ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {b}) =
        Polynomial.X - Polynomial.C ((p : ℤ_[p]) ^ 2) :=
      charPoly_quotient_X_sub_C hp2Mem
    rw [hcharA, hcharB, one_mul]
  have hevalEq :
      (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlPositiveMuModule p)).eval 0 =
        -((p : ℤ_[p]) ^ 2) := by
    rw [hchar, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
  have hevalNe :
      (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlPositiveMuModule p)).eval 0 ≠ 0 := by
    rw [hevalEq]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hpNe)
  have hcard :
      Nat.card (iwasawaCoinvariants ℤ_[p] (augmentationControlPositiveMuModule p)) = p ^ 3 := by
    rw [Nat.card_congr (iwasawaCoinvariantsQuotientSpanEquiv ℤ_[p] (a * b)).toEquiv]
    have hcc : PowerSeries.constantCoeff (a * b) = -((p : ℤ_[p]) ^ 3) := by
      simp only [a, b, map_mul, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X]
      ring
    have hspan : Ideal.span {-((p : ℤ_[p]) ^ 3)} = maximalIdeal ℤ_[p] ^ 3 := by
      rw [Ideal.span_singleton_neg, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
    rw [hcc, Nat.card_congr (Submodule.quotEquivOfEq _ _ hspan).toEquiv,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow 3,
      PadicInt.card_residueField]
  refine ⟨htor, hmu, hevalEq, hcard, ?_⟩
  exact blochKatoSelmer_subsingleton_of_charPoly_eval_zero_ne_zero
    (algebraMap_padicInt_padic_injective p) (augmentationControlPositiveMuControlDatum p)
    htor hevalNe

/-- **Sharpness Obstruction 1 carrier (`X` in `ℤ_[p]⟦X⟧`)**: torsion Iwasawa module whose
characteristic polynomial `X` vanishes at `X = 0` (modeling BSD / Bloch–Kato analytic rank `1`)
(`thm:augmentation-control-sharpness`). -/
abbrev augmentationControlRankOneModule (p : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧)}

/-- **`MazurGreenbergControlDatum` on `augmentationControlRankOneModule p`**, demonstrating that
`MazurGreenbergControlDatum` holds genuinely even when `Sel_V` is nonzero
(`thm:augmentation-control-sharpness`). -/
@[expose] noncomputable def augmentationControlRankOneControlDatum (p : ℕ) [Fact p.Prime] :
    MazurGreenbergControlDatum ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p)
      (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p)) :=
  MazurGreenbergControlEmbedding.canonical ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p)

/-- **Sharpness Obstruction 1 (Order of vanishing at `X = 0`)**: for
`X_Iw = ℤ_[p]⟦X⟧ ⧸ Ideal.span {X}`, `X_Iw` is finitely generated `ℤ_[p]⟦X⟧`-torsion and admits
`augmentationControlRankOneControlDatum p`, yet `(charPoly ℤ_[p] X_Iw).eval 0 = 0`, its
coinvariants `≃ ℤ_[p]` are NOT `ℤ_[p]`-torsion, and `canonicalSelmerSpace` has `ℚ_[p]`-dimension
`1` (`¬ Subsingleton`) (`thm:augmentation-control-sharpness`). -/
theorem augmentationControl_rankOne_obstruction (p : ℕ) [Fact p.Prime] :
    Module.IsTorsion ℤ_[p]⟦X⟧ (augmentationControlRankOneModule p) ∧
      (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlRankOneModule p)).eval 0 = 0 ∧
      ¬ Module.IsTorsion ℤ_[p] (iwasawaCoinvariants ℤ_[p] (augmentationControlRankOneModule p)) ∧
      Module.finrank ℚ_[p]
        (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p)) = 1 ∧
      ¬ Subsingleton (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p)) := by
  have htor : Module.IsTorsion ℤ_[p]⟦X⟧ (augmentationControlRankOneModule p) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self PowerSeries.X)
      (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
  have hchar : TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlRankOneModule p) =
      Polynomial.X := by
    have h0Mem : (0 : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := Submodule.zero_mem _
    have h := charPoly_quotient_X_sub_C h0Mem
    rw [map_zero, sub_zero, map_zero, sub_zero] at h
    exact h
  have heval0 :
      (TauCeti.Iwasawa.charPoly ℤ_[p] (augmentationControlRankOneModule p)).eval 0 = 0 := by
    rw [hchar, Polynomial.eval_X]
  have hnotTor :
      ¬ Module.IsTorsion ℤ_[p]
          (iwasawaCoinvariants ℤ_[p] (augmentationControlRankOneModule p)) := by
    intro hT
    let e := iwasawaCoinvariantsQuotientXEquiv ℤ_[p]
    obtain ⟨c, hc⟩ := @hT (e.symm 1)
    change (c : ℤ_[p]) • e.symm 1 = 0 at hc
    have hc1 : (c : ℤ_[p]) = 0 := by
      have hmap := congrArg e hc
      simp [map_smul] at hmap
    exact nonZeroDivisors.ne_zero c.2 hc1
  let eW : TensorProduct ℤ_[p] ℚ_[p]
      (iwasawaCoinvariants ℤ_[p] (augmentationControlRankOneModule p)) ≃ₗ[ℚ_[p]] ℚ_[p] :=
    (LinearEquiv.baseChange ℤ_[p] ℚ_[p]
      (iwasawaCoinvariants ℤ_[p] (augmentationControlRankOneModule p)) ℤ_[p]
      (iwasawaCoinvariantsQuotientXEquiv ℤ_[p])).trans
      (Algebra.TensorProduct.rid ℤ_[p] ℚ_[p] ℚ_[p]).toLinearEquiv
  let eSel : canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p) ≃ₗ[ℚ_[p]]
      Module.Dual ℚ_[p] ℚ_[p] :=
    eW.dualMap.symm
  let eSelQp : canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p) ≃ₗ[ℚ_[p]]
      ℚ_[p] :=
    eSel.trans (LinearMap.ringLmapEquivSelf ℚ_[p] ℚ_[p] ℚ_[p])
  have hfinrank : Module.finrank ℚ_[p]
      (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p)) = 1 := by
    rw [LinearEquiv.finrank_eq eSelQp, Module.finrank_self]
  have hnotSub :
      ¬ Subsingleton (canonicalSelmerSpace ℤ_[p] ℚ_[p] (augmentationControlRankOneModule p)) := by
    intro _
    have _ : Subsingleton ℚ_[p] := eSelQp.symm.injective.subsingleton
    exact one_ne_zero (Subsingleton.elim (1 : ℚ_[p]) 0)
  exact ⟨htor, heval0, hnotTor, hfinrank, hnotSub⟩

/-- **Sharpness Obstruction 2 (Mazur–Tate–Teitelbaum exceptional `p`-adic zero)**: for any prime `p`
and critical parameters `1 ≤ j`, `j + 1 ≤ k`, choosing the Steinberg/exceptional Hecke root
`α_p = (p : ℚ_[p]) ^ (j - 1) ≠ 0` and nonvanishing algebraic `L`-ratio `L_alg = 1 ≠ 0` causes
`exceptionalEulerFactor α_p χ_p (p : ℚ_[p]) k j = 0` (with critical exponent sum
`(j - 1) + (k - j - 1) + 2 = k`), forcing every `L_p : ℤ_[p]⟦X⟧` satisfying the interpolation
specialization at `X = 0` (witnessed concretely by `L_p = PowerSeries.X`) to satisfy
`constantCoeff L_p = 0` and `PowerSeries.X ∣ L_p` (`thm:augmentation-control-sharpness`). -/
theorem augmentationControl_exceptionalZero_obstruction (p : ℕ) [Fact p.Prime]
    (χ_p : ℚ_[p]) {k j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j + 1 ≤ k) :
    let p_val : ℚ_[p] := (p : ℚ_[p])
    let α_p : ℚ_[p] := p_val ^ (j - 1)
    let L_alg : ℚ_[p] := 1
    (j - 1) + (k - j - 1) + 2 = k ∧
      α_p ≠ 0 ∧ L_alg ≠ 0 ∧
      exceptionalEulerFactor α_p χ_p p_val k j = 0 ∧
      (∃ L_p : ℤ_[p]⟦X⟧, L_p ≠ 0 ∧
        algebraMap ℤ_[p] ℚ_[p] (PowerSeries.constantCoeff L_p) =
          exceptionalEulerFactor α_p χ_p p_val k j * L_alg ∧
        PowerSeries.X ∣ L_p) := by
  intro p_val α_p L_alg
  have hexp : (j - 1) + (k - j - 1) + 2 = k := by
    omega
  have hp0 : p_val ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hα0 : α_p ≠ 0 := pow_ne_zero (j - 1) hp0
  have heuler0 : exceptionalEulerFactor α_p χ_p p_val k j = 0 := by
    rw [exceptionalEulerFactor]
    have hfirst : 1 - α_p⁻¹ * p_val ^ (j - 1) = 0 := by
      change 1 - α_p⁻¹ * α_p = 0
      rw [inv_mul_cancel₀ hα0, sub_self]
    rw [hfirst, zero_mul]
  refine ⟨hexp, hα0, one_ne_zero, heuler0, ⟨PowerSeries.X, PowerSeries.X_ne_zero, ?_, dvd_rfl⟩⟩
  rw [PowerSeries.constantCoeff_X, map_zero, heuler0, zero_mul]

end PaperLib.NumberTheory.Iwasawa.KatoSelmer

end
