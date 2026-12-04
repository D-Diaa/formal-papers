/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.DvrDualLength
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenSouleRegulator
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenTateDuality
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CoatesLichtenbaumTorsion
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.NumberTheory.Padics.DirichletLFunction
public import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
public import TauCeti.RingTheory.FittingIdeal.Basic

import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Herbrand–Ribet / Mazur–Wiles Odd-Character Fitting Ideal and Colength Control

Textbook formalization of the Herbrand–Ribet / Mazur–Wiles odd-character Fitting ideal and
colength control theorem over complete discrete valuation rings $\mathcal{O}$ and abelian CM
number fields $E$, combining the Iwasawa Main Conjecture divisibility
$(L_p(T)) \le \mathrm{char}_{\Lambda}(X_\infty^-)$ with coinvariant specialization modulo
$(T - (\chi_{\mathrm{cyc}}(\gamma)^{2m + 2} - 1))$, global Poitou–Tate / Matlis duality
(`KlingenTateDuality`), and the Bloch–Kato / Perrin-Riou dual exponential regulator relation
(`KlingenSouleRegulator`), all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Complete-DVR Valuation Bridge and Exact Fitting-Ideal Specialization**: identifies
   `IsDiscreteValuationRing.addVal 𝒪 a = emultiplicity ϖ a`, constructs the canonical
   base-change isomorphism $\mathcal{O} \otimes_{\mathcal{O}\llbracket X \rrbracket} M
   \simeq_{\mathcal{O}} M / (X - \alpha) M$ along evaluation at $\alpha \in \mathfrak{m}_𝒪$,
   proves exact Fitting-ideal specialization
   $\mathrm{Fitt}_0^{\mathcal{O}}(M / (X - \alpha) M) = \mathrm{Fitt}_0^\Lambda(M)(\alpha)$,
   and proves Iwasawa descent colength control for both pseudo-null-free modules (via
   `FittingCharacteristic`) and arbitrary torsion modules (via `LambdaTorsionFiniteness`).
2. **Herbrand–Ribet / Mazur–Wiles Odd-Character Fitting and Colength Control**: combines Iwasawa
   Main Conjecture divisibility $(L_p) \le \mathrm{char}(X_\infty^-)$, coinvariant surjection
   $X_\infty^- / (X - (\chi_{\mathrm{cyc}}(\gamma)^{2m + 2} - 1)) \twoheadrightarrow H^2_{-, \psi}$,
   and Poitou–Tate / Matlis duality $\Sha^2_{+, \psi} \simeq_{\mathcal{O}} (H^2_{-, \psi})^\vee$
   to prove:
   - Fitting control $(L_\ell(1 - (2m+2), \psi)) \le
     \mathrm{Fitt}_0^{\mathcal{O}}(\Sha^2_{+, \psi})$ and Stickelberger annihilation
     $L_\ell(1 - (2m+2), \psi) \cdot \Sha^2_{+, \psi} = 0$;
   - exact colength bound
     $\mathrm{length}_{\mathcal{O}}(\Sha^2_{+, \psi}) \le v_\varpi(L_\ell(1 - (2m+2), \psi))$;
   - finiteness, cardinality control, Herbrand–Ribet unit vanishing, global abelian CM sum-over-odd
     character bounds, and the explicit regulator bridge from `KlingenSouleRegulator`.
3. **Concrete Bernoulli Valuations and Ground Evaluations**: proves $\ell$-adic unit/valuation
   bounds for $B_6 = 1/42$ at $\ell = 11, m = 2$, $B_{10} = 5/66$ at $\ell = 19, m = 4$, and
   Kummer's irregular prime $37 \mid \mathrm{num}(B_{32})$ at $\ell = 37, m = 15$, together with
   zero-hypothesis ground realizations achieving both regular vanishing and tight length-$1$
   equality.
4. **Sharpness Counterexamples**: proves unconditionally that dropping any key hypothesis breaks
   control: (i) even $\psi$ forces $L_\ell(1 - (2m+2), \omega^{1-(2m+2)}\psi) = 0$; (ii) the
   trivial/non-primitive character has nonzero simple-pole residue $(1 - 1/\ell)$ at $s = 1$;
   (iii) vanishing specialization $L_p(\alpha_m) = 0$ gives infinite coinvariant length; and
   (iv) pseudo-null modules violate the Fitting/colength bound despite $\mathrm{char} = (1)$.

## References

* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*,
  *Invent. Math.* **76** (1984), 179–330, doi:10.1007/BF01388599.
* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  *Invent. Math.* **34** (1976), 151–162, doi:10.1007/BF01425475.
* J. Herbrand, *Sur les classes des corps circulaires*,
  *J. Math. Pures Appl.* (9) **11** (1932), 417–441.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997.
-/

public section

noncomputable section

open PowerSeries
open PaperLib.Iwasawa.CoatesLichtenbaumTorsion
open PaperLib.Iwasawa.LambdaTorsionFiniteness
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.HerbrandRibetStickelberger
open PadicComplex
open scoped BigOperators Pointwise PowerSeries TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. DVR Valuation Bridge and Exact Iwasawa Coinvariant Fitting Specialization -/

section ValuationAndSpecialization

/-- Higher cyclotomic weight `r = 2 * m + 2`. -/
@[expose] def herbrandRibWeight (m : ℕ) : ℕ :=
  2 * m + 2

/-- Specialization point `α_m = χ_cyc(γ)^{2m + 2} - 1 ∈ 𝔪_𝒪` attached to a principal unit
`u ∈ 1 + 𝔪_𝒪` (representing `χ_cyc(γ)`) and weight parameter `m`. -/
@[expose] def herbrandRibSpecPoint {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    (u : principalUnits 𝒪) (m : ℕ) : 𝒪 :=
  (((u ^ (herbrandRibWeight m) : principalUnits 𝒪) : 𝒪ˣ) : 𝒪) - 1

/-- The specialization point `α_m = u^{2m + 2} - 1` lies in `IsLocalRing.maximalIdeal 𝒪`. -/
theorem herbrandRib_specPoint_mem_maximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    (u : principalUnits 𝒪) (m : ℕ) :
    herbrandRibSpecPoint u m ∈ IsLocalRing.maximalIdeal 𝒪 :=
  coe_sub_one_mem_maximalIdeal (u ^ herbrandRibWeight m)

/-- At the trivial principal unit `1`, the specialization point vanishes: `1^{2m+2} - 1 = 0`. -/
@[simp]
theorem herbrandRib_specPoint_one {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] (m : ℕ) :
    herbrandRibSpecPoint (1 : principalUnits 𝒪) m = 0 := by
  dsimp only [herbrandRibSpecPoint]
  rw [one_pow, OneMemClass.coe_one, Units.val_one, sub_self]

/-- Principal-ideal identification between the cyclotomic twist series
`twistSeries (u^{-(2m+2)}) = u^{-(2m+2)}(1 + X) - 1` and `X - C(u^{2m+2} - 1)`. -/
theorem herbrandRib_span_twistSeries_neg_eq_span_X_sub_C {𝒪 : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] (u : principalUnits 𝒪) (m : ℕ) :
    Ideal.span
        {twistSeries ((((u : 𝒪ˣ) ^ (-(herbrandRibWeight m : ℤ)) : 𝒪ˣ) : 𝒪))} =
      Ideal.span {(PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m) : 𝒪⟦X⟧)} := by
  have h := span_twistSeries_eq_span_X_sub_C
    (((u : 𝒪ˣ) ^ (-(herbrandRibWeight m : ℤ)) : 𝒪ˣ))
  have hinv : ((((u : 𝒪ˣ) ^ (-(herbrandRibWeight m : ℤ)) : 𝒪ˣ))⁻¹ : 𝒪ˣ) =
      ((u ^ herbrandRibWeight m : principalUnits 𝒪) : 𝒪ˣ) := by
    rw [← zpow_neg, neg_neg, zpow_natCast, SubgroupClass.coe_pow]
  simpa only [hinv, herbrandRibSpecPoint] using h

/-- Canonical `𝒪`-linear equivalence between coinvariants modulo `X - C(u^{2m+2} - 1)` and
cyclotomically twisted coinvariants modulo `u^{-(2m+2)}(1 + X) - 1`. -/
@[expose] def herbrandRibQuotSMulTopXSubCEquivTwist {𝒪 M : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    (u : principalUnits 𝒪) (m : ℕ) :
    QuotSMulTop (PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m)) M ≃ₗ[𝒪]
      QuotSMulTop
        (twistSeries ((((u : 𝒪ˣ) ^ (-(herbrandRibWeight m : ℤ)) : 𝒪ˣ) : 𝒪))) M := by
  have hsub :
      ((PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m) : 𝒪⟦X⟧) •
          (⊤ : Submodule 𝒪⟦X⟧ M)) =
        (twistSeries ((((u : 𝒪ˣ) ^ (-(herbrandRibWeight m : ℤ)) : 𝒪ˣ) : 𝒪)) •
          (⊤ : Submodule 𝒪⟦X⟧ M)) := by
    rw [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul,
      herbrandRib_span_twistSeries_neg_eq_span_X_sub_C u m]
  exact (Submodule.quotEquivOfEq _ _ hsub).restrictScalars 𝒪

/-- On quotient classes `[x]`, `herbrandRibQuotSMulTopXSubCEquivTwist` acts as `[x] ↦ [x]`. -/
@[simp]
theorem herbrandRib_quotSMulTop_X_sub_C_equiv_twist_mk {𝒪 M : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    (u : principalUnits 𝒪) (m : ℕ) (x : M) :
    herbrandRibQuotSMulTopXSubCEquivTwist u m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk x :=
  rfl

/-- **Exact valuation identity `addVal 𝒪 a = emultiplicity ϖ a`**: for every discrete valuation
ring `𝒪` with uniformizer `ϖ` (`Irreducible ϖ`) and every `a : 𝒪`, the additive DVR valuation
coincides with the `ϖ`-adic multiplicity `v_ϖ(a)`. -/
theorem herbrandRib_addVal_eq_emultiplicity {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (a : 𝒪) :
    IsDiscreteValuationRing.addVal 𝒪 a = emultiplicity ϖ a := by
  by_cases ha : a = 0
  · subst ha
    rw [IsDiscreteValuationRing.addVal_zero, emultiplicity_zero_right]
  · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    have hadd : IsDiscreteValuationRing.addVal 𝒪 ((u : 𝒪) * ϖ ^ n) = (n : ℕ∞) :=
      IsDiscreteValuationRing.addVal_def' u hϖ n
    have hdvd : ϖ ^ n ∣ (u : 𝒪) * ϖ ^ n := ⟨u, mul_comm _ _⟩
    have hndvd : ¬ ϖ ^ (n + 1) ∣ (u : 𝒪) * ϖ ^ n := by
      rintro ⟨c, hc⟩
      have hcancel : (u : 𝒪) * ϖ ^ n = (ϖ * c) * ϖ ^ n := by
        rw [hc, pow_succ']; ring
      have hu : (u : 𝒪) = ϖ * c := mul_right_cancel₀ (pow_ne_zero n hϖ.ne_zero) hcancel
      exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c * ((u⁻¹ : 𝒪ˣ) : 𝒪), by
        calc ϖ * (c * ((u⁻¹ : 𝒪ˣ) : 𝒪)) = (ϖ * c) * ((u⁻¹ : 𝒪ˣ) : 𝒪) := by ring
          _ = (u : 𝒪) * ((u⁻¹ : 𝒪ˣ) : 𝒪) := by rw [← hu]
          _ = 1 := Units.mul_inv u⟩)
    rw [hadd, (emultiplicity_eq_coe.mpr ⟨hdvd, hndvd⟩).symm]

/-- **Kernel of adic point evaluation**: over any complete local ring `𝒪` and `α ∈ 𝔪_𝒪`,
`ker(evalAtMaximalIdeal hα) = Ideal.span {X - C α}`. -/
theorem herbrandRib_ker_evalAtMaximalIdeal {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] {α : 𝒪}
    (hα : α ∈ IsLocalRing.maximalIdeal 𝒪) :
    RingHom.ker (evalAtMaximalIdeal hα).toRingHom =
      Ideal.span {(PowerSeries.X - PowerSeries.C α : 𝒪⟦X⟧)} := by
  ext f
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Ideal.mem_span_singleton]
  exact (X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero hα f).symm

/-- **DVR colength bound from membership in `Fitt₀`**: for any finitely generated module `N` over
a DVR `𝒪` and any nonzero element `a ∈ TauCeti.fittingIdeal 𝒪 N 0`, `N` is `𝒪`-torsion of finite
length, `a` annihilates `N`, and `Module.length 𝒪 N ≤ IsDiscreteValuationRing.addVal 𝒪 a`. -/
theorem herbrandRib_length_le_addVal_of_mem_fittingIdeal {𝒪 N : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup N] [Module 𝒪 N] [Module.Finite 𝒪 N] {a : 𝒪}
    (ha0 : a ≠ 0) (ha : a ∈ TauCeti.fittingIdeal 𝒪 N 0) :
    a ∈ Module.annihilator 𝒪 N ∧
      Module.IsTorsion 𝒪 N ∧
      Module.length 𝒪 N < ⊤ ∧
      Module.length 𝒪 N ≤ IsDiscreteValuationRing.addVal 𝒪 a := by
  have hann : a ∈ Module.annihilator 𝒪 N := TauCeti.fittingIdeal_zero_le_annihilator ha
  have htors : Module.IsTorsion 𝒪 N := fun x ↦
    ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha0⟩, Module.mem_annihilator.mp hann x⟩
  have hlen_lt : Module.length 𝒪 N < ⊤ := by
    classical
    obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htors
    have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
      rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
    have hlen_eq : Module.length 𝒪 N = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
      rw [e.length_eq, (DirectSum.linearEquivFunOnFintype 𝒪 ι _).length_eq,
        Module.length_pi_of_fintype, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
        IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    rw [hlen_eq]
    exact ENat.natCast_lt_top _
  have hfit : TauCeti.fittingIdeal 𝒪 N 0 =
      IsLocalRing.maximalIdeal 𝒪 ^ (Module.length 𝒪 N).toNat :=
    tateDual_dvr_fittingIdeal_zero_eq_pow hlen_lt
  have hle_ideal : Ideal.span {a} ≤ IsLocalRing.maximalIdeal 𝒪 ^ (Module.length 𝒪 N).toNat := by
    rw [← hfit, Ideal.span_singleton_le_iff_mem]
    exact ha
  have hlen_quot :
      Module.length 𝒪 (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪 ^ (Module.length 𝒪 N).toNat) ≤
        Module.length 𝒪 (𝒪 ⧸ Ideal.span {a}) :=
    (dvr_ideal_le_iff_length_quot_ge).mp hle_ideal
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.natCast_toNat hlen_lt.ne, dvr_length_quotient_span_eq_addVal ha0] at hlen_quot
  exact ⟨hann, htors, hlen_lt, hlen_quot⟩

/-- **Exact base-change equivalence for coinvariants modulo `X - C α`**: equipping `𝒪` with the
`𝒪⟦X⟧`-algebra structure via `evalAtMaximalIdeal hα`, there is a canonical `𝒪`-linear isomorphism
`𝒪 ⊗[𝒪⟦X⟧] M ≃ₗ[𝒪] QuotSMulTop (X - C α) M`, and in particular `QuotSMulTop (X - C α) M` is
finitely generated over `𝒪` whenever `M` is finitely generated over `𝒪⟦X⟧`. -/
theorem herbrandRib_fittingIdeal_quotSMulTop_X_sub_C_eq_map {𝒪 M : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [AddCommGroup M] [Module 𝒪 M] [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] {α : 𝒪} (hα : α ∈ IsLocalRing.maximalIdeal 𝒪) :
    ∃ _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M),
      TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) 0 =
        (TauCeti.fittingIdeal 𝒪⟦X⟧ M 0).map (evalAtMaximalIdeal hα).toRingHom := by
  let ev : 𝒪⟦X⟧ →+* 𝒪 := (evalAtMaximalIdeal hα).toRingHom
  let _ : Algebra 𝒪⟦X⟧ 𝒪 := ev.toAlgebra
  let Q := QuotSMulTop (PowerSeries.X - PowerSeries.C α) M
  let S : Submodule 𝒪⟦X⟧ M := (PowerSeries.X - PowerSeries.C α : 𝒪⟦X⟧) • (⊤ : Submodule 𝒪⟦X⟧ M)
  have hsmul_eval : ∀ (f : 𝒪⟦X⟧) (m : M),
      (Submodule.Quotient.mk (f • m) : Q) = ev f • (Submodule.Quotient.mk m : Q) := fun f m ↦ by
    have hzero : evalAtMaximalIdeal hα (f - PowerSeries.C (ev f)) = 0 := by
      rw [map_sub, evalAtMaximalIdeal_C]; exact sub_self _
    obtain ⟨q, hq⟩ := (X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero hα _).mpr hzero
    have hdiff : f • m - (ev f) • m ∈ S := by
      have hCm : (ev f) • m = PowerSeries.C (ev f) • m := by
        rw [← PowerSeries.algebraMap_eq, algebraMap_smul]
      rw [hCm, ← sub_smul, hq, mul_smul]
      exact Submodule.smul_mem_pointwise_smul (q • m) _ ⊤ Submodule.mem_top
    have hmk : (Submodule.Quotient.mk (f • m) : Q) = Submodule.Quotient.mk ((ev f) • m) :=
      (Submodule.Quotient.eq S).mpr hdiff
    exact hmk
  have hsmul_q : ∀ (f : 𝒪⟦X⟧) (x : Q), f • x = ev f • x := fun f x ↦
    Submodule.Quotient.induction_on S x fun m ↦ hsmul_eval f m
  let bilin : 𝒪 →ₗ[𝒪⟦X⟧] (M →ₗ[𝒪⟦X⟧] Q) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • (Submodule.Quotient.mk m : Q)
          map_add' := fun m₁ m₂ ↦ by rw [Submodule.Quotient.mk_add, smul_add]
          map_smul' := fun f m ↦ by
            simp only [RingHom.id_apply]
            change r • (Submodule.Quotient.mk (f • m) : Q) = f • (r • (Submodule.Quotient.mk m : Q))
            rw [hsmul_eval, hsmul_q, smul_comm] }
      map_add' := fun r₁ r₂ ↦ LinearMap.ext fun m ↦ add_smul r₁ r₂ _
      map_smul' := fun f r ↦ LinearMap.ext fun m ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        change (ev f * r) • (Submodule.Quotient.mk m : Q) = f • (r • (Submodule.Quotient.mk m : Q))
        rw [hsmul_q, mul_smul] }
  let fwd : (𝒪 ⊗[𝒪⟦X⟧] M) →ₗ[𝒪⟦X⟧] Q := TensorProduct.lift bilin
  have hfwd_tmul : ∀ (r : 𝒪) (m : M), fwd (r ⊗ₜ[𝒪⟦X⟧] m) = r • (Submodule.Quotient.mk m : Q) :=
    fun _ _ ↦ rfl
  have hfwd_O : ∀ (s : 𝒪) (t : 𝒪 ⊗[𝒪⟦X⟧] M), fwd (s • t) = s • fwd t := fun s t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul r m =>
      change fwd ((s * r) ⊗ₜ[𝒪⟦X⟧] m) = s • fwd (r ⊗ₜ[𝒪⟦X⟧] m)
      rw [hfwd_tmul, hfwd_tmul, mul_smul]
    | add x y ihx ihy => rw [smul_add, map_add, map_add, smul_add, ihx, ihy]
  let mkT : M →ₗ[𝒪⟦X⟧] (𝒪 ⊗[𝒪⟦X⟧] M) :=
    { toFun := fun m ↦ (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m
      map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add 1 m₁ m₂
      map_smul' := fun f m ↦ by
        simp only [RingHom.id_apply]
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul'] }
  have hkerS : S ≤ LinearMap.ker mkT := by
    rintro _ ⟨m, -, rfl⟩
    rw [LinearMap.mem_ker]
    change (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] ((PowerSeries.X - PowerSeries.C α) • m) = 0
    rw [← TensorProduct.smul_tmul]
    have h0 : (PowerSeries.X - PowerSeries.C α : 𝒪⟦X⟧) • (1 : 𝒪) = 0 := by
      change ev (PowerSeries.X - PowerSeries.C α) * 1 = 0
      rw [mul_one]
      change evalAtMaximalIdeal hα (PowerSeries.X - PowerSeries.C α) = 0
      rw [map_sub, evalAtMaximalIdeal_X, evalAtMaximalIdeal_C, sub_self]
    rw [h0, TensorProduct.zero_tmul]
  let bwd : Q →ₗ[𝒪⟦X⟧] (𝒪 ⊗[𝒪⟦X⟧] M) := Submodule.liftQ S mkT hkerS
  have hbwd_mk : ∀ m : M, bwd (Submodule.Quotient.mk m) = (1 : 𝒪) ⊗ₜ[𝒪⟦X⟧] m := fun _ ↦ rfl
  have hleft : Function.LeftInverse bwd fwd := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul r m =>
      rw [hfwd_tmul]
      have hCr : r • (Submodule.Quotient.mk m : Q) =
          PowerSeries.C r • (Submodule.Quotient.mk m : Q) := by
        rw [← PowerSeries.algebraMap_eq, algebraMap_smul]
      rw [hCr, map_smul, hbwd_mk, TensorProduct.smul_tmul']
      change (ev (PowerSeries.C r) * 1) ⊗ₜ[𝒪⟦X⟧] m = r ⊗ₜ[𝒪⟦X⟧] m
      have hevC : ev (PowerSeries.C r) = r := evalAtMaximalIdeal_C hα r
      rw [hevC, mul_one]
    | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]
  have hright : Function.RightInverse bwd fwd := fun x ↦
    Submodule.Quotient.induction_on S x fun m ↦ by
      rw [hbwd_mk, hfwd_tmul, one_smul]
  let e : (𝒪 ⊗[𝒪⟦X⟧] M) ≃ₗ[𝒪] Q :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      map_add' := map_add fwd
      map_smul' := fun s t ↦ hfwd_O s t }
  have hfinQ : Module.Finite 𝒪 Q := Module.Finite.equiv e
  refine ⟨hfinQ, ?_⟩
  rw [← TauCeti.fittingIdeal_congr e 0,
    TauCeti.fittingIdeal_baseChange (R := 𝒪⟦X⟧) (M := M) 𝒪 0]
  rfl

/-- **Iwasawa Main Conjecture descent to coinvariants (pseudo-null-free case)**:
over a complete DVR `𝒪`, if `X_inf` is a finitely generated torsion pseudo-null-free
`𝒪⟦X⟧`-module satisfying the Iwasawa Main Conjecture divisibility
`Ideal.span {L_p} ≤ charIdeal 𝒪⟦X⟧ X_inf`, then at every `α ∈ 𝔪_𝒪` with
`L_val := evalAtMaximalIdeal hα L_p ≠ 0`:
1. `Ideal.span {L_val} ≤ Fitt₀^𝒪(QuotSMulTop (X - C α) X_inf)`;
2. `Module.length 𝒪 (QuotSMulTop (X - C α) X_inf) ≤ IsDiscreteValuationRing.addVal 𝒪 L_val`;
3. `QuotSMulTop (X - C α) X_inf` is finitely generated and torsion of finite length over `𝒪`. -/
theorem herbrandRib_iwasawa_descent_fitting_and_length_bound {𝒪 X_inf : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [Module.Finite 𝒪⟦X⟧ X_inf] [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    (hX_tors : Module.IsTorsion 𝒪⟦X⟧ X_inf) {L_p : 𝒪⟦X⟧}
    (hIMC : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf)
    {α : 𝒪} (hα : α ∈ IsLocalRing.maximalIdeal 𝒪) (hne : evalAtMaximalIdeal hα L_p ≠ 0) :
    ∃ _ : Module.Finite 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf),
      Ideal.span {evalAtMaximalIdeal hα L_p} ≤
        TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) 0 ∧
      Module.IsTorsion 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) < ⊤ ∧
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) ≤
        IsDiscreteValuationRing.addVal 𝒪 (evalAtMaximalIdeal hα L_p) := by
  have hfit_eq : TauCeti.fittingIdeal 𝒪⟦X⟧ X_inf 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf :=
    (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hX_tors).mpr inferInstance
  obtain ⟨hfinQ, hfitQ⟩ := herbrandRib_fittingIdeal_quotSMulTop_X_sub_C_eq_map (M := X_inf) hα
  have hspan_le : Ideal.span {evalAtMaximalIdeal hα L_p} ≤
      TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) 0 := by
    rw [hfitQ, hfit_eq]
    have hmap : (Ideal.span {L_p}).map (evalAtMaximalIdeal hα).toRingHom =
        Ideal.span {evalAtMaximalIdeal hα L_p} := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [← hmap]
    exact Ideal.map_mono hIMC
  have hmem : evalAtMaximalIdeal hα L_p ∈
      TauCeti.fittingIdeal 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) 0 :=
    (Ideal.span_singleton_le_iff_mem _).mp hspan_le
  obtain ⟨_, htorsQ, hltQ, hleQ⟩ :=
    herbrandRib_length_le_addVal_of_mem_fittingIdeal hne hmem
  exact ⟨hfinQ, hspan_le, htorsQ, hltQ, hleQ⟩

/-- **General Coates–Lichtenbaum Euler-characteristic bound (without pseudo-null-freeness)**:
for any finitely generated torsion `𝒪⟦X⟧`-module `X_inf` with
`Ideal.span {L_p} ≤ charIdeal 𝒪⟦X⟧ X_inf` and `evalAtMaximalIdeal (u^{2m+2} - 1) L_p ≠ 0`,
`length_𝒪(X_inf / (X - α_m) X_inf) ≤ length_𝒪(X_inf[u^{-(2m+2)}(1+X)-1]) + addVal_𝒪(L_p(α_m))`. -/
theorem herbrandRib_iwasawa_eulerChar_bound_general {𝒪 X_inf : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
    [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [Module.Finite 𝒪⟦X⟧ X_inf] (hX_tors : Module.IsTorsion 𝒪⟦X⟧ X_inf) {L_p : 𝒪⟦X⟧}
    (hIMC : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf)
    (u : principalUnits 𝒪) (m : ℕ)
    (hne : evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p ≠ 0) :
    Module.length 𝒪
        (QuotSMulTop (PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m)) X_inf) ≤
      Module.length 𝒪
          (Submodule.torsionBy 𝒪⟦X⟧ X_inf
            (twistSeries (((u ^ (-(herbrandRibWeight m : ℤ)) : principalUnits 𝒪) : 𝒪ˣ) : 𝒪))) +
        IsDiscreteValuationRing.addVal 𝒪
          (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p) := by
  have _ : UniqueFactorizationMonoid 𝒪⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := 𝒪⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨F, hchar⟩ : ∃ F : 𝒪⟦X⟧, TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf = Ideal.span {F} :=
    ⟨_, (Submodule.IsPrincipal.span_singleton_generator _).symm⟩
  have hFL : F ∣ L_p :=
    Ideal.span_singleton_le_span_singleton.mp (hchar ▸ hIMC)
  obtain ⟨q, hq⟩ := hFL
  have hα_eq : (((u ^ (-(-(herbrandRibWeight m : ℤ))) : principalUnits 𝒪) : 𝒪ˣ) : 𝒪) - 1 =
      herbrandRibSpecPoint u m := by
    rw [neg_neg, zpow_natCast]; rfl
  have hev_L : evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p =
      evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) F *
        evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) q := by
    rw [hq, map_mul]
  have hF_ne :
      evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(-(herbrandRibWeight m : ℤ)))))
        F ≠ 0 := by
    rw [evalAtMaximalIdeal_congr hα_eq _ (herbrandRib_specPoint_mem_maximalIdeal u m) F]
    intro h0
    rw [h0, zero_mul] at hev_L
    exact hne hev_L
  have hadd_le :
      IsDiscreteValuationRing.addVal 𝒪
          (evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(-(herbrandRibWeight m : ℤ)))))
            F) ≤
        IsDiscreteValuationRing.addVal 𝒪
          (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p) := by
    rw [evalAtMaximalIdeal_congr hα_eq _ (herbrandRib_specPoint_mem_maximalIdeal u m) F,
      IsDiscreteValuationRing.addVal_le_iff_dvd]
    exact ⟨evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) q, hev_L⟩
  have heul := twisted_eulerChar_length_enat u (-(herbrandRibWeight m : ℤ)) hX_tors hchar hF_ne
  rw [SubgroupClass.coe_zpow] at heul
  rw [(herbrandRibQuotSMulTopXSubCEquivTwist u m).length_eq, heul]
  exact add_le_add le_rfl hadd_le

end ValuationAndSpecialization

/-! ### 2. Herbrand–Ribet / Mazur–Wiles Odd-Character Fitting & Colength Control Theorem -/

section OddCharFittingControl

/-- **Herbrand–Ribet / Mazur–Wiles Odd-Character Fitting Ideal and Colength Control Theorem**:
combining:
- Iwasawa Main Conjecture divisibility `Ideal.span {L_p} ≤ charIdeal 𝒪⟦X⟧ X_inf` for a
  pseudo-null-free finitely generated torsion `𝒪⟦X⟧`-module `X_inf`;
- specialization at `α_m = u^{2m + 2} - 1` (`u = χ_cyc(γ) ∈ principalUnits 𝒪`) with
  `L_val = L_p(α_m) ≠ 0`;
- surjective coinvariant descent `q : QuotSMulTop (X - C α_m) X_inf ↠ H2_minus`; and
- global Poitou–Tate / Matlis duality `ePT : Sha2_plus ≃ₗ[𝒪] tateDualMatlisDual 𝒪 H2_minus`,

we obtain unconditionally:
1. Fitting-ideal inclusion `Ideal.span {L_val} ≤ Fitt₀^𝒪(H2_minus)` and
   `Ideal.span {L_val} ≤ Fitt₀^𝒪(Sha2_plus)`;
2. Stickelberger / Mazur–Wiles annihilation `L_val ∈ Ann_𝒪(Sha2_plus)`;
3. exact duality length equality `length_𝒪(Sha2_plus) = length_𝒪(H2_minus)` and colength bound
   `length_𝒪(Sha2_plus) ≤ addVal_𝒪(L_val) = emultiplicity ϖ L_val`;
4. finiteness, finite generation, torsionness, and cardinality bound
   `#Sha2_plus ≤ #(ResidueField 𝒪)^(addVal_𝒪(L_val)).toNat`;
5. Herbrand–Ribet unit vanishing: `IsUnit L_val → Subsingleton Sha2_plus`. -/
theorem herbrandRib_oddChar_fitting_and_colength_control
    {𝒪 X_inf H2_minus Sha2_plus : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [Module.Finite 𝒪⟦X⟧ X_inf] [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    [AddCommGroup H2_minus] [Module 𝒪 H2_minus]
    [AddCommGroup Sha2_plus] [Module 𝒪 Sha2_plus]
    (hX_tors : Module.IsTorsion 𝒪⟦X⟧ X_inf) {L_p : 𝒪⟦X⟧}
    (hIMC : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf)
    (u : principalUnits 𝒪) (m : ℕ)
    (hne : evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p ≠ 0)
    (q : QuotSMulTop (PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m)) X_inf →ₗ[𝒪]
      H2_minus)
    (hq : Function.Surjective q)
    (ePT : Sha2_plus ≃ₗ[𝒪] tateDualMatlisDual 𝒪 H2_minus) :
    let L_val : 𝒪 := evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p
    ∃ (_ : Module.Finite 𝒪 H2_minus) (_ : Module.Finite 𝒪 Sha2_plus),
      Ideal.span {L_val} ≤ TauCeti.fittingIdeal 𝒪 H2_minus 0 ∧
      Ideal.span {L_val} ≤ TauCeti.fittingIdeal 𝒪 Sha2_plus 0 ∧
      L_val ∈ Module.annihilator 𝒪 Sha2_plus ∧
      Module.length 𝒪 Sha2_plus = Module.length 𝒪 H2_minus ∧
      Module.length 𝒪 Sha2_plus ≤ IsDiscreteValuationRing.addVal 𝒪 L_val ∧
      (∀ {ϖ : 𝒪}, Irreducible ϖ → Module.length 𝒪 Sha2_plus ≤ emultiplicity ϖ L_val) ∧
      Finite Sha2_plus ∧
      Module.IsTorsion 𝒪 Sha2_plus ∧
      Nat.card Sha2_plus ≤
        Nat.card (IsLocalRing.ResidueField 𝒪) ^ (IsDiscreteValuationRing.addVal 𝒪 L_val).toNat ∧
      (IsUnit L_val → Subsingleton Sha2_plus) := by
  intro L_val
  have hα := herbrandRib_specPoint_mem_maximalIdeal u m
  obtain ⟨hfinQ, hspanQ, _, hltQ, hleQ⟩ :=
    herbrandRib_iwasawa_descent_fitting_and_length_bound hX_tors hIMC hα hne
  have hfinH2 : Module.Finite 𝒪 H2_minus := Module.Finite.of_surjective q hq
  have hlenH2_le_Q : Module.length 𝒪 H2_minus ≤
      Module.length 𝒪 (QuotSMulTop (PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m))
        X_inf) :=
    Module.length_le_of_surjective q hq
  have hltH2 : Module.length 𝒪 H2_minus < ⊤ := lt_of_le_of_lt hlenH2_le_Q hltQ
  have hfitH2 : Ideal.span {L_val} ≤ TauCeti.fittingIdeal 𝒪 H2_minus 0 :=
    hspanQ.trans (TauCeti.fittingIdeal_le_of_surjective hq 0)
  have hlenSha_eq : Module.length 𝒪 Sha2_plus = Module.length 𝒪 H2_minus := by
    rw [ePT.length_eq, tateDual_length_matlisDual_eq hltH2]
  have hltSha : Module.length 𝒪 Sha2_plus < ⊤ := hlenSha_eq ▸ hltH2
  obtain ⟨hfinSha_fg, htorsSha⟩ :=
    (tateDual_finiteGeneration_and_torsion_iff (𝒪 := 𝒪) (M := Sha2_plus)).1.mp hltSha
  have hfit_eq : TauCeti.fittingIdeal 𝒪 Sha2_plus 0 = TauCeti.fittingIdeal 𝒪 H2_minus 0 := by
    rw [tateDual_dvr_fittingIdeal_zero_eq_pow hltSha,
      tateDual_dvr_fittingIdeal_zero_eq_pow hltH2, hlenSha_eq]
  have hfitSha : Ideal.span {L_val} ≤ TauCeti.fittingIdeal 𝒪 Sha2_plus 0 := hfit_eq ▸ hfitH2
  have hannSha : L_val ∈ Module.annihilator 𝒪 Sha2_plus :=
    TauCeti.fittingIdeal_zero_le_annihilator
      ((Ideal.span_singleton_le_iff_mem _).mp hfitSha)
  have hlenSha_le : Module.length 𝒪 Sha2_plus ≤ IsDiscreteValuationRing.addVal 𝒪 L_val :=
    hlenSha_eq ▸ hlenH2_le_Q.trans hleQ
  obtain ⟨hfinSha_type, hcardSha⟩ := tateDual_finite_and_natCard_of_length_lt_top hltSha
  have hval_ne_top : IsDiscreteValuationRing.addVal 𝒪 L_val ≠ ⊤ :=
    fun htop ↦ hne (IsDiscreteValuationRing.addVal_eq_top_iff.mp htop)
  have htoNat_le : (Module.length 𝒪 Sha2_plus).toNat ≤
      (IsDiscreteValuationRing.addVal 𝒪 L_val).toNat := by
    have hle_cast : ((Module.length 𝒪 Sha2_plus).toNat : ℕ∞) ≤
        ((IsDiscreteValuationRing.addVal 𝒪 L_val).toNat : ℕ∞) := by
      rwa [ENat.natCast_toNat hltSha.ne, ENat.natCast_toNat hval_ne_top]
    exact ENat.natCast_le_natCast.mp hle_cast
  have hcard_le : Nat.card Sha2_plus ≤
      Nat.card (IsLocalRing.ResidueField 𝒪) ^ (IsDiscreteValuationRing.addVal 𝒪 L_val).toNat := by
    rw [hcardSha]
    exact Nat.pow_le_pow_right Nat.card_pos htoNat_le
  have hunit_vanish : IsUnit L_val → Subsingleton Sha2_plus := fun hu ↦ by
    have hv0 : IsDiscreteValuationRing.addVal 𝒪 L_val = 0 :=
      IsDiscreteValuationRing.addVal_eq_zero_of_unit hu.unit
    have hlen0 : Module.length 𝒪 Sha2_plus = 0 := le_antisymm (hv0 ▸ hlenSha_le) zero_le
    exact Module.length_eq_zero_iff.mp hlen0
  refine ⟨hfinH2, hfinSha_fg, hfitH2, hfitSha, hannSha, hlenSha_eq, hlenSha_le, ?_,
    hfinSha_type, htorsSha, hcard_le, hunit_vanish⟩
  intro ϖ hϖ
  rwa [← herbrandRib_addVal_eq_emultiplicity hϖ L_val]

/-- **Global Abelian CM Odd-Character Sum Control**:
over an abelian CM Galois group `G` (`c^2 = 1`, `c ≠ 1`, `ℓ ≠ 2`, `ℓ ∤ |G|`, full character dual
`Nat.card (G →* 𝒪ˣ) = Fintype.card G`) with global Poitou–Tate Matlis duality
`ePT : Sha2 ≃ₗ[𝒪] tateDualMatlisDual 𝒪 H2` intertwining `ρ_Sha` and the Cartier-sign-twisted dual
`tateDualTwistedContraRep ρ_H2 ε` (`ε c = -1`), if every odd character `ψ : G →* 𝒪ˣ` (`ψ c = -1`)
satisfies Iwasawa Main Conjecture divisibility and coinvariant descent onto
`charIsotypicSubmodule ρ_H2 ψ` at `α_m = u^{2m+2} - 1` with nonzero `L_val ψ`, then:
1. every odd-character dual eigenspace `Sha2^{ε ψ⁻¹}` satisfies
   `Module.length 𝒪 (Sha2^{ε ψ⁻¹}) ≤ addVal 𝒪 (L_val ψ)`;
2. the full plus-part satisfies `Module.length 𝒪 (tateDualPlusPart c ρ_Sha) ≤
   ∑ ψ ∈ S_odd, addVal 𝒪 (L_val ψ)`;
3. over a `ℤ_[ℓ]`-finite free DVR `𝒪`, `Module.length ℤ_[ℓ] (tateDualPlusPart c ρ_Sha) ≤
   finrank ℤ_[ℓ] 𝒪 * ∑ ψ ∈ S_odd, addVal 𝒪 (L_val ψ)`;
4. if every `L_val ψ` (`ψ ∈ S_odd`) is a unit in `𝒪`, then `tateDualPlusPart c ρ_Sha = 0`. -/
theorem herbrandRib_global_abelianCM_colength_control
    {ℓ : ℕ} [Fact ℓ.Prime] {G 𝒪 H2 Sha2 : Type*}
    [Group G] [IsMulCommutative G] [Fintype G]
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    [Algebra ℤ_[ℓ] 𝒪] [Module.Finite ℤ_[ℓ] 𝒪] [Module.Free ℤ_[ℓ] 𝒪]
    [AddCommGroup H2] [Module 𝒪 H2] [AddCommGroup Sha2] [Module 𝒪 Sha2]
    (hℓ2 : ℓ ≠ 2) (hndvd : ¬ (ℓ ∣ Fintype.card G))
    (hchars : Nat.card (G →* 𝒪ˣ) = Fintype.card G)
    {c : G} (hc2 : c ^ 2 = 1) (hc_ne : c ≠ 1)
    (ρ_H2 : G →* (H2 →ₗ[𝒪] H2)) (ρ_Sha : G →* (Sha2 →ₗ[𝒪] Sha2))
    {ε : G →* 𝒪ˣ} (hεc : ε c = -1)
    (ePT : Sha2 ≃ₗ[𝒪] tateDualMatlisDual 𝒪 H2)
    (hequiv : ∀ (g : G) (x : Sha2),
      ePT (ρ_Sha g x) = tateDualTwistedContraRep ρ_H2 ε g (ePT x))
    (hlenH2 : Module.length 𝒪 H2 < ⊤)
    (u : principalUnits 𝒪) (m : ℕ)
    (X_inf : (G →* 𝒪ˣ) → Type*) [∀ ψ, AddCommGroup (X_inf ψ)]
    [∀ ψ, Module 𝒪 (X_inf ψ)] [∀ ψ, Module 𝒪⟦X⟧ (X_inf ψ)]
    [∀ ψ, IsScalarTower 𝒪 𝒪⟦X⟧ (X_inf ψ)] [∀ ψ, Module.Finite 𝒪⟦X⟧ (X_inf ψ)]
    [∀ ψ, TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ (X_inf ψ)]
    (L_p : (G →* 𝒪ˣ) → 𝒪⟦X⟧)
    (hX_tors : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 → Module.IsTorsion 𝒪⟦X⟧ (X_inf ψ))
    (hIMC : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 →
      Ideal.span {L_p ψ} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ (X_inf ψ))
    (hne : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 →
      evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ) ≠ 0)
    (q_desc : ∀ ψ : G →* 𝒪ˣ, ψ c = -1 →
      QuotSMulTop (PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m)) (X_inf ψ) →ₗ[𝒪]
        charIsotypicSubmodule ρ_H2 ψ)
    (hq_surj : ∀ ψ (hψ : ψ c = -1), Function.Surjective (q_desc ψ hψ)) :
    let _ : Module ℤ_[ℓ] (tateDualPlusPart c ρ_Sha) :=
      Module.compHom _ (algebraMap ℤ_[ℓ] 𝒪)
    ∃ S_odd : Finset (G →* 𝒪ˣ),
      2 * S_odd.card = Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      (∀ ψ ∈ S_odd,
        Module.length 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) ≤
          IsDiscreteValuationRing.addVal 𝒪
            (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ))) ∧
      Module.length 𝒪 (tateDualPlusPart c ρ_Sha) ≤
        ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal 𝒪
          (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) ∧
      Module.length ℤ_[ℓ] (tateDualPlusPart c ρ_Sha) ≤
        (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
          ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal 𝒪
            (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) ∧
      ((∀ ψ ∈ S_odd,
          IsUnit (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ))) →
        Subsingleton (tateDualPlusPart c ρ_Sha)) := by
  intro instModZ
  have hprime : ℓ.Prime := Fact.out
  have hnot_dvd_two : ¬ (ℓ ∣ 2) := fun hd ↦
    hℓ2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hprime.ne_one)
  have h2_unit : IsUnit (2 : 𝒪) := by
    have h2p : IsUnit (2 : ℤ_[ℓ]) := by
      change IsUnit ((2 : ℕ) : ℤ_[ℓ])
      exact PadicInt.isUnit_iff.mpr
        (PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr hnot_dvd_two))
    simpa only [map_ofNat] using h2p.map (algebraMap ℤ_[ℓ] 𝒪)
  have hG_unit : IsUnit (Fintype.card G : 𝒪) := by
    have hGp : IsUnit ((Fintype.card G : ℕ) : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr hndvd))
    simpa only [map_natCast] using hGp.map (algebraMap ℤ_[ℓ] 𝒪)
  let H2m := tateDualMinusPart c ρ_H2
  let ρ_H2m : G →* (H2m →ₗ[𝒪] H2m) :=
    { toFun := fun g ↦
        { toFun := fun x ↦ ⟨ρ_H2 g x.1, tateDual_mem_minusPart_iff.mpr <| by
            have hcomm : c * g = g * c := IsMulCommutative.is_comm.comm c g
            have hxc : ρ_H2 c x.1 = -x.1 := tateDual_mem_minusPart_iff.mp x.2
            calc ρ_H2 c (ρ_H2 g x.1) = ρ_H2 (c * g) x.1 := by rw [map_mul]; rfl
              _ = ρ_H2 (g * c) x.1 := by rw [hcomm]
              _ = ρ_H2 g (ρ_H2 c x.1) := by rw [map_mul]; rfl
              _ = ρ_H2 g (-x.1) := by rw [hxc]
              _ = -(ρ_H2 g x.1) := map_neg _ _⟩
          map_add' := fun x y ↦ Subtype.ext (map_add (ρ_H2 g) x.1 y.1)
          map_smul' := fun r x ↦ Subtype.ext (map_smul (ρ_H2 g) r x.1) }
      map_one' := LinearMap.ext fun x ↦ Subtype.ext (by simp)
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun x ↦ Subtype.ext (by
        change ρ_H2 (g₁ * g₂) x.1 = ρ_H2 g₁ (ρ_H2 g₂ x.1); rw [map_mul]; rfl) }
  have hρ_H2m_c : ρ_H2m c = -LinearMap.id :=
    LinearMap.ext fun x ↦ Subtype.ext (tateDual_mem_minusPart_iff.mp x.2)
  obtain ⟨S_odd, hcard_odd, hodd_mem, ⟨eSplit⟩⟩ :=
    exists_odd_isotypic_linearEquiv c ρ_H2m h2_unit hG_unit hchars hc2 hc_ne hρ_H2m_c
  have hsum_val : ∀ (ψ : G →* 𝒪ˣ) (y : H2m),
      (unscaledCharSum ρ_H2m ψ y).1 = unscaledCharSum ρ_H2 ψ y.1 := fun ψ y ↦ by
    change H2m.subtype ((∑ g : G, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ_H2m g) y) =
      (∑ g : G, (((ψ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ_H2 g) y.1
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rfl
  have hiso_sub : ∀ ψ ∈ S_odd,
      Module.length 𝒪 (charIsotypicSubmodule ρ_H2m ψ) =
        Module.length 𝒪 (charIsotypicSubmodule ρ_H2 ψ) := fun ψ hψ ↦ by
    have hψc : ψ c = -1 := hodd_mem ψ hψ
    let φ : charIsotypicSubmodule ρ_H2m ψ →ₗ[𝒪] charIsotypicSubmodule ρ_H2 ψ :=
      { toFun := fun z ↦ ⟨z.1.1, by
          obtain ⟨y, hy⟩ := z.2
          exact ⟨y.1, (hsum_val ψ y).symm.trans (congrArg Subtype.val hy)⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hφ_inj : Function.Injective φ := fun x y h ↦ by
      have hv : (φ x).1 = (φ y).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hv)
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨x, ⟨y, rfl⟩⟩
      let ym : H2m := ⟨unscaledCharSum ρ_H2 ψ y, tateDual_mem_minusPart_iff.mpr <| by
        rw [(unscaledCharSum_equivariant_and_sum_eq ρ_H2).1 ψ c y, hψc, Units.val_neg,
          Units.val_one, neg_one_smul]⟩
      have hscale : unscaledCharSum ρ_H2 ψ ym.1 = (Fintype.card G : 𝒪) • ym.1 :=
        ((unscaledCharSum_equivariant_and_sum_eq ρ_H2).2.1 ⟨y, rfl⟩).1
      let invG : 𝒪 := ((hG_unit.unit⁻¹ : 𝒪ˣ) : 𝒪)
      refine ⟨⟨ym, ⟨invG • ym, ?_⟩⟩, rfl⟩
      refine Subtype.ext ?_
      rw [hsum_val ψ (invG • ym)]
      change unscaledCharSum ρ_H2 ψ (invG • ym.1) = ym.1
      rw [map_smul, hscale, ← mul_smul, IsUnit.val_inv_mul hG_unit, one_smul]
    exact (LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).length_eq
  have hchar_bound : ∀ ψ ∈ S_odd,
      Module.length 𝒪 (charIsotypicSubmodule ρ_Sha (ε * ψ⁻¹)) ≤
        IsDiscreteValuationRing.addVal 𝒪
          (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) ∧
      Module.length 𝒪 (charIsotypicSubmodule ρ_H2 ψ) ≤
        IsDiscreteValuationRing.addVal 𝒪
          (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) := by
    intro ψ hψ
    have hψc : ψ c = -1 := hodd_mem ψ hψ
    obtain ⟨_, _, ⟨eChar⟩, hlen_eq, _, _, _, _, _⟩ :=
      tateDual_poitouTate_sha2_plus_equiv_matlisDual_h2_minus hc2 ρ_Sha ρ_H2 hεc hψc h2_unit
        hG_unit ePT hequiv hlenH2
    obtain ⟨_, _, _, _, _, _, hle_Sha, _, _, _, _, _⟩ :=
      herbrandRib_oddChar_fitting_and_colength_control (hX_tors ψ hψc) (hIMC ψ hψc) u m
        (hne ψ hψc) (q_desc ψ hψc) (hq_surj ψ hψc) eChar
    exact ⟨hle_Sha, hlen_eq ▸ hle_Sha⟩
  have hne_s : S_odd.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty, mul_zero] at hcard_odd
    exact Fintype.card_ne_zero hcard_odd.symm
  obtain ⟨ψ₀, hψ₀⟩ := hne_s
  obtain ⟨_, ⟨ePlus⟩, _, _, _, _, _, _, _⟩ :=
    tateDual_poitouTate_sha2_plus_equiv_matlisDual_h2_minus hc2 ρ_Sha ρ_H2 hεc
      (hodd_mem ψ₀ hψ₀) h2_unit hG_unit ePT hequiv hlenH2
  have hlenH2m : Module.length 𝒪 H2m < ⊤ :=
    lt_of_le_of_lt (Module.length_le_of_injective _ (Submodule.subtype_injective _)) hlenH2
  have hplus_eq : Module.length 𝒪 (tateDualPlusPart c ρ_Sha) =
      ∑ ψ ∈ S_odd, Module.length 𝒪 (charIsotypicSubmodule ρ_H2 ψ) := by
    classical
    rw [ePlus.length_eq, tateDual_length_matlisDual_eq hlenH2m, ← eSplit.length_eq,
      Module.length_pi_of_fintype, Finset.univ_eq_attach,
      Finset.sum_attach S_odd (fun ψ ↦ Module.length 𝒪 (charIsotypicSubmodule ρ_H2m ψ))]
    exact Finset.sum_congr rfl fun ψ hψ ↦ hiso_sub ψ hψ
  have hplus_le : Module.length 𝒪 (tateDualPlusPart c ρ_Sha) ≤
      ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal 𝒪
        (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) := by
    rw [hplus_eq]
    exact Finset.sum_le_sum fun ψ hψ ↦ (hchar_bound ψ hψ).2
  have hZ_le : Module.length ℤ_[ℓ] (tateDualPlusPart c ρ_Sha) ≤
      (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
        ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal 𝒪
          (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) := by
    calc Module.length ℤ_[ℓ] (tateDualPlusPart c ρ_Sha)
        ≤ (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) * Module.length 𝒪 (tateDualPlusPart c ρ_Sha) :=
          length_restrictScalars_le_finrank_mul (R := ℤ_[ℓ]) (𝒪 := 𝒪)
            (N := tateDualPlusPart c ρ_Sha)
      _ ≤ (Module.finrank ℤ_[ℓ] 𝒪 : ℕ∞) *
            ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal 𝒪
              (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) :=
          mul_le_mul_of_nonneg_left hplus_le zero_le
  have hvanish :
      (∀ ψ ∈ S_odd,
        IsUnit (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ))) →
      Subsingleton (tateDualPlusPart c ρ_Sha) := fun hall ↦ by
    have hsum0 : ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal 𝒪
        (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) (L_p ψ)) = 0 :=
      Finset.sum_eq_zero fun ψ hψ ↦
        IsDiscreteValuationRing.addVal_eq_zero_of_unit (hall ψ hψ).unit
    exact Module.length_eq_zero_iff.mp (le_antisymm (hsum0 ▸ hplus_le) zero_le)
  exact ⟨S_odd, hcard_odd, hodd_mem, fun ψ hψ ↦ (hchar_bound ψ hψ).1, hplus_le, hZ_le, hvanish⟩

/-- **Bloch–Kato Regulator to `Sha²_+` Colength Control Bridge**:
connects `KlingenSouleRegulator.souleReg_blochKato_dualExp_eq_padicLFunction`
(`exp^*_{BK}(c_{M, 2m+2}) = L_ℓ(1 - (2m+2), ω^{1-(2m+2)} ψ)`) with
`herbrandRib_oddChar_fitting_and_colength_control`: whenever `ι : 𝒪 →+* ℂ_[ℓ]` identifies
`L_p(α_m)` with `souleRegDualExpRegulator ℓ M hℓ2 ψ (2m+2)` and the Kubota–Leopoldt special value
`L_ℓ(1 - (2m+2), ω^{1-(2m+2)} ψ)` is nonzero, `L_p(α_m)` is automatically nonzero and bounds
both the Fitting ideal and the Jordan–Hölder length of `Sha2_plus`. -/
theorem herbrandRib_regulator_to_sha2_colength_bridge
    {ℓ M : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) [NeZero M] (hcop : M.Coprime ℓ)
    {ψ : DirichletCharacter ℂ_[ℓ] M} (hodd : ψ.Odd) (m : ℕ)
    {𝒪 X_inf H2_minus Sha2_plus : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪] [Finite (IsLocalRing.ResidueField 𝒪)]
    [AddCommGroup X_inf] [Module 𝒪 X_inf] [Module 𝒪⟦X⟧ X_inf] [IsScalarTower 𝒪 𝒪⟦X⟧ X_inf]
    [Module.Finite 𝒪⟦X⟧ X_inf] [TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ X_inf]
    [AddCommGroup H2_minus] [Module 𝒪 H2_minus]
    [AddCommGroup Sha2_plus] [Module 𝒪 Sha2_plus]
    (hX_tors : Module.IsTorsion 𝒪⟦X⟧ X_inf) {L_p : 𝒪⟦X⟧}
    (hIMC : Ideal.span {L_p} ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ X_inf)
    (u : principalUnits 𝒪)
    (ι : 𝒪 →+* ℂ_[ℓ])
    (hreg : ι (evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p) =
      souleRegDualExpRegulator ℓ M hℓ2 ψ (souleRegWeight m))
    (hLne : padicLFunction ℓ (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m))
      (1 - ((souleRegWeight m : ℕ) : ℂ_[ℓ])) ≠ 0)
    (q : QuotSMulTop (PowerSeries.X - PowerSeries.C (herbrandRibSpecPoint u m)) X_inf →ₗ[𝒪]
      H2_minus)
    (hq : Function.Surjective q)
    (ePT : Sha2_plus ≃ₗ[𝒪] tateDualMatlisDual 𝒪 H2_minus) :
    let L_val : 𝒪 := evalAtMaximalIdeal (herbrandRib_specPoint_mem_maximalIdeal u m) L_p
    ι L_val = padicLFunction ℓ (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m))
        (1 - ((souleRegWeight m : ℕ) : ℂ_[ℓ])) ∧
      L_val ≠ 0 ∧
      Module.length 𝒪 Sha2_plus ≤ IsDiscreteValuationRing.addVal 𝒪 L_val ∧
      Finite Sha2_plus := by
  intro L_val
  have hmatch : ι L_val =
      padicLFunction ℓ (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m))
        (1 - ((souleRegWeight m : ℕ) : ℂ_[ℓ])) :=
    hreg.trans (souleReg_blochKato_dualExp_eq_padicLFunction hℓ2 hcop hodd m)
  have hne : L_val ≠ 0 := fun h0 ↦ hLne (by rw [← hmatch, h0, map_zero])
  obtain ⟨_, _, _, _, _, _, hlen_le, _, hfin, _, _, _⟩ :=
    herbrandRib_oddChar_fitting_and_colength_control hX_tors hIMC u m hne q hq ePT
  exact ⟨hmatch, hne, hlen_le, hfin⟩

end OddCharFittingControl

/-! ### 3. Padic Valuations of Bernoulli Special Values (`ℓ = 11, 19, 37`) -/

section BernoulliValuations

/-- For every prime `ℓ` and nonzero `a : ℤ_[ℓ]`, `addVal ℤ_[ℓ] a = (a.valuation : ℕ∞)`. -/
theorem herbrandRib_padicInt_addVal_eq_val {ℓ : ℕ} [Fact ℓ.Prime] {a : ℤ_[ℓ]} (ha : a ≠ 0) :
    IsDiscreteValuationRing.addVal ℤ_[ℓ] a = (a.valuation : ℕ∞) := by
  conv_lhs => rw [PadicInt.unitCoeff_spec ha]
  rw [AddValuation.map_mul, AddValuation.map_pow,
    IsDiscreteValuationRing.addVal_eq_zero_of_unit (PadicInt.unitCoeff ha),
    IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := ℓ)),
    zero_add, nsmul_one]

/-- Natural-number coprimality criterion for `IsUnit (n : ℤ_[ℓ])` and `addVal ℤ_[ℓ] n = 0`. -/
theorem herbrandRib_padicInt_isUnit_and_addVal_zero {ℓ n : ℕ} [hp : Fact ℓ.Prime]
    (hndvd : ¬ ℓ ∣ n) :
    IsUnit (n : ℤ_[ℓ]) ∧ IsDiscreteValuationRing.addVal ℤ_[ℓ] (n : ℤ_[ℓ]) = 0 := by
  have hu : IsUnit (n : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hndvd))
  exact ⟨hu, IsDiscreteValuationRing.addVal_eq_zero_of_unit hu.unit⟩

/-- **Regularity of `B_6 = 1/42` at `ℓ = 11, m = 2` (`2m + 2 = 6`)**:
both `1` and `42` are `11`-adic units with `addVal ℤ_[11] = 0`. -/
theorem herbrandRib_bernoulli6_regular_ell11 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    _root_.bernoulli 6 = (1 : ℚ) / 42 ∧
      IsUnit (42 : ℤ_[11]) ∧
      IsDiscreteValuationRing.addVal ℤ_[11] (42 : ℤ_[11]) = 0 := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨hu, hv⟩ := herbrandRib_padicInt_isUnit_and_addVal_zero (ℓ := 11) (n := 42) (by decide)
  exact ⟨souleReg_ground_ell11_m2.2.2.1, hu, hv⟩

/-- **Regularity of `B_10 = 5/66` at `ℓ = 19, m = 4` (`2m + 2 = 10`)**:
both `5` and `66` are `19`-adic units with `addVal ℤ_[19] = 0`. -/
theorem herbrandRib_bernoulli10_regular_ell19 :
    let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    _root_.bernoulli 10 = (5 : ℚ) / 66 ∧
      IsUnit (5 : ℤ_[19]) ∧
      IsUnit (66 : ℤ_[19]) ∧
      IsDiscreteValuationRing.addVal ℤ_[19] (5 : ℤ_[19]) = 0 := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  obtain ⟨hu5, hv5⟩ := herbrandRib_padicInt_isUnit_and_addVal_zero (ℓ := 19) (n := 5) (by decide)
  obtain ⟨hu66, _⟩ := herbrandRib_padicInt_isUnit_and_addVal_zero (ℓ := 19) (n := 66) (by decide)
  exact ⟨souleReg_ground_ell19_m4.2.2.1, hu5, hu66, hv5⟩

/-- **Irregularity of `B_32` at Kummer's first irregular pair `ℓ = 37, m = 15` (`2m + 2 = 32`)**:
`B_32` is `37`-integral (`IsUnit ((bernoulli 32).den : ℤ_[37])`), while its numerator has strictly
positive `37`-adic valuation `1 ≤ addVal ℤ_[37] ((bernoulli 32).num : ℤ_[37])`. -/
theorem herbrandRib_bernoulli32_irregular_ell37 :
    let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    herbrandRibWeight 15 = 32 ∧
      IsUnit (((_root_.bernoulli 32).den : ℕ) : ℤ_[37]) ∧
      (1 : ℕ∞) ≤
        IsDiscreteValuationRing.addVal ℤ_[37] (((_root_.bernoulli 32).num : ℤ) : ℤ_[37]) := by
  let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  obtain ⟨hden, _, hnum⟩ := ground_irregular_prime_thirty_seven_bernoulli_32
  have hu_den := (herbrandRib_padicInt_isUnit_and_addVal_zero (ℓ := 37) hden).1
  obtain ⟨k, hk⟩ := hnum
  have hdvd : (37 : ℤ_[37]) ∣ (((_root_.bernoulli 32).num : ℤ) : ℤ_[37]) :=
    ⟨(k : ℤ_[37]), by exact_mod_cast hk⟩
  have hle : IsDiscreteValuationRing.addVal ℤ_[37] (37 : ℤ_[37]) ≤
      IsDiscreteValuationRing.addVal ℤ_[37] (((_root_.bernoulli 32).num : ℤ) : ℤ_[37]) :=
    (IsDiscreteValuationRing.addVal_le_iff_dvd).mpr hdvd
  have hv37 : IsDiscreteValuationRing.addVal ℤ_[37] (37 : ℤ_[37]) = 1 :=
    IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := 37))
  exact ⟨rfl, hu_den, hv37 ▸ hle⟩

end BernoulliValuations

/-! ### 4. Concrete Ground Realizations (`ℓ = 11, m = 2`; `ℓ = 19, m = 4`; `ℓ = 37, m = 15`) -/

section GroundAndSharpness

private theorem herbrandRib_isPseudoNullFree_quotient_span_singleton {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p]⟦X⟧} (hf : f ≠ 0) :
    TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f}) := by
  have _ : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  rw [← TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
      (Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
        (mem_nonZeroDivisors_of_ne_zero hf)),
    TauCeti.fittingIdeal_quotient_zero, TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf]

private theorem herbrandRib_quotSMulTop_cyclic_length {p : ℕ} [Fact p.Prime]
    {f : ℤ_[p]⟦X⟧} {α : ℤ_[p]} (hα : α ∈ IsLocalRing.maximalIdeal ℤ_[p])
    (hne : evalAtMaximalIdeal hα f ≠ 0) :
    Module.length ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α)
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f})) =
      IsDiscreteValuationRing.addVal ℤ_[p] (evalAtMaximalIdeal hα f) := by
  have _ : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hfitQ := herbrandRib_fittingIdeal_quotSMulTop_X_sub_C_eq_map
    (M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {f}) hα
  obtain ⟨hfinQ, hfit_eq⟩ := hfitQ
  rw [TauCeti.fittingIdeal_quotient_zero, Ideal.map_span, Set.image_singleton] at hfit_eq
  change TauCeti.fittingIdeal ℤ_[p]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f})) 0 =
      Ideal.span {evalAtMaximalIdeal hα f} at hfit_eq
  have hmem : evalAtMaximalIdeal hα f ∈ TauCeti.fittingIdeal ℤ_[p]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f})) 0 := by
    rw [hfit_eq]; exact Ideal.mem_span_singleton_self _
  obtain ⟨_, _, hltQ, _⟩ := herbrandRib_length_le_addVal_of_mem_fittingIdeal hne hmem
  have hpow := tateDual_dvr_fittingIdeal_zero_eq_pow hltQ
  rw [hfit_eq] at hpow
  have hlen_quot :
      Module.length ℤ_[p] (ℤ_[p] ⧸ Ideal.span {evalAtMaximalIdeal hα f}) =
        Module.length ℤ_[p]
          (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p] ^
            (Module.length ℤ_[p]
              (QuotSMulTop (PowerSeries.X - PowerSeries.C α)
                (ℤ_[p]⟦X⟧ ⧸ Ideal.span {f}))).toNat) :=
    (Submodule.quotEquivOfEq _ _ hpow).length_eq
  rw [dvr_length_quotient_span_eq_addVal hne,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.natCast_toNat hltQ.ne] at hlen_quot
  exact hlen_quot.symm

/-- **Concrete ground realization at `ℓ = 11, m = 2` (`r = 6`, `u = 1 + 11`)**:
1. Regular unit Iwasawa series `L_reg = 1 + 11 X` specializes at `α_2 = (1 + 11)^6 - 1` to an
   `11`-adic unit (`addVal = 0`), forcing `Subsingleton Sha2_plus` via
   `herbrandRib_oddChar_fitting_and_colength_control`;
2. Nontrivial valuation-`1` series `L_irr = 11 + X` specializes at `α_2 = (1 + 11)^6 - 1` to
   `11 + ((1 + 11)^6 - 1) = 11 * 161051 / ...` with exact valuation `addVal ℤ_[11] = 1`
   (since `(11 + ((1+11)^6 - 1)) / 11 ≡ 7 ≢ 0 [MOD 11]`), yielding a nontrivial Matlis-dual module
   `Sha2_plus` achieving tight equality `length = 1 = v_11(L_irr(α_2))` and `#Sha2_plus = 11`. -/
theorem herbrandRib_ground_ell11_m2 :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let u := padicOneAddP 11
    let α := herbrandRibSpecPoint u 2
    let hα := herbrandRib_specPoint_mem_maximalIdeal u 2
    let L_reg : ℤ_[11]⟦X⟧ := 1 + PowerSeries.C (11 : ℤ_[11]) * PowerSeries.X
    let L_irr : ℤ_[11]⟦X⟧ := PowerSeries.C (11 : ℤ_[11]) + PowerSeries.X
    let Q_reg := QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_reg})
    let Q_irr := QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_irr})
    herbrandRibWeight 2 = 6 ∧
      _root_.bernoulli 6 = (1 : ℚ) / 42 ∧
      IsDiscreteValuationRing.addVal ℤ_[11] (evalAtMaximalIdeal hα L_reg) = 0 ∧
      Subsingleton (tateDualMatlisDual ℤ_[11] Q_reg) ∧
      IsDiscreteValuationRing.addVal ℤ_[11] (evalAtMaximalIdeal hα L_irr) = 1 ∧
      Module.length ℤ_[11] (tateDualMatlisDual ℤ_[11] Q_irr) = 1 ∧
      Nat.card (tateDualMatlisDual ℤ_[11] Q_irr) = 11 := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let u := padicOneAddP 11
  let α := herbrandRibSpecPoint u 2
  let hα := herbrandRib_specPoint_mem_maximalIdeal u 2
  let L_reg : ℤ_[11]⟦X⟧ := 1 + PowerSeries.C (11 : ℤ_[11]) * PowerSeries.X
  let L_irr : ℤ_[11]⟦X⟧ := PowerSeries.C (11 : ℤ_[11]) + PowerSeries.X
  have hα_val : α = ((1 + (11 : ℤ_[11])) ^ 6 - 1) := by
    dsimp only [α, herbrandRibSpecPoint, herbrandRibWeight, u]
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, coe_padicOneAddP]
    norm_num
  have hev_reg : evalAtMaximalIdeal hα L_reg = 1 + (11 : ℤ_[11]) * α := by
    simp only [L_reg, map_add, map_one, map_mul, evalAtMaximalIdeal_C, evalAtMaximalIdeal_X]; rfl
  have hu_reg : IsUnit (evalAtMaximalIdeal hα L_reg) := by
    rw [hev_reg, show (1 : ℤ_[11]) + 11 * α = 1 - (-(11 * α)) by ring]
    refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.maximalIdeal ℤ_[11]).neg_mem ?_))
    exact (IsLocalRing.maximalIdeal ℤ_[11]).mul_mem_left _ hα
  have hv_reg : IsDiscreteValuationRing.addVal ℤ_[11] (evalAtMaximalIdeal hα L_reg) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_of_unit hu_reg.unit
  have hL_reg_ne : L_reg ≠ 0 := fun h0 ↦ hu_reg.ne_zero (by rw [h0, map_zero])
  have _ : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[11]⟦X⟧ (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_reg}) :=
    herbrandRib_isPseudoNullFree_quotient_span_singleton hL_reg_ne
  have hreg_tors : Module.IsTorsion ℤ_[11]⟦X⟧ (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_reg}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hL_reg_ne)
  have _ : UniqueFactorizationMonoid ℤ_[11]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[11]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hreg_char : TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_reg}) =
      Ideal.span {L_reg} := TauCeti.Iwasawa.charIdeal_quotient_span_singleton hL_reg_ne
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvan_reg⟩ :=
    herbrandRib_oddChar_fitting_and_colength_control hreg_tors hreg_char.ge u 2 hu_reg.ne_zero
      LinearMap.id Function.surjective_id (LinearEquiv.refl ℤ_[11] _)
  have hev_irr :
      evalAtMaximalIdeal hα L_irr = ((11 : ℕ) : ℤ_[11]) * ((271454 : ℕ) : ℤ_[11]) := by
    simp only [L_irr, map_add, evalAtMaximalIdeal_C, evalAtMaximalIdeal_X]
    change (11 : ℤ_[11]) + α = ((11 : ℕ) : ℤ_[11]) * ((271454 : ℕ) : ℤ_[11])
    rw [hα_val]; norm_num
  have hv271454 : IsDiscreteValuationRing.addVal ℤ_[11] ((271454 : ℕ) : ℤ_[11]) = 0 :=
    (herbrandRib_padicInt_isUnit_and_addVal_zero (ℓ := 11) (n := 271454) (by decide)).2
  have hv_irr : IsDiscreteValuationRing.addVal ℤ_[11] (evalAtMaximalIdeal hα L_irr) = 1 := by
    rw [hev_irr, AddValuation.map_mul,
      IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := 11)),
      hv271454, add_zero]
  have hne_irr : evalAtMaximalIdeal hα L_irr ≠ 0 := fun h0 ↦ by
    rw [h0, IsDiscreteValuationRing.addVal_zero] at hv_irr
    exact ENat.top_ne_one hv_irr
  have hlenQ_irr : Module.length ℤ_[11]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_irr})) = 1 := by
    rw [herbrandRib_quotSMulTop_cyclic_length hα hne_irr, hv_irr]
  have hltQ_irr : Module.length ℤ_[11]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_irr})) < ⊤ := by
    rw [hlenQ_irr]; exact ENat.one_lt_top
  have hlenDual_irr : Module.length ℤ_[11]
      (tateDualMatlisDual ℤ_[11]
        (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_irr}))) = 1 := by
    rw [tateDual_length_matlisDual_eq hltQ_irr, hlenQ_irr]
  have hcard_irr : Nat.card
      (tateDualMatlisDual ℤ_[11]
        (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_irr}))) = 11 := by
    have hlt_d : Module.length ℤ_[11]
        (tateDualMatlisDual ℤ_[11]
          (QuotSMulTop (PowerSeries.X - PowerSeries.C α)
            (ℤ_[11]⟦X⟧ ⧸ Ideal.span {L_irr}))) < ⊤ := by
      rw [hlenDual_irr]; exact ENat.one_lt_top
    rw [(tateDual_finite_and_natCard_of_length_lt_top hlt_d).2, hlenDual_irr,
      PadicInt.card_residueField 11]
    norm_num
  exact ⟨rfl, herbrandRib_bernoulli6_regular_ell11.1, hv_reg, hvan_reg hu_reg,
    hv_irr, hlenDual_irr, hcard_irr⟩

/-- **Concrete ground realization at `ℓ = 19, m = 4` (`r = 10`, `u = 1 + 19`)**:
1. Regular `B_10 = 5 / 66` and `L_reg = 5 + 66 X` specialize at `α_4 = (1 + 19)^10 - 1` to a
   `19`-adic unit (`addVal = 0`), forcing `Subsingleton Sha2_plus`;
2. Nontrivial valuation-`1` series `L_irr = 19 + X` achieves tight equality
   `addVal ℤ_[19] (L_irr(α_4)) = 1 = length_ℤ_[19](Sha2_plus)` and `#Sha2_plus = 19`. -/
theorem herbrandRib_ground_ell19_m4 :
    let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
    let u := padicOneAddP 19
    let α := herbrandRibSpecPoint u 4
    let hα := herbrandRib_specPoint_mem_maximalIdeal u 4
    let L_reg : ℤ_[19]⟦X⟧ :=
      PowerSeries.C (5 : ℤ_[19]) + PowerSeries.C (66 : ℤ_[19]) * PowerSeries.X
    let L_irr : ℤ_[19]⟦X⟧ := PowerSeries.C (19 : ℤ_[19]) + PowerSeries.X
    let Q_reg := QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_reg})
    let Q_irr := QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_irr})
    herbrandRibWeight 4 = 10 ∧
      _root_.bernoulli 10 = (5 : ℚ) / 66 ∧
      IsDiscreteValuationRing.addVal ℤ_[19] (evalAtMaximalIdeal hα L_reg) = 0 ∧
      Subsingleton (tateDualMatlisDual ℤ_[19] Q_reg) ∧
      IsDiscreteValuationRing.addVal ℤ_[19] (evalAtMaximalIdeal hα L_irr) = 1 ∧
      Module.length ℤ_[19] (tateDualMatlisDual ℤ_[19] Q_irr) = 1 ∧
      Nat.card (tateDualMatlisDual ℤ_[19] Q_irr) = 19 := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  let u := padicOneAddP 19
  let α := herbrandRibSpecPoint u 4
  let hα := herbrandRib_specPoint_mem_maximalIdeal u 4
  let L_reg : ℤ_[19]⟦X⟧ := PowerSeries.C (5 : ℤ_[19]) + PowerSeries.C (66 : ℤ_[19]) * PowerSeries.X
  let L_irr : ℤ_[19]⟦X⟧ := PowerSeries.C (19 : ℤ_[19]) + PowerSeries.X
  have hα_val : α = ((1 + (19 : ℤ_[19])) ^ 10 - 1) := by
    dsimp only [α, herbrandRibSpecPoint, herbrandRibWeight, u]
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, coe_padicOneAddP]
    norm_num
  have hu5 : IsUnit (5 : ℤ_[19]) := herbrandRib_bernoulli10_regular_ell19.2.1
  have hev_reg : evalAtMaximalIdeal hα L_reg = (5 : ℤ_[19]) + (66 : ℤ_[19]) * α := by
    simp only [L_reg, map_add, map_mul, evalAtMaximalIdeal_C, evalAtMaximalIdeal_X]; rfl
  have hu_reg : IsUnit (evalAtMaximalIdeal hα L_reg) := by
    rw [hev_reg, show (5 : ℤ_[19]) + 66 * α =
        (5 : ℤ_[19]) * (1 - (-(((hu5.unit⁻¹ : ℤ_[19]ˣ) : ℤ_[19]) * (66 * α)))) by
      rw [mul_sub, mul_one, mul_neg, sub_neg_eq_add, ← mul_assoc, IsUnit.mul_val_inv hu5, one_mul]]
    refine hu5.mul (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.maximalIdeal ℤ_[19]).neg_mem ?_)))
    exact (IsLocalRing.maximalIdeal ℤ_[19]).mul_mem_left _
      ((IsLocalRing.maximalIdeal ℤ_[19]).mul_mem_left _ hα)
  have hv_reg : IsDiscreteValuationRing.addVal ℤ_[19] (evalAtMaximalIdeal hα L_reg) = 0 :=
    IsDiscreteValuationRing.addVal_eq_zero_of_unit hu_reg.unit
  have hL_reg_ne : L_reg ≠ 0 := fun h0 ↦ hu_reg.ne_zero (by rw [h0, map_zero])
  have _ : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[19]⟦X⟧ (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_reg}) :=
    herbrandRib_isPseudoNullFree_quotient_span_singleton hL_reg_ne
  have hreg_tors : Module.IsTorsion ℤ_[19]⟦X⟧ (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_reg}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hL_reg_ne)
  have _ : UniqueFactorizationMonoid ℤ_[19]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[19]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hreg_char : TauCeti.Iwasawa.charIdeal ℤ_[19]⟦X⟧ (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_reg}) =
      Ideal.span {L_reg} := TauCeti.Iwasawa.charIdeal_quotient_span_singleton hL_reg_ne
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvan_reg⟩ :=
    herbrandRib_oddChar_fitting_and_colength_control hreg_tors hreg_char.ge u 4 hu_reg.ne_zero
      LinearMap.id Function.surjective_id (LinearEquiv.refl ℤ_[19] _)
  have hev_irr :
      evalAtMaximalIdeal hα L_irr = ((19 : ℕ) : ℤ_[19]) * ((538947368422 : ℕ) : ℤ_[19]) := by
    simp only [L_irr, map_add, evalAtMaximalIdeal_C, evalAtMaximalIdeal_X]
    change (19 : ℤ_[19]) + α = ((19 : ℕ) : ℤ_[19]) * ((538947368422 : ℕ) : ℤ_[19])
    rw [hα_val]; norm_num
  have hv_big : IsDiscreteValuationRing.addVal ℤ_[19] ((538947368422 : ℕ) : ℤ_[19]) = 0 :=
    (herbrandRib_padicInt_isUnit_and_addVal_zero (ℓ := 19) (n := 538947368422) (by decide)).2
  have hv_irr : IsDiscreteValuationRing.addVal ℤ_[19] (evalAtMaximalIdeal hα L_irr) = 1 := by
    rw [hev_irr, AddValuation.map_mul,
      IsDiscreteValuationRing.addVal_uniformizer (PadicInt.irreducible_p (p := 19)),
      hv_big, add_zero]
  have hne_irr : evalAtMaximalIdeal hα L_irr ≠ 0 := fun h0 ↦ by
    rw [h0, IsDiscreteValuationRing.addVal_zero] at hv_irr
    exact ENat.top_ne_one hv_irr
  have hlenQ_irr : Module.length ℤ_[19]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_irr})) = 1 := by
    rw [herbrandRib_quotSMulTop_cyclic_length hα hne_irr, hv_irr]
  have hltQ_irr : Module.length ℤ_[19]
      (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_irr})) < ⊤ := by
    rw [hlenQ_irr]; exact ENat.one_lt_top
  have hlenDual_irr : Module.length ℤ_[19]
      (tateDualMatlisDual ℤ_[19]
        (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_irr}))) = 1 := by
    rw [tateDual_length_matlisDual_eq hltQ_irr, hlenQ_irr]
  have hcard_irr : Nat.card
      (tateDualMatlisDual ℤ_[19]
        (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_irr}))) = 19 := by
    have hlt_d : Module.length ℤ_[19]
        (tateDualMatlisDual ℤ_[19]
          (QuotSMulTop (PowerSeries.X - PowerSeries.C α)
            (ℤ_[19]⟦X⟧ ⧸ Ideal.span {L_irr}))) < ⊤ := by
      rw [hlenDual_irr]; exact ENat.one_lt_top
    rw [(tateDual_finite_and_natCard_of_length_lt_top hlt_d).2, hlenDual_irr,
      PadicInt.card_residueField 19]
    norm_num
  exact ⟨rfl, herbrandRib_bernoulli10_regular_ell19.1, hv_reg, hvan_reg hu_reg,
    hv_irr, hlenDual_irr, hcard_irr⟩

/-- **Irregular-prime ground realization at Kummer's pair `(ℓ = 37, m = 15, 2m + 2 = 32)`**:
`37 ∣ (bernoulli 32).num` gives `1 ≤ addVal ℤ_[37] ((bernoulli 32).num : ℤ_[37])`, permitting the
nontrivial length-`1` Matlis dual of `ℤ_[37] ⧸ (37)` with `length = 1 ≤ v_37(num(B_32))`. -/
theorem herbrandRib_ground_irregular37_m15 :
    let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    let M := ℤ_[37] ⧸ Ideal.span {(37 : ℤ_[37])}
    herbrandRibWeight 15 = 32 ∧
      (1 : ℕ∞) ≤
        IsDiscreteValuationRing.addVal ℤ_[37] (((_root_.bernoulli 32).num : ℤ) : ℤ_[37]) ∧
      Module.length ℤ_[37] (tateDualMatlisDual ℤ_[37] M) = 1 ∧
      Module.length ℤ_[37] (tateDualMatlisDual ℤ_[37] M) ≤
        IsDiscreteValuationRing.addVal ℤ_[37] (((_root_.bernoulli 32).num : ℤ) : ℤ_[37]) ∧
      Nat.card (tateDualMatlisDual ℤ_[37] M) = 37 := by
  let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  let M := ℤ_[37] ⧸ Ideal.span {(37 : ℤ_[37])}
  have hlenM : Module.length ℤ_[37] M = 1 :=
    dvr_length_quotient_uniformizer (PadicInt.irreducible_p (p := 37))
  have hltM : Module.length ℤ_[37] M < ⊤ := by rw [hlenM]; exact ENat.one_lt_top
  have hlenD : Module.length ℤ_[37] (tateDualMatlisDual ℤ_[37] M) = 1 := by
    rw [tateDual_length_matlisDual_eq hltM, hlenM]
  have hltD : Module.length ℤ_[37] (tateDualMatlisDual ℤ_[37] M) < ⊤ := by
    rw [hlenD]; exact ENat.one_lt_top
  have hcardD : Nat.card (tateDualMatlisDual ℤ_[37] M) = 37 := by
    rw [(tateDual_finite_and_natCard_of_length_lt_top hltD).2, hlenD,
      PadicInt.card_residueField 37]
    norm_num
  have hv := herbrandRib_bernoulli32_irregular_ell37.2.2
  exact ⟨rfl, hv, hlenD, hlenD ▸ hv, hcardD⟩

/-- **Sharpness counterexamples (even-character vanishing, trivial-character pole at `s = 1`,
vanishing specialization, and pseudo-null failure)**:
1. **Even character `ψ`**: `padicLFunction ℓ (ω^{1 - (2m+2)} ψ) (1 - (2m+2)) = 0` identically;
2. **Non-primitive / trivial character pole at `s = 1`**: for every odd prime `ℓ`, the
   Kubota–Leopoldt numerator of `(1 : DirichletCharacter ℂ_[ℓ] 1)` at `t = 0` (`s = 1`) equals
   the nonzero Euler residue `(ℓ - 1) / ℓ ≠ 0`, obstructing holomorphicity at `s = 1`;
3. **Vanishing specialization `L_p(α_m) = 0`**: for `L_p = X - C α_m`, `L_p(α_m) = 0`,
   `addVal ℤ_[ℓ] 0 = ⊤`, and `QuotSMulTop (X - C α_m) (ℤ_[ℓ]⟦X⟧ ⧸ (X - C α_m))` has length `⊤`
   (`¬ Finite`);
4. **Pseudo-null failure**: for `N_pn = ℤ_[ℓ]⟦X⟧ ⧸ (ℓ, X - C α_m)`, `charIdeal ℤ_[ℓ]⟦X⟧ N_pn = ⊤ =
   Ideal.span {1}` (`addVal ℤ_[ℓ] 1 = 0`), yet `Module.length ℤ_[ℓ] (QuotSMulTop (X - C α_m) N_pn)
   = 1 > 0`, showing `IsPseudoNullFree` cannot be dropped from Fitting/colength control. -/
theorem herbrandRib_sharpness_evenChar_pole_vanishing_and_pseudoNull
    {ℓ M : ℕ} [hp : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) [NeZero M]
    {ψ : DirichletCharacter ℂ_[ℓ] M} (heven : ψ.Even) (m : ℕ) :
    let u := padicOneAddP ℓ
    let α := herbrandRibSpecPoint u m
    let hα := herbrandRib_specPoint_mem_maximalIdeal u m
    let Q_van := QuotSMulTop (PowerSeries.X - PowerSeries.C α)
      (ℤ_[ℓ]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X - PowerSeries.C α : ℤ_[ℓ]⟦X⟧)})
    let N_pn := ℤ_[ℓ]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), PowerSeries.X - PowerSeries.C α}
    let Q_pn := QuotSMulTop (PowerSeries.X - PowerSeries.C α) N_pn
    padicLFunction ℓ (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m))
        (1 - ((souleRegWeight m : ℕ) : ℂ_[ℓ])) = 0 ∧
      padicLFunctionNumer ℓ (1 : DirichletCharacter ℂ_[ℓ] 1) ℓ 0 =
        ((ℓ - 1 : ℕ) : ℂ_[ℓ]) / (ℓ : ℂ_[ℓ]) ∧
      padicLFunctionNumer ℓ (1 : DirichletCharacter ℂ_[ℓ] 1) ℓ 0 ≠ 0 ∧
      evalAtMaximalIdeal hα (PowerSeries.X - PowerSeries.C α : ℤ_[ℓ]⟦X⟧) = 0 ∧
      Module.length ℤ_[ℓ] Q_van = ⊤ ∧
      ¬ Finite Q_van ∧
      TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ N_pn = Ideal.span {(1 : ℤ_[ℓ]⟦X⟧)} ∧
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (evalAtMaximalIdeal hα (1 : ℤ_[ℓ]⟦X⟧)) = 0 ∧
      Module.length ℤ_[ℓ] Q_pn = 1 := by
  let u := padicOneAddP ℓ
  let α := herbrandRibSpecPoint u m
  let hα := herbrandRib_specPoint_mem_maximalIdeal u m
  -- 1. Even character vanishing
  have h1 : padicLFunction ℓ (souleRegTwistedOddChar ℓ M hℓ2 ψ (souleRegWeight m))
      (1 - ((souleRegWeight m : ℕ) : ℂ_[ℓ])) = 0 :=
    (souleReg_sharpness_evenChar_and_wildPrime hℓ2 heven m).2.1
  -- 2. Trivial character pole residue (ℓ - 1) / ℓ ≠ 0 at t = 0 (s = 1)
  have h2_eq : padicLFunctionNumer ℓ (1 : DirichletCharacter ℂ_[ℓ] 1) ℓ 0 =
      ((ℓ - 1 : ℕ) : ℂ_[ℓ]) / (ℓ : ℂ_[ℓ]) := by
    rw [padicLFunctionNumer_def]
    have hfilt : (Finset.Icc 1 ℓ).filter (fun a ↦ ¬ ℓ ∣ a) = Finset.Ico 1 ℓ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      refine ⟨fun ⟨⟨h1a, haℓ⟩, hnd⟩ ↦ ⟨h1a, lt_of_le_of_ne haℓ fun h ↦ hnd (h ▸ dvd_refl ℓ)⟩,
        fun ⟨h1a, haℓ⟩ ↦
          ⟨⟨h1a, haℓ.le⟩, fun hd ↦ Nat.not_lt_of_le (Nat.le_of_dvd (by omega) hd) haℓ⟩⟩
    rw [hfilt]
    have hterm : ∀ a ∈ Finset.Ico 1 ℓ,
        (1 : DirichletCharacter ℂ_[ℓ] 1) (a : ZMod 1) * diamondPow ℓ (a : ℤ) 0 *
          ∑' j : ℕ, padicBinom (p := ℓ) 0 j * ((ℓ : ℂ_[ℓ]) / (a : ℂ_[ℓ])) ^ j *
            (_root_.bernoulli j : ℂ_[ℓ]) = 1 := fun a ha ↦ by
      rw [Finset.mem_Ico] at ha
      have hnd_nat : ¬ ℓ ∣ a := fun hd ↦ Nat.not_lt_of_le (Nat.le_of_dvd (by omega) hd) ha.2
      have hnd_int : ¬ (ℓ : ℤ) ∣ (a : ℤ) := fun hd ↦ hnd_nat (Int.ofNat_dvd.mp hd)
      have hchi1 : (1 : DirichletCharacter ℂ_[ℓ] 1) (a : ZMod 1) = 1 := by
        have h1 : (a : ZMod 1) = (1 : ZMod 1) := Subsingleton.elim _ _
        rw [h1, map_one]
      have hdiam : diamondPow ℓ (a : ℤ) 0 = 1 := diamondPow_zero_right hnd_int
      have htsum : (∑' j : ℕ, padicBinom (p := ℓ) 0 j * ((ℓ : ℂ_[ℓ]) / (a : ℂ_[ℓ])) ^ j *
          (_root_.bernoulli j : ℂ_[ℓ])) = 1 := by
        rw [tsum_eq_single 0]
        · simp [_root_.bernoulli_zero]
        · intro j hj0
          have hbin0 : padicBinom (p := ℓ) 0 j = 0 := by
            rw [padicBinom_def]
            have h0mem : 0 ∈ Finset.range j := Finset.mem_range.mpr (Nat.pos_of_ne_zero hj0)
            rw [Finset.prod_eq_zero h0mem (by simp), zero_div]
          rw [hbin0, zero_mul, zero_mul]
      rw [hchi1, hdiam, htsum, one_mul, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      one_div_mul_eq_div]
  have h2_ne : padicLFunctionNumer ℓ (1 : DirichletCharacter ℂ_[ℓ] 1) ℓ 0 ≠ 0 := by
    rw [h2_eq]
    have hℓ_pos : 1 < ℓ := hp.out.one_lt
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  -- 3. Vanishing specialization gives length = ⊤ and ¬ Finite
  have h3_ev : evalAtMaximalIdeal hα (PowerSeries.X - PowerSeries.C α : ℤ_[ℓ]⟦X⟧) = 0 := by
    rw [map_sub, evalAtMaximalIdeal_X, evalAtMaximalIdeal_C, sub_self]
  let I_van : Ideal ℤ_[ℓ]⟦X⟧ := Ideal.span {(PowerSeries.X - PowerSeries.C α : ℤ_[ℓ]⟦X⟧)}
  let Q_van := QuotSMulTop (PowerSeries.X - PowerSeries.C α) (ℤ_[ℓ]⟦X⟧ ⧸ I_van)
  have hQ_van_len : Module.length ℤ_[ℓ] Q_van = ⊤ := by
    have hbot : ((PowerSeries.X - PowerSeries.C α : ℤ_[ℓ]⟦X⟧) •
        (⊤ : Submodule ℤ_[ℓ]⟦X⟧ (ℤ_[ℓ]⟦X⟧ ⧸ I_van))) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨q, -, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk I_van ((PowerSeries.X - PowerSeries.C α) * f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨f, rfl⟩
    let e1 : Q_van ≃ₗ[ℤ_[ℓ]] (ℤ_[ℓ]⟦X⟧ ⧸ I_van) :=
      (Submodule.quotEquivOfEqBot _ hbot).restrictScalars ℤ_[ℓ]
    let e2 : (ℤ_[ℓ]⟦X⟧ ⧸ I_van) ≃+* ℤ_[ℓ] :=
      (Ideal.quotEquivOfEq (herbrandRib_ker_evalAtMaximalIdeal hα).symm).trans
        (RingHom.quotientKerEquivOfSurjective fun r ↦ ⟨PowerSeries.C r, evalAtMaximalIdeal_C hα r⟩)
    let e2L : (ℤ_[ℓ]⟦X⟧ ⧸ I_van) ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
      { toFun := e2
        invFun := e2.symm
        left_inv := e2.left_inv
        right_inv := e2.right_inv
        map_add' := map_add e2
        map_smul' := fun r q ↦ by
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
          have hsm : r • Ideal.Quotient.mk I_van f =
              Ideal.Quotient.mk I_van (PowerSeries.C r) * Ideal.Quotient.mk I_van f := by
            rw [← map_mul, ← algebraMap_smul (ℤ_[ℓ]⟦X⟧) r, PowerSeries.algebraMap_eq]; rfl
          have heC : e2 (Ideal.Quotient.mk I_van (PowerSeries.C r)) = r :=
            evalAtMaximalIdeal_C hα r
          rw [hsm, map_mul, heC]; rfl }
    rw [(e1.trans e2L).length_eq, dvr_length_self_eq_top ℤ_[ℓ]]
  have hQ_van_inf : ¬ Finite Q_van := fun hfin ↦ by
    have hlt : Module.length ℤ_[ℓ] Q_van < ⊤ := by
      have : Finite (Submodule ℤ_[ℓ] Q_van) :=
        Finite.of_injective _ (SetLike.coe_injective (A := Submodule ℤ_[ℓ] Q_van))
      exact lt_top_iff_ne_top.mpr
        (Module.length_ne_top_iff_finiteDimensionalOrder.mpr inferInstance)
    exact hlt.ne hQ_van_len
  -- 4. Pseudo-null failure: char = (1), addVal 1 = 0, yet coinvariant length = 1
  have hI_eq : Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), PowerSeries.X - PowerSeries.C α} =
      Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), (PowerSeries.X : ℤ_[ℓ]⟦X⟧)} := by
    have hα_dvd : (ℓ : ℤ_[ℓ]) ∣ α := by
      rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hα
    obtain ⟨c, hc⟩ := hα_dvd
    have hCα_mem : PowerSeries.C α ∈ Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]),
        (PowerSeries.X : ℤ_[ℓ]⟦X⟧)} := by
      rw [hc, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    have hCα_mem' : PowerSeries.C α ∈ Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]),
        PowerSeries.X - PowerSeries.C α} := by
      rw [hc, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro g (rfl | hg)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · obtain rfl : g = PowerSeries.X - PowerSeries.C α := Set.mem_singleton_iff.mp hg
        exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          hCα_mem
    · rintro g (rfl | hg)
      · exact Ideal.subset_span (Set.mem_insert _ _)
      · obtain rfl : g = PowerSeries.X := Set.mem_singleton_iff.mp hg
        have hmem : (PowerSeries.X - PowerSeries.C α) + PowerSeries.C α ∈
            Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), PowerSeries.X - PowerSeries.C α} :=
          Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            hCα_mem'
        exact SetLike.mem_coe.mpr (by simpa only [sub_add_cancel] using hmem)
  let N_pn := ℤ_[ℓ]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), PowerSeries.X - PowerSeries.C α}
  have hpn : TauCeti.Iwasawa.IsPseudoNull ℤ_[ℓ]⟦X⟧ N_pn :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦ by
      rw [hI_eq] at h𝔮
      exact PadicInt.one_lt_height_of_C_p_mem_of_X_mem
        (h𝔮 (Ideal.subset_span (Set.mem_insert _ _)))
        (h𝔮 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hchar_pn : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ N_pn = Ideal.span {(1 : ℤ_[ℓ]⟦X⟧)} := by
    rw [hpn.charIdeal_eq_top, Ideal.span_singleton_one]
  have hval_one :
      IsDiscreteValuationRing.addVal ℤ_[ℓ] (evalAtMaximalIdeal hα (1 : ℤ_[ℓ]⟦X⟧)) = 0 := by
    rw [map_one, IsDiscreteValuationRing.addVal_one]
  have hlen_pn : Module.length ℤ_[ℓ] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) N_pn) = 1 := by
    have hbot_pn : ((PowerSeries.X - PowerSeries.C α : ℤ_[ℓ]⟦X⟧) •
        (⊤ : Submodule ℤ_[ℓ]⟦X⟧ N_pn)) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨q, -, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk _ ((PowerSeries.X - PowerSeries.C α) * f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    let e_pn1 : QuotSMulTop (PowerSeries.X - PowerSeries.C α) N_pn ≃ₗ[ℤ_[ℓ]] N_pn :=
      (Submodule.quotEquivOfEqBot _ hbot_pn).restrictScalars ℤ_[ℓ]
    let evZMod : ℤ_[ℓ]⟦X⟧ →+* (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) :=
      (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])})).comp (evalAtMaximalIdeal hα).toRingHom
    have hker_evZMod : RingHom.ker evZMod =
        Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), PowerSeries.X - PowerSeries.C α} := by
      ext f
      rw [RingHom.mem_ker]
      change Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}) (evalAtMaximalIdeal hα f) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨r, hr⟩
        have hzero :
            evalAtMaximalIdeal hα (f - PowerSeries.C (ℓ : ℤ_[ℓ]) * PowerSeries.C r) = 0 := by
          rw [map_sub, map_mul, evalAtMaximalIdeal_C, evalAtMaximalIdeal_C, hr, sub_self]
        obtain ⟨q, hq⟩ := (X_sub_C_dvd_iff_evalAtMaximalIdeal_eq_zero hα _).mpr hzero
        have hf_eq : f = PowerSeries.C (ℓ : ℤ_[ℓ]) * PowerSeries.C r +
            (PowerSeries.X - PowerSeries.C α) * q := by linear_combination hq
        rw [hf_eq]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_right _ _
            (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · intro hf
        have hle : Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), PowerSeries.X - PowerSeries.C α} ≤
            RingHom.ker evZMod := Ideal.span_le.mpr <| by
          rintro g (rfl | hg)
          · rw [SetLike.mem_coe, RingHom.mem_ker]
            change Ideal.Quotient.mk _ (evalAtMaximalIdeal hα (PowerSeries.C (ℓ : ℤ_[ℓ]))) = 0
            rw [evalAtMaximalIdeal_C, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_span_singleton_self _
          · obtain rfl : g = PowerSeries.X - PowerSeries.C α := Set.mem_singleton_iff.mp hg
            rw [SetLike.mem_coe, RingHom.mem_ker]
            change Ideal.Quotient.mk _ (evalAtMaximalIdeal hα (PowerSeries.X - PowerSeries.C α)) = 0
            rw [h3_ev, map_zero]
        have hmem := hle hf
        rw [RingHom.mem_ker] at hmem
        change Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}) (evalAtMaximalIdeal hα f) = 0 at hmem
        rwa [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmem
    have hsurj_evZMod : Function.Surjective evZMod := fun q ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨PowerSeries.C r, by
        change Ideal.Quotient.mk _ (evalAtMaximalIdeal hα (PowerSeries.C r)) = _
        rw [evalAtMaximalIdeal_C]⟩
    let eR : N_pn ≃+* (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) :=
      (Ideal.quotEquivOfEq hker_evZMod.symm).trans
        (RingHom.quotientKerEquivOfSurjective hsurj_evZMod)
    let e_pn2 : N_pn ≃ₗ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) :=
      { toFun := eR
        invFun := eR.symm
        left_inv := eR.left_inv
        right_inv := eR.right_inv
        map_add' := map_add eR
        map_smul' := fun r q ↦ by
          let I_pn : Ideal ℤ_[ℓ]⟦X⟧ :=
            Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), PowerSeries.X - PowerSeries.C α}
          obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := I_pn) q
          have hsm : r • Ideal.Quotient.mk I_pn f =
              Ideal.Quotient.mk I_pn (PowerSeries.C r) * Ideal.Quotient.mk I_pn f := by
            rw [← map_mul, ← algebraMap_smul (ℤ_[ℓ]⟦X⟧) r, PowerSeries.algebraMap_eq]; rfl
          have heC : eR (Ideal.Quotient.mk I_pn (PowerSeries.C r)) =
              Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}) r := by
            change Ideal.Quotient.mk _ (evalAtMaximalIdeal hα (PowerSeries.C r)) = _
            rw [evalAtMaximalIdeal_C]
          change eR (r • Ideal.Quotient.mk I_pn f) = r • eR (Ideal.Quotient.mk I_pn f)
          rw [hsm, map_mul, heC]
          rfl }
    rw [(e_pn1.trans e_pn2).length_eq]
    exact dvr_length_quotient_uniformizer (PadicInt.irreducible_p (p := ℓ))
  exact ⟨h1, h2_eq, h2_ne, h3_ev, hQ_van_len, hQ_van_inf, hchar_pn, hval_one, hlen_pn⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
