/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.CircularUnitIwasawa
public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.K2iTorsionComparison
public import PaperLib.NumberTheory.Iwasawa.StickelbergerSoule.SouleCyclotomicIndex

import PaperLib.RingTheory.FittingIdeal.Exact
import PaperLib.RingTheory.Iwasawa.FittingCharacteristic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Fitting Specialization, Coates–Sinnott Annihilation, and Soulé–$H^2$–$K_{2i-2}$ Comparison

This entry module establishes exact Fitting-ideal base-change specialization along
$\mathrm{eval}_\alpha : \mathbb{Z}_p\llbracket X \rrbracket \twoheadrightarrow \mathbb{Z}_p$
($\|\alpha\|_p < 1$), Greither–Kurihara–Wiles Fitting specialization, Coates–Sinnott higher
Stickelberger annihilation, and unified Soulé–$H^2$–$K_{2i-2}$ master comparison theorems, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.StickelbergerSoule.souleQuotientEquivOfSubsingletonTorsion`:
  descended $\mathbb{Z}_p$-linear isomorphism $(E / C)_\tau \simeq H^1 / C_{\mathrm{Soule}}$.

## Main results

* `fittingIdeal_quotSMulTop_X_sub_C_eq_map`, `fittingIdeal_zero_quotSMulTop_X_sub_C_eq_span_eval`:
  exact Fitting-ideal specialization and Greither–Kurihara–Wiles criterion.
* `fittingIdeal_zero_souleQuotient_eq_H2_and_span_eval`, `coatesSinnott_bernoulli_annihilator_H2`:
  Soulé Fitting comparison and Coates–Sinnott Bernoulli–Stickelberger annihilation.
* `stickelberger_soule_master_odd_weight_comparison`,
  `stickelberger_soule_master_bijective_chern_comparison`,
  `stickelberger_kubotaLeopoldt_even_weight_K2i_comparison`: unified comparison theorems.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher $K$-groups*,
  Invent. Math. **24** (1974), 149–161, doi:10.1007/BF01404303.
* C. Soulé, *$K$-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295, doi:10.1007/BF01406843.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  no. 3, 493–540, doi:10.2307/1971468.

## Tags

Fitting ideal, Stickelberger element, Coates-Sinnott conjecture, Soule index, Iwasawa theory
-/

public section

open scoped PowerSeries TensorProduct BigOperators Pointwise
open PowerSeries

namespace PaperLib.NumberTheory.StickelbergerSoule

/-! ### 1. Exact Fitting-Ideal Specialization at $X = \alpha$ -/

section FittingSpecialization

variable {p : ℕ} [hp : Fact p.Prime]

private lemma sub_C_evalPadicPowerSeries_mem_span {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1)
    (f : ℤ_[p]⟦X⟧) :
    f - PowerSeries.C (Iwasawa.evalPadicPowerSeries f α) ∈
      Ideal.span {PowerSeries.X - PowerSeries.C α} := by
  rw [← ker_evalPadicRingHom α hα, RingHom.mem_ker, map_sub, evalPadicRingHom_apply,
    evalPadicRingHom_apply, Iwasawa.evalPadicPowerSeries_C, sub_self]

private lemma smul_quotSMulTop_eq_eval_smul {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (f : ℤ_[p]⟦X⟧)
    (q : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :
    f • q = (evalPadicRingHom α hα f) • q := by
  have hmem := sub_C_evalPadicPowerSeries_mem_span hα f
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨g, hg⟩ := hmem
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    have hdiff : f • (Submodule.Quotient.mk m : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) -
        (evalPadicRingHom α hα f) • Submodule.Quotient.mk m = 0 := by
      have hC : (evalPadicRingHom α hα f) •
            (Submodule.Quotient.mk m : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) =
          PowerSeries.C (Iwasawa.evalPadicPowerSeries f α) • Submodule.Quotient.mk m := by
        rw [evalPadicRingHom_apply, ← algebraMap_smul ℤ_[p]⟦X⟧]
        rfl
      rw [hC, ← sub_smul, hg, mul_comm, mul_smul]
      change Submodule.Quotient.mk
          (g • ((PowerSeries.X - PowerSeries.C α) • m)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem _ g ⟨m, Submodule.mem_top, rfl⟩
    exact sub_eq_zero.mp hdiff

/-- If $M$ is a finitely generated $\mathbb{Z}_p\llbracket X \rrbracket$-module with compatible
$\mathbb{Z}_p$-action and $\|\alpha\|_p < 1$, then $M / (X - C(\alpha)) M$ is finitely generated
over $\mathbb{Z}_p$. -/
theorem moduleFinite_quotSMulTop_X_sub_C {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) :
    Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) := by
  let τ : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C α
  have hfinQ : Module.Finite ℤ_[p]⟦X⟧ (QuotSMulTop τ M) :=
    Module.Finite.of_surjective (Submodule.mkQ (τ • (⊤ : Submodule ℤ_[p]⟦X⟧ M)))
      (Submodule.mkQ_surjective _)
  obtain ⟨s, hs⟩ := hfinQ.fg_top
  refine Module.Finite.of_fg_top ⟨s, ?_⟩
  rw [eq_top_iff]
  intro q hqt
  clear hqt
  have hq : q ∈ Submodule.span ℤ_[p]⟦X⟧ (s : Set (QuotSMulTop τ M)) := hs.symm ▸ Submodule.mem_top
  induction hq using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul f x _ hx =>
    rw [smul_quotSMulTop_eq_eval_smul hα f x]
    exact Submodule.smul_mem _ (evalPadicRingHom α hα f) hx

/-- **Exact Fitting-ideal specialization at $X = \alpha$ ($\|\alpha\|_p < 1$)**:
for every finitely generated $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ with compatible
$\mathbb{Z}_p$-action and every $k \in \mathbb{N}$,
$$\mathrm{Fitt}_k^{\mathbb{Z}_p}\bigl(M / (X - C(\alpha)) M\bigr)
  = \mathrm{eval}_\alpha\bigl(\mathrm{Fitt}_k^{\mathbb{Z}_p\llbracket X \rrbracket}(M)\bigr).$$ -/
theorem fittingIdeal_quotSMulTop_X_sub_C_eq_map {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (k : ℕ) :
    let _ : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
      moduleFinite_quotSMulTop_X_sub_C hα
    TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) k =
      (TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M k).map (evalPadicRingHom α hα) := by
  dsimp only
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  let τ : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C α
  let : Algebra ℤ_[p]⟦X⟧ ℤ_[p] := (evalPadicRingHom α hα).toAlgebra
  have hbase : ∀ (r : ℤ_[p]) (m : M),
      (1 : ℤ_[p]) ⊗ₜ[ℤ_[p]⟦X⟧] (r • m) = r • ((1 : ℤ_[p]) ⊗ₜ[ℤ_[p]⟦X⟧] m) := by
    intro r m
    have hr : r • m = PowerSeries.C r • m := (algebraMap_smul ℤ_[p]⟦X⟧ r m).symm
    rw [hr, ← TensorProduct.smul_tmul]
    change (evalPadicRingHom α hα (PowerSeries.C r) * (1 : ℤ_[p])) ⊗ₜ[ℤ_[p]⟦X⟧] m = _
    rw [evalPadicRingHom_apply, Iwasawa.evalPadicPowerSeries_C, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let φ : M →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ_[p]⟦X⟧] M) :=
    { toFun := fun m ↦ (1 : ℤ_[p]) ⊗ₜ[ℤ_[p]⟦X⟧] m
      map_add' := fun m₁ m₂ ↦ TensorProduct.tmul_add 1 m₁ m₂
      map_smul' := fun r m ↦ by simpa using hbase r m }
  have hφ_ker : (τ • (⊤ : Submodule ℤ_[p]⟦X⟧ M)).restrictScalars ℤ_[p] ≤ LinearMap.ker φ := by
    rintro _ ⟨m, -, rfl⟩
    change (1 : ℤ_[p]) ⊗ₜ[ℤ_[p]⟦X⟧] (τ • m) = 0
    rw [← TensorProduct.smul_tmul]
    change (evalPadicRingHom α hα τ * (1 : ℤ_[p])) ⊗ₜ[ℤ_[p]⟦X⟧] m = 0
    have hτ0 : evalPadicRingHom α hα τ = 0 := by
      rw [← RingHom.mem_ker, ker_evalPadicRingHom α hα]
      exact Ideal.mem_span_singleton_self τ
    rw [hτ0, zero_mul, TensorProduct.zero_tmul]
  let toTensor : QuotSMulTop τ M →ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ_[p]⟦X⟧] M) :=
    Submodule.liftQ ((τ • (⊤ : Submodule ℤ_[p]⟦X⟧ M)).restrictScalars ℤ_[p]) φ hφ_ker
  let bil : ℤ_[p] →ₗ[ℤ_[p]⟦X⟧] (M →ₗ[ℤ_[p]⟦X⟧] QuotSMulTop τ M) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ r • (Submodule.Quotient.mk m : QuotSMulTop τ M)
          map_add' := fun m₁ m₂ ↦ by rw [Submodule.Quotient.mk_add, smul_add]
          map_smul' := fun f m ↦ by
            change r • (Submodule.Quotient.mk (f • m) : QuotSMulTop τ M) =
              f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
            rw [Submodule.Quotient.mk_smul, smul_quotSMulTop_eq_eval_smul hα f,
              smul_quotSMulTop_eq_eval_smul hα f, smul_comm] }
      map_add' := fun r₁ r₂ ↦ by
        ext m; exact add_smul r₁ r₂ _
      map_smul' := fun f r ↦ by
        ext m
        change ((evalPadicRingHom α hα f) * r) • (Submodule.Quotient.mk m : QuotSMulTop τ M) =
          f • (r • (Submodule.Quotient.mk m : QuotSMulTop τ M))
        rw [smul_quotSMulTop_eq_eval_smul hα f, mul_smul] }
  let fromTensorAdd : (ℤ_[p] ⊗[ℤ_[p]⟦X⟧] M) →ₗ[ℤ_[p]⟦X⟧] QuotSMulTop τ M :=
    TensorProduct.lift bil
  let fromTensor : (ℤ_[p] ⊗[ℤ_[p]⟦X⟧] M) →ₗ[ℤ_[p]] QuotSMulTop τ M :=
    { toFun := fromTensorAdd
      map_add' := fromTensorAdd.map_add
      map_smul' := fun r t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul s m =>
          change fromTensorAdd ((r * s) ⊗ₜ[ℤ_[p]⟦X⟧] m) = r • fromTensorAdd (s ⊗ₜ[ℤ_[p]⟦X⟧] m)
          simp only [fromTensorAdd, TensorProduct.lift.tmul, bil, LinearMap.coe_mk,
            AddHom.coe_mk, mul_smul]
        | add t₁ t₂ h₁ h₂ =>
          rw [smul_add, map_add, h₁, h₂, map_add, smul_add] }
  let e : QuotSMulTop τ M ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ_[p]⟦X⟧] M) :=
    LinearEquiv.ofLinearMap toTensor fromTensor
      (by
        apply LinearMap.ext
        intro t
        induction t using TensorProduct.inductionOn with
        | tmul r m =>
          change toTensor (fromTensor (r ⊗ₜ[ℤ_[p]⟦X⟧] m)) = r ⊗ₜ[ℤ_[p]⟦X⟧] m
          have hfr : fromTensor (r ⊗ₜ[ℤ_[p]⟦X⟧] m) =
              r • (Submodule.Quotient.mk m : QuotSMulTop τ M) := rfl
          rw [hfr, map_smul]
          change r • ((1 : ℤ_[p]) ⊗ₜ[ℤ_[p]⟦X⟧] m) = r ⊗ₜ[ℤ_[p]⟦X⟧] m
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        | add t₁ t₂ h₁ h₂ =>
          rw [map_add, map_add, h₁, h₂])
      (by
        apply LinearMap.ext
        intro q
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          change fromTensor ((1 : ℤ_[p]) ⊗ₜ[ℤ_[p]⟦X⟧] m) = Submodule.Quotient.mk m
          change (1 : ℤ_[p]) • (Submodule.Quotient.mk m : QuotSMulTop τ M) = _
          rw [one_smul])
  rw [TauCeti.fittingIdeal_congr e k, TauCeti.fittingIdeal_baseChange]
  rfl

/-- Over $\mathbb{Z}_p\llbracket X \rrbracket$, a finitely generated torsion module satisfies
$\mathrm{Fitt}_0^{\Lambda}(M) = \mathrm{char}_{\Lambda}(M)$ if and only if $M$ has no
nontrivial pseudo-null submodule. -/
theorem fittingIdeal_zero_eq_charIdeal_padicPowerSeries_iff {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0 = TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M ↔
      TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M :=
  TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM

/-- **General Fitting specialization upper bound**: for any finitely generated torsion
$\mathbb{Z}_p\llbracket X \rrbracket$-module $M$ with $\mathrm{char}(M) = (f)$ and
$\|\alpha\|_p < 1$,
$$\mathrm{Fitt}_0^{\mathbb{Z}_p}\bigl(M / (X - C(\alpha)) M\bigr) \subseteq (f(\alpha)).$$ -/
theorem fittingIdeal_zero_quotSMulTop_X_sub_C_le_span_eval {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M)
    {f : ℤ_[p]⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f})
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) :
    let _ : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
      moduleFinite_quotSMulTop_X_sub_C hα
    TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) 0 ≤
      Ideal.span {Iwasawa.evalPadicPowerSeries f α} := by
  dsimp only
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  rw [fittingIdeal_quotSMulTop_X_sub_C_eq_map hα 0]
  have hle : TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0 ≤ Ideal.span {f} :=
    hchar ▸ TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal hM
  calc
    (TauCeti.fittingIdeal ℤ_[p]⟦X⟧ M 0).map (evalPadicRingHom α hα)
        ≤ (Ideal.span {f}).map (evalPadicRingHom α hα) := Ideal.map_mono hle
    _ = Ideal.span {Iwasawa.evalPadicPowerSeries f α} := by
      rw [Ideal.map_span, Set.image_singleton, evalPadicRingHom_apply]

/-- **Greither–Kurihara–Wiles Fitting-ideal specialization theorem**: if $M$ is finitely
generated, torsion, and pseudo-null-free over $\mathbb{Z}_p\llbracket X \rrbracket$ with
$\mathrm{char}(M) = (f)$ and $\|\alpha\|_p < 1$, then
$$\mathrm{Fitt}_0^{\mathbb{Z}_p}\bigl(M / (X - C(\alpha)) M\bigr) = (f(\alpha)).$$ -/
theorem fittingIdeal_zero_quotSMulTop_X_sub_C_eq_span_eval {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f})
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) :
    let _ : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
      moduleFinite_quotSMulTop_X_sub_C hα
    TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) 0 =
      Ideal.span {Iwasawa.evalPadicPowerSeries f α} := by
  dsimp only
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  rw [fittingIdeal_quotSMulTop_X_sub_C_eq_map hα 0,
    (fittingIdeal_zero_eq_charIdeal_padicPowerSeries_iff hM).mpr inferInstance, hchar,
    Ideal.map_span, Set.image_singleton, evalPadicRingHom_apply]

/-- **Annihilator membership at $X = \alpha$**: under the hypotheses of the
Greither–Kurihara–Wiles specialization theorem, $f(\alpha)$ lies in the $\mathbb{Z}_p$-annihilator
of $M / (X - C(\alpha)) M$. -/
theorem eval_mem_annihilator_quotSMulTop_X_sub_C {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f})
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) :
    Iwasawa.evalPadicPowerSeries f α ∈
      Module.annihilator ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) := by
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  have hfit := fittingIdeal_zero_quotSMulTop_X_sub_C_eq_span_eval hM hchar hα
  have hle : Ideal.span {Iwasawa.evalPadicPowerSeries f α} ≤
      Module.annihilator ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :=
    hfit ▸ TauCeti.fittingIdeal_zero_le_annihilator
  exact hle (Ideal.mem_span_singleton_self _)

/-- **Pointwise annihilation of $M / (X - C(\alpha)) M$ by $f(\alpha)$**. -/
theorem eval_smul_eq_zero_quotSMulTop_X_sub_C {M : Type*} [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M = Ideal.span {f})
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1)
    (x : QuotSMulTop (PowerSeries.X - PowerSeries.C α) M) :
    Iwasawa.evalPadicPowerSeries f α • x = 0 :=
  Module.mem_annihilator.mp (eval_mem_annihilator_quotSMulTop_X_sub_C hM hchar hα) x

/-- **Equal-characteristic-ideal Fitting comparison**: if two finitely generated torsion
pseudo-null-free $\mathbb{Z}_p\llbracket X \rrbracket$-modules have the same characteristic ideal,
their coinvariants at $X - C(\alpha)$ have identical zeroth $\mathbb{Z}_p$-Fitting ideals. -/
theorem fittingIdeal_zero_quotSMulTop_X_sub_C_eq_of_charIdeal_eq {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℤ_[p]⟦X⟧ M₁] [Module.Finite ℤ_[p]⟦X⟧ M₁]
    [Module ℤ_[p] M₁] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M₁]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M₁]
    [AddCommGroup M₂] [Module ℤ_[p]⟦X⟧ M₂] [Module.Finite ℤ_[p]⟦X⟧ M₂]
    [Module ℤ_[p] M₂] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M₂]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ M₂]
    (hM₁ : Module.IsTorsion ℤ_[p]⟦X⟧ M₁) (hM₂ : Module.IsTorsion ℤ_[p]⟦X⟧ M₂)
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M₁ = TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ M₂)
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) :
    let _ : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₁) :=
      moduleFinite_quotSMulTop_X_sub_C hα
    let _ : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₂) :=
      moduleFinite_quotSMulTop_X_sub_C hα
    TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₁) 0 =
      TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₂) 0 := by
  dsimp only
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₁) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) M₂) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  rw [fittingIdeal_quotSMulTop_X_sub_C_eq_map hα 0,
    fittingIdeal_quotSMulTop_X_sub_C_eq_map hα 0,
    (fittingIdeal_zero_eq_charIdeal_padicPowerSeries_iff hM₁).mpr inferInstance,
    (fittingIdeal_zero_eq_charIdeal_padicPowerSeries_iff hM₂).mpr inferInstance, hchar]

end FittingSpecialization

/-! ### 2. Greither–Kurihara–Wiles Soulé Fitting Comparison & Coates–Sinnott Annihilation -/

section SouleFittingAndCoatesSinnott

variable {p : ℕ} [hp : Fact p.Prime]

/-- When $X_\infty[\tau]$ is trivial in a Tate descent short exact sequence
$0 \to E_\tau \xrightarrow{\iota} H^1 \xrightarrow{\pi} X_\infty[\tau] \to 0$, the induced map
$(E / C)_\tau \to H^1 / C_{\mathrm{Soule}}$ is bijective. -/
theorem bijective_souleQuotientIncl_of_subsingleton_torsion
    {E H1 X_inf : Type*} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E]
    [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E]
    [AddCommGroup H1] [Module ℤ_[p] H1]
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    {ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    [Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ)] :
    Function.Bijective (souleQuotientIncl τ C ι) := by
  obtain ⟨hinj, hex, _⟩ := souleQuotient_shortExact τ C hι hιπ hπ
  refine ⟨hinj, fun y ↦ ?_⟩
  exact (hex y).mp (Subsingleton.elim _ 0)

/-- Canonical $\mathbb{Z}_p$-linear equivalence $(E / C)_\tau \simeq_{\mathbb{Z}_p}
H^1 / C_{\mathrm{Soule}}$ when $X_\infty[\tau]$ is trivial. -/
noncomputable def souleQuotientEquivOfSubsingletonTorsion
    {E H1 X_inf : Type*} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E]
    [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E]
    [AddCommGroup H1] [Module ℤ_[p] H1]
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    {ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    [Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ)] :
    QuotSMulTop τ (E ⧸ C) ≃ₗ[ℤ_[p]] (H1 ⧸ souleCyclotomicSubmodule τ C ι) :=
  LinearEquiv.ofBijective (souleQuotientIncl τ C ι)
    (bijective_souleQuotientIncl_of_subsingleton_torsion τ C hι hιπ hπ)

/-- Underlying-function formula for `souleQuotientEquivOfSubsingletonTorsion`. -/
@[simp, grind =]
theorem souleQuotientEquivOfSubsingletonTorsion_apply
    {E H1 X_inf : Type*} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E]
    [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E]
    [AddCommGroup H1] [Module ℤ_[p] H1]
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    {ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    [Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ)]
    (q : QuotSMulTop τ (E ⧸ C)) :
    souleQuotientEquivOfSubsingletonTorsion τ C hι hιπ hπ q =
      souleQuotientIncl τ C ι q := by
  rw [souleQuotientEquivOfSubsingletonTorsion]
  rfl

/-- General Fitting-ideal product inclusion along the descended Soulé exact sequence
$0 \to (E / C)_\tau \to H^1 / C_{\mathrm{Soule}} \to X_\infty[\tau] \to 0$. -/
theorem fittingIdeal_zero_mul_le_souleQuotient
    {E H1 X_inf : Type*} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E]
    [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E]
    [AddCommGroup H1] [Module ℤ_[p] H1]
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    (τ : ℤ_[p]⟦X⟧) (C : Submodule ℤ_[p]⟦X⟧ E)
    {ι : QuotSMulTop τ E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ}
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    [Module.Finite ℤ_[p] (QuotSMulTop τ (E ⧸ C))]
    [Module.Finite ℤ_[p] (H1 ⧸ souleCyclotomicSubmodule τ C ι)]
    [Module.Finite ℤ_[p] (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ)] :
    TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop τ (E ⧸ C)) 0 *
        TauCeti.fittingIdeal ℤ_[p] (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ) 0 ≤
      TauCeti.fittingIdeal ℤ_[p] (H1 ⧸ souleCyclotomicSubmodule τ C ι) 0 := by
  obtain ⟨_, hex, hsurj⟩ := souleQuotient_shortExact τ C hι hιπ hπ
  exact TauCeti.fittingIdeal_zero_mul_le_of_exact hex hsurj

/-- **Exact $\mathbb{Z}_p$-Fitting ideal of $H^2 \simeq X_{\infty, \tau_\alpha}$** for a
pseudo-null-free torsion Iwasawa module $X_\infty$ with $\mathrm{char}(X_\infty) = (f)$. -/
theorem fittingIdeal_zero_H2_eq_span_eval {X_inf H2 : Type*}
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf] [Module.Finite ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) {f : ℤ_[p]⟦X⟧}
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    TauCeti.fittingIdeal ℤ_[p] H2 0 = Ideal.span {Iwasawa.evalPadicPowerSeries f α} := by
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  rw [TauCeti.fittingIdeal_congr eH2 0,
    fittingIdeal_zero_quotSMulTop_X_sub_C_eq_span_eval hX hcharX hα]

/-- **Greither–Kurihara–Wiles Soulé Fitting-ideal comparison theorem**:
when $E / C$ and $X_\infty$ are finitely generated, torsion, and pseudo-null-free over
$\mathbb{Z}_p\llbracket X \rrbracket$ with $\mathrm{char}(E / C) = \mathrm{char}(X_\infty) = (f)$
and $f(\alpha) \neq 0$, the Tate descent sequence $0 \to E_{\tau_\alpha} \to H^1 \to
X_\infty[\tau_\alpha] \to 0$ and $H^2 \simeq X_{\infty, \tau_\alpha}$ yield exact equality of
zeroth $\mathbb{Z}_p$-Fitting ideals
$$\mathrm{Fitt}_0^{\mathbb{Z}_p}(H^1 / C_{\mathrm{Soule}})
  = \mathrm{Fitt}_0^{\mathbb{Z}_p}(H^2) = (f(\alpha)),$$
and $f(\alpha)$ annihilates both $H^1 / C_{\mathrm{Soule}}$ and $H^2$. -/
theorem fittingIdeal_zero_souleQuotient_eq_H2_and_span_eval
    {E H1 X_inf H2 : Type*} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E]
    [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E]
    [AddCommGroup H1] [Module ℤ_[p] H1]
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf] [Module.Finite ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    (C : Submodule ℤ_[p]⟦X⟧ E) [Module.Finite ℤ_[p]⟦X⟧ (E ⧸ C)]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (E ⧸ C)]
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) {f : ℤ_[p]⟦X⟧}
    {ι : QuotSMulTop (PowerSeries.X - PowerSeries.C α) E →ₗ[ℤ_[p]] H1}
    {π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)}
    [Module.Finite ℤ_[p] (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι)]
    (hι : Function.Injective ι) (hιπ : Function.Exact ι π) (hπ : Function.Surjective π)
    (hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C)) (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0)
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :
    TauCeti.fittingIdeal ℤ_[p]
        (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) 0 =
        TauCeti.fittingIdeal ℤ_[p] H2 0 ∧
      TauCeti.fittingIdeal ℤ_[p] H2 0 = Ideal.span {Iwasawa.evalPadicPowerSeries f α} ∧
      (∀ x : H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι,
        Iwasawa.evalPadicPowerSeries f α • x = 0) ∧
      (∀ y : H2, Iwasawa.evalPadicPowerSeries f α • y = 0) := by
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) (E ⧸ C)) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  have : Subsingleton
      (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf (PowerSeries.X - PowerSeries.C α)) :=
    subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hX hcharX hα hfα
  let eQ := souleQuotientEquivOfSubsingletonTorsion
    (PowerSeries.X - PowerSeries.C α) C hι hιπ hπ
  have hfitH2 : TauCeti.fittingIdeal ℤ_[p] H2 0 = Ideal.span {Iwasawa.evalPadicPowerSeries f α} :=
    fittingIdeal_zero_H2_eq_span_eval hα hX hcharX eH2
  have hfitQ : TauCeti.fittingIdeal ℤ_[p]
      (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) 0 =
      Ideal.span {Iwasawa.evalPadicPowerSeries f α} := by
    rw [TauCeti.fittingIdeal_congr eQ.symm 0,
      fittingIdeal_zero_quotSMulTop_X_sub_C_eq_span_eval hEC (hchar_eq.trans hcharX) hα]
  have hannQ : ∀ x : H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι,
      Iwasawa.evalPadicPowerSeries f α • x = 0 := by
    have hle : Ideal.span {Iwasawa.evalPadicPowerSeries f α} ≤
        Module.annihilator ℤ_[p]
          (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι) :=
      hfitQ ▸ TauCeti.fittingIdeal_zero_le_annihilator
    exact Module.mem_annihilator.mp (hle (Ideal.mem_span_singleton_self _))
  have hannH2 : ∀ y : H2, Iwasawa.evalPadicPowerSeries f α • y = 0 := by
    have hle : Ideal.span {Iwasawa.evalPadicPowerSeries f α} ≤ Module.annihilator ℤ_[p] H2 :=
      hfitH2 ▸ TauCeti.fittingIdeal_zero_le_annihilator
    exact Module.mem_annihilator.mp (hle (Ideal.mem_span_singleton_self _))
  exact ⟨hfitQ.trans hfitH2.symm, hfitH2, hannQ, hannH2⟩

/-- **Coates–Sinnott annihilation under a surjection $X_{\infty, \tau_\alpha} \twoheadrightarrow
H^2$**: even when $X_{\infty, \tau_\alpha} \to H^2$ has a nontrivial kernel $W$,
$(f(\alpha)) \subseteq \mathrm{Fitt}_0^{\mathbb{Z}_p}(H^2)$, so $f(\alpha)$ (and every multiple
of $f(\alpha)$) annihilates $H^2$ and its unramified submodule $H^2_{\mathrm{unr}}$. -/
theorem coatesSinnott_annihilator_H2_and_unramifiedH2
    {X_inf H2 ι : Type*} {H1_v : ι → Type*}
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf] [Module.Finite ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    [∀ v, AddCommGroup (H1_v v)] [∀ v, Module ℤ_[p] (H1_v v)]
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) {f : ℤ_[p]⟦X⟧}
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    {q : QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf →ₗ[ℤ_[p]] H2}
    (hq : Function.Surjective q)
    (δ_et : H2 →ₗ[ℤ_[p]] (∀ v : ι, H1_v v)) :
    Ideal.span {Iwasawa.evalPadicPowerSeries f α} ≤ TauCeti.fittingIdeal ℤ_[p] H2 0 ∧
      (∀ y : H2, Iwasawa.evalPadicPowerSeries f α • y = 0) ∧
      (∀ y : unramifiedH2 δ_et, Iwasawa.evalPadicPowerSeries f α • y = 0) ∧
      (∀ θ : ℤ_[p], Iwasawa.evalPadicPowerSeries f α ∣ θ →
        (∀ y : H2, θ • y = 0) ∧ (∀ y : unramifiedH2 δ_et, θ • y = 0)) := by
  have : Module.Finite ℤ_[p] (QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf) :=
    moduleFinite_quotSMulTop_X_sub_C hα
  have hle_fit : Ideal.span {Iwasawa.evalPadicPowerSeries f α} ≤
      TauCeti.fittingIdeal ℤ_[p] H2 0 := by
    rw [← fittingIdeal_zero_quotSMulTop_X_sub_C_eq_span_eval hX hcharX hα]
    exact TauCeti.fittingIdeal_le_of_surjective hq 0
  have hannH2 : ∀ y : H2, Iwasawa.evalPadicPowerSeries f α • y = 0 :=
    Module.mem_annihilator.mp
      ((hle_fit.trans TauCeti.fittingIdeal_zero_le_annihilator) (Ideal.mem_span_singleton_self _))
  have hannUnr : ∀ y : unramifiedH2 δ_et, Iwasawa.evalPadicPowerSeries f α • y = 0 := fun y ↦
    Subtype.ext (hannH2 y.1)
  refine ⟨hle_fit, hannH2, hannUnr, fun θ ⟨c, hc⟩ ↦ ?_⟩
  rw [hc, mul_comm]
  exact ⟨fun y ↦ by rw [mul_smul, hannH2, smul_zero],
    fun y ↦ by rw [mul_smul, hannUnr, smul_zero]⟩

/-- **Coates–Sinnott annihilation of $K_{\mathrm{loc}}$ and $K_{\mathrm{int}}$ under bijective
Soulé Chern character**: when $\mathrm{ch} : K_{\mathrm{loc}} \xrightarrow{\sim} H^2$ is
bijective and compatible with the Dedekind localization sequence, $f(\alpha)$ annihilates both
$K_{\mathrm{loc}}$ and $K_{\mathrm{int}}$, and $\mathrm{Fitt}_0^{\mathbb{Z}_p}(K_{\mathrm{loc}})
= (f(\alpha))$ whenever $H^2 \simeq X_{\infty, \tau_\alpha}$. -/
theorem coatesSinnott_annihilator_K_int_and_K_loc_of_bijective_chern
    {X_inf H2 K_int K_loc ι : Type*} {R_v H1_v : ι → Type*}
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf] [Module.Finite ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    [AddCommGroup K_int] [Module ℤ_[p] K_int] [Module.Finite ℤ_[p] K_int]
    [AddCommGroup K_loc] [Module ℤ_[p] K_loc] [Module.Finite ℤ_[p] K_loc]
    [∀ v, AddCommGroup (R_v v)] [∀ v, Module ℤ_[p] (R_v v)]
    [∀ v, AddCommGroup (H1_v v)] [∀ v, Module ℤ_[p] (H1_v v)]
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) {f : ℤ_[p]⟦X⟧}
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) X_inf)
    {ι_K : K_int →ₗ[ℤ_[p]] K_loc} {δ_K : K_loc →ₗ[ℤ_[p]] (∀ v : ι, R_v v)}
    (hι : Function.Injective ι_K) (hex : Function.Exact ι_K δ_K)
    {ch : K_loc →ₗ[ℤ_[p]] H2} {δ_et : H2 →ₗ[ℤ_[p]] (∀ v : ι, H1_v v)}
    [Module.Finite ℤ_[p] (unramifiedH2 δ_et)]
    (hch : Function.Bijective ch)
    (β : ∀ v : ι, R_v v ≃ₗ[ℤ_[p]] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    TauCeti.fittingIdeal ℤ_[p] K_loc 0 = Ideal.span {Iwasawa.evalPadicPowerSeries f α} ∧
      TauCeti.fittingIdeal ℤ_[p] K_int 0 = TauCeti.fittingIdeal ℤ_[p] (unramifiedH2 δ_et) 0 ∧
      (∀ x : K_loc, Iwasawa.evalPadicPowerSeries f α • x = 0) ∧
      (∀ x : K_int, Iwasawa.evalPadicPowerSeries f α • x = 0) ∧
      (∀ θ : ℤ_[p], Iwasawa.evalPadicPowerSeries f α ∣ θ → ∀ x : K_int, θ • x = 0) := by
  let eCh : K_loc ≃ₗ[ℤ_[p]] H2 := LinearEquiv.ofBijective ch hch
  have hfitH2 := fittingIdeal_zero_H2_eq_span_eval hα hX hcharX eH2
  have hfitLoc : TauCeti.fittingIdeal ℤ_[p] K_loc 0 =
      Ideal.span {Iwasawa.evalPadicPowerSeries f α} := by
    rw [TauCeti.fittingIdeal_congr eCh 0, hfitH2]
  have hfitInt :=
    fittingIdeal_zero_K_int_eq_unramifiedH2_of_bijective_chern hι hex hch β hcomm
  have hannLoc : ∀ x : K_loc, Iwasawa.evalPadicPowerSeries f α • x = 0 :=
    Module.mem_annihilator.mp
      ((hfitLoc ▸ TauCeti.fittingIdeal_zero_le_annihilator) (Ideal.mem_span_singleton_self _))
  have hannInt : ∀ x : K_int, Iwasawa.evalPadicPowerSeries f α • x = 0 := fun x ↦
    hι (by rw [map_smul, hannLoc, map_zero])
  refine ⟨hfitLoc, hfitInt, hannLoc, hannInt, fun θ ⟨c, hc⟩ x ↦ ?_⟩
  rw [hc, mul_comm, mul_smul, hannInt, smul_zero]

/-- **Coates–Sinnott annihilation via Kubota–Leopoldt Bernoulli interpolation**:
if $f \in \mathbb{Z}_p\llbracket X \rrbracket$ matches the $p$-adic $\zeta$-branch
$L_p(s, \omega^{1 - i})$ at $s = 1 - n$ for an odd prime $p$ with $n \ge 1$ and
$n + i \equiv 1 \pmod{p - 1}$, then at $\alpha = (1 + p)^{1 - n} - 1$, the evaluation
$a = f(\alpha)$ matches $-(1 - p^{n - 1}) B_n / n$, generates $\mathrm{Fitt}_0^{\mathbb{Z}_p}(H^2)$,
annihilates $H^2$ and $H^2_{\mathrm{unr}}$, and when nonzero satisfies $\# H^2 = \|a\|_p^{-1}$. -/
theorem coatesSinnott_bernoulli_annihilator_H2
    {X_inf H2 ι : Type*} {H1_v : ι → Type*}
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf] [Module.Finite ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    [∀ v, AddCommGroup (H1_v v)] [∀ v, Module ℤ_[p] (H1_v v)]
    (hodd : p ≠ 2) {i n : ℕ} (hn : 1 ≤ n) (hmod : n + i ≡ 1 [MOD p - 1])
    {f : ℤ_[p]⟦X⟧}
    (hf : ((Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint p (1 - (n : ℤ))) : ℚ_[p]) :
        ℂ_[p]) = PadicComplex.padicZetaBranch p i (1 - (n : ℂ_[p])))
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (eH2 : H2 ≃ₗ[ℤ_[p]]
      QuotSMulTop (PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint p (1 - (n : ℤ)))) X_inf)
    (δ_et : H2 →ₗ[ℤ_[p]] (∀ v : ι, H1_v v)) :
    let a : ℤ_[p] := Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint p (1 - (n : ℤ)))
    ((a : ℚ_[p]) : ℂ_[p]) =
        -(1 - (p : ℂ_[p]) ^ (n - 1)) * (bernoulli n : ℂ_[p]) / (n : ℂ_[p]) ∧
      TauCeti.fittingIdeal ℤ_[p] H2 0 = Ideal.span {a} ∧
      (∀ y : H2, a • y = 0) ∧
      (∀ y : unramifiedH2 δ_et, a • y = 0) ∧
      (a ≠ 0 → (Nat.card H2 : ℝ) = ‖(a : ℚ_[p])‖⁻¹) := by
  intro a
  have hα := norm_cyclotomicEvalPoint_lt_one p (1 - (n : ℤ))
  have hbern := hf.trans (padicZetaBranch_one_sub_eq_bernoulli hodd i hn hmod)
  have hfit := fittingIdeal_zero_H2_eq_span_eval hα hX hcharX eH2
  have hannH2 : ∀ y : H2, a • y = 0 :=
    Module.mem_annihilator.mp
      ((hfit ▸ TauCeti.fittingIdeal_zero_le_annihilator) (Ideal.mem_span_singleton_self _))
  have hannUnr : ∀ y : unramifiedH2 δ_et, a • y = 0 := fun y ↦ Subtype.ext (hannH2 y.1)
  refine ⟨hbern, hfit, hannH2, hannUnr, fun ha0 ↦ ?_⟩
  rw [Nat.card_congr eH2.toEquiv]
  exact twisted_natCard_quotSMulTop_cast_of_isPseudoNullFree hX hcharX hα ha0

end SouleFittingAndCoatesSinnott

/-! ### 3. Master Unified Poitou–Tate / Soulé Index / Fitting / Higher $K_{2i-2}$ Comparisons -/

section MasterComparisons

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Master Odd-Weight Stickelberger–Soulé–$H^2$–$K_{2i-2}$ Comparison Theorem**:
isolates the algebraic Wiles / Greither–Kurihara Fitting-comparison step by taking as explicit
diagrammatic module and exact-sequence parameters:
1. a four-term Poitou–Tate exact sequence $0 \to E / C \to U_C \to X_{\mathrm{ram}} \to
   Y_{\mathrm{unr}} \to 0$ with Main Conjecture characteristic-ideal inputs
   $\mathrm{char}(X_{\mathrm{ram}}) = \mathrm{char}(U_C) = (f_L)$,
2. a Tate descent short exact sequence $0 \to E_{\tau_\alpha} \to H^1 \to
   Y_{\mathrm{unr}}[\tau_\alpha] \to 0$ and isomorphism $H^2 \simeq Y_{\mathrm{unr}, \tau_\alpha}$,
3. a Dedekind localization exact sequence $0 \to K_{\mathrm{int}} \to K_{\mathrm{loc}} \to
   \bigoplus_v R_v \to 0$ with a compatible surjective Soulé Chern map
   $\mathrm{ch} : K_{\mathrm{loc}} \twoheadrightarrow H^2$. -/
theorem stickelberger_soule_master_odd_weight_comparison
    {E U_C X_ram Y_unr H1 H2 K_int K_loc ι : Type*} {R_v H1_v : ι → Type*}
    [Fintype ι]
    [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E] [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E]
    (C : Submodule ℤ_[p]⟦X⟧ E) [Module.Finite ℤ_[p]⟦X⟧ (E ⧸ C)]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (E ⧸ C)]
    [AddCommGroup U_C] [Module ℤ_[p]⟦X⟧ U_C] [Module.Finite ℤ_[p]⟦X⟧ U_C]
    [AddCommGroup X_ram] [Module ℤ_[p]⟦X⟧ X_ram] [Module.Finite ℤ_[p]⟦X⟧ X_ram]
    [AddCommGroup Y_unr] [Module ℤ_[p]⟦X⟧ Y_unr] [Module.Finite ℤ_[p]⟦X⟧ Y_unr]
    [Module ℤ_[p] Y_unr] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ Y_unr]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ Y_unr]
    [AddCommGroup H1] [Module ℤ_[p] H1]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    [AddCommGroup K_int] [Module ℤ_[p] K_int] [Finite K_int]
    [AddCommGroup K_loc] [Module ℤ_[p] K_loc] [Finite K_loc]
    [∀ v, AddCommGroup (R_v v)] [∀ v, Module ℤ_[p] (R_v v)]
    [∀ v, AddCommGroup (H1_v v)] [∀ v, Module ℤ_[p] (H1_v v)]
    -- Four-term Poitou–Tate exact sequence & Main Conjecture
    {fPT : (E ⧸ C) →ₗ[ℤ_[p]⟦X⟧] U_C} {gPT : U_C →ₗ[ℤ_[p]⟦X⟧] X_ram}
    {hPT : X_ram →ₗ[ℤ_[p]⟦X⟧] Y_unr}
    (hU : Module.IsTorsion ℤ_[p]⟦X⟧ U_C) (hXram : Module.IsTorsion ℤ_[p]⟦X⟧ X_ram)
    (hfPT : Function.Injective fPT) (hfgPT : Function.Exact fPT gPT)
    (hghPT : Function.Exact gPT hPT) (hhPT : Function.Surjective hPT)
    {f_L g : ℤ_[p]⟦X⟧} (hfL0 : f_L ≠ 0)
    (hcharU : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ U_C = Ideal.span {f_L})
    (hMC : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_ram = Ideal.span {f_L})
    (hcharY : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Y_unr = Ideal.span {g})
    -- Tate descent at X - C(α)
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (hgα : Iwasawa.evalPadicPowerSeries g α ≠ 0)
    {ι_tate : QuotSMulTop (PowerSeries.X - PowerSeries.C α) E →ₗ[ℤ_[p]] H1}
    {π_tate : H1 →ₗ[ℤ_[p]]
      Submodule.torsionBy ℤ_[p]⟦X⟧ Y_unr (PowerSeries.X - PowerSeries.C α)}
    [Module.Finite ℤ_[p]
      (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι_tate)]
    (hι_tate : Function.Injective ι_tate) (hιπ_tate : Function.Exact ι_tate π_tate)
    (hπ_tate : Function.Surjective π_tate)
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) Y_unr)
    -- Dedekind localization & Soulé surjective Chern map
    {ι_K : K_int →ₗ[ℤ_[p]] K_loc} {δ_K : K_loc →ₗ[ℤ_[p]] (∀ v : ι, R_v v)}
    (hι_K : Function.Injective ι_K) (hex_K : Function.Exact ι_K δ_K)
    (hδ_K : Function.Surjective δ_K)
    {ch : K_loc →ₗ[ℤ_[p]] H2} (hch : Function.Surjective ch)
    {δ_et : H2 →ₗ[ℤ_[p]] (∀ v : ι, H1_v v)}
    (β : ∀ v : ι, R_v v ≃ₗ[ℤ_[p]] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) = TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Y_unr ∧
      (souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι_tate).toAddSubgroup.index =
        Nat.card H2 ∧
      (Nat.card H2 : ℝ) = ‖(Iwasawa.evalPadicPowerSeries g α : ℚ_[p])‖⁻¹ ∧
      TauCeti.fittingIdeal ℤ_[p]
        (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι_tate) 0 =
        TauCeti.fittingIdeal ℤ_[p] H2 0 ∧
      TauCeti.fittingIdeal ℤ_[p] H2 0 = Ideal.span {Iwasawa.evalPadicPowerSeries g α} ∧
      (∀ y : H2, Iwasawa.evalPadicPowerSeries g α • y = 0) ∧
      (∀ y : unramifiedH2 δ_et, Iwasawa.evalPadicPowerSeries g α • y = 0) ∧
      Nat.card H2 ∣ Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) ∧
      Nat.card H2 ≤ Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) ∧
      Nat.card (unramifiedH2 δ_et) ∣ Nat.card K_int ∧
      Nat.card (unramifiedH2 δ_et) ≤ Nat.card K_int := by
  have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C) := fun x ↦ by
    obtain ⟨r, hr⟩ := @hU (fPT x)
    refine ⟨r, hfPT ?_⟩
    rw [Submonoid.smul_def] at hr ⊢
    rw [map_smul, hr, map_zero]
  have hY : Module.IsTorsion ℤ_[p]⟦X⟧ Y_unr := fun y ↦ by
    obtain ⟨x, rfl⟩ := hhPT y
    obtain ⟨r, hr⟩ := @hXram x
    refine ⟨r, ?_⟩
    rw [Submonoid.smul_def] at hr ⊢
    rw [← map_smul, hr, map_zero]
  have hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Y_unr :=
    (mainConjecture_charIdeal_equiv_of_exact₄ hU hXram hfPT hfgPT hghPT hhPT hfL0 hcharU).mp hMC
  obtain ⟨hidx, -, -⟩ := souleIndex_eq_natCard_H2_of_isPseudoNullFree C hα hι_tate hιπ_tate
    hπ_tate hEC hY hchar_eq hcharY hgα eH2
  obtain ⟨-, hnorm⟩ := souleIndex_cast_eq_padicNorm_inv_of_isPseudoNullFree C hα hι_tate
    hιπ_tate hπ_tate hEC hY hchar_eq hcharY hgα eH2
  obtain ⟨hfit_eq, hfitH2, -, hannH2⟩ := fittingIdeal_zero_souleQuotient_eq_H2_and_span_eval C hα
    hι_tate hιπ_tate hπ_tate hEC hY hchar_eq hcharY hgα eH2
  have hannUnr : ∀ y : unramifiedH2 δ_et, Iwasawa.evalPadicPowerSeries g α • y = 0 := fun y ↦
    Subtype.ext (hannH2 y.1)
  have hdvd_tot := natCard_H2_dvd_natCard_K_int_mul_prod hι_K hex_K hδ_K hch β
  have hle_tot := natCard_H2_le_natCard_K_int_mul_prod hι_K hex_K hδ_K hch β
  have hdvd_unr := natCard_unramifiedH2_dvd_natCard_K_int hex_K hch β hcomm
  have hle_unr := natCard_unramifiedH2_le_natCard_K_int hex_K hch β hcomm
  exact ⟨hchar_eq, hidx, hnorm, hfit_eq, hfitH2, hannH2, hannUnr,
    hdvd_tot, hle_tot, hdvd_unr, hle_unr⟩

/-- **Master Bijective-Chern Stickelberger–Soulé–$H^2$–$K_{2i-2}$ Comparison Theorem**:
when Soulé's Chern character $\mathrm{ch} : K_{\mathrm{loc}} \xrightarrow{\sim} H^2$ is
bijective (e.g. Tate's $K_2$ theorem or Quillen–Lichtenbaum isomorphism), all cardinality,
Fitting-ideal, and Coates–Sinnott annihilation statements sharpen to exact equalities across
$H^1 / C_{\mathrm{Soule}}$, $H^2$, $K_{\mathrm{loc}}$, and $K_{\mathrm{int}}$. -/
theorem stickelberger_soule_master_bijective_chern_comparison
    {E U_C X_ram Y_unr H1 H2 K_int K_loc ι : Type*} {R_v H1_v : ι → Type*}
    [Fintype ι]
    [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E] [Module ℤ_[p] E] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ E]
    (C : Submodule ℤ_[p]⟦X⟧ E) [Module.Finite ℤ_[p]⟦X⟧ (E ⧸ C)]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ (E ⧸ C)]
    [AddCommGroup U_C] [Module ℤ_[p]⟦X⟧ U_C] [Module.Finite ℤ_[p]⟦X⟧ U_C]
    [AddCommGroup X_ram] [Module ℤ_[p]⟦X⟧ X_ram] [Module.Finite ℤ_[p]⟦X⟧ X_ram]
    [AddCommGroup Y_unr] [Module ℤ_[p]⟦X⟧ Y_unr] [Module.Finite ℤ_[p]⟦X⟧ Y_unr]
    [Module ℤ_[p] Y_unr] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ Y_unr]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ Y_unr]
    [AddCommGroup H1] [Module ℤ_[p] H1]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    [AddCommGroup K_int] [Module ℤ_[p] K_int] [Module.Finite ℤ_[p] K_int]
    [AddCommGroup K_loc] [Module ℤ_[p] K_loc] [Module.Finite ℤ_[p] K_loc]
    [∀ v, AddCommGroup (R_v v)] [∀ v, Module ℤ_[p] (R_v v)]
    [∀ v, AddCommGroup (H1_v v)] [∀ v, Module ℤ_[p] (H1_v v)]
    {fPT : (E ⧸ C) →ₗ[ℤ_[p]⟦X⟧] U_C} {gPT : U_C →ₗ[ℤ_[p]⟦X⟧] X_ram}
    {hPT : X_ram →ₗ[ℤ_[p]⟦X⟧] Y_unr}
    (hU : Module.IsTorsion ℤ_[p]⟦X⟧ U_C) (hXram : Module.IsTorsion ℤ_[p]⟦X⟧ X_ram)
    (hfPT : Function.Injective fPT) (hfgPT : Function.Exact fPT gPT)
    (hghPT : Function.Exact gPT hPT) (hhPT : Function.Surjective hPT)
    {f_L g : ℤ_[p]⟦X⟧} (hfL0 : f_L ≠ 0)
    (hcharU : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ U_C = Ideal.span {f_L})
    (hMC : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_ram = Ideal.span {f_L})
    (hcharY : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Y_unr = Ideal.span {g})
    {α : ℤ_[p]} (hα : ‖(α : ℚ_[p])‖ < 1) (hgα : Iwasawa.evalPadicPowerSeries g α ≠ 0)
    {ι_tate : QuotSMulTop (PowerSeries.X - PowerSeries.C α) E →ₗ[ℤ_[p]] H1}
    {π_tate : H1 →ₗ[ℤ_[p]]
      Submodule.torsionBy ℤ_[p]⟦X⟧ Y_unr (PowerSeries.X - PowerSeries.C α)}
    [Module.Finite ℤ_[p]
      (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι_tate)]
    (hι_tate : Function.Injective ι_tate) (hιπ_tate : Function.Exact ι_tate π_tate)
    (hπ_tate : Function.Surjective π_tate)
    (eH2 : H2 ≃ₗ[ℤ_[p]] QuotSMulTop (PowerSeries.X - PowerSeries.C α) Y_unr)
    {ι_K : K_int →ₗ[ℤ_[p]] K_loc} {δ_K : K_loc →ₗ[ℤ_[p]] (∀ v : ι, R_v v)}
    (hι_K : Function.Injective ι_K) (hex_K : Function.Exact ι_K δ_K)
    (hδ_K : Function.Surjective δ_K)
    {ch : K_loc →ₗ[ℤ_[p]] H2} (hch : Function.Bijective ch)
    {δ_et : H2 →ₗ[ℤ_[p]] (∀ v : ι, H1_v v)}
    [Module.Finite ℤ_[p] (unramifiedH2 δ_et)]
    (β : ∀ v : ι, R_v v ≃ₗ[ℤ_[p]] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) =
        (souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι_tate).toAddSubgroup.index ∧
      Nat.card K_int = Nat.card (unramifiedH2 δ_et) ∧
      TauCeti.fittingIdeal ℤ_[p] K_loc 0 =
        TauCeti.fittingIdeal ℤ_[p]
          (H1 ⧸ souleCyclotomicSubmodule (PowerSeries.X - PowerSeries.C α) C ι_tate) 0 ∧
      TauCeti.fittingIdeal ℤ_[p] K_loc 0 = Ideal.span {Iwasawa.evalPadicPowerSeries g α} ∧
      TauCeti.fittingIdeal ℤ_[p] K_int 0 = TauCeti.fittingIdeal ℤ_[p] (unramifiedH2 δ_et) 0 ∧
      (∀ x : K_loc, Iwasawa.evalPadicPowerSeries g α • x = 0) ∧
      (∀ x : K_int, Iwasawa.evalPadicPowerSeries g α • x = 0) := by
  have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hEC : Module.IsTorsion ℤ_[p]⟦X⟧ (E ⧸ C) := fun x ↦ by
    obtain ⟨r, hr⟩ := @hU (fPT x)
    refine ⟨r, hfPT ?_⟩
    rw [Submonoid.smul_def] at hr ⊢
    rw [map_smul, hr, map_zero]
  have hY : Module.IsTorsion ℤ_[p]⟦X⟧ Y_unr := fun y ↦ by
    obtain ⟨x, rfl⟩ := hhPT y
    obtain ⟨r, hr⟩ := @hXram x
    refine ⟨r, ?_⟩
    rw [Submonoid.smul_def] at hr ⊢
    rw [← map_smul, hr, map_zero]
  have hchar_eq : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ (E ⧸ C) =
      TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ Y_unr :=
    (mainConjecture_charIdeal_equiv_of_exact₄ hU hXram hfPT hfgPT hghPT hhPT hfL0 hcharU).mp hMC
  obtain ⟨hidx, -, -⟩ := souleIndex_eq_natCard_H2_of_isPseudoNullFree C hα hι_tate hιπ_tate
    hπ_tate hEC hY hchar_eq hcharY hgα eH2
  obtain ⟨hfit_eq, -, -, -⟩ := fittingIdeal_zero_souleQuotient_eq_H2_and_span_eval C hα
    hι_tate hιπ_tate hπ_tate hEC hY hchar_eq hcharY hgα eH2
  obtain ⟨hfitLoc, hfitInt, hannLoc, hannInt, -⟩ :=
    coatesSinnott_annihilator_K_int_and_K_loc_of_bijective_chern hα hY hcharY eH2
      hι_K hex_K hch β hcomm
  have hcardTot :=
    natCard_K_int_mul_prod_eq_natCard_H2_of_bijective_chern hι_K hex_K hδ_K hch β
  have hcardUnr :=
    natCard_K_int_eq_natCard_unramifiedH2_of_bijective_chern hι_K hex_K hch β hcomm
  have hfitH2 := fittingIdeal_zero_H2_eq_span_eval hα hY hcharY eH2
  exact ⟨hcardTot.trans hidx.symm, hcardUnr, hfitLoc.trans (hfitH2.symm.trans hfit_eq.symm),
    hfitLoc, hfitInt, hannLoc, hannInt⟩

/-- **Even-Weight Kubota–Leopoldt $L$-Value to $H^2$ to $K_{2i-2}$ Comparison Theorem**:
links a power series $f \in \mathbb{Z}_p\llbracket X \rrbracket$ matching
$L_p(1 - n, \omega^{1 - i})$ at $\alpha = (1 + p)^{1 - n} - 1$ (odd prime $p$, $n \ge 1$,
$n + i \equiv 1 \pmod{p - 1}$) to the Bernoulli value $-(1 - p^{n - 1}) B_n / n$, the
cardinality and Fitting ideal of $H^2 \simeq X_{\infty, \tau_\alpha}$, Coates–Sinnott
annihilation, and the Dedekind–Soulé divisibility/cardinality lower bounds on $K_{\mathrm{int}}$. -/
theorem stickelberger_kubotaLeopoldt_even_weight_K2i_comparison
    {X_inf H2 K_int K_loc ι : Type*} {R_v H1_v : ι → Type*} [Fintype ι]
    [AddCommGroup X_inf] [Module ℤ_[p]⟦X⟧ X_inf] [Module.Finite ℤ_[p]⟦X⟧ X_inf]
    [Module ℤ_[p] X_inf] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ X_inf]
    [TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf]
    [AddCommGroup H2] [Module ℤ_[p] H2] [Module.Finite ℤ_[p] H2]
    [AddCommGroup K_int] [Module ℤ_[p] K_int] [Finite K_int]
    [AddCommGroup K_loc] [Module ℤ_[p] K_loc] [Finite K_loc]
    [∀ v, AddCommGroup (R_v v)] [∀ v, Module ℤ_[p] (R_v v)]
    [∀ v, AddCommGroup (H1_v v)] [∀ v, Module ℤ_[p] (H1_v v)]
    (hodd : p ≠ 2) {i n : ℕ} (hn : 1 ≤ n) (hmod : n + i ≡ 1 [MOD p - 1])
    {f : ℤ_[p]⟦X⟧}
    (hf : ((Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint p (1 - (n : ℤ))) : ℚ_[p]) :
        ℂ_[p]) = PadicComplex.padicZetaBranch p i (1 - (n : ℂ_[p])))
    (hX : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf)
    (hcharX : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {f})
    (ha0 : Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint p (1 - (n : ℤ))) ≠ 0)
    (eH2 : H2 ≃ₗ[ℤ_[p]]
      QuotSMulTop (PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint p (1 - (n : ℤ)))) X_inf)
    {ι_K : K_int →ₗ[ℤ_[p]] K_loc} {δ_K : K_loc →ₗ[ℤ_[p]] (∀ v : ι, R_v v)}
    (hι_K : Function.Injective ι_K) (hex_K : Function.Exact ι_K δ_K)
    (hδ_K : Function.Surjective δ_K)
    {ch : K_loc →ₗ[ℤ_[p]] H2} (hch : Function.Surjective ch)
    {δ_et : H2 →ₗ[ℤ_[p]] (∀ v : ι, H1_v v)}
    (β : ∀ v : ι, R_v v ≃ₗ[ℤ_[p]] H1_v v)
    (hcomm : ∀ (x : K_loc) (v : ι), δ_et (ch x) v = β v (δ_K x v)) :
    let a : ℤ_[p] := Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint p (1 - (n : ℤ)))
    ((a : ℚ_[p]) : ℂ_[p]) =
        -(1 - (p : ℂ_[p]) ^ (n - 1)) * (bernoulli n : ℂ_[p]) / (n : ℂ_[p]) ∧
      (Nat.card H2 : ℝ) = ‖(a : ℚ_[p])‖⁻¹ ∧
      TauCeti.fittingIdeal ℤ_[p] H2 0 = Ideal.span {a} ∧
      (∀ y : H2, a • y = 0) ∧
      (∀ y : unramifiedH2 δ_et, a • y = 0) ∧
      Nat.card H2 ∣ Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) ∧
      Nat.card H2 ≤ Nat.card K_int * ∏ v : ι, Nat.card (H1_v v) ∧
      Nat.card (unramifiedH2 δ_et) ∣ Nat.card K_int ∧
      Nat.card (unramifiedH2 δ_et) ≤ Nat.card K_int := by
  intro a
  obtain ⟨hbern, hfit, hannH2, hannUnr, hnorm⟩ :=
    coatesSinnott_bernoulli_annihilator_H2 hodd hn hmod hf hX hcharX eH2 δ_et
  exact ⟨hbern, hnorm ha0, hfit, hannH2, hannUnr,
    natCard_H2_dvd_natCard_K_int_mul_prod hι_K hex_K hδ_K hch β,
    natCard_H2_le_natCard_K_int_mul_prod hι_K hex_K hδ_K hch β,
    natCard_unramifiedH2_dvd_natCard_K_int hex_K hch β hcomm,
    natCard_unramifiedH2_le_natCard_K_int hex_K hch β hcomm⟩

end MasterComparisons

/-! ### 4. Sharp Non-Pseudo-Null-Free Counterexample and End-to-End Instantiated Witnesses -/

section SharpCounterexampleAndWitnesses

private lemma ufd_padicPowerSeries' (p : ℕ) [Fact p.Prime] :
    UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
  TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le

private lemma padicInt_span_p_sq_lt_span_p (p : ℕ) [Fact p.Prime] :
    Ideal.span {(p : ℤ_[p]) ^ 2} < Ideal.span {(p : ℤ_[p])} := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨(p : ℤ_[p]), sq (p : ℤ_[p])⟩
  · intro heq
    have hp_mem : (p : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ 2} :=
      heq.symm ▸ Ideal.mem_span_singleton_self (p : ℤ_[p])
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hp_mem
    have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : (p : ℤ_[p]) * r = 1 := mul_left_cancel₀ hp0 (by linear_combination -hr)
    exact PadicInt.irreducible_p.not_isUnit (IsUnit.of_mul_eq_one r h1)

private lemma quot_C_p_X_equiv_padicInt_quot_p (p : ℕ) [Fact p.Prime] :
    Nonempty ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}) ≃ₗ[ℤ_[p]]
      (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])})) := by
  let cMap : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := PowerSeries.constantCoeff
      map_add' := map_add _
      map_smul' := fun r f ↦ by
        simp [Algebra.smul_def, map_mul, constantCoeff_C] }
  let ψ : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
    (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {(p : ℤ_[p])})).toLinearMap.comp cMap
  have hker : (Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}).restrictScalars ℤ_[p] =
      LinearMap.ker ψ := by
    ext f
    simp only [Submodule.restrictScalars_mem, LinearMap.mem_ker, ψ, cMap, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · intro hf
      obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hf
      have hc := congrArg (PowerSeries.constantCoeff (R := ℤ_[p])) huv
      simp only [map_add, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, add_zero] at hc
      exact ⟨PowerSeries.constantCoeff u, by rw [← hc, mul_comm]⟩
    · rintro ⟨c, hc⟩
      have hsub : f - PowerSeries.C ((p : ℤ_[p]) * c) ∈ Ideal.span {PowerSeries.X} := by
        rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, constantCoeff_C, hc,
          sub_self]
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hsub
      have hdecomp : f = PowerSeries.C c * PowerSeries.C (p : ℤ_[p]) + g * PowerSeries.X := by
        calc
          f = (f - PowerSeries.C ((p : ℤ_[p]) * c)) + PowerSeries.C ((p : ℤ_[p]) * c) :=
            (sub_add_cancel _ _).symm
          _ = PowerSeries.X * g + PowerSeries.C (p : ℤ_[p]) * PowerSeries.C c := by
            rw [hg, map_mul]
          _ = PowerSeries.C c * PowerSeries.C (p : ℤ_[p]) + g * PowerSeries.X := by ring
      exact Ideal.mem_span_pair.mpr ⟨PowerSeries.C c, g, hdecomp.symm⟩
  have hsurj : Function.Surjective ψ := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with
    | H a =>
      refine ⟨PowerSeries.C a, ?_⟩
      simp [ψ, cMap]
  let I : Ideal ℤ_[p]⟦X⟧ := Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}
  have e : (ℤ_[p]⟦X⟧ ⧸ I.restrictScalars ℤ_[p]) ≃ₗ[ℤ_[p]] (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) :=
    (Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective ψ hsurj)
  exact ⟨e⟩

/-- Sharp non-pseudo-null-free counterexample: $M = (\Lambda / (X - p)) \times (\Lambda / (p, X))$
has $\mathrm{char}_\Lambda(M) = (X - p)$, $\mathrm{Fitt}_0^{\mathbb{Z}_p}(M_X) = (p^2) < (f(0))$,
$\# M[X] = p$, and $\# M_X = p^2 \neq \|f(0)\|_p^{-1}$. -/
private theorem nonPseudoNullFree_fitting_strict_lt_and_herbrand_witness (p : ℕ)
    [hp : Fact p.Prime] :
    let Λ := ℤ_[p]⟦X⟧
    let f : Λ := PowerSeries.X - PowerSeries.C (p : ℤ_[p])
    let M := (Λ ⧸ Ideal.span {f}) × (Λ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X})
    let τ : Λ := PowerSeries.X - PowerSeries.C (0 : ℤ_[p])
    have : Module.Finite ℤ_[p] (QuotSMulTop τ M) :=
      moduleFinite_quotSMulTop_X_sub_C (α := (0 : ℤ_[p])) (by simp)
    ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M ∧
      TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {f} ∧
      TauCeti.fittingIdeal Λ M 0 < TauCeti.Iwasawa.charIdeal Λ M ∧
      TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop τ M) 0 = Ideal.span {(p : ℤ_[p]) ^ 2} ∧
      TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop τ M) 0 <
        Ideal.span {Iwasawa.evalPadicPowerSeries f 0} ∧
      Nat.card (Submodule.torsionBy Λ M τ) = p ∧
      Nat.card (QuotSMulTop τ M) = p ^ 2 ∧
      (Nat.card (QuotSMulTop τ M) : ℝ) ≠ ‖(Iwasawa.evalPadicPowerSeries f 0 : ℚ_[p])‖⁻¹ := by
  intro Λ f M τ
  have : UniqueFactorizationMonoid Λ := ufd_padicPowerSeries' p
  have h0lt : ‖((0 : ℤ_[p]) : ℚ_[p])‖ < 1 := by simp
  have : Module.Finite ℤ_[p] (QuotSMulTop τ M) := moduleFinite_quotSMulTop_X_sub_C h0lt
  let Q₁ := Λ ⧸ Ideal.span {f}
  let Q₂ := Λ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p]), PowerSeries.X}
  have hf0 : f ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff (R := ℤ_[p]) 1) h0
    rw [show f = PowerSeries.X - PowerSeries.C (p : ℤ_[p]) from rfl, map_sub, coeff_one_X,
      coeff_C, map_zero] at hc
    simp at hc
  have hQ₁_tors : Module.IsTorsion Λ Q₁ :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf0)
  have hQ₂_pn : TauCeti.Iwasawa.IsPseudoNull Λ Q₂ :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem
        (h𝔮 (Ideal.subset_span (by simp))) (h𝔮 (Ideal.subset_span (by simp)))
  have hM_tors : Module.IsTorsion Λ M := hQ₁_tors.prod hQ₂_pn.isTorsion
  have hcharM : TauCeti.Iwasawa.charIdeal Λ M = Ideal.span {f} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hM_tors .inl_snd
        LinearMap.inl_injective LinearMap.snd_surjective,
      TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf0,
      hQ₂_pn.charIdeal_eq_top, Ideal.mul_top]
  obtain ⟨eQ₂⟩ := quot_C_p_X_equiv_padicInt_quot_p p
  have hp0 : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hcard_p : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = p := by
    rw [natCard_quotient_span_padicInt hp0]
    have hval : IsDiscreteValuationRing.addVal ℤ_[p] (p : ℤ_[p]) = 1 :=
      IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p
    rw [hval, ENat.toNat_one, pow_one]
  have hcardQ₂ : Nat.card Q₂ = p := by
    rw [Nat.card_congr eQ₂.toEquiv, hcard_p]
  have : TauCeti.Iwasawa.IsPseudoNullFree Λ Q₁ := isPseudoNullFree_quotient_span_singleton hf0
  have hnot_pnf : ¬ TauCeti.Iwasawa.IsPseudoNullFree Λ M := by
    intro hpnf
    have hbotM : TauCeti.Iwasawa.maxPseudoNull Λ M = ⊥ := TauCeti.Iwasawa.maxPseudoNull_eq_bot
    have hbotQ₁ : TauCeti.Iwasawa.maxPseudoNull Λ Q₁ = ⊥ := TauCeti.Iwasawa.maxPseudoNull_eq_bot
    have htopQ₂ : TauCeti.Iwasawa.maxPseudoNull Λ Q₂ = ⊤ :=
      TauCeti.Iwasawa.isPseudoNull_iff_maxPseudoNull_eq_top.mp hQ₂_pn
    have heqProd : TauCeti.Iwasawa.maxPseudoNull Λ M =
        (⊥ : Submodule Λ Q₁).prod (⊤ : Submodule Λ Q₂) := by
      rw [TauCeti.Iwasawa.maxPseudoNull_prod, hbotQ₁, htopQ₂]
    have hsubQ₂ : Subsingleton Q₂ := ⟨fun x y ↦ by
      have hx : ((0, x) : M) ∈ TauCeti.Iwasawa.maxPseudoNull Λ M :=
        heqProd.symm ▸ ⟨Submodule.zero_mem _, Submodule.mem_top⟩
      have hy : ((0, y) : M) ∈ TauCeti.Iwasawa.maxPseudoNull Λ M :=
        heqProd.symm ▸ ⟨Submodule.zero_mem _, Submodule.mem_top⟩
      rw [hbotM] at hx hy
      have hx0 : x = 0 := congrArg Prod.snd hx
      have hy0 : y = 0 := congrArg Prod.snd hy
      rw [hx0, hy0]⟩
    have h1 : Nat.card Q₂ = 1 := Nat.card_unique
    exact hp.out.ne_one (hcardQ₂.symm.trans h1)
  have hfit_lt_char : TauCeti.fittingIdeal Λ M 0 < TauCeti.Iwasawa.charIdeal Λ M := by
    refine lt_of_le_of_ne (TauCeti.Iwasawa.fittingIdeal_zero_le_charIdeal hM_tors) fun heq ↦ ?_
    exact hnot_pnf ((fittingIdeal_zero_eq_charIdeal_padicPowerSeries_iff hM_tors).mp heq)
  have heval_f : Iwasawa.evalPadicPowerSeries f 0 = -(p : ℤ_[p]) := by
    rw [← evalPadicRingHom_apply 0 h0lt,
      show f = PowerSeries.X - PowerSeries.C (p : ℤ_[p]) from rfl,
      map_sub, evalPadicRingHom_apply, evalPadicRingHom_apply,
      Iwasawa.evalPadicPowerSeries_X, Iwasawa.evalPadicPowerSeries_C, zero_sub]
  have hfit_spec : TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop τ M) 0 =
      Ideal.span {(p : ℤ_[p]) ^ 2} := by
    rw [fittingIdeal_quotSMulTop_X_sub_C_eq_map h0lt 0, TauCeti.fittingIdeal_prod_zero,
      TauCeti.fittingIdeal_quotient_zero, TauCeti.fittingIdeal_quotient_zero, Ideal.map_mul,
      Ideal.map_span, Ideal.map_span, Set.image_singleton, evalPadicRingHom_apply, heval_f,
      Ideal.span_singleton_neg]
    have hmap2 : Ideal.span ((evalPadicRingHom 0 h0lt) '' {PowerSeries.C (p : ℤ_[p]),
        PowerSeries.X}) = Ideal.span {(p : ℤ_[p])} := by
      rw [Set.image_pair, evalPadicRingHom_apply, evalPadicRingHom_apply,
        Iwasawa.evalPadicPowerSeries_C, Iwasawa.evalPadicPowerSeries_X]
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ (rfl | hx)
        · exact Ideal.mem_span_singleton_self _
        · rw [Set.mem_singleton_iff.mp hx]; exact Submodule.zero_mem _
      · rintro _ hx
        rw [Set.mem_singleton_iff.mp hx]
        exact Ideal.subset_span (Set.mem_insert _ _)
    rw [hmap2, Ideal.span_singleton_mul_span_singleton, sq]
  have hfit_spec_lt : TauCeti.fittingIdeal ℤ_[p] (QuotSMulTop τ M) 0 <
      Ideal.span {Iwasawa.evalPadicPowerSeries f 0} := by
    rw [hfit_spec, heval_f, Ideal.span_singleton_neg]
    exact padicInt_span_p_sq_lt_span_p p
  have hf_eval_ne : Iwasawa.evalPadicPowerSeries f 0 ≠ 0 := by
    rw [heval_f]; exact neg_ne_zero.mpr hp0
  have hsubQ₁_tors : Subsingleton (Submodule.torsionBy Λ Q₁ τ) :=
    subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hQ₁_tors
      (TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf0) h0lt hf_eval_ne
  have hτ_eq_X : τ = PowerSeries.X := by simp [τ]
  have hX_kills_Q₂ : ∀ y : Q₂, τ • y = 0 := fun y ↦ by
    induction y using Submodule.Quotient.induction_on with
    | H g =>
      rw [hτ_eq_X]
      change Submodule.Quotient.mk (PowerSeries.X * g) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right g _ (Ideal.subset_span (by simp))
  let eTors : Submodule.torsionBy Λ M τ ≃ Q₂ :=
    { toFun := fun z ↦ z.1.2
      invFun := fun y ↦ ⟨(0, y), by
        rw [Submodule.mem_torsionBy_iff]
        exact Prod.ext (smul_zero τ) (hX_kills_Q₂ y)⟩
      left_inv := fun ⟨⟨x, y⟩, hz⟩ ↦ by
        rw [Submodule.mem_torsionBy_iff] at hz
        have hxτ : x ∈ Submodule.torsionBy Λ Q₁ τ := by
          rw [Submodule.mem_torsionBy_iff]
          exact congrArg Prod.fst hz
        have hx0 : x = 0 := congrArg Subtype.val
          (Subsingleton.elim (⟨x, hxτ⟩ : Submodule.torsionBy Λ Q₁ τ) 0)
        exact Subtype.ext (Prod.ext hx0.symm rfl)
      right_inv := fun _ ↦ rfl }
  have hcard_tors : Nat.card (Submodule.torsionBy Λ M τ) = p := by
    rw [Nat.card_congr eTors, hcardQ₂]
  have hcard_quot : Nat.card (QuotSMulTop τ M) = p ^ 2 := by
    rw [twisted_natCard_quotSMulTop_eq_mul_prime_pow hM_tors hcharM h0lt hf_eval_ne, hcard_tors,
      heval_f]
    have hval : IsDiscreteValuationRing.addVal ℤ_[p] (-(p : ℤ_[p])) = 1 := by
      have hneg : (-(p : ℤ_[p])) = ((-1 : ℤ_[p]ˣ) : ℤ_[p]) * (p : ℤ_[p]) := by simp
      rw [hneg, (IsDiscreteValuationRing.addVal ℤ_[p]).map_mul,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit (-1 : ℤ_[p]ˣ), zero_add]
      exact IsDiscreteValuationRing.addVal_uniformizer PadicInt.irreducible_p
    rw [hval, ENat.toNat_one, pow_one, sq]
  have hnorm_ne : (Nat.card (QuotSMulTop τ M) : ℝ) ≠
      ‖(Iwasawa.evalPadicPowerSeries f 0 : ℚ_[p])‖⁻¹ := by
    rw [hcard_quot, heval_f, PadicInt.coe_neg, norm_neg,
      show ((p : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) from rfl, Padic.norm_p, inv_inv]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    push_cast
    nlinarith
  exact ⟨hnot_pnf, hcharM, hfit_lt_char, hfit_spec, hfit_spec_lt, hcard_tors, hcard_quot, hnorm_ne⟩

/-- Rank-$1$ linear characteristic-ideal instantiation of
`stickelberger_soule_master_bijective_chern_comparison` for $a \neq (1 + p)^{i - 1} - 1$. -/
private theorem endToEnd_rankOne_fitting_soule_K2i_witness (p : ℕ) [hp : Fact p.Prime] {i : ℕ}
    {a : ℤ_[p]} (ha_ne : a ≠ cyclotomicEvalPoint p ((i : ℤ) - 1)) :
    let Λ := ℤ_[p]⟦X⟧
    let α := cyclotomicEvalPoint p ((i : ℤ) - 1)
    let τ : Λ := PowerSeries.X - PowerSeries.C α
    let f : Λ := PowerSeries.X - PowerSeries.C a
    let C : Submodule Λ Λ := Ideal.span {f}
    let Q := Λ ⧸ C
    let H1 := QuotSMulTop τ Λ
    let H2 := QuotSMulTop τ Q
    have : Module.Finite ℤ_[p] H2 :=
      moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1))
    have : Module.Finite ℤ_[p]
        (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) := by
      have : Module.Finite ℤ_[p] H1 :=
        moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1))
      exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    (souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)).toAddSubgroup.index =
        Nat.card H2 ∧
      ((souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)).toAddSubgroup.index : ℝ) =
        ‖((α - a : ℤ_[p]) : ℚ_[p])‖⁻¹ ∧
      TauCeti.fittingIdeal ℤ_[p]
        (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) 0 =
        Ideal.span {α - a} ∧
      TauCeti.fittingIdeal ℤ_[p] H2 0 = Ideal.span {α - a} ∧
      (∀ y : H2, (α - a) • y = 0) := by
  intro Λ α τ f C Q H1 H2
  have : UniqueFactorizationMonoid Λ := ufd_padicPowerSeries' p
  have hα := norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1)
  have : Module.Finite ℤ_[p] H1 := moduleFinite_quotSMulTop_X_sub_C hα
  have : Module.Finite ℤ_[p] H2 := moduleFinite_quotSMulTop_X_sub_C hα
  have : Module.Finite ℤ_[p]
      (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hf0 : f ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff (R := ℤ_[p]) 1) h0
    simp [f] at hc
  have : TauCeti.Iwasawa.IsPseudoNullFree Λ Q := isPseudoNullFree_quotient_span_singleton hf0
  have hQtors : Module.IsTorsion Λ Q :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf0)
  have hcharQ : TauCeti.Iwasawa.charIdeal Λ Q = Ideal.span {f} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf0
  have heval_f : Iwasawa.evalPadicPowerSeries f α = α - a := by
    rw [← evalPadicRingHom_apply α hα, show f = PowerSeries.X - PowerSeries.C a from rfl,
      map_sub, evalPadicRingHom_apply, evalPadicRingHom_apply,
      Iwasawa.evalPadicPowerSeries_X, Iwasawa.evalPadicPowerSeries_C]
  have hfα : Iwasawa.evalPadicPowerSeries f α ≠ 0 := by
    rw [heval_f]
    exact sub_ne_zero.mpr ha_ne.symm
  have : Subsingleton (Submodule.torsionBy Λ Q τ) :=
    subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree hQtors hcharQ hα hfα
  let π_tate : H1 →ₗ[ℤ_[p]] Submodule.torsionBy Λ Q τ := 0
  have hι_inj : Function.Injective (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) := Function.injective_id
  have hιπ : Function.Exact (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) π_tate := fun y ↦
    ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ Subsingleton.elim _ _⟩
  have hπ_surj : Function.Surjective π_tate := fun z ↦ ⟨0, Subsingleton.elim 0 z⟩
  let fPT : Q →ₗ[Λ] (Q × Q) := LinearMap.inl Λ Q Q
  let gPT : (Q × Q) →ₗ[Λ] (Q × Q) := LinearMap.comp (LinearMap.inl Λ Q Q) (LinearMap.snd Λ Q Q)
  let hPT : (Q × Q) →ₗ[Λ] Q := LinearMap.snd Λ Q Q
  have hfPT : Function.Injective fPT := LinearMap.inl_injective
  have hfgPT : Function.Exact fPT gPT := fun ⟨x, y⟩ ↦ by
    change (y, (0 : Q)) = (0, 0) ↔ ∃ z : Q, (z, (0 : Q)) = (x, y)
    constructor
    · intro h; refine ⟨x, Prod.ext rfl (congrArg Prod.fst h).symm⟩
    · rintro ⟨z, hz⟩; exact Prod.ext (congrArg Prod.snd hz).symm rfl
  have hghPT : Function.Exact gPT hPT := fun ⟨x, y⟩ ↦ by
    change y = 0 ↔ ∃ z : Q × Q, (z.2, (0 : Q)) = (x, y)
    constructor
    · intro hy; refine ⟨(0, x), Prod.ext rfl hy.symm⟩
    · rintro ⟨z, hz⟩; exact (congrArg Prod.snd hz).symm
  have hhPT : Function.Surjective hPT := LinearMap.snd_surjective
  have hQQ_tors : Module.IsTorsion Λ (Q × Q) := hQtors.prod hQtors
  have hcharQQ : TauCeti.Iwasawa.charIdeal Λ (Q × Q) = Ideal.span {f ^ 2} := by
    rw [TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hQQ_tors .inl_snd
        LinearMap.inl_injective LinearMap.snd_surjective, hcharQ,
      Ideal.span_singleton_mul_span_singleton, sq]
  have hf2_ne : f ^ 2 ≠ 0 := pow_ne_zero 2 hf0
  let δ0 : H2 →ₗ[ℤ_[p]] (∀ _ : Empty, PUnit.{1}) := 0
  have : Module.Finite ℤ_[p] (unramifiedH2 δ0) := by
    have : Finite H2 := (twisted_finite_torsionBy_and_quotSMulTop hQtors hcharQ hα hfα).2
    exact Module.Finite.of_finite
  obtain ⟨hcard_eq, -, hfit_loc_eq_Q, hfit_loc_eq_span, -, hannLoc, -⟩ :=
    stickelberger_soule_master_bijective_chern_comparison (ι := Empty)
      (R_v := fun _ ↦ PUnit.{1}) (H1_v := fun _ ↦ PUnit.{1})
      (E := Λ) (U_C := Q × Q) (X_ram := Q × Q) (Y_unr := Q) (H1 := H1) (H2 := H2)
      (K_int := H2) (K_loc := H2) C
      hQQ_tors hQQ_tors hfPT hfgPT hghPT hhPT hf2_ne hcharQQ hcharQQ hcharQ
      hα hfα hι_inj hιπ hπ_surj (LinearEquiv.refl ℤ_[p] H2)
      (ι_K := LinearMap.id) (δ_K := δ0) Function.injective_id
      (fun x ↦ by simp [δ0]) (fun y ↦ ⟨0, funext fun v ↦ Empty.elim v⟩)
      (ch := LinearMap.id) Function.bijective_id (δ_et := δ0)
      (fun v ↦ Empty.elim v) (fun _ v ↦ Empty.elim v)
  have hprod1 : (∏ _v : Empty, Nat.card (PUnit.{1})) = 1 := Finset.prod_empty
  rw [hprod1, mul_one] at hcard_eq
  rw [heval_f] at hfit_loc_eq_span hannLoc
  obtain ⟨hnorm, -⟩ := souleIndex_cast_eq_padicNorm_inv_of_isPseudoNullFree C hα hι_inj hιπ
    hπ_surj hQtors hQtors rfl hcharQ hfα (LinearEquiv.refl ℤ_[p] H2)
  rw [heval_f] at hnorm
  exact ⟨hcard_eq.symm, hnorm, hfit_loc_eq_Q.symm.trans hfit_loc_eq_span, hfit_loc_eq_span, hannLoc⟩

/-- **Concrete numerical rank-$1$ witnesses at $(p, i, a) = (5, 3, 0)$ and $(5, 3, 10)$**:
verifies index $= \# H^2 = 5$, $\mathrm{Fitt}_0 = (5)$, and $5$-annihilation at $a = 0$, together
with index $= \# H^2 = 25$, $\mathrm{Fitt}_0 = (25)$, and $25$-annihilation at $a = 10$. -/
private theorem endToEnd_rankOne_fitting_p5_i3 :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let α := cyclotomicEvalPoint 5 ((3 : ℤ) - 1)
    let τ : ℤ_[5]⟦X⟧ := PowerSeries.X - PowerSeries.C α
    let H1 := QuotSMulTop τ ℤ_[5]⟦X⟧
    let check (a d : ℤ_[5]) (n : ℕ) : Prop :=
      let C : Submodule ℤ_[5]⟦X⟧ ℤ_[5]⟦X⟧ := Ideal.span {PowerSeries.X - PowerSeries.C a}
      let H2 := QuotSMulTop τ (ℤ_[5]⟦X⟧ ⧸ C)
      have : Module.Finite ℤ_[5] H2 :=
        moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one 5 ((3 : ℤ) - 1))
      have : Module.Finite ℤ_[5]
          (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[5]] H1)) := by
        have : Module.Finite ℤ_[5] H1 :=
          moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one 5 ((3 : ℤ) - 1))
        exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
      (souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[5]] H1)).toAddSubgroup.index = n ∧
        Nat.card H2 = n ∧
        TauCeti.fittingIdeal ℤ_[5]
          (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[5]] H1)) 0 =
          Ideal.span {d} ∧
        TauCeti.fittingIdeal ℤ_[5] H2 0 = Ideal.span {d} ∧
        (∀ y : H2, d • y = 0)
    check 0 5 5 ∧ check 10 25 25 := by
  intro _ α τ H1 check
  have hα_val : α = (35 : ℤ_[5]) := by
    rw [show α = cyclotomicEvalPoint 5 (2 : ℤ) from by
      change cyclotomicEvalPoint 5 ((3 : ℤ) - 1) = _; norm_num]
    simp only [cyclotomicEvalPoint_def, zpow_ofNat, Units.val_pow_eq_pow_val,
      val_cyclotomicBaseUnit]; norm_num
  have h5 : ‖((5 : ℤ_[5]) : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by
    rw [show ((5 : ℤ_[5]) : ℚ_[5]) = ((5 : ℕ) : ℚ_[5]) by push_cast; rfl, Padic.norm_p]; norm_num
  have h7u : IsUnit (7 : ℤ_[5]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ ?_)
    have hz : PadicInt.toZMod (7 : ℤ_[5]) = 0 :=
      (PadicInt.toZMod_eq_zero_iff_dvd _).mpr ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)
    rw [map_ofNat] at hz; exact absurd hz (by decide)
  constructor
  · have hspan : Ideal.span {cyclotomicEvalPoint 5 (((3 : ℕ) : ℤ) - 1) - (0 : ℤ_[5])} =
        Ideal.span {(5 : ℤ_[5])} := by
      change Ideal.span {α - 0} = _
      rw [sub_zero, hα_val, show (35 : ℤ_[5]) = (5 : ℤ_[5]) * (7 : ℤ_[5]) by norm_num,
        Ideal.span_singleton_mul_right_unit h7u]
    obtain ⟨hidx_eq, hidx_norm, hfitQ, hfitH2, -⟩ :=
      endToEnd_rankOne_fitting_soule_K2i_witness 5 (i := 3) (a := (0 : ℤ_[5]))
        (by change (0 : ℤ_[5]) ≠ α; rw [hα_val]; norm_num)
    have hnorm35 :
        ‖(((cyclotomicEvalPoint 5 (((3 : ℕ) : ℤ) - 1) - (0 : ℤ_[5]) : ℤ_[5]) : ℚ_[5]))‖⁻¹ =
          (5 : ℝ) := by
      have hfac : cyclotomicEvalPoint 5 (((3 : ℕ) : ℤ) - 1) - (0 : ℤ_[5]) =
          (5 : ℤ_[5]) * (7 : ℤ_[5]) := by
        change α - 0 = _; rw [sub_zero, hα_val]; norm_num
      have h7 : ‖((7 : ℤ_[5]) : ℚ_[5])‖ = 1 := PadicInt.isUnit_iff.mp h7u
      rw [hfac, PadicInt.coe_mul, norm_mul, mul_inv, h7, inv_one, mul_one, h5, inv_inv]
    have hidx5 : (souleCyclotomicSubmodule τ
        (Ideal.span {PowerSeries.X - PowerSeries.C (0 : ℤ_[5])})
        (LinearMap.id : H1 →ₗ[ℤ_[5]] H1)).toAddSubgroup.index = 5 := by
      rw [hnorm35] at hidx_norm; exact_mod_cast hidx_norm
    rw [hspan] at hfitQ hfitH2
    have : Module.Finite ℤ_[5]
        (QuotSMulTop τ (ℤ_[5]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (0 : ℤ_[5])})) :=
      moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one 5 ((3 : ℤ) - 1))
    refine ⟨hidx5, hidx_eq.symm.trans hidx5, hfitQ, hfitH2, fun y ↦ ?_⟩
    exact Module.mem_annihilator.mp
      (TauCeti.fittingIdeal_zero_le_annihilator (hfitH2.symm ▸ Ideal.mem_span_singleton_self _)) y
  · have hsub_val : cyclotomicEvalPoint 5 (((3 : ℕ) : ℤ) - 1) - (10 : ℤ_[5]) = (25 : ℤ_[5]) := by
      change α - (10 : ℤ_[5]) = (25 : ℤ_[5]); rw [hα_val]; norm_num
    obtain ⟨hidx_eq, hidx_norm, hfitQ, hfitH2, hann⟩ := endToEnd_rankOne_fitting_soule_K2i_witness 5
      (i := 3) (a := (10 : ℤ_[5])) (by change (10 : ℤ_[5]) ≠ α; rw [hα_val]; norm_num)
    rw [hsub_val] at hidx_norm hfitQ hfitH2 hann
    have hnorm25 : ‖((25 : ℤ_[5]) : ℚ_[5])‖⁻¹ = (25 : ℝ) := by
      rw [show (25 : ℤ_[5]) = (5 : ℤ_[5]) ^ 2 by norm_num, PadicInt.coe_pow, norm_pow, h5]
      norm_num
    have hidx25 : (souleCyclotomicSubmodule τ
        (Ideal.span {PowerSeries.X - PowerSeries.C (10 : ℤ_[5])})
        (LinearMap.id : H1 →ₗ[ℤ_[5]] H1)).toAddSubgroup.index = 25 := by
      rw [hnorm25] at hidx_norm; exact_mod_cast hidx_norm
    exact ⟨hidx25, hidx_eq.symm.trans hidx25, hfitQ, hfitH2, hann⟩

/-- **End-to-end regular-prime odd-weight Fitting and generation witness** at
$(p, i) \in \{(5, 3), (7, 5), (11, 7)\}$: verifies $\# H^2 = 1$, $C_{\mathrm{Soule}} = H^1$,
$[H^1 : C_{\mathrm{Soule}}] = 1$, and $\mathrm{Fitt}_0^{\mathbb{Z}_p}(H^1 / C_{\mathrm{Soule}})
= \mathrm{Fitt}_0^{\mathbb{Z}_p}(H^2) = \top$. -/
private theorem endToEnd_regular_prime_odd_weight_fitting_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let check (p : ℕ) [Fact p.Prime] (i : ℕ) : Prop :=
      let α := cyclotomicEvalPoint p ((i : ℤ) - 1)
      let τ : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C α
      let C : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ := Ideal.span {(1 : ℤ_[p]⟦X⟧)}
      let H1 := QuotSMulTop τ ℤ_[p]⟦X⟧
      let H2 := QuotSMulTop τ (ℤ_[p]⟦X⟧ ⧸ C)
      have : Module.Finite ℤ_[p] H2 :=
        moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1))
      have : Module.Finite ℤ_[p]
          (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) := by
        have : Module.Finite ℤ_[p] H1 :=
          moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1))
        exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
      Nat.card H2 = 1 ∧
        souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1) = ⊤ ∧
        (souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)).toAddSubgroup.index = 1 ∧
        TauCeti.fittingIdeal ℤ_[p]
          (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) 0 = ⊤ ∧
        TauCeti.fittingIdeal ℤ_[p] H2 0 = ⊤
    check 5 3 ∧ check 7 5 ∧ check 11 7 := by
  intro _ _ _ check
  have hgen : ∀ (p : ℕ) [Fact p.Prime] (i : ℕ), check p i := fun p _ i ↦ by
    have hα := norm_cyclotomicEvalPoint_lt_one p ((i : ℤ) - 1)
    let τ : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C (cyclotomicEvalPoint p ((i : ℤ) - 1))
    let C : Submodule ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ := Ideal.span {(1 : ℤ_[p]⟦X⟧)}
    let X_inf := ℤ_[p]⟦X⟧ ⧸ C
    let H1 := QuotSMulTop τ ℤ_[p]⟦X⟧
    have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ := ufd_padicPowerSeries' p
    have : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[p]⟦X⟧ X_inf :=
      isPseudoNullFree_quotient_span_singleton one_ne_zero
    have hchar : TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ X_inf = Ideal.span {(1 : ℤ_[p]⟦X⟧)} :=
      TauCeti.Iwasawa.charIdeal_quotient_span_singleton one_ne_zero
    have htors : Module.IsTorsion ℤ_[p]⟦X⟧ X_inf := Ideal.isTorsion_quotient_of_mem
      (Ideal.mem_span_singleton_self (1 : ℤ_[p]⟦X⟧)) (mem_nonZeroDivisors_of_ne_zero one_ne_zero)
    have hunit : IsUnit (Iwasawa.evalPadicPowerSeries (1 : ℤ_[p]⟦X⟧)
        (cyclotomicEvalPoint p ((i : ℤ) - 1))) := by
      rw [← constantCoeff_padicShiftEquiv _ hα, map_one, PowerSeries.constantCoeff_one]
      exact isUnit_one
    have : Subsingleton (Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ) :=
      subsingleton_torsionBy_X_sub_C_of_isPseudoNullFree htors hchar hα hunit.ne_zero
    let π : H1 →ₗ[ℤ_[p]] Submodule.torsionBy ℤ_[p]⟦X⟧ X_inf τ := 0
    obtain ⟨hcard, htop, hidx⟩ := souleCyclotomicSubmodule_eq_top_of_isUnit_eval C hα
      (ι := (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) (π := π)
      Function.injective_id (fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ Subsingleton.elim _ _⟩)
      (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩) htors htors rfl hchar hunit (LinearEquiv.refl ℤ_[p] _)
    have : Module.Finite ℤ_[p] H1 := moduleFinite_quotSMulTop_X_sub_C hα
    have : Module.Finite ℤ_[p] (QuotSMulTop τ X_inf) := moduleFinite_quotSMulTop_X_sub_C hα
    have : Module.Finite ℤ_[p]
        (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    have hsubQ : Subsingleton
        (H1 ⧸ souleCyclotomicSubmodule τ C (LinearMap.id : H1 →ₗ[ℤ_[p]] H1)) :=
      htop ▸ Submodule.Quotient.subsingleton_iff.mpr rfl
    exact ⟨hcard, htop, hidx, TauCeti.fittingIdeal_zero_eq_top_iff.mpr hsubQ,
      TauCeti.fittingIdeal_zero_eq_top_iff.mpr (Nat.card_eq_one_iff_unique.mp hcard).1⟩
  exact ⟨hgen 5 3, hgen 7 5, hgen 11 7⟩

/-- Irregular-prime Kurihara–Soulé instantiation of
`stickelberger_kubotaLeopoldt_even_weight_K2i_comparison` at $(p, n, i) = (691, 12, 679)$. -/
private theorem endToEnd_kurihara_soule_691_K22_fitting_witness :
    let _ : Fact (Nat.Prime 691) := ⟨prime_691⟩
    let α := cyclotomicEvalPoint 691 (1 - (12 : ℤ))
    let τ : ℤ_[691]⟦X⟧ := PowerSeries.X - PowerSeries.C α
    let a_KL : ℤ_[691] :=
      ⟨-(1 - (691 : ℚ_[691]) ^ 11) * (bernoulli 12 : ℚ_[691]) / 12, by
        change ‖-(1 - (691 : ℚ_[691]) ^ 11) * (bernoulli 12 : ℚ_[691]) / 12‖ ≤ 1
        rw [norm_kubotaLeopoldt_twelve_691]; norm_num⟩
    let f : ℤ_[691]⟦X⟧ := PowerSeries.X - PowerSeries.C (α - a_KL)
    let H2 := QuotSMulTop τ (ℤ_[691]⟦X⟧ ⧸ Ideal.span {f})
    have : Subsingleton (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) := by
      simpa using subsingleton_primaryComponent_zmod_prime_pow_sub_one
        (p := 691) (f := 1) (i := 12) prime_691 le_rfl (by decide)
    let _ : Module ℤ_[691] (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) :=
      { smul := fun _ _ ↦ 0, one_smul := fun _ ↦ Subsingleton.elim _ _,
        mul_smul := fun _ _ _ ↦ Subsingleton.elim _ _, smul_zero := fun _ ↦ rfl,
        smul_add := fun _ _ _ ↦ Subsingleton.elim _ _,
        add_smul := fun _ _ _ ↦ Subsingleton.elim _ _,
        zero_smul := fun _ ↦ rfl }
    ‖(-(1 - (691 : ℚ_[691]) ^ 11) * (bernoulli 12 : ℚ_[691]) / 12)‖ = (691 : ℝ)⁻¹ ∧
      (have : Module.Finite ℤ_[691] H2 :=
        moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one 691 (1 - (12 : ℤ)))
      TauCeti.fittingIdeal ℤ_[691] H2 0 = Ideal.span {(691 : ℤ_[691])}) ∧
      Nat.card H2 = 691 ∧
      (∀ y : H2, (691 : ℤ_[691]) • y = 0) ∧
      Nat.card (AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) = 1 ∧
      (∀ {ι K_int K_loc : Type*} [AddCommGroup K_int] [Module ℤ_[691] K_int]
        [AddCommGroup K_loc] [Module ℤ_[691] K_loc] [Finite K_loc]
        {ι_K : K_int →ₗ[ℤ_[691]] K_loc}
        {δ_K : K_loc →ₗ[ℤ_[691]]
          (∀ _ : ι, AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691)},
        Function.Injective ι_K → Function.Exact ι_K δ_K →
        ∀ {ch : K_loc →ₗ[ℤ_[691]] H2}, Function.Surjective ch →
        691 ∣ Nat.card K_int ∧ 691 ≤ Nat.card K_int) := by
  intro _ α τ a_KL f H2 hsubR instModR
  have : UniqueFactorizationMonoid ℤ_[691]⟦X⟧ := ufd_padicPowerSeries' 691
  have hα := norm_cyclotomicEvalPoint_lt_one 691 (1 - (12 : ℤ))
  have : Module.Finite ℤ_[691] H2 := moduleFinite_quotSMulTop_X_sub_C hα
  have hf0 : f ≠ 0 := fun h0 ↦ by simpa [f] using congrArg (PowerSeries.coeff (R := ℤ_[691]) 1) h0
  have : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[691]⟦X⟧ (ℤ_[691]⟦X⟧ ⧸ Ideal.span {f}) :=
    isPseudoNullFree_quotient_span_singleton hf0
  have hXtors : Module.IsTorsion ℤ_[691]⟦X⟧ (ℤ_[691]⟦X⟧ ⧸ Ideal.span {f}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf0)
  have hcharX : TauCeti.Iwasawa.charIdeal ℤ_[691]⟦X⟧ (ℤ_[691]⟦X⟧ ⧸ Ideal.span {f}) =
      Ideal.span {f} := TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf0
  have heval : Iwasawa.evalPadicPowerSeries f α = a_KL := by
    rw [← evalPadicRingHom_apply α hα, show f = PowerSeries.X - PowerSeries.C (α - a_KL) from rfl,
      map_sub, evalPadicRingHom_apply, evalPadicRingHom_apply,
      Iwasawa.evalPadicPowerSeries_X, Iwasawa.evalPadicPowerSeries_C, sub_sub_cancel]
  have ha_norm : ‖(a_KL : ℚ_[691])‖ = (691 : ℝ)⁻¹ := norm_kubotaLeopoldt_twelve_691
  have ha_ne : a_KL ≠ 0 := fun h0 ↦ by
    have hnorm0 : ‖(a_KL : ℚ_[691])‖ = 0 := by rw [h0, PadicInt.coe_zero, norm_zero]
    rw [ha_norm] at hnorm0; norm_num at hnorm0
  have hzb := padicZetaBranch_one_sub_eq_bernoulli (p := 691) (by decide) 679 (n := 12)
    (by decide) (by decide)
  have hf_match : ((Iwasawa.evalPadicPowerSeries f (cyclotomicEvalPoint 691 (1 - ((12 : ℕ) : ℤ))) :
      ℚ_[691]) : ℂ_[691]) = PadicComplex.padicZetaBranch 691 679 (1 - ((12 : ℕ) : ℂ_[691])) := by
    rw [show cyclotomicEvalPoint 691 (1 - ((12 : ℕ) : ℤ)) = α from rfl, heval, hzb]
    have hq : (a_KL : ℚ_[691]) =
        ((-(1 - (691 : ℚ) ^ 11) * bernoulli 12 / 12 : ℚ) : ℚ_[691]) := by
      change -(1 - (691 : ℚ_[691]) ^ 11) * (bernoulli 12 : ℚ_[691]) / 12 = _
      push_cast; rfl
    change UniformSpace.Completion.coeRingHom
        (algebraMap ℚ_[691] (PadicAlgCl 691) (a_KL : ℚ_[691])) = _
    rw [hq, map_ratCast, map_ratCast]; push_cast; norm_num
  have : Finite H2 := (twisted_finite_torsionBy_and_quotSMulTop hXtors hcharX hα (heval ▸ ha_ne)).2
  let δ0 : H2 →ₗ[ℤ_[691]]
      (∀ _ : Unit, AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691) := 0
  obtain ⟨-, hcardH2_real, hfitH2_aKL, hannH2_aKL, -, -, -, -, -⟩ :=
    stickelberger_kubotaLeopoldt_even_weight_K2i_comparison (p := 691)
      (X_inf := ℤ_[691]⟦X⟧ ⧸ Ideal.span {f}) (H2 := H2) (K_int := H2) (K_loc := H2) (ι := Unit)
      (R_v := fun _ ↦ AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691)
      (H1_v := fun _ ↦ AddCommGroup.primaryComponent (ZMod (691 ^ 11 - 1)) 691)
      (by decide) (i := 679) (n := 12) (by decide) (by decide) hf_match hXtors hcharX
      (heval ▸ ha_ne) (LinearEquiv.refl ℤ_[691] H2) (ι_K := LinearMap.id) (δ_K := δ0)
      Function.injective_id (fun x ↦ by simp [δ0]) (fun y ↦ ⟨0, Subsingleton.elim _ _⟩)
      (ch := LinearMap.id) Function.surjective_id (δ_et := δ0)
      (fun _ ↦ LinearEquiv.refl ℤ_[691] _) (fun _ _ ↦ rfl)
  change (Nat.card H2 : ℝ) = ‖(Iwasawa.evalPadicPowerSeries f α : ℚ_[691])‖⁻¹ at hcardH2_real
  change TauCeti.fittingIdeal ℤ_[691] H2 0 =
    Ideal.span {Iwasawa.evalPadicPowerSeries f α} at hfitH2_aKL
  change ∀ y : H2, Iwasawa.evalPadicPowerSeries f α • y = 0 at hannH2_aKL
  rw [heval] at hcardH2_real hfitH2_aKL hannH2_aKL
  have h691_norm : ‖((691 : ℤ_[691]) : ℚ_[691])‖ = (691 : ℝ)⁻¹ := by
    rw [show ((691 : ℤ_[691]) : ℚ_[691]) = ((691 : ℕ) : ℚ_[691]) by push_cast; rfl, Padic.norm_p]
    norm_num
  have hu_norm : ‖(a_KL : ℚ_[691]) / (691 : ℚ_[691])‖ = 1 := by
    rw [norm_div, ha_norm, show (691 : ℚ_[691]) = ((691 : ℤ_[691]) : ℚ_[691]) from rfl, h691_norm]
    norm_num
  let u : ℤ_[691] := ⟨(a_KL : ℚ_[691]) / (691 : ℚ_[691]),
    show ‖(a_KL : ℚ_[691]) / (691 : ℚ_[691])‖ ≤ 1 from le_of_eq hu_norm⟩
  have hspan_eq : Ideal.span {a_KL} = Ideal.span {(691 : ℤ_[691])} := by
    have ha_eq : a_KL = (691 : ℤ_[691]) * u := Subtype.ext (mul_div_cancel₀ _
      (by exact_mod_cast prime_691.ne_zero : (691 : ℚ_[691]) ≠ 0)).symm
    rw [ha_eq, Ideal.span_singleton_mul_right_unit (PadicInt.isUnit_iff.mpr hu_norm)]
  have hcardH2 : Nat.card H2 = 691 := by
    rw [ha_norm, inv_inv] at hcardH2_real; exact_mod_cast hcardH2_real
  have hannH2 : ∀ y : H2, (691 : ℤ_[691]) • y = 0 := fun y ↦ by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (hspan_eq.symm ▸ Ideal.mem_span_singleton_self (691 : ℤ_[691]))
    rw [hc, mul_comm, mul_smul, hannH2_aKL y, smul_zero]
  refine ⟨norm_kubotaLeopoldt_twelve_691, hfitH2_aKL.trans hspan_eq, hcardH2, hannH2,
    Nat.card_unique, fun {ι K_int K_loc} _ _ _ _ _ {ι_K δ_K} hι hex {ch} hch ↦ ?_⟩
  exact ⟨hcardH2 ▸ natCard_H2_dvd_natCard_K_int hι hex hch (fun _ ↦ LinearEquiv.refl ℤ_[691] _)
      (fun _ ↦ hsubR),
    hcardH2 ▸ natCard_H2_le_natCard_K_int hι hex hch (fun _ ↦ LinearEquiv.refl ℤ_[691] _)
      (fun _ ↦ hsubR)⟩

/-- **End-to-end Tate–Garland–Birch–Tate $i = 2$ ($K_2(\mathbb{Z})$) Fitting witness** for every
odd prime $p$: verifies $\# K_2(\mathbb{Z})[p^\infty] = 1$, $\# K_1(\mathbb{F}_p)[p^\infty] = 1$,
$\lvert 24 (-B_2 / 2) \rvert_p = 1$, trivial Fitting ideal $\mathrm{Fitt}_0^{\mathbb{Z}_p}(H^2)
= \top$, and exact $K_2$–$H^2$ equality. -/
private theorem endToEnd_tate_K2_odd_prime_fitting_witness {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) :
    let α := cyclotomicEvalPoint p (1 - (2 : ℤ))
    let τ : ℤ_[p]⟦X⟧ := PowerSeries.X - PowerSeries.C α
    let H2 := QuotSMulTop τ (ℤ_[p]⟦X⟧ ⧸ (⊤ : Ideal ℤ_[p]⟦X⟧))
    have : Module.Finite ℤ_[p] H2 :=
      moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one p (1 - (2 : ℤ)))
    Nat.card (AddCommGroup.primaryComponent (ZMod 2) p) = 1 ∧
      Nat.card (AddCommGroup.primaryComponent (Additive (ZMod p)ˣ) p) = 1 ∧
      ‖(24 * (-bernoulli 2 / 2) : ℚ_[p])‖ = 1 ∧
      Nat.card H2 = 1 ∧
      TauCeti.fittingIdeal ℤ_[p] H2 0 = ⊤ := by
  intro α τ H2
  have : Module.Finite ℤ_[p] H2 :=
    moduleFinite_quotSMulTop_X_sub_C (norm_cyclotomicEvalPoint_lt_one p (1 - (2 : ℤ)))
  have : Subsingleton (ℤ_[p]⟦X⟧ ⧸ (⊤ : Ideal ℤ_[p]⟦X⟧)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  have : Subsingleton H2 := Function.Surjective.subsingleton (Submodule.mkQ_surjective _)
  exact ⟨natCard_primaryComponent_zmod_two_of_odd hp.out hp2,
    natCard_primaryComponent_units_zmod_prime (p := p), norm_tate_K2_value_eq_one (p := p) hp2,
    Nat.card_unique, TauCeti.fittingIdeal_zero_eq_top_iff.mpr inferInstance⟩

end SharpCounterexampleAndWitnesses

end PaperLib.NumberTheory.StickelbergerSoule
