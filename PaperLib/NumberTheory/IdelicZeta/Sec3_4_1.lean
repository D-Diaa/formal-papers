/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE file.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.QuasiCharacter
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.LocalZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.ArchimedeanZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.FiniteHeckeL
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.IdelicHaar
public import Mathlib.Analysis.Meromorphic.IsolatedZeros

import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic

/-!
# Weil's Identity in the Unramified Case

This module assembles the unramified case of Weil's identity relating the global idelic zeta
integral `globalIdelicZeta f c` of a factorizable Schwartz–Bruhat function `f` on the adeles of a
number field `K` to the finite Hecke L-function `finiteHeckeL χ` and the `S`-idelic zeta
integral `sIdelicZeta S`.

## Main definitions

* `TauCeti.GlobalNumberFields.modifiedIdelicZeta`: the modified global idelic zeta product
  $$\widetilde{Z}(f, c) := Z_\infty(f_\infty, c_\infty) \prod_{v} \widetilde{Z}_v(f_v, c_v)$$
  where $\widetilde{Z}_v(f_v, c_v) = \int_{K_v^\times} (f_v(g_v) - f_v(\pi_v^{-1} g_v)) c_v(g_v)\,
  d\mu_v(g_v)$ at unramified finite places $v$ and $\widetilde{Z}_v(f_v, c_v) = Z_v(f_v, c_v)$ at
  ramified finite places $v$.
* `TauCeti.GlobalNumberFields.globalIdelicZetaCont`: the meromorphic continuation of
  `s ↦ globalIdelicZeta f (χ * normPow K s)` to the right half-plane `{s : ℂ | 0 < s.re}`, defined
  as `modifiedIdelicZeta f (χ * normPow K s) * finiteHeckeL χ s`.

## Main theorems

* `TauCeti.GlobalNumberFields.finite_mulSupport_localModifiedZetaAt`,
  `TauCeti.GlobalNumberFields.modifiedIdelicZeta_eq_mul_finset_prod`,
  `TauCeti.GlobalNumberFields.hasProd_localModifiedZetaAt`: finiteness of the multiplicative
  support and unconditional convergence of the finite-place Euler product defining
  `modifiedIdelicZeta`.
* `TauCeti.GlobalNumberFields.tendstoUniformlyOn_modifiedIdelicZeta`: uniform convergence on
  compact subsets of `{s : ℂ | 0 < s.re}` (for any unitary Hecke character `χ`) of the finite
  partial products toward `s ↦ modifiedIdelicZeta f (χ * normPow K s)`.
* `TauCeti.GlobalNumberFields.isHolomorphicOnPositive_modifiedIdelicZeta`,
  `TauCeti.GlobalNumberFields.differentiableOn_modifiedIdelicZeta`,
  `TauCeti.GlobalNumberFields.analyticOnNhd_modifiedIdelicZeta_chart`: holomorphy of
  `modifiedIdelicZeta f` on the positive-shift locus `positiveQuasiCharacters K`.
* `TauCeti.GlobalNumberFields.modifiedIdelicZeta_eq_sIdelicZeta_mul_prod`: for any unitary Hecke
  character `χ`, any finite set `S ⊇ χ.ramifiedPlaces` such that `f.finPart v = 1_{𝒪_v}` for all
  `v ∉ S`, and any `s : ℂ` with `0 < s.re`,
  $$\widetilde{Z}(f, \chi \|\cdot\|^s) = Z_{S_0}(f_{S_0}, (\chi \|\cdot\|^s)_{S_0})
    \prod_{v \in S \setminus S_0} \widetilde{Z}_v(f_v, (\chi \|\cdot\|^s)_v)$$
  where $S_0 = \chi.\mathrm{ramifiedPlaces}$.
* `TauCeti.GlobalNumberFields.globalIdelicZeta_eq_modifiedIdelicZeta_mul_heckeFiniteL`,
  `TauCeti.GlobalNumberFields.globalIdelicZeta_eq_sIdelicZeta_mul_prod_mul_partialHeckeL`: on
  `{s : ℂ | 1 < s.re}`, `globalIdelicZeta f (χ * normPow K s)` equals both
  `modifiedIdelicZeta f (χ * normPow K s) * finiteHeckeL χ s` and
  `sIdelicZeta S_0 ... * (∏ v ∈ S \ S_0, localModifiedZetaAt ...) * partialHeckeL χ S_0 s`.
* `TauCeti.GlobalNumberFields.meromorphicOn_globalIdelicZetaCont`,
  `TauCeti.GlobalNumberFields.analyticOnNhd_globalIdelicZetaCont_of_ne_normPow`,
  `TauCeti.GlobalNumberFields.globalIdelicZetaCont_eq_sIdelicZeta_mul_prod_mul_partialHeckeL`:
  meromorphic continuation (holomorphic when `χ` is not a purely imaginary norm power) to
  `{s : ℂ | 0 < s.re}` satisfying the factorization identically on `{s : ℂ | 0 < s.re}`.
* `TauCeti.GlobalNumberFields.weil_identity_of_meromorphicOn`,
  `TauCeti.GlobalNumberFields.weil_identity_of_differentiableOn`: uniqueness by the Identity
  Theorem on `{s : ℂ | 0 < s.re}`.
* `TauCeti.GlobalNumberFields.modifiedIdelicZeta_standardGaussian`,
  `TauCeti.GlobalNumberFields.globalIdelicZeta_standardGaussian`,
  `TauCeti.GlobalNumberFields.globalIdelicZeta_standardGaussian_ne_zero`: concrete non-vacuity
  evaluations on the standard global Gaussian `FactorizableSchwartz.standardGaussian K` (and `ℚ`).
-/

public section

open Filter NumberField IsDedekindDomain
open scoped Topology

namespace TauCeti.GlobalNumberFields

open PaperLib.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. The modified global idelic zeta product -/

/-- The **modified global idelic zeta function** of a factorizable Schwartz–Bruhat function `f`
and a Hecke quasi-character `c`, defined as the archimedean zeta integral times the product of the
modified local zeta integrals over all finite places `v`. -/
noncomputable def modifiedIdelicZeta (f : FactorizableSchwartz K) (c : HeckeCharacter K) : ℂ :=
  archimedeanZeta f.infPart c *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), localModifiedZetaAt v (f.finPart v) (c.finiteComponent v)

/-- Definitional unfolding of `modifiedIdelicZeta`. -/
theorem modifiedIdelicZeta_def (f : FactorizableSchwartz K) (c : HeckeCharacter K) :
    modifiedIdelicZeta f c =
      archimedeanZeta f.infPart c *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K),
          localModifiedZetaAt v (f.finPart v) (c.finiteComponent v) := by
  rfl

/-- At every finite place `v` outside both `f.supportFinset` and `c.ramifiedPlaces`, the modified
local zeta factor equals `1`. -/
theorem localModifiedZetaAt_eq_one_of_notMem (f : FactorizableSchwartz K)
    (c : HeckeCharacter K) {v : HeightOneSpectrum (𝓞 K)}
    (hv_f : v ∉ f.supportFinset) (hv_c : v ∉ c.ramifiedPlaces) :
    localModifiedZetaAt v (f.finPart v) (c.finiteComponent v) = 1 := by
  have hcond : c.conductorExponent v = 0 :=
    not_not.mp fun h ↦ hv_c ((c.mem_ramifiedPlaces_iff v).mpr h)
  rw [f.eq_indicator_of_notMem_supportFinset hv_f]
  exact localModifiedZetaAt_indicator_integers c hcond

/-- The multiplicative support of `v ↦ localModifiedZetaAt v (f.finPart v) (c.finiteComponent v)`
is contained in `(f.supportFinset : Set _) ∪ (c.ramifiedPlaces : Set _)`. -/
theorem mulSupport_localModifiedZetaAt_subset (f : FactorizableSchwartz K) (c : HeckeCharacter K) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
        localModifiedZetaAt v (f.finPart v) (c.finiteComponent v)) ⊆
      (f.supportFinset : Set (HeightOneSpectrum (𝓞 K))) ∪
        (c.ramifiedPlaces : Set (HeightOneSpectrum (𝓞 K))) := by
  intro v hv
  by_contra hv'
  rw [Set.mem_union, not_or, Finset.mem_coe, Finset.mem_coe] at hv'
  exact hv (localModifiedZetaAt_eq_one_of_notMem f c hv'.1 hv'.2)

/-- The multiplicative support of the modified local zeta factors is finite. -/
theorem finite_mulSupport_localModifiedZetaAt (f : FactorizableSchwartz K) (c : HeckeCharacter K) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
        localModifiedZetaAt v (f.finPart v) (c.finiteComponent v)).Finite :=
  (f.supportFinset.finite_toSet.union c.ramifiedPlaces.finite_toSet).subset
    (mulSupport_localModifiedZetaAt_subset f c)

/-- For any finite set `S` containing `f.supportFinset` and `c.ramifiedPlaces`, `modifiedIdelicZeta`
reduces to a finite product over `S`. -/
theorem modifiedIdelicZeta_eq_mul_finset_prod (f : FactorizableSchwartz K) (c : HeckeCharacter K)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS_f : f.supportFinset ⊆ S) (hS_c : c.ramifiedPlaces ⊆ S) :
    modifiedIdelicZeta f c =
      archimedeanZeta f.infPart c *
        ∏ v ∈ S, localModifiedZetaAt v (f.finPart v) (c.finiteComponent v) := by
  have hsub : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      localModifiedZetaAt v (f.finPart v) (c.finiteComponent v)) ⊆
      (S : Set (HeightOneSpectrum (𝓞 K))) :=
    (mulSupport_localModifiedZetaAt_subset f c).trans
      (Set.union_subset (Finset.coe_subset.mpr hS_f) (Finset.coe_subset.mpr hS_c))
  rw [modifiedIdelicZeta_def, finprod_eq_prod_of_mulSupport_subset _ hsub]

/-- For any finite set `S` containing `c.ramifiedPlaces` such that `f.finPart v = 1_{𝒪_v}` for all
`v ∉ S`, `modifiedIdelicZeta` reduces to a finite product over `S`. -/
theorem modifiedIdelicZeta_eq_mul_finset_prod_of_eq_indicator (f : FactorizableSchwartz K)
    (c : HeckeCharacter K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS_ram : c.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1) :
    modifiedIdelicZeta f c =
      archimedeanZeta f.infPart c *
        ∏ v ∈ S, localModifiedZetaAt v (f.finPart v) (c.finiteComponent v) := by
  refine modifiedIdelicZeta_eq_mul_finset_prod f c (fun v hv ↦ ?_) hS_ram
  by_contra hvS
  exact (f.mem_supportFinset_iff v).mp hv (hS_fin v hvS)

/-- The infinite product of the modified local zeta factors converges unconditionally (indeed has
finite multiplicative support) to the `finprod` appearing in `modifiedIdelicZeta`. -/
theorem hasProd_localModifiedZetaAt (f : FactorizableSchwartz K) (c : HeckeCharacter K) :
    HasProd (fun v : HeightOneSpectrum (𝓞 K) ↦
        localModifiedZetaAt v (f.finPart v) (c.finiteComponent v))
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        localModifiedZetaAt v (f.finPart v) (c.finiteComponent v)) := by
  have hfin := finite_mulSupport_localModifiedZetaAt f c
  have hsub : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      localModifiedZetaAt v (f.finPart v) (c.finiteComponent v)) ⊆
      (hfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv; exact Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hv)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  exact hasProd_prod_of_ne_finset_one (s := hfin.toFinset)
    (L := SummationFilter.unconditional _)
    (f := fun v : HeightOneSpectrum (𝓞 K) ↦
      localModifiedZetaAt v (f.finPart v) (c.finiteComponent v))
    (fun v hv ↦ not_not.mp fun hne ↦ hv (hfin.mem_toFinset.mpr hne))

/-- **Uniform convergence on compact subsets**: for any factorizable Schwartz–Bruhat function `f`
and any Hecke character `χ`, the finite partial products
`T ↦ (s ↦ archimedeanZeta f.infPart (χ * ‖·‖^s) * ∏ v ∈ T, localModifiedZetaAt ...)`
converge uniformly on every subset `U : Set ℂ` (in particular every compact subset of
`{s : ℂ | 0 < s.re}`) to `s ↦ modifiedIdelicZeta f (χ * ‖·‖^s)`. -/
theorem tendstoUniformlyOn_modifiedIdelicZeta (f : FactorizableSchwartz K) (χ : HeckeCharacter K)
    (U : Set ℂ) :
    TendstoUniformlyOn
      (fun (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) ↦
        archimedeanZeta f.infPart (χ * HeckeCharacter.normPow K s) *
          ∏ v ∈ T, localModifiedZetaAt v (f.finPart v)
            ((χ * HeckeCharacter.normPow K s).finiteComponent v))
      (fun s : ℂ ↦ modifiedIdelicZeta f (χ * HeckeCharacter.normPow K s))
      atTop U := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (f.supportFinset ∪ χ.ramifiedPlaces)] with T hT s _
  have hS_f : f.supportFinset ⊆ T := Finset.subset_union_left.trans hT
  have hS_c : (χ * HeckeCharacter.normPow K s).ramifiedPlaces ⊆ T := by
    rw [HeckeCharacter.ramifiedPlaces_mul_normPow]
    exact Finset.subset_union_right.trans hT
  rw [modifiedIdelicZeta_eq_mul_finset_prod f (χ * HeckeCharacter.normPow K s) hS_f hS_c, dist_self]
  exact hε

/-! ### 2. Holomorphy of `modifiedIdelicZeta` on the positive-shift locus -/

private theorem differentiableOn_finset_prod' {ι : Type*} (S : Finset ι) {g : ι → ℂ → ℂ}
    {U : Set ℂ} (hg : ∀ i ∈ S, DifferentiableOn ℂ (g i) U) :
    DifferentiableOn ℂ (fun s ↦ ∏ i ∈ S, g i s) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a S ha ih =>
    have hprod : (fun s ↦ ∏ i ∈ insert a S, g i s) = fun s ↦ g a s * ∏ i ∈ S, g i s := by
      ext s; exact Finset.prod_insert ha
    rw [hprod]
    exact (hg a (Finset.mem_insert_self a S)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- For any factorizable Schwartz–Bruhat function `f` and any Hecke character `χ`, the chart
`s ↦ modifiedIdelicZeta f (χ * normPow K s)` is complex differentiable on
`{s : ℂ | -χ.shift < s.re}`. -/
theorem differentiableOn_modifiedIdelicZeta (f : FactorizableSchwartz K) (χ : HeckeCharacter K) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ modifiedIdelicZeta f (χ * HeckeCharacter.normPow K s))
      {s : ℂ | -χ.shift < s.re} := by
  classical
  let S : Finset (HeightOneSpectrum (𝓞 K)) := f.supportFinset ∪ χ.ramifiedPlaces
  have hprod : DifferentiableOn ℂ
      (fun s : ℂ ↦ archimedeanZeta f.infPart (χ * HeckeCharacter.normPow K s) *
        ∏ v ∈ S, localModifiedZetaAt v (f.finPart v)
          ((χ * HeckeCharacter.normPow K s).finiteComponent v))
      {s : ℂ | -χ.shift < s.re} :=
    (differentiableOn_archimedeanZeta f.infPart χ).mul <|
      differentiableOn_finset_prod' S fun v _ ↦
        differentiableOn_localModifiedZetaAt χ (f.finPart_mem_localSchwartz v)
  refine hprod.congr fun s _ ↦ ?_
  refine modifiedIdelicZeta_eq_mul_finset_prod f (χ * HeckeCharacter.normPow K s)
    Finset.subset_union_left ?_
  rw [HeckeCharacter.ramifiedPlaces_mul_normPow]
  exact Finset.subset_union_right

/-- The modified global idelic zeta function `c ↦ modifiedIdelicZeta f c` is holomorphic on the
positive-shift locus `positiveQuasiCharacters K`. -/
theorem isHolomorphicOnPositive_modifiedIdelicZeta (f : FactorizableSchwartz K) :
    IsHolomorphicOnPositive (modifiedIdelicZeta f) :=
  (isHolomorphicOnPositive_iff _).mpr fun χ hχ ↦ by
    simpa [hχ] using differentiableOn_modifiedIdelicZeta f χ

/-- On every shifted chart `{s : ℂ | -c.shift < s.re}`, `s ↦ modifiedIdelicZeta f (c * ‖·‖^s)` is
analytic. -/
theorem analyticOnNhd_modifiedIdelicZeta_chart (f : FactorizableSchwartz K)
    (c : HeckeCharacter K) :
    AnalyticOnNhd ℂ
      (fun s : ℂ ↦ modifiedIdelicZeta f (c * HeckeCharacter.normPow K s))
      {s : ℂ | -c.shift < s.re} :=
  (isHolomorphicOnPositive_modifiedIdelicZeta f).analyticOnNhd_chart c

/-! ### 3. Weil's Identity (modified and global forms) -/

/-- **Weil's Modified Identity**: for any factorizable Schwartz–Bruhat function `f`, any unitary
Hecke character `χ`, any finite set `S` of finite places containing `S₀ = χ.ramifiedPlaces` such
that `f.finPart v = 1_{𝒪_v}` for all `v ∉ S`, and any `s : ℂ` with `0 < s.re`,
`modifiedIdelicZeta f (χ * normPow K s)` equals the `S₀`-idelic zeta integral times the product of
the modified local zeta integrals over `S \ S₀`. -/
theorem modifiedIdelicZeta_eq_sIdelicZeta_mul_prod (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS_ram : χ.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {s : ℂ} (hs : 0 < s.re) :
    modifiedIdelicZeta f (χ * HeckeCharacter.normPow K s) =
      sIdelicZeta χ.ramifiedPlaces (factorizableSFunc χ.ramifiedPlaces f.infPart f.finPart)
          ((χ * HeckeCharacter.normPow K s).sComponent χ.ramifiedPlaces) *
        ∏ v ∈ S \ χ.ramifiedPlaces,
          localModifiedZetaAt v (f.finPart v)
            ((χ * HeckeCharacter.normPow K s).finiteComponent v) := by
  let c : HeckeCharacter K := χ * HeckeCharacter.normPow K s
  have hc_ram : c.ramifiedPlaces = χ.ramifiedPlaces := HeckeCharacter.ramifiedPlaces_mul_normPow χ s
  have hc_shift : 0 < c.shift := by
    rw [show c = χ * HeckeCharacter.normPow K s from rfl, HeckeCharacter.shift_mul,
      HeckeCharacter.shift_normPow, hχ, zero_add]
    exact hs
  rw [modifiedIdelicZeta_eq_mul_finset_prod_of_eq_indicator f c (hc_ram ▸ hS_ram) hS_fin,
    ← Finset.prod_sdiff hS_ram, mul_comm (∏ v ∈ S \ χ.ramifiedPlaces, _), ← mul_assoc,
    sIdelicZeta_factorizable χ.ramifiedPlaces f.infPart f.finPart
      (fun v _ ↦ f.finPart_mem_localSchwartz v) hc_shift]
  congr 2
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hcond : c.conductorExponent v ≠ 0 := (c.mem_ramifiedPlaces_iff v).mp (hc_ram ▸ hv)
  exact localModifiedZetaAt_of_ramified c (f.finPart v) hcond

private theorem localModifiedZetaAt_eq_eulerFactor_mul_localTateZetaAt
    (f : FactorizableSchwartz K) {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ χ.ramifiedPlaces) {s : ℂ} (hs : 0 < s.re) :
    localModifiedZetaAt v (f.finPart v) ((χ * HeckeCharacter.normPow K s).finiteComponent v) =
      (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s)) *
        localTateZetaAt v (f.finPart v) ((χ * HeckeCharacter.normPow K s).finiteComponent v) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hcond_χ : χ.conductorExponent v = 0 :=
    not_not.mp fun h ↦ hv ((χ.mem_ramifiedPlaces_iff v).mpr h)
  have hcond_c : (χ * HeckeCharacter.normPow K s).conductorExponent v = 0 := by
    rw [HeckeCharacter.conductorExponent_mul_normPow]; exact hcond_χ
  have hshift_c : 0 < (χ * HeckeCharacter.normPow K s).shift := by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow, hχ, zero_add]; exact hs
  rw [localModifiedZetaAt_eq_one_sub_mul_localTateZetaAt (χ * HeckeCharacter.normPow K s)
    (f.finPart_mem_localSchwartz v) hcond_c hshift_c hπ]
  congr 2
  have hndvd : ¬ v.asIdeal ∣ χ.finiteConductor :=
    (χ.dvd_finiteConductor_iff v).not.mpr (not_not.mpr hcond_χ)
  rw [HeckeCharacter.finiteComponent_mul, ContinuousMonoidHom.mul_apply, Units.val_mul,
    ← primeIdealHeckeCharVal_eq_of_isUniformizer hndvd hπ,
    finiteComponent_normPow_eq_localNormPow, TauCeti.coe_localNormPow_apply]
  congr 1
  have habs : (TauCeti.normalizedAbsoluteValue (v.adicCompletion K)
      (π : v.adicCompletion K) : ℝ) = ((Ideal.absNorm v.asIdeal : ℝ))⁻¹ := by
    rw [TauCeti.normalizedAbsoluteValue_coe, (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd,
      zpow_neg_one, NNRat.cast_inv, NNRat.cast_natCast,
      v.natCard_residueField_adicCompletion_eq_absNorm]
  have harg : ((Ideal.absNorm v.asIdeal : ℂ)).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  rw [habs, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.inv_cpow_eq_ite, ite_eq_right harg, Complex.cpow_neg]

private theorem partialHeckeL_ramifiedPlaces_eq (χ : HeckeCharacter K) (s : ℂ) :
    partialHeckeL χ χ.ramifiedPlaces s = finiteHeckeL χ s := by
  rw [χ.ramifiedPlaces_eq_support_finiteConductorModulus]
  exact partialHeckeL_ramifiedPlaces χ s

/-- **Weil's Identity on `Re s > 1` (compact form)**: for any factorizable Schwartz–Bruhat
function `f`, any unitary Hecke character `χ`, and any `s : ℂ` with `1 < s.re`,
`globalIdelicZeta f (χ * normPow K s)` equals
`modifiedIdelicZeta f (χ * normPow K s) * finiteHeckeL χ s`. -/
theorem globalIdelicZeta_eq_modifiedIdelicZeta_mul_heckeFiniteL (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    globalIdelicZeta f (χ * HeckeCharacter.normPow K s) =
      modifiedIdelicZeta f (χ * HeckeCharacter.normPow K s) * finiteHeckeL χ s := by
  classical
  let S : Finset (HeightOneSpectrum (𝓞 K)) := f.supportFinset ∪ χ.ramifiedPlaces
  have hS_ram : χ.ramifiedPlaces ⊆ S := Finset.subset_union_right
  have hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 :=
    fun v hv ↦ f.eq_indicator_of_notMem_supportFinset fun h ↦ hv (Finset.mem_union_left _ h)
  have hc_shift : 0 < (χ * HeckeCharacter.normPow K s).shift := by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow, hχ, zero_add]
    exact zero_lt_one.trans hs
  have hglob := globalIdelicZeta_eq_sIdelicZeta_mul_partialHeckeL f hχ hS_ram hS_fin hs
  have hmod := modifiedIdelicZeta_eq_sIdelicZeta_mul_prod f hχ hS_ram hS_fin (zero_lt_one.trans hs)
  rw [hglob, hmod, partialHeckeL_eq_prod_primeIdealHeckeCharVal hχ]
  rw [sIdelicZeta_factorizable S f.infPart f.finPart
      (fun v _ ↦ f.finPart_mem_localSchwartz v) hc_shift,
    sIdelicZeta_factorizable χ.ramifiedPlaces f.infPart f.finPart
      (fun v _ ↦ f.finPart_mem_localSchwartz v) hc_shift]
  have hprod_S :
      (∏ v ∈ S, localTateZetaAt v (f.finPart v)
          ((χ * HeckeCharacter.normPow K s).finiteComponent v)) =
        (∏ v ∈ χ.ramifiedPlaces, localTateZetaAt v (f.finPart v)
          ((χ * HeckeCharacter.normPow K s).finiteComponent v)) *
        (∏ v ∈ S \ χ.ramifiedPlaces, localTateZetaAt v (f.finPart v)
          ((χ * HeckeCharacter.normPow K s).finiteComponent v)) := by
    rw [← Finset.prod_sdiff hS_ram, mul_comm]
  have heuler_S :
      (∏ v ∈ S, (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))) =
        ∏ v ∈ S \ χ.ramifiedPlaces,
          (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s)) := by
    rw [← Finset.prod_sdiff hS_ram]
    have hram_one :
        ∏ v ∈ χ.ramifiedPlaces,
          (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s)) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hdvd : v.asIdeal ∣ χ.finiteConductor :=
        (χ.dvd_finiteConductor_iff v).mpr ((χ.mem_ramifiedPlaces_iff v).mp hv)
      rw [primeIdealHeckeCharVal_of_dvd hdvd, zero_mul, sub_zero]
    rw [hram_one, mul_one]
  have hmod_prod :
      (∏ v ∈ S \ χ.ramifiedPlaces,
          localModifiedZetaAt v (f.finPart v)
            ((χ * HeckeCharacter.normPow K s).finiteComponent v)) =
        (∏ v ∈ S \ χ.ramifiedPlaces,
          (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))) *
        (∏ v ∈ S \ χ.ramifiedPlaces,
          localTateZetaAt v (f.finPart v)
            ((χ * HeckeCharacter.normPow K s).finiteComponent v)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    exact localModifiedZetaAt_eq_eulerFactor_mul_localTateZetaAt f hχ
      (Finset.mem_sdiff.mp hv).2 (zero_lt_one.trans hs)
  rw [hprod_S, heuler_S, hmod_prod]
  ring

/-- **Weil's Identity on `Re s > 1` (expanded `S₀`-factorized form)**: for any factorizable
Schwartz–Bruhat function `f`, any unitary Hecke character `χ`, any finite set `S` containing
`S₀ = χ.ramifiedPlaces` such that `f.finPart v = 1_{𝒪_v}` for all `v ∉ S`, and any `s : ℂ` with
`1 < s.re`, `globalIdelicZeta f (χ * normPow K s)` equals the `S₀`-idelic zeta integral times the
product of modified local zeta integrals over `S \ S₀` times `partialHeckeL χ S₀ s`. -/
theorem globalIdelicZeta_eq_sIdelicZeta_mul_prod_mul_partialHeckeL (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS_ram : χ.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {s : ℂ} (hs : 1 < s.re) :
    globalIdelicZeta f (χ * HeckeCharacter.normPow K s) =
      sIdelicZeta χ.ramifiedPlaces (factorizableSFunc χ.ramifiedPlaces f.infPart f.finPart)
          ((χ * HeckeCharacter.normPow K s).sComponent χ.ramifiedPlaces) *
        (∏ v ∈ S \ χ.ramifiedPlaces,
          localModifiedZetaAt v (f.finPart v)
            ((χ * HeckeCharacter.normPow K s).finiteComponent v)) *
        partialHeckeL χ χ.ramifiedPlaces s := by
  rw [globalIdelicZeta_eq_modifiedIdelicZeta_mul_heckeFiniteL f hχ hs,
    modifiedIdelicZeta_eq_sIdelicZeta_mul_prod f hχ hS_ram hS_fin (zero_lt_one.trans hs),
    partialHeckeL_ramifiedPlaces_eq χ s]

/-! ### 4. Meromorphic continuation to `Re s > 0` and Identity Theorem uniqueness -/

/-- The **meromorphic continuation** of the global idelic zeta function
`s ↦ globalIdelicZeta f (χ * normPow K s)` to the right half-plane `{s : ℂ | 0 < s.re}`, defined
via Weil's factorization `modifiedIdelicZeta f (χ * normPow K s) * finiteHeckeL χ s`. -/
noncomputable def globalIdelicZetaCont (f : FactorizableSchwartz K) (χ : HeckeCharacter K)
    (s : ℂ) : ℂ :=
  modifiedIdelicZeta f (χ * HeckeCharacter.normPow K s) * finiteHeckeL χ s

/-- On `{s : ℂ | 1 < s.re}`, `globalIdelicZetaCont` agrees with `globalIdelicZeta`. -/
theorem globalIdelicZetaCont_eq_globalIdelicZeta (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) {s : ℂ} (hs : 1 < s.re) :
    globalIdelicZetaCont f χ s = globalIdelicZeta f (χ * HeckeCharacter.normPow K s) :=
  (globalIdelicZeta_eq_modifiedIdelicZeta_mul_heckeFiniteL f hχ hs).symm

/-- `globalIdelicZetaCont f χ` is meromorphic on the open half-plane
`{s : ℂ | -χ.shift < s.re}`. -/
theorem meromorphicOn_globalIdelicZetaCont (f : FactorizableSchwartz K)
    (χ : HeckeCharacter K) :
    MeromorphicOn (globalIdelicZetaCont f χ) {s : ℂ | -χ.shift < s.re} := fun s hs ↦
  ((analyticOnNhd_modifiedIdelicZeta_chart f χ s hs).meromorphicAt).mul
    ((meromorphicNFOn_finiteHeckeL χ).meromorphicOn s (Set.mem_univ s))

/-- When `χ` is not a purely imaginary norm power `normPow K (I * t)`, `globalIdelicZetaCont f χ`
is analytic on the entire right half-plane `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_globalIdelicZetaCont_of_ne_normPow (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t)) :
    AnalyticOnNhd ℂ (globalIdelicZetaCont f χ) {s : ℂ | 0 < s.re} := fun s hs ↦
  (analyticOnNhd_modifiedIdelicZeta_chart f χ s (by simpa [hχ] using hs)).mul
    (analyticOnNhd_finiteHeckeL_of_ne_normPow hχ hnt s hs)

/-- For every unitary Hecke character `χ`, `globalIdelicZetaCont f χ` is analytic at every point
`s` with `0 < s.re` away from the unique potential pole `s = 1 - I * t` when
`χ = normPow K (I * t)`. -/
theorem analyticAt_globalIdelicZetaCont_of_ne_pole (f : FactorizableSchwartz K)
    (χ : HeckeCharacter K) (hχ : χ.shift = 0) {s : ℂ} (hs : 0 < s.re)
    (hpole : ∀ t : ℝ, χ = HeckeCharacter.normPow K (Complex.I * t) → s ≠ 1 - Complex.I * t) :
    AnalyticAt ℂ (globalIdelicZetaCont f χ) s :=
  (analyticOnNhd_modifiedIdelicZeta_chart f χ s (by simpa [hχ] using hs)).mul
    (analyticAt_finiteHeckeL_of_ne_normPow_pole χ hχ hs hpole)

/-- **Weil's Identity on `Re s > 0`**: for every `s : ℂ` with `0 < s.re`, the meromorphic
continuation `globalIdelicZetaCont f χ s` equals the `S₀`-idelic zeta integral times the
product of modified local zeta integrals over `S \ S₀` times `partialHeckeL χ S₀ s`. -/
theorem globalIdelicZetaCont_eq_sIdelicZeta_mul_prod_mul_partialHeckeL (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS_ram : χ.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {s : ℂ} (hs : 0 < s.re) :
    globalIdelicZetaCont f χ s =
      sIdelicZeta χ.ramifiedPlaces (factorizableSFunc χ.ramifiedPlaces f.infPart f.finPart)
          ((χ * HeckeCharacter.normPow K s).sComponent χ.ramifiedPlaces) *
        (∏ v ∈ S \ χ.ramifiedPlaces,
          localModifiedZetaAt v (f.finPart v)
            ((χ * HeckeCharacter.normPow K s).finiteComponent v)) *
        partialHeckeL χ χ.ramifiedPlaces s := by
  rw [globalIdelicZetaCont,
    modifiedIdelicZeta_eq_sIdelicZeta_mul_prod f hχ hS_ram hS_fin hs,
    partialHeckeL_ramifiedPlaces_eq χ s]

private theorem isPreconnected_re_pos : IsPreconnected {s : ℂ | 0 < s.re} := by
  have hconv : Convex ℝ {s : ℂ | 0 < s.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; rw [hab]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
  exact hconv.isPreconnected

/-- **Identity Theorem for Weil's Identity (meromorphic case)**: any meromorphic function `Z` on
`{s : ℂ | 0 < s.re}` agreeing with `s ↦ globalIdelicZeta f (χ * normPow K s)` on
`{s : ℂ | 1 < s.re}` agrees on a punctured neighborhood of every `s` with `0 < s.re` with the
factorized right-hand side of Weil's identity. -/
theorem weil_identity_of_meromorphicOn (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS_ram : χ.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {Z : ℂ → ℂ} (hZ_mero : MeromorphicOn Z {s : ℂ | 0 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → Z s = globalIdelicZeta f (χ * HeckeCharacter.normPow K s)) :
    ∀ s : ℂ, 0 < s.re →
      Z =ᶠ[𝓝[≠] s] fun z : ℂ ↦
        sIdelicZeta χ.ramifiedPlaces (factorizableSFunc χ.ramifiedPlaces f.infPart f.finPart)
            ((χ * HeckeCharacter.normPow K z).sComponent χ.ramifiedPlaces) *
          (∏ v ∈ S \ χ.ramifiedPlaces,
            localModifiedZetaAt v (f.finPart v)
              ((χ * HeckeCharacter.normPow K z).finiteComponent v)) *
          partialHeckeL χ χ.ramifiedPlaces z := by
  have hsub_mero : MeromorphicOn (Z - globalIdelicZetaCont f χ) {s : ℂ | 0 < s.re} :=
    hZ_mero.sub (fun s hs ↦ meromorphicOn_globalIdelicZetaCont f χ s (by simpa [hχ] using hs))
  have h2_mem : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by norm_num
  have hzero_near_2 : (Z - globalIdelicZetaCont f χ) =ᶠ[𝓝[≠] (2 : ℂ)] 0 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hnhds : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := hopen.mem_nhds (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds] with z hz
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    rw [hZ_eq z hz, globalIdelicZetaCont_eq_globalIdelicZeta f hχ hz]
  have hord2 : meromorphicOrderAt (Z - globalIdelicZetaCont f χ) (2 : ℂ) = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hzero_near_2
  intro s hs
  have hords : meromorphicOrderAt (Z - globalIdelicZetaCont f χ) s = ⊤ :=
    hsub_mero.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_re_pos h2_mem hs hord2
  have hev : (Z - globalIdelicZetaCont f χ) =ᶠ[𝓝[≠] s] 0 :=
    meromorphicOrderAt_eq_top_iff.mp hords
  have hopen_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hev, nhdsWithin_le_nhds (hopen_pos.mem_nhds hs)] with z hz hzpos
  simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hz
  rw [hz, globalIdelicZetaCont_eq_sIdelicZeta_mul_prod_mul_partialHeckeL f hχ hS_ram hS_fin hzpos]

/-- **Identity Theorem for Weil's Identity (holomorphic case)**: when `χ` is not a purely imaginary
norm power `normPow K (I * t)`, any holomorphic function `Z` on `{s : ℂ | 0 < s.re}` agreeing with
`s ↦ globalIdelicZeta f (χ * normPow K s)` on `{s : ℂ | 1 < s.re}` equals the factorized right-hand
side of Weil's identity pointwise at every `s` with `0 < s.re`. -/
theorem weil_identity_of_differentiableOn (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS_ram : χ.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {Z : ℂ → ℂ} (hZ_holo : DifferentiableOn ℂ Z {s : ℂ | 0 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → Z s = globalIdelicZeta f (χ * HeckeCharacter.normPow K s)) :
    ∀ s : ℂ, 0 < s.re →
      Z s =
        sIdelicZeta χ.ramifiedPlaces (factorizableSFunc χ.ramifiedPlaces f.infPart f.finPart)
            ((χ * HeckeCharacter.normPow K s).sComponent χ.ramifiedPlaces) *
          (∏ v ∈ S \ χ.ramifiedPlaces,
            localModifiedZetaAt v (f.finPart v)
              ((χ * HeckeCharacter.normPow K s).finiteComponent v)) *
          partialHeckeL χ χ.ramifiedPlaces s := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hZ_an : AnalyticOnNhd ℂ Z {s : ℂ | 0 < s.re} :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr hZ_holo
  have hC_an : AnalyticOnNhd ℂ (globalIdelicZetaCont f χ) {s : ℂ | 0 < s.re} :=
    analyticOnNhd_globalIdelicZetaCont_of_ne_normPow f hχ hnt
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), Z z = globalIdelicZetaCont f χ z := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hev : ∀ᶠ z in 𝓝[≠] (2 : ℂ), Z z = globalIdelicZetaCont f χ z := by
      filter_upwards [nhdsWithin_le_nhds (hopen1.mem_nhds (by norm_num))] with z hz
      rw [hZ_eq z hz, globalIdelicZetaCont_eq_globalIdelicZeta f hχ hz]
    exact hev.frequently
  have heq : Set.EqOn Z (globalIdelicZetaCont f χ) {s : ℂ | 0 < s.re} :=
    hZ_an.eqOn_of_preconnected_of_frequently_eq hC_an isPreconnected_re_pos (by norm_num) hfreq
  intro s hs
  rw [heq hs, globalIdelicZetaCont_eq_sIdelicZeta_mul_prod_mul_partialHeckeL f hχ hS_ram hS_fin hs]

/-! ### 5. Concrete non-vacuity evaluations on the standard global Gaussian -/

/-- For the standard global Gaussian `FactorizableSchwartz.standardGaussian K` and any unramified
Hecke character `c` (`c.ramifiedPlaces = ∅`), `modifiedIdelicZeta` reduces to the archimedean zeta
integral. -/
theorem modifiedIdelicZeta_standardGaussian {c : HeckeCharacter K}
    (hc_ram : c.ramifiedPlaces = ∅) :
    modifiedIdelicZeta (FactorizableSchwartz.standardGaussian K) c =
      archimedeanZeta
        (TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)) c := by
  have hS_f : (FactorizableSchwartz.standardGaussian K).supportFinset ⊆ ∅ := by
    rw [FactorizableSchwartz.standardGaussian_supportFinset]
  have hS_c : c.ramifiedPlaces ⊆ ∅ := by rw [hc_ram]
  rw [modifiedIdelicZeta_eq_mul_finset_prod _ c hS_f hS_c, Finset.prod_empty, mul_one,
    FactorizableSchwartz.standardGaussian_infPart]

/-- For the standard global Gaussian `FactorizableSchwartz.standardGaussian K` and `1 < s.re`,
`globalIdelicZeta (standardGaussian K) (normPow K s)` equals the archimedean Gaussian zeta integral
times the Dedekind zeta function `dedekindZetaC K s`. -/
theorem globalIdelicZeta_standardGaussian {s : ℂ} (hs : 1 < s.re) :
    globalIdelicZeta (FactorizableSchwartz.standardGaussian K) (HeckeCharacter.normPow K s) =
      archimedeanZeta
          (TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))
          (HeckeCharacter.normPow K s) *
        TauCeti.LFunctions.dedekindZetaC K s := by
  have h1 := globalIdelicZeta_eq_modifiedIdelicZeta_mul_heckeFiniteL
    (FactorizableSchwartz.standardGaussian K) (χ := (1 : HeckeCharacter K))
    HeckeCharacter.shift_one hs
  have hmul : (1 : HeckeCharacter K) * HeckeCharacter.normPow K s = HeckeCharacter.normPow K s :=
    ContinuousMonoidHom.ext fun _ ↦ one_mul _
  rw [hmul, finiteHeckeL_one] at h1
  rw [h1, modifiedIdelicZeta_standardGaussian (by
    simpa [HeckeCharacter.ramifiedPlaces_one] using
      HeckeCharacter.ramifiedPlaces_mul_normPow (1 : HeckeCharacter K) s)]

/-- Non-vacuity witness: for every number field `K` and every real `s > 1`, the standard global
Gaussian `FactorizableSchwartz.standardGaussian K` has compact-open indicator finite parts and
nonzero global idelic zeta value at `normPow K s`. -/
theorem globalIdelicZeta_standardGaussian_ne_zero {s : ℝ} (hs : 1 < s) :
    globalIdelicZeta (FactorizableSchwartz.standardGaussian K)
      (HeckeCharacter.normPow K (s : ℂ)) ≠ 0 := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  rw [globalIdelicZeta_standardGaussian hsC]
  refine mul_ne_zero (archimedeanZeta_archGaussian_ne_zero (K := K) s (zero_lt_one.trans hs)) ?_
  rw [TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta hsC]
  exact TauCeti.dedekindZeta_ne_zero_of_one_lt_re hsC

/-- Explicit specialization of the non-vacuity witness to `ℚ` at `s = 2`. -/
theorem globalIdelicZeta_standardGaussian_rat_two_ne_zero :
    globalIdelicZeta (FactorizableSchwartz.standardGaussian ℚ)
      (HeckeCharacter.normPow ℚ (2 : ℂ)) ≠ 0 := by
  simpa using globalIdelicZeta_standardGaussian_ne_zero (K := ℚ) (s := 2) (by norm_num)

end TauCeti.GlobalNumberFields
