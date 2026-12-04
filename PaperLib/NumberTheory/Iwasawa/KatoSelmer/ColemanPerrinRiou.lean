/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.Iwasawa.StructureTheorem

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Coleman–Perrin-Riou Regulators and Poitou–Tate Characteristic-Ideal Cancellation

This module formalizes the Iwasawa-theoretic explicit reciprocity specialization and global
Poitou–Tate characteristic-ideal cancellation of K. Kato (2004), *Astérisque* 295, §12.5 and
§14.10–14.15 (Theorem 14.2), together with the horizontal Euler-system cancellation mechanism of
K. Rubin (2000), *Euler Systems*, Chapter II, Theorems 2.3.3–2.3.4.

Over the Iwasawa algebra $\Lambda = \mathcal{O}\llbracket X \rrbracket$ of a discrete valuation
ring $\mathcal{O}$ with uniformizer $\varpi$, we establish:

1. **Coleman–Perrin-Riou local regulator bridge (`ColemanReciprocityBridge`)**: an injective
   $\Lambda$-linear Coleman–Perrin-Riou regulator $\mathrm{col} : H^1_{\mathrm{Iw}, s} \to \Lambda$
   whose cokernel is annihilated by $\varpi^c$ (covering both pseudo-null cokernels and positive
   $\mu$-invariant vertical cokernels), paired with global-to-local singular projection
   $\mathrm{loc}_s : H^1_{\mathrm{Iw}} \to H^1_{\mathrm{Iw}, s}$ and Kato's global Iwasawa zeta
   class $z_{\mathrm{Iw}} \in H^1_{\mathrm{Iw}}$ with image
   $L_p := \mathrm{col}(\mathrm{loc}_s(z_{\mathrm{Iw}}))$.
2. **Rank-one torsion-quotient and automatic global-to-local injectivity**: from first principles,
   any rank-one $\Lambda$-module embedding modulo torsion into $\Lambda \oplus M_{\mathrm{tors}}$
   has torsion quotient modulo a class with nonzero analytic image, and any $\Lambda$-linear map
   from a rank-one torsion-free $\Lambda$-module into a torsion-free $\Lambda$-module that is
   nonzero on $z_{\mathrm{Iw}}$ is automatically injective (`colemanPerrinRiou_locSing_injective`).
3. **Exact 4-term Poitou–Tate duality and Rubin–Kato characteristic-ideal cancellation
   (`PoitouTateSelmerSequence`, `rubinKato_cotorsion_and_charIdeal_dvd`)**: from the exact tail
   $H^1_{\mathrm{Iw}} \to H^1_{\mathrm{Iw}, s} \to X_\infty \to X_{\mathrm{str}} \to 0$, Rohrlich
   nonvanishing $L_p \neq 0$, and Rubin's horizontal bound
   $\mathrm{char}(X_{\mathrm{str}}) \mid \mathrm{char}(H^1_{\mathrm{Iw}} / \Lambda z_{\mathrm{Iw}})$
   in $\Lambda[1/\varpi]$, we deduce $\Lambda$-cotorsion of $X_\infty$ (**Kato Theorem 14.2(1)**)
   and the one-sided Iwasawa Main Conjecture divisibility
   $\mathrm{char}(X_\infty)\Lambda[1/\varpi] \mid (L_p)\Lambda[1/\varpi]$
   (**Kato Theorem 14.2(2)**), together with horizontal characteristic-polynomial divisibility
   (`rubinKato_charPoly_dvd_zetaImage`).
4. **Concrete unconditional $\mathbb{Z}_p\llbracket X \rrbracket$ witnesses and sharpness**:
   a non-trivial global-index cancellation witness (`Q_glob ≠ 0`, `Im_∂ ≠ 0`, `X_str ≠ 0`), a
   positive $\mu$-invariant regulator-cokernel witness (`μ = 1 > 0`), and a sharpness witness at
   $L_p = 0$ where $X_\infty = \mathbb{Z}_p\llbracket X \rrbracket$ fails to be $\Lambda$-torsion.

## Main declarations

* `NumberTheory.Iwasawa.KatoSelmer.ColemanReciprocityBridge`
* `NumberTheory.Iwasawa.KatoSelmer.ColemanReciprocityBridge.ofSurjective`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_exists_bridge_of_isPseudoNull`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_injective_of_rankOne_torsionFree`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_quotient_isTorsion_of_rankOne`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_locSing_injective`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_regulatorCokernel_charIdeal_away_eq_top`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_localZetaQuotient_charIdeal_mul`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_localZetaQuotient_charIdeal_of_isPseudoNull`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_localZetaQuotient_charIdeal_away`
* `NumberTheory.Iwasawa.KatoSelmer.PoitouTateSelmerSequence`
* `NumberTheory.Iwasawa.KatoSelmer.poitouTate_short_exact_sequences`
* `NumberTheory.Iwasawa.KatoSelmer.rubinKato_dualSelmer_isTorsion`
* `NumberTheory.Iwasawa.KatoSelmer.rubinKato_charIdeal_dvd_in_lambdaInv`
* `NumberTheory.Iwasawa.KatoSelmer.rubinKato_cotorsion_and_charIdeal_dvd`
* `NumberTheory.Iwasawa.KatoSelmer.rubinKato_charIdeal_dvd_of_rankOne_with_torsion`
* `NumberTheory.Iwasawa.KatoSelmer.rubinKato_charPoly_dvd_zetaImage`
* `NumberTheory.Iwasawa.KatoSelmer.rubinKato_constantCoeff_charPoly_ne_zero`
* `NumberTheory.Iwasawa.KatoSelmer.padicNontrivialBridge`
* `NumberTheory.Iwasawa.KatoSelmer.padicNontrivialSelmerSequence`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_nontrivial_cancellation`
* `NumberTheory.Iwasawa.KatoSelmer.padicPositiveMuBridge`
* `NumberTheory.Iwasawa.KatoSelmer.padicPositiveMuSelmerSequence`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_positive_mu_cokernel_witness`
* `NumberTheory.Iwasawa.KatoSelmer.padicZeroZetaBridge`
* `NumberTheory.Iwasawa.KatoSelmer.padicZeroZetaSelmerSequence`
* `NumberTheory.Iwasawa.KatoSelmer.colemanPerrinRiou_zero_zetaImage_not_isTorsion`
-/

public section

open IsLocalRing PowerSeries Submodule
open scoped Polynomial PowerSeries

namespace PaperLib.NumberTheory.Iwasawa.KatoSelmer

universe u v w x y

/-! ### 1. Commutative-Algebraic & Rank-One Torsion Foundations -/

section RankOneFoundations

/-- Over a commutative ring `A`, if `f : M →ₗ[A] N` is exact with `g : N →ₗ[A] P` and both `M` and
`P` are `A`-torsion, then the middle module `N` is `A`-torsion. -/
private theorem isTorsion_of_exact_torsion {A M N P : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hfg : Function.Exact f g)
    (hM : Module.IsTorsion A M) (hP : Module.IsTorsion A P) :
    Module.IsTorsion A N := by
  intro n
  obtain ⟨a, ha⟩ := @hP (g n)
  have hgn : g ((a : A) • n) = 0 := by
    rw [map_smul, ← Submonoid.smul_def, ha]
  obtain ⟨m, hm⟩ := (hfg ((a : A) • n)).mp hgn
  obtain ⟨b, hb⟩ := @hM m
  refine ⟨b * a, ?_⟩
  rw [Submonoid.smul_def, Submonoid.coe_mul, mul_smul, ← hm, ← map_smul, ← Submonoid.smul_def,
    hb, map_zero]

private theorem isTorsionFree_of_injective_linearMap {A M N : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module.IsTorsionFree A N]
    {f : M →ₗ[A] N} (hf : Function.Injective f) :
    Module.IsTorsionFree A M := by
  refine (Module.isTorsionFree_iff_smul_eq_zero (R := A) (M := M)).mpr ?_
  intro r m hrm
  have hfm : r • f m = 0 := by
    rw [← map_smul, hrm, map_zero]
  rcases (Module.isTorsionFree_iff_smul_eq_zero (R := A) (M := N)).mp inferInstance r (f m) hfm
    with hr0 | hfm0
  · exact Or.inl hr0
  · exact Or.inr (hf (hfm0.trans (map_zero f).symm))

/-- For a finitely generated torsion `O⟦X⟧`-module `M` annihilated by `PowerSeries.C (ϖ ^ c)`, the
extended characteristic ideal in `Localization.Away (PowerSeries.C ϖ)` is `⊤`. -/
private theorem charIdeal_away_eq_top_of_mem_annihilator
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
    {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {c : ℕ}
    (h_ann : PowerSeries.C (ϖ ^ c) ∈ Module.annihilator O⟦X⟧ M) :
    Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
      (TauCeti.Iwasawa.charIdeal O⟦X⟧ M) = ⊤ := by
  classical
  let ι := algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
  rw [TauCeti.Iwasawa.charIdeal_def, Finsupp.prod]
  suffices hprod : ∀ s : Finset (PrimeSpectrum O⟦X⟧),
      (∀ 𝔭 ∈ s, 𝔭 ∈ (TauCeti.Iwasawa.charDivisor O⟦X⟧ M).support) →
      Ideal.map ι (∏ 𝔭 ∈ s, 𝔭.asIdeal ^ TauCeti.Iwasawa.charDivisor O⟦X⟧ M 𝔭) = ⊤ by
    exact hprod _ (fun _ h ↦ h)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, Ideal.one_eq_top]
    exact Ideal.map_top ι
  | @insert 𝔭 t hnotmem ih =>
    intro hsub
    have ht_top :
        Ideal.map ι (∏ x ∈ t, x.asIdeal ^ TauCeti.Iwasawa.charDivisor O⟦X⟧ M x) = ⊤ :=
      ih (fun q hq ↦ hsub q (Finset.mem_insert_of_mem hq))
    have h𝔭_supp : 𝔭 ∈ Module.support O⟦X⟧ M :=
      ((TauCeti.Iwasawa.mem_support_charDivisor hM).mp
        (hsub 𝔭 (Finset.mem_insert_self 𝔭 t))).1
    have h_le : Module.annihilator O⟦X⟧ M ≤ 𝔭.asIdeal :=
      Module.mem_support_iff_of_finite.mp h𝔭_supp
    have hC_pow : (PowerSeries.C ϖ) ^ c ∈ 𝔭.asIdeal := by
      rw [← map_pow]
      exact h_le h_ann
    have hC_mem : PowerSeries.C ϖ ∈ 𝔭.asIdeal :=
      𝔭.isPrime.mem_of_pow_mem c hC_pow
    have hmap_top : Ideal.map ι 𝔭.asIdeal = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem ι hC_mem)
        (IsLocalization.Away.algebraMap_isUnit (PowerSeries.C ϖ))
    rw [Finset.prod_insert hnotmem, Ideal.map_mul, ht_top, Ideal.map_pow, hmap_top,
      ← Ideal.one_eq_top, one_pow, mul_one]

/-- **Rank-one torsion-free automatic injectivity and torsion quotient
(`lem:cpr-rank-one-injective`).**
Over an integral domain `A`, let `M` and `N` be torsion-free `A`-modules, let `φ : M →ₗ[A] A` be an
`A`-linear functional whose kernel is `A`-torsion (for instance, an injective embedding `M ↪ A`),
and let `f : M →ₗ[A] N` be an `A`-linear map sending `z : M` to a nonzero element `f z ≠ 0`. Then
`f` is injective and the cyclic quotient `M ⧸ (A ∙ z)` is `A`-torsion. -/
theorem colemanPerrinRiou_injective_of_rankOne_torsionFree
    {A M N : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] [Module.IsTorsionFree A M]
    [AddCommGroup N] [Module A N] [Module.IsTorsionFree A N]
    {φ : M →ₗ[A] A} (hker : Module.IsTorsion A (LinearMap.ker φ))
    {f : M →ₗ[A] N} {z : M} (hfz : f z ≠ 0) :
    Function.Injective f ∧ Module.IsTorsion A (M ⧸ (A ∙ z)) := by
  have hφz : φ z ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := @hker ⟨z, LinearMap.mem_ker.mpr h0⟩
    have haz : (a : A) • z = 0 := congrArg Subtype.val ha
    have hfa : (a : A) • f z = 0 := by
      rw [← map_smul, haz, map_zero]
    have hdisj := (Module.isTorsionFree_iff_smul_eq_zero (R := A) (M := N)).mp
      inferInstance (a : A) (f z) hfa
    exact hfz (hdisj.resolve_left (nonZeroDivisors.ne_zero a.2))
  have hrel : ∀ y : M, ∃ c ∈ nonZeroDivisors A, (c * φ z) • y = (c * φ y) • z := by
    intro y
    have hw : φ (φ z • y - φ y • z) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    obtain ⟨c, hc⟩ := @hker ⟨φ z • y - φ y • z, LinearMap.mem_ker.mpr hw⟩
    have hcy : (c : A) • (φ z • y - φ y • z) = 0 := congrArg Subtype.val hc
    rw [smul_sub, smul_smul, smul_smul, sub_eq_zero] at hcy
    exact ⟨c.1, c.2, hcy⟩
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨c, hc, hcy⟩ := hrel y
    have hcz_ne : c * φ z ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hc) hφz
    have hfy : (c * φ y) • f z = 0 := by
      calc (c * φ y) • f z
          = f ((c * φ y) • z) := (map_smul f _ z).symm
        _ = f ((c * φ z) • y) := by rw [← hcy]
        _ = (c * φ z) • f y := map_smul f _ y
        _ = 0 := by rw [hy, smul_zero]
    have hcy0 : c * φ y = 0 :=
      ((Module.isTorsionFree_iff_smul_eq_zero (R := A) (M := N)).mp
        inferInstance (c * φ y) (f z) hfy).resolve_right hfz
    rw [hcy0, zero_smul] at hcy
    exact ((Module.isTorsionFree_iff_smul_eq_zero (R := A) (M := M)).mp
      inferInstance (c * φ z) y hcy).resolve_left hcz_ne
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨c, hc, hcy⟩ := hrel y
    have hcz_mem : c * φ z ∈ nonZeroDivisors A :=
      mul_mem hc (mem_nonZeroDivisors_of_ne_zero hφz)
    refine ⟨⟨c * φ z, hcz_mem⟩, ?_⟩
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, hcy, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton.mpr ⟨c * φ y, rfl⟩

end RankOneFoundations

/-! ### 2. Coleman–Perrin-Riou Local Regulator & Kato Explicit Reciprocity Specialization -/

/-- **Coleman–Perrin-Riou Local Regulator Bridge (`def:cpr-reciprocity-bridge`).**
Over the Iwasawa algebra `O⟦X⟧` of a commutative ring `O` with distinguished element `ϖ`
(typically a discrete valuation ring with uniformizer `ϖ`, Kato 2004, Theorem 12.5 and §14.10), a
`ColemanReciprocityBridge` packages:
* the local-at-`p` singular Iwasawa projection `locSing : H1_glob →ₗ[O⟦X⟧] H1_loc_sing`,
* an injective `O⟦X⟧`-linear Coleman–Perrin-Riou regulator `colMap : H1_loc_sing →ₗ[O⟦X⟧] O⟦X⟧`
  whose cokernel `O⟦X⟧ ⧸ LinearMap.range colMap` is annihilated by `ϖ ^ cokerExp`
  (`PowerSeries.C (ϖ ^ cokerExp) ∈ LinearMap.range colMap`), and
* Kato's global Iwasawa zeta element `zetaElem : H1_glob`. -/
structure ColemanReciprocityBridge (O : Type u) [CommRing O] (ϖ : O)
    (H1_glob : Type v) [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
    (H1_loc_sing : Type w) [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing] where
  /-- Local-at-`p` singular Iwasawa cohomology projection. -/
  locSing : H1_glob →ₗ[O⟦X⟧] H1_loc_sing
  /-- Coleman–Perrin-Riou local regulator map into the Iwasawa algebra `O⟦X⟧`. -/
  colMap : H1_loc_sing →ₗ[O⟦X⟧] O⟦X⟧
  /-- Injectivity of the Coleman–Perrin-Riou regulator on singular local cohomology. -/
  colMap_injective : Function.Injective colMap
  /-- Uniformizer power exponent annihilating the regulator cokernel. -/
  cokerExp : ℕ
  /-- Membership `C (ϖ ^ cokerExp) ∈ range(colMap)`, ensuring vanishing cokernel in `O⟦X⟧[1/ϖ]`. -/
  pow_uniformizer_mem_range : PowerSeries.C (ϖ ^ cokerExp) ∈ LinearMap.range colMap
  /-- Kato's global Iwasawa zeta class in `H1_glob`. -/
  zetaElem : H1_glob

namespace ColemanReciprocityBridge

section BasicDefs

variable {O : Type u} [CommRing O] {ϖ : O}
  {H1_glob : Type v} [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
  {H1_loc_sing : Type w} [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing]

/-- The `p`-adic `L`-series power series `colMap (locSing zetaElem) ∈ O⟦X⟧` attached to Kato's
global zeta element via Kato's explicit reciprocity law (`def:cpr-reciprocity-bridge`). -/
@[expose] def pAdicLSeries (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) : O⟦X⟧ :=
  D.colMap (D.locSing D.zetaElem)

/-- Definitional expansion of `pAdicLSeries` (`def:cpr-reciprocity-bridge`). -/
theorem pAdicLSeries_eq (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) :
    D.pAdicLSeries = D.colMap (D.locSing D.zetaElem) :=
  rfl

/-- Global Iwasawa cohomology quotient `H1_glob ⧸ (O⟦X⟧ ∙ zetaElem)`
(`def:cpr-reciprocity-bridge`). -/
abbrev globalZetaQuotient (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) : Type v :=
  H1_glob ⧸ (O⟦X⟧ ∙ D.zetaElem)

/-- Local singular Iwasawa quotient `H1_loc_sing ⧸ (O⟦X⟧ ∙ locSing zetaElem)`
(`def:cpr-reciprocity-bridge`). -/
abbrev localZetaQuotient (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) : Type w :=
  H1_loc_sing ⧸ (O⟦X⟧ ∙ D.locSing D.zetaElem)

/-- Cokernel `O⟦X⟧ ⧸ LinearMap.range colMap` of the Coleman–Perrin-Riou local regulator
(`def:cpr-reciprocity-bridge`). -/
abbrev regulatorCokernel (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) : Type u :=
  O⟦X⟧ ⧸ LinearMap.range D.colMap

/-- Induced `O⟦X⟧`-linear map `globalZetaQuotient →ₗ[O⟦X⟧] localZetaQuotient` modulo Kato's zeta
element (`def:cpr-reciprocity-bridge`). -/
@[expose] noncomputable def quotLocSing (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) :
    D.globalZetaQuotient →ₗ[O⟦X⟧] D.localZetaQuotient :=
  Submodule.mapQ (O⟦X⟧ ∙ D.zetaElem) (O⟦X⟧ ∙ D.locSing D.zetaElem) D.locSing
    ((Submodule.span_singleton_le_iff_mem D.zetaElem _).mpr
      (Submodule.mem_span_singleton_self (D.locSing D.zetaElem)))

/-- Simp evaluation of `quotLocSing` on residue classes (`def:cpr-reciprocity-bridge`). -/
@[simp]
theorem quotLocSing_mk (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) (x : H1_glob) :
    D.quotLocSing (Submodule.Quotient.mk x) = Submodule.Quotient.mk (D.locSing x) :=
  rfl

/-- Induced `O⟦X⟧`-linear map `localZetaQuotient →ₗ[O⟦X⟧] O⟦X⟧ ⧸ Ideal.span {pAdicLSeries}`
from the Coleman–Perrin-Riou regulator (`def:cpr-reciprocity-bridge`). -/
@[expose] noncomputable def quotColMap (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) :
    D.localZetaQuotient →ₗ[O⟦X⟧] O⟦X⟧ ⧸ Ideal.span {D.pAdicLSeries} :=
  Submodule.mapQ (O⟦X⟧ ∙ D.locSing D.zetaElem) (Ideal.span {D.pAdicLSeries}) D.colMap
    ((Submodule.span_singleton_le_iff_mem (D.locSing D.zetaElem) _).mpr
      (Ideal.mem_span_singleton_self D.pAdicLSeries))

/-- Simp evaluation of `quotColMap` on residue classes (`def:cpr-reciprocity-bridge`). -/
@[simp]
theorem quotColMap_mk (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) (y : H1_loc_sing) :
    D.quotColMap (Submodule.Quotient.mk y) = Submodule.Quotient.mk (D.colMap y) :=
  rfl

/-- Constructor for `ColemanReciprocityBridge` when `colMap` is surjective (`cokerExp = 0`)
(`def:cpr-reciprocity-bridge`). -/
@[expose] noncomputable def ofSurjective (locSing : H1_glob →ₗ[O⟦X⟧] H1_loc_sing)
    (colMap : H1_loc_sing →ₗ[O⟦X⟧] O⟦X⟧) (h_inj : Function.Injective colMap)
    (h_surj : Function.Surjective colMap) (zetaElem : H1_glob) :
    ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing where
  locSing := locSing
  colMap := colMap
  colMap_injective := h_inj
  cokerExp := 0
  pow_uniformizer_mem_range := by
    rw [pow_zero, map_one]
    exact h_surj 1
  zetaElem := zetaElem

@[simp]
theorem ofSurjective_pAdicLSeries (locSing : H1_glob →ₗ[O⟦X⟧] H1_loc_sing)
    (colMap : H1_loc_sing →ₗ[O⟦X⟧] O⟦X⟧) (h_inj : Function.Injective colMap)
    (h_surj : Function.Surjective colMap) (zetaElem : H1_glob) :
    (ofSurjective (ϖ := ϖ) locSing colMap h_inj h_surj zetaElem).pAdicLSeries =
      colMap (locSing zetaElem) :=
  rfl

end BasicDefs

section PseudoNullConstructor

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {H1_glob : Type v} [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
  {H1_loc_sing : Type w} [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing]

/-- Over a discrete valuation ring `O` with uniformizer `ϖ`, any pseudo-null quotient `O⟦X⟧ ⧸ I`
is annihilated by a power `C (ϖ ^ c)` because `(ϖ, X)` is the unique height-two prime of `O⟦X⟧`
(`lem:cpr-pseudonull-bridge`). -/
theorem exists_pow_uniformizer_mem_of_isPseudoNull (hϖ : Irreducible ϖ)
    {I : Ideal O⟦X⟧} (hI : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (O⟦X⟧ ⧸ I)) :
    ∃ c : ℕ, PowerSeries.C (ϖ ^ c) ∈ I := by
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hC_max : PowerSeries.C ϖ ∈ maximalIdeal O⟦X⟧ := by
    rw [TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff, Ideal.mem_comap,
      PowerSeries.constantCoeff_C, mem_maximalIdeal, mem_nonunits_iff]
    exact hϖ.not_isUnit
  have hrad : PowerSeries.C ϖ ∈ I.radical := by
    rw [← Ideal.span_singleton_le_iff_mem, Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro J ⟨hIJ, hJp⟩
    have hlt : 1 < J.height :=
      (TauCeti.Iwasawa.isPseudoNull_quotient_iff I).mp hI ⟨J, hJp⟩ hIJ
    have hJ : J = maximalIdeal O⟦X⟧ :=
      (Ideal.lt_height_iff_eq_maximalIdeal (n := 1) hdim).mp hlt
    rw [hJ, Ideal.span_singleton_le_iff_mem]
    exact hC_max
  obtain ⟨c, hc⟩ := Ideal.mem_radical_iff.mp hrad
  refine ⟨c, ?_⟩
  rwa [map_pow]

end PseudoNullConstructor

end ColemanReciprocityBridge

section ColemanSpecialization

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {H1_glob : Type v} [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
  {H1_loc_sing : Type w} [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing]

/-- Existence of a `ColemanReciprocityBridge` whenever `colMap` is injective with pseudo-null
cokernel `O⟦X⟧ ⧸ LinearMap.range colMap` (`lem:cpr-pseudonull-bridge`). -/
theorem colemanPerrinRiou_exists_bridge_of_isPseudoNull (hϖ : Irreducible ϖ)
    (locSing : H1_glob →ₗ[O⟦X⟧] H1_loc_sing) (colMap : H1_loc_sing →ₗ[O⟦X⟧] O⟦X⟧)
    (h_inj : Function.Injective colMap)
    (h_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (O⟦X⟧ ⧸ LinearMap.range colMap))
    (zetaElem : H1_glob) :
    ∃ D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing,
      D.locSing = locSing ∧
        D.colMap = colMap ∧
        D.zetaElem = zetaElem ∧
        D.pAdicLSeries = colMap (locSing zetaElem) := by
  obtain ⟨c, hc⟩ := ColemanReciprocityBridge.exists_pow_uniformizer_mem_of_isPseudoNull hϖ h_pn
  exact ⟨⟨locSing, colMap, h_inj, c, hc, zetaElem⟩, rfl, rfl, rfl, rfl⟩

/-- In any `ColemanReciprocityBridge`, `H1_loc_sing` is finitely generated over `O⟦X⟧`
(`lem:cpr-pseudonull-bridge`). -/
theorem colemanPerrinRiou_locSing_finite
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) :
    Module.Finite O⟦X⟧ H1_loc_sing :=
  Module.Finite.of_injective D.colMap D.colMap_injective

omit [IsDiscreteValuationRing O] in
/-- In any `ColemanReciprocityBridge`, `H1_loc_sing` is torsion-free over `O⟦X⟧`
(`lem:cpr-pseudonull-bridge`). -/
theorem colemanPerrinRiou_locSing_isTorsionFree
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) :
    Module.IsTorsionFree O⟦X⟧ H1_loc_sing :=
  isTorsionFree_of_injective_linearMap D.colMap_injective

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- In any `ColemanReciprocityBridge`, `quotColMap` is injective (`prop:cpr-local-char-ideal`). -/
theorem colemanPerrinRiou_quotColMap_injective
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) :
    Function.Injective D.quotColMap := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, D.quotColMap_mk, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton'] at hq
  obtain ⟨a, ha⟩ := hq
  have hcol : D.colMap (a • D.locSing D.zetaElem) = D.colMap y := by
    rw [map_smul, smul_eq_mul]
    exact ha
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_span_singleton.mpr ⟨a, D.colMap_injective hcol⟩)

/-- **Rank-one global cohomology yields torsion global and local zeta quotients
(`thm:cpr-rank-one-torsion-quotients`).**
Suppose `H1_glob` embeds `O⟦X⟧`-linearly with torsion kernel (for instance, injectively or via a
pseudo-isomorphism) into `O⟦X⟧ × M_tors` for an `O⟦X⟧`-torsion module `M_tors`, and suppose Kato's
`p`-adic `L`-series `D.pAdicLSeries` is nonzero. Then:
1. `D.locSing D.zetaElem ≠ 0`,
2. `D.globalZetaQuotient` is `O⟦X⟧`-torsion, and
3. `D.localZetaQuotient` is finitely generated and `O⟦X⟧`-torsion. -/
theorem colemanPerrinRiou_quotient_isTorsion_of_rankOne
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing)
    {M_tors : Type*} [AddCommGroup M_tors] [Module O⟦X⟧ M_tors]
    (hM_tors : Module.IsTorsion O⟦X⟧ M_tors)
    {ι_glob : H1_glob →ₗ[O⟦X⟧] O⟦X⟧ × M_tors}
    (hker_ι : Module.IsTorsion O⟦X⟧ (LinearMap.ker ι_glob))
    (hL : D.pAdicLSeries ≠ 0) :
    D.locSing D.zetaElem ≠ 0 ∧
      Module.IsTorsion O⟦X⟧ D.globalZetaQuotient ∧
      Module.Finite O⟦X⟧ D.localZetaQuotient ∧
      Module.IsTorsion O⟦X⟧ D.localZetaQuotient := by
  have hloc_ne : D.locSing D.zetaElem ≠ 0 := by
    intro h0
    apply hL
    rw [D.pAdicLSeries_eq, h0, map_zero]
  let φ : H1_glob →ₗ[O⟦X⟧] O⟦X⟧ := LinearMap.fst O⟦X⟧ O⟦X⟧ M_tors ∘ₗ ι_glob
  have hker_φ : Module.IsTorsion O⟦X⟧ (LinearMap.ker φ) := by
    intro x
    obtain ⟨a, ha⟩ := @hM_tors (ι_glob x.1).2
    have ha_ker : (a : O⟦X⟧) • x.1 ∈ LinearMap.ker ι_glob := by
      rw [LinearMap.mem_ker, map_smul]
      refine Prod.ext ?_ ?_
      · have hx0 : (ι_glob x.1).1 = 0 := LinearMap.mem_ker.mp x.2
        simp [hx0]
      · simpa [Submonoid.smul_def] using ha
    obtain ⟨b, hb⟩ := @hker_ι ⟨(a : O⟦X⟧) • x.1, ha_ker⟩
    refine ⟨b * a, ?_⟩
    apply Subtype.ext
    have hbx : (b : O⟦X⟧) • ((a : O⟦X⟧) • x.1) = 0 := congrArg Subtype.val hb
    simpa [Submonoid.smul_def, mul_smul] using hbx
  have hφ_zeta : φ D.zetaElem ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := @hker_φ ⟨D.zetaElem, LinearMap.mem_ker.mpr h0⟩
    have haz : (a : O⟦X⟧) • D.zetaElem = 0 := congrArg Subtype.val ha
    have haL : (a : O⟦X⟧) * D.pAdicLSeries = 0 := by
      rw [D.pAdicLSeries_eq, ← smul_eq_mul, ← map_smul, ← map_smul, haz, map_zero, map_zero]
    exact mul_ne_zero (nonZeroDivisors.ne_zero a.2) hL haL
  have hQ_glob : Module.IsTorsion O⟦X⟧ D.globalZetaQuotient := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hw : φ (φ D.zetaElem • y - φ y • D.zetaElem) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
    obtain ⟨c, hc⟩ := @hker_φ ⟨φ D.zetaElem • y - φ y • D.zetaElem, LinearMap.mem_ker.mpr hw⟩
    have hcy : (c : O⟦X⟧) • (φ D.zetaElem • y - φ y • D.zetaElem) = 0 := congrArg Subtype.val hc
    rw [smul_sub, smul_smul, smul_smul, sub_eq_zero] at hcy
    have hcz : (c : O⟦X⟧) * φ D.zetaElem ∈ nonZeroDivisors O⟦X⟧ :=
      mul_mem c.2 (mem_nonZeroDivisors_of_ne_zero hφ_zeta)
    refine ⟨⟨(c : O⟦X⟧) * φ D.zetaElem, hcz⟩, ?_⟩
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, hcy, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton.mpr ⟨(c : O⟦X⟧) * φ y, rfl⟩
  have : Module.Finite O⟦X⟧ H1_loc_sing := colemanPerrinRiou_locSing_finite D
  have hfin_Qloc : Module.Finite O⟦X⟧ D.localZetaQuotient :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have h_quotL_tors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {D.pAdicLSeries}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hL)
  have hQ_loc : Module.IsTorsion O⟦X⟧ D.localZetaQuotient :=
    h_quotL_tors.of_injective (colemanPerrinRiou_quotColMap_injective D)
  exact ⟨hloc_ne, hQ_glob, hfin_Qloc, hQ_loc⟩

/-- **Automatic injectivity of `locSing` on torsion-free global cohomology
(`thm:cpr-rank-one-torsion-quotients`).**
If `H1_glob` is `O⟦X⟧`-torsion-free, `D.globalZetaQuotient` is `O⟦X⟧`-torsion (in particular,
whenever `H1_glob` has `O⟦X⟧`-rank one by `colemanPerrinRiou_quotient_isTorsion_of_rankOne`), and
`D.pAdicLSeries ≠ 0`, then `D.locSing : H1_glob →ₗ[O⟦X⟧] H1_loc_sing` is automatically injective,
and `D.quotLocSing : D.globalZetaQuotient →ₗ[O⟦X⟧] D.localZetaQuotient` is injective as well. -/
theorem colemanPerrinRiou_locSing_injective
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing)
    [Module.IsTorsionFree O⟦X⟧ H1_glob]
    (hQ_glob : Module.IsTorsion O⟦X⟧ D.globalZetaQuotient)
    (hL : D.pAdicLSeries ≠ 0) :
    Function.Injective D.locSing ∧ Function.Injective D.quotLocSing := by
  have hinj : Function.Injective D.locSing := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, ha⟩ := @hQ_glob (Submodule.Quotient.mk y)
    rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    have hbL : b * D.pAdicLSeries = 0 := by
      calc b * D.pAdicLSeries
          = D.colMap (D.locSing (b • D.zetaElem)) := by
              rw [D.pAdicLSeries_eq, map_smul, map_smul, smul_eq_mul]
        _ = D.colMap (D.locSing ((a : O⟦X⟧) • y)) := by rw [hb]
        _ = (a : O⟦X⟧) * D.colMap (D.locSing y) := by
              rw [map_smul, map_smul, smul_eq_mul]
        _ = 0 := by rw [hy, map_zero, mul_zero]
    have hb0 : b = 0 := (mul_eq_zero.mp hbL).resolve_right hL
    rw [hb0, zero_smul] at hb
    exact ((Module.isTorsionFree_iff_smul_eq_zero (R := O⟦X⟧) (M := H1_glob)).mp
      inferInstance (a : O⟦X⟧) y hb.symm).resolve_left (nonZeroDivisors.ne_zero a.2)
  refine ⟨hinj, ?_⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, D.quotLocSing_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_span_singleton] at hq
  obtain ⟨a, ha⟩ := hq
  rw [← map_smul] at ha
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_span_singleton.mpr ⟨a, hinj ha⟩)

/-- The regulator cokernel `D.regulatorCokernel` is a finitely generated torsion `O⟦X⟧`-module whose
localized characteristic ideal in `Localization.Away (PowerSeries.C ϖ)` is the unit ideal `⊤`
(`prop:cpr-local-char-ideal`). -/
theorem colemanPerrinRiou_regulatorCokernel_charIdeal_away_eq_top
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) (hϖ : Irreducible ϖ) :
    Module.IsTorsion O⟦X⟧ D.regulatorCokernel ∧
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ D.regulatorCokernel) = ⊤ := by
  have hpow_ne : PowerSeries.C (ϖ ^ D.cokerExp) ≠ (0 : O⟦X⟧) :=
    (map_ne_zero_iff _ PowerSeries.C_injective).mpr (pow_ne_zero D.cokerExp hϖ.ne_zero)
  have hM : Module.IsTorsion O⟦X⟧ D.regulatorCokernel :=
    Ideal.isTorsion_quotient_of_mem D.pow_uniformizer_mem_range
      (mem_nonZeroDivisors_of_ne_zero hpow_ne)
  have hann : PowerSeries.C (ϖ ^ D.cokerExp) ∈ Module.annihilator O⟦X⟧ D.regulatorCokernel := by
    rw [Ideal.annihilator_quotient]
    exact D.pow_uniformizer_mem_range
  exact ⟨hM, charIdeal_away_eq_top_of_mem_annihilator hM hann⟩

/-- **Integral Coleman characteristic-ideal identity (`prop:cpr-local-char-ideal`).**
Whenever `D.pAdicLSeries ≠ 0`, the characteristic ideal of `D.localZetaQuotient` multiplied by the
characteristic ideal of `D.regulatorCokernel` equals the principal ideal `(D.pAdicLSeries)` in
`O⟦X⟧`. -/
theorem colemanPerrinRiou_localZetaQuotient_charIdeal_mul
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing) (hL : D.pAdicLSeries ≠ 0) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ D.localZetaQuotient *
        TauCeti.Iwasawa.charIdeal O⟦X⟧ D.regulatorCokernel =
      Ideal.span {D.pAdicLSeries} := by
  have : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := O⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hspan_le : Ideal.span {D.pAdicLSeries} ≤ LinearMap.range D.colMap :=
    (Ideal.span_singleton_le_iff_mem _).mpr ⟨D.locSing D.zetaElem, rfl⟩
  let π : (O⟦X⟧ ⧸ Ideal.span {D.pAdicLSeries}) →ₗ[O⟦X⟧] D.regulatorCokernel :=
    Submodule.factor hspan_le
  have hπ_surj : Function.Surjective π := by
    intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  have hex : Function.Exact D.quotColMap π := by
    intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have hr : r ∈ LinearMap.range D.colMap := (Submodule.Quotient.mk_eq_zero _).mp h0
      obtain ⟨y, rfl⟩ := hr
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rintro ⟨q₀, hq₀⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      have hsub : D.colMap y - r ∈ LinearMap.range D.colMap :=
        hspan_le ((Submodule.Quotient.eq _).mp hq₀)
      have hr : r ∈ LinearMap.range D.colMap := by
        have hmem := Submodule.sub_mem (LinearMap.range D.colMap) ⟨y, rfl⟩ hsub
        rwa [sub_sub_cancel] at hmem
      exact (Submodule.Quotient.mk_eq_zero _).mpr hr
  have hN_tors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {D.pAdicLSeries}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hL)
  have hmul := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hN_tors hex
    (colemanPerrinRiou_quotColMap_injective D) hπ_surj
  rw [TauCeti.Iwasawa.charIdeal_quotient_span_singleton hL] at hmul
  exact hmul.symm

/-- **Integral Coleman characteristic-ideal equality under pseudo-null cokernel
(`prop:cpr-local-char-ideal`).**
If `D.regulatorCokernel` is pseudo-null over `O⟦X⟧` and `D.pAdicLSeries ≠ 0`, then integrally in
`O⟦X⟧` one has `charIdeal O⟦X⟧ D.localZetaQuotient = Ideal.span {D.pAdicLSeries}`. -/
theorem colemanPerrinRiou_localZetaQuotient_charIdeal_of_isPseudoNull
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing)
    (h_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ D.regulatorCokernel)
    (hL : D.pAdicLSeries ≠ 0) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ D.localZetaQuotient = Ideal.span {D.pAdicLSeries} := by
  have hmul := colemanPerrinRiou_localZetaQuotient_charIdeal_mul D hL
  rw [h_pn.charIdeal_eq_top, ← Ideal.one_eq_top, mul_one] at hmul
  exact hmul

/-- **Localized Coleman characteristic-ideal identity in `O⟦X⟧[1/ϖ]`
(`prop:cpr-local-char-ideal`).**
For any uniformizer `ϖ` of `O` and any `ColemanReciprocityBridge` with `D.pAdicLSeries ≠ 0`, in
`Localization.Away (PowerSeries.C ϖ)` the extended characteristic ideal of `D.localZetaQuotient`
equals the principal ideal generated by `D.pAdicLSeries`. -/
theorem colemanPerrinRiou_localZetaQuotient_charIdeal_away
    (D : ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing)
    (hϖ : Irreducible ϖ) (hL : D.pAdicLSeries ≠ 0) :
    Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ D.localZetaQuotient) =
      Ideal.span {algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) D.pAdicLSeries} := by
  let ι := algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
  have hmul := congrArg (Ideal.map ι) (colemanPerrinRiou_localZetaQuotient_charIdeal_mul D hL)
  rw [Ideal.map_mul, (colemanPerrinRiou_regulatorCokernel_charIdeal_away_eq_top D hϖ).2,
    Ideal.map_span, Set.image_singleton, ← Ideal.one_eq_top, mul_one] at hmul
  exact hmul

end ColemanSpecialization

/-! ### 3. Four-Term Poitou–Tate Global Duality & Rubin–Kato Characteristic-Ideal Cancellation -/

/-- **Four-Term Poitou–Tate Global Duality Sequence (`def:cpr-poitou-tate-sequence`).**
Extends `ColemanReciprocityBridge` by the Pontryagin dual relaxed/Bloch–Kato Iwasawa Selmer group
`X_inf` and the Pontryagin dual strict Selmer group `X_str` connected by the Poitou–Tate global
duality exact tail
`H1_glob →[locSing] H1_loc_sing →[ptBoundary] X_inf →[strictProj] X_str → 0`
(Kato 2004, §14.14; Rubin 2000, Theorem 2.3.4). Zero Selmer cotorsion or Euler-system conclusions
are assumed in the structure. -/
structure PoitouTateSelmerSequence (O : Type u) [CommRing O] (ϖ : O)
    (H1_glob : Type v) [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
    (H1_loc_sing : Type w) [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing]
    (X_inf : Type x) [AddCommGroup X_inf] [Module O⟦X⟧ X_inf]
    (X_str : Type y) [AddCommGroup X_str] [Module O⟦X⟧ X_str]
    extends ColemanReciprocityBridge O ϖ H1_glob H1_loc_sing where
  /-- Poitou–Tate global-to-local boundary morphism `H1_loc_sing →ₗ[O⟦X⟧] X_inf`. -/
  ptBoundary : H1_loc_sing →ₗ[O⟦X⟧] X_inf
  /-- Natural restriction/projection `X_inf →ₗ[O⟦X⟧] X_str` onto the dual strict Selmer group. -/
  strictProj : X_inf →ₗ[O⟦X⟧] X_str
  /-- Poitou–Tate exactness at `H1_loc_sing`: `ker(ptBoundary) = range(locSing)`. -/
  exact_locSing_ptBoundary : Function.Exact locSing ptBoundary
  /-- Poitou–Tate exactness at `X_inf`: `ker(strictProj) = range(ptBoundary)`. -/
  exact_ptBoundary_strictProj : Function.Exact ptBoundary strictProj
  /-- Surjectivity onto the dual strict Selmer group `X_str`. -/
  strictProj_surjective : Function.Surjective strictProj

namespace PoitouTateSelmerSequence

variable {O : Type u} [CommRing O] {ϖ : O}
  {H1_glob : Type v} [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
  {H1_loc_sing : Type w} [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing]
  {X_inf : Type x} [AddCommGroup X_inf] [Module O⟦X⟧ X_inf]
  {X_str : Type y} [AddCommGroup X_str] [Module O⟦X⟧ X_str]

/-- The Poitou–Tate boundary image `Im_∂ := LinearMap.range ptBoundary ≤ X_inf`
(`def:cpr-poitou-tate-sequence`). -/
noncomputable abbrev boundaryImage
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str) :
    Submodule O⟦X⟧ X_inf :=
  LinearMap.range P.ptBoundary

/-- Descended `O⟦X⟧`-linear boundary map `localZetaQuotient →ₗ[O⟦X⟧] boundaryImage`
(`def:cpr-poitou-tate-sequence`). -/
@[expose] noncomputable def quotPtBoundary
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str) :
    P.localZetaQuotient →ₗ[O⟦X⟧] P.boundaryImage :=
  Submodule.liftQ (O⟦X⟧ ∙ P.locSing P.zetaElem) P.ptBoundary.rangeRestrict <| by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    apply Subtype.ext
    exact P.exact_locSing_ptBoundary.apply_apply_eq_zero P.zetaElem

/-- Simp evaluation of `quotPtBoundary` on residue classes (`def:cpr-poitou-tate-sequence`). -/
@[simp]
theorem coe_quotPtBoundary_mk
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str) (y : H1_loc_sing) :
    (P.quotPtBoundary (Submodule.Quotient.mk y) : X_inf) = P.ptBoundary y :=
  rfl

end PoitouTateSelmerSequence

section RubinKatoCancellation

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {H1_glob : Type v} [AddCommGroup H1_glob] [Module O⟦X⟧ H1_glob]
  {H1_loc_sing : Type w} [AddCommGroup H1_loc_sing] [Module O⟦X⟧ H1_loc_sing]
  {X_inf : Type x} [AddCommGroup X_inf] [Module O⟦X⟧ X_inf]
  {X_str : Type y} [AddCommGroup X_str] [Module O⟦X⟧ X_str]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- **Splitting of the Poitou–Tate 4-term tail into two short exact sequences
(`lem:cpr-poitou-tate-short-exact`).**
For any `PoitouTateSelmerSequence`, `quotPtBoundary` is surjective with
`Function.Exact P.quotLocSing P.quotPtBoundary`, and `0 → P.boundaryImage → X_inf → X_str → 0` is
short exact. -/
theorem poitouTate_short_exact_sequences
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str) :
    Function.Exact P.quotLocSing P.quotPtBoundary ∧
      Function.Surjective P.quotPtBoundary ∧
      Function.Injective P.boundaryImage.subtype ∧
      Function.Exact P.boundaryImage.subtype P.strictProj ∧
      Function.Surjective P.strictProj := by
  refine ⟨?_, ?_, P.boundaryImage.injective_subtype, ?_, P.strictProj_surjective⟩
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have hy : P.ptBoundary y = 0 := congrArg Subtype.val h0
      obtain ⟨x, rfl⟩ := (P.exact_locSing_ptBoundary y).mp hy
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    · rintro ⟨q₀, hq₀⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hq₀)
      have hy : y = P.locSing (x - a • P.zetaElem) := by
        rw [map_sub, map_smul, ha, sub_sub_cancel]
      apply Subtype.ext
      rw [P.coe_quotPtBoundary_mk, hy]
      exact P.exact_locSing_ptBoundary.apply_apply_eq_zero _
  · rintro ⟨_, ⟨y, rfl⟩⟩
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · exact LinearMap.exact_iff.mpr
      (P.exact_ptBoundary_strictProj.linearMap_ker_eq.trans (Submodule.range_subtype _).symm)

/-- **Kato's Dual Selmer Cotorsion Theorem (`thm:cpr-rubin-kato-cotorsion`,
Kato 2004, Thm. 14.2(1)).**
If `P.pAdicLSeries ≠ 0` (from Rohrlich's cyclotomic nonvanishing theorem) and the dual strict
Selmer group `X_str` is finitely generated and `O⟦X⟧`-torsion (from Rubin's horizontal Kolyvagin
system bound), then `P.boundaryImage` and the Pontryagin dual relaxed/Bloch–Kato Iwasawa Selmer
group `X_inf` are both finitely generated **torsion** `O⟦X⟧`-modules. -/
theorem rubinKato_dualSelmer_isTorsion
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str)
    [Module.Finite O⟦X⟧ X_str] (hL : P.pAdicLSeries ≠ 0)
    (hX_str : Module.IsTorsion O⟦X⟧ X_str) :
    Module.Finite O⟦X⟧ X_inf ∧
      Module.IsTorsion O⟦X⟧ P.boundaryImage ∧
      Module.IsTorsion O⟦X⟧ X_inf := by
  have : Module.Finite O⟦X⟧ H1_loc_sing :=
    colemanPerrinRiou_locSing_finite P.toColemanReciprocityBridge
  have : Module.Finite O⟦X⟧ P.localZetaQuotient :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨_, hsurj_b, _, hex_str, hsurj_str⟩ := poitouTate_short_exact_sequences P
  have h_quotL_tors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {P.pAdicLSeries}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hL)
  have hQ_loc_tors : Module.IsTorsion O⟦X⟧ P.localZetaQuotient :=
    h_quotL_tors.of_injective
      (colemanPerrinRiou_quotColMap_injective P.toColemanReciprocityBridge)
  have : Module.Finite O⟦X⟧ P.boundaryImage :=
    Module.Finite.of_surjective P.quotPtBoundary hsurj_b
  have hIm_tors : Module.IsTorsion O⟦X⟧ P.boundaryImage :=
    hQ_loc_tors.of_surjective hsurj_b
  have hX_inf_fin : Module.Finite O⟦X⟧ X_inf :=
    Module.Finite.of_exact hex_str hsurj_str
  have hX_inf_tors : Module.IsTorsion O⟦X⟧ X_inf :=
    isTorsion_of_exact_torsion hex_str hIm_tors hX_str
  exact ⟨hX_inf_fin, hIm_tors, hX_inf_tors⟩

/-- **Rubin–Kato Characteristic-Ideal Cancellation in `O⟦X⟧[1/ϖ]`
(`thm:cpr-rubin-kato-cancellation`, Kato 2004, Thm. 14.2(2) & Rubin 2000, Thm. 2.3.4).**
Assume `H1_glob` is `O⟦X⟧`-torsion-free with torsion global zeta quotient
`P.globalZetaQuotient`, `X_str` is finitely generated and `O⟦X⟧`-torsion, `P.pAdicLSeries ≠ 0`, and
Rubin's horizontal Euler-system divisibility
`Ideal.map ι (charIdeal O⟦X⟧ X_str) ∣ Ideal.map ι (charIdeal O⟦X⟧ P.globalZetaQuotient)`
holds in `Localization.Away (PowerSeries.C ϖ)`. Then in `Localization.Away (PowerSeries.C ϖ)`,
`Ideal.map ι (charIdeal O⟦X⟧ X_inf)` divides `Ideal.span {ι P.pAdicLSeries}`. -/
theorem rubinKato_charIdeal_dvd_in_lambdaInv
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str)
    [Module.IsTorsionFree O⟦X⟧ H1_glob] [Module.Finite O⟦X⟧ X_str]
    (hϖ : Irreducible ϖ) (hL : P.pAdicLSeries ≠ 0)
    (hQ_glob : Module.IsTorsion O⟦X⟧ P.globalZetaQuotient)
    (hX_str : Module.IsTorsion O⟦X⟧ X_str)
    (hEuler :
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) ∣
        Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.globalZetaQuotient)) :
    Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_inf) ∣
      Ideal.span {algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) P.pAdicLSeries} := by
  let ι := algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
  have : Module.Finite O⟦X⟧ H1_loc_sing :=
    colemanPerrinRiou_locSing_finite P.toColemanReciprocityBridge
  have : Module.Finite O⟦X⟧ P.localZetaQuotient :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have h_quotL_tors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {P.pAdicLSeries}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hL)
  have hQ_loc_tors : Module.IsTorsion O⟦X⟧ P.localZetaQuotient :=
    h_quotL_tors.of_injective
      (colemanPerrinRiou_quotColMap_injective P.toColemanReciprocityBridge)
  obtain ⟨_, hinj_q⟩ :=
    colemanPerrinRiou_locSing_injective P.toColemanReciprocityBridge hQ_glob hL
  obtain ⟨hex_q, hsurj_q, hinj_sub, hex_str, hsurj_str⟩ := poitouTate_short_exact_sequences P
  obtain ⟨hfin_Xinf, _, hX_inf_tors⟩ := rubinKato_dualSelmer_isTorsion P hL hX_str
  have : Module.Finite O⟦X⟧ X_inf := hfin_Xinf
  have hses₁ := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hQ_loc_tors hex_q hinj_q hsurj_q
  have hses₂ := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hX_inf_tors hex_str hinj_sub hsurj_str
  have hloc_away :=
    colemanPerrinRiou_localZetaQuotient_charIdeal_away P.toColemanReciprocityBridge hϖ hL
  have hses₁_away := congrArg (Ideal.map ι) hses₁
  rw [hloc_away, Ideal.map_mul] at hses₁_away
  have hses₂_away := congrArg (Ideal.map ι) hses₂
  rw [Ideal.map_mul] at hses₂_away
  obtain ⟨K, hK⟩ := hEuler
  refine ⟨K, ?_⟩
  calc Ideal.span {ι P.pAdicLSeries}
      = Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.globalZetaQuotient) *
          Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.boundaryImage) := hses₁_away
    _ = (Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) * K) *
          Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.boundaryImage) := by rw [hK]
    _ = (Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.boundaryImage) *
          Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str)) * K := by ring
    _ = Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_inf) * K := by rw [← hses₂_away]

/-- **Combined Kato Theorem 14.2(1)–(2) from Rank-One Global Embedding
(`thm:cpr-rubin-kato-cancellation`).**
Starting directly from an injective `O⟦X⟧`-linear embedding `ι_glob : H1_glob →ₗ[O⟦X⟧] O⟦X⟧`
(rank-one torsion-free global Iwasawa cohomology, without assuming `zetaElem` generates `H1_glob`),
Rohrlich nonvanishing `P.pAdicLSeries ≠ 0`, cotorsion of `X_str`, and Rubin's Euler-system bound in
`O⟦X⟧[1/ϖ]`, we obtain unconditionally:
1. automatic injectivity of `P.locSing`,
2. `O⟦X⟧`-finiteness and `O⟦X⟧`-cotorsion of `X_inf`, and
3. the one-sided Iwasawa Main Conjecture divisibility in `Localization.Away (PowerSeries.C ϖ)`. -/
theorem rubinKato_cotorsion_and_charIdeal_dvd
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str)
    [Module.Finite O⟦X⟧ X_str]
    {ι_glob : H1_glob →ₗ[O⟦X⟧] O⟦X⟧} (hι_glob : Function.Injective ι_glob)
    (hϖ : Irreducible ϖ) (hL : P.pAdicLSeries ≠ 0)
    (hX_str : Module.IsTorsion O⟦X⟧ X_str)
    (hEuler :
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) ∣
        Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.globalZetaQuotient)) :
    Function.Injective P.locSing ∧
      Module.Finite O⟦X⟧ X_inf ∧
      Module.IsTorsion O⟦X⟧ X_inf ∧
      (Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_inf) ∣
        Ideal.span {algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) P.pAdicLSeries}) := by
  have : Module.IsTorsionFree O⟦X⟧ H1_glob :=
    isTorsionFree_of_injective_linearMap hι_glob
  have hker_ι : Module.IsTorsion O⟦X⟧ (LinearMap.ker ι_glob) := by
    have : Subsingleton (LinearMap.ker ι_glob) :=
      Submodule.subsingleton_iff_eq_bot.mpr (LinearMap.ker_eq_bot.mpr hι_glob)
    exact TauCeti.Iwasawa.IsPseudoNull.of_subsingleton.isTorsion
  obtain ⟨hloc_inj, hQ_glob⟩ :=
    colemanPerrinRiou_injective_of_rankOne_torsionFree
      (M := H1_glob) (N := O⟦X⟧) hker_ι (f := P.colMap ∘ₗ P.locSing) (z := P.zetaElem) hL
  have hinj_loc : Function.Injective P.locSing :=
    Function.Injective.of_comp (f := P.colMap) hloc_inj
  obtain ⟨hfin_Xinf, _, hX_inf_tors⟩ := rubinKato_dualSelmer_isTorsion P hL hX_str
  have hdvd := rubinKato_charIdeal_dvd_in_lambdaInv P hϖ hL hQ_glob hX_str hEuler
  exact ⟨hinj_loc, hfin_Xinf, hX_inf_tors, hdvd⟩

/-- **Rubin–Kato Cancellation Allowing `ϖ`-Power Torsion in Global Cohomology
(`thm:cpr-rubin-kato-cancellation`).**
Without assuming `H1_glob` is torsion-free, suppose `H1_glob` is finitely generated, embeds with
`O⟦X⟧`-torsion kernel into `O⟦X⟧ × M_tors` for an `O⟦X⟧`-torsion module `M_tors`, and
`LinearMap.ker P.locSing` is annihilated by `PowerSeries.C (ϖ ^ k)`. Then Rubin–Kato cancellation
still yields `Ideal.map ι (charIdeal O⟦X⟧ X_inf) ∣ Ideal.span {ι P.pAdicLSeries}` in
`O⟦X⟧[1/ϖ]`. -/
theorem rubinKato_charIdeal_dvd_of_rankOne_with_torsion
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str)
    [Module.Finite O⟦X⟧ H1_glob] [Module.Finite O⟦X⟧ X_str]
    {M_tors : Type*} [AddCommGroup M_tors] [Module O⟦X⟧ M_tors]
    (hM_tors : Module.IsTorsion O⟦X⟧ M_tors)
    {ι_glob : H1_glob →ₗ[O⟦X⟧] O⟦X⟧ × M_tors}
    (hker_ι : Module.IsTorsion O⟦X⟧ (LinearMap.ker ι_glob))
    {k : ℕ} (hker_loc : PowerSeries.C (ϖ ^ k) ∈ Module.annihilator O⟦X⟧ (LinearMap.ker P.locSing))
    (hϖ : Irreducible ϖ) (hL : P.pAdicLSeries ≠ 0)
    (hX_str : Module.IsTorsion O⟦X⟧ X_str)
    (hEuler :
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) ∣
        Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.globalZetaQuotient)) :
    Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
        (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_inf) ∣
      Ideal.span {algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)) P.pAdicLSeries} := by
  let ι := algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
  obtain ⟨_, hQ_glob_tors, hfin_Qloc, hQ_loc_tors⟩ :=
    colemanPerrinRiou_quotient_isTorsion_of_rankOne
      P.toColemanReciprocityBridge hM_tors hker_ι hL
  have : Module.Finite O⟦X⟧ P.localZetaQuotient := hfin_Qloc
  have : Module.Finite O⟦X⟧ P.globalZetaQuotient :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  let κ : LinearMap.ker P.locSing →ₗ[O⟦X⟧] P.globalZetaQuotient :=
    (O⟦X⟧ ∙ P.zetaElem).mkQ ∘ₗ (LinearMap.ker P.locSing).subtype
  have hκ_inj : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hu
    obtain ⟨b, hb⟩ := hu
    have hbL : b * P.pAdicLSeries = 0 := by
      calc b * P.pAdicLSeries
          = P.colMap (P.locSing (b • P.zetaElem)) := by
              rw [P.pAdicLSeries_eq, map_smul, map_smul, smul_eq_mul]
        _ = P.colMap (P.locSing u.1) := by rw [hb]
        _ = 0 := by rw [LinearMap.mem_ker.mp u.2, map_zero]
    have hb0 : b = 0 := (mul_eq_zero.mp hbL).resolve_right hL
    rw [hb0, zero_smul] at hb
    exact Subtype.ext hb.symm
  have : Module.Finite O⟦X⟧ (LinearMap.ker P.locSing) :=
    Module.Finite.of_injective κ hκ_inj
  have hker_tors : Module.IsTorsion O⟦X⟧ (LinearMap.ker P.locSing) :=
    hQ_glob_tors.of_injective hκ_inj
  have hex_κ : Function.Exact κ P.quotLocSing.rangeRestrict := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have hq0 : P.quotLocSing (Submodule.Quotient.mk x) = 0 := congrArg Subtype.val h0
      rw [P.quotLocSing_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at hq0
      obtain ⟨a, ha⟩ := hq0
      have hu : x - a • P.zetaElem ∈ LinearMap.ker P.locSing := by
        rw [LinearMap.mem_ker, map_sub, map_smul, ha, sub_self]
      refine ⟨⟨x - a • P.zetaElem, hu⟩, ?_⟩
      change Submodule.Quotient.mk (x - a • P.zetaElem) = Submodule.Quotient.mk x
      refine (Submodule.Quotient.eq _).mpr ?_
      rw [sub_sub_cancel_left]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩)
    · rintro ⟨u, hux⟩
      rw [← hux]
      apply Subtype.ext
      change Submodule.Quotient.mk (P.locSing u.1) = 0
      rw [LinearMap.mem_ker.mp u.2, Submodule.Quotient.mk_zero]
  have hses_ker := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact
    hQ_glob_tors hex_κ hκ_inj P.quotLocSing.surjective_rangeRestrict
  have hker_top := charIdeal_away_eq_top_of_mem_annihilator hker_tors hker_loc
  have hses_ker_away := congrArg (Ideal.map ι) hses_ker
  rw [Ideal.map_mul, hker_top, ← Ideal.one_eq_top, one_mul] at hses_ker_away
  obtain ⟨hex_q, hsurj_q, hinj_sub, hex_str, hsurj_str⟩ := poitouTate_short_exact_sequences P
  have hex_im : Function.Exact (LinearMap.range P.quotLocSing).subtype P.quotPtBoundary :=
    LinearMap.exact_iff.mpr (hex_q.linearMap_ker_eq.trans (Submodule.range_subtype _).symm)
  obtain ⟨hfin_Xinf, _, hX_inf_tors⟩ := rubinKato_dualSelmer_isTorsion P hL hX_str
  have : Module.Finite O⟦X⟧ X_inf := hfin_Xinf
  have hses₁ := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact
    hQ_loc_tors hex_im (LinearMap.range P.quotLocSing).injective_subtype hsurj_q
  have hses₂ := TauCeti.Iwasawa.charIdeal_eq_mul_of_exact hX_inf_tors hex_str hinj_sub hsurj_str
  have hloc_away :=
    colemanPerrinRiou_localZetaQuotient_charIdeal_away P.toColemanReciprocityBridge hϖ hL
  have hses₁_away := congrArg (Ideal.map ι) hses₁
  rw [hloc_away, Ideal.map_mul, ← hses_ker_away] at hses₁_away
  have hses₂_away := congrArg (Ideal.map ι) hses₂
  rw [Ideal.map_mul] at hses₂_away
  obtain ⟨K, hK⟩ := hEuler
  refine ⟨K, ?_⟩
  calc Ideal.span {ι P.pAdicLSeries}
      = Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.globalZetaQuotient) *
          Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.boundaryImage) := hses₁_away
    _ = (Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) * K) *
          Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.boundaryImage) := by rw [hK]
    _ = (Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.boundaryImage) *
          Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str)) * K := by ring
    _ = Ideal.map ι (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_inf) * K := by rw [← hses₂_away]

section CompleteDVR

variable [IsAdicComplete (maximalIdeal O) O]

/-- **Horizontal Characteristic-Polynomial Divisibility (`cor:cpr-char-poly-divisibility`,
Kato 2004, Thm. 14.2(2)).**
Over a complete discrete valuation ring `O` with uniformizer `ϖ`, under the hypotheses of
`rubinKato_cotorsion_and_charIdeal_dvd`, the distinguished characteristic polynomial
`TauCeti.Iwasawa.charPoly O X_inf` divides `P.pAdicLSeries` in
`Localization.Away (PowerSeries.C ϖ)` and integrally divides
`PowerSeries.C (ϖ ^ m) * P.pAdicLSeries` in `O⟦X⟧` for some `m : ℕ`. -/
theorem rubinKato_charPoly_dvd_zetaImage
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str)
    [Module.Finite O⟦X⟧ X_str]
    {ι_glob : H1_glob →ₗ[O⟦X⟧] O⟦X⟧} (hι_glob : Function.Injective ι_glob)
    (hϖ : Irreducible ϖ) (hL : P.pAdicLSeries ≠ 0)
    (hX_str : Module.IsTorsion O⟦X⟧ X_str)
    (hEuler :
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) ∣
        Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.globalZetaQuotient)) :
    let ι := algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ))
    ι (TauCeti.Iwasawa.charPoly O X_inf : O⟦X⟧) ∣ ι P.pAdicLSeries ∧
      ∃ m : ℕ, (TauCeti.Iwasawa.charPoly O X_inf : O⟦X⟧) ∣
        PowerSeries.C (ϖ ^ m) * P.pAdicLSeries := by
  intro ι
  obtain ⟨_, _, hX_inf_tors, hdvd_ideal⟩ :=
    rubinKato_cotorsion_and_charIdeal_dvd P hι_glob hϖ hL hX_str hEuler
  have hchar_eq := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hX_inf_tors
  rw [hchar_eq, Ideal.map_span, Set.image_singleton, map_mul] at hdvd_ideal
  let cMu := ι (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O X_inf))
  let fChar := ι (TauCeti.Iwasawa.charPoly O X_inf : O⟦X⟧)
  obtain ⟨K, hK⟩ := hdvd_ideal
  have hle : Ideal.span {cMu * fChar} * K ≤ Ideal.span {cMu * fChar} :=
    Submodule.mul_le.mpr (fun _ ha k _ ↦ Ideal.mul_mem_right k _ ha)
  have hmem : ι P.pAdicLSeries ∈ Ideal.span {cMu * fChar} :=
    hle (hK ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
  have hdvd_loc : fChar ∣ ι P.pAdicLSeries :=
    ⟨cMu * r, by linear_combination hr⟩
  refine ⟨hdvd_loc, ?_⟩
  obtain ⟨y, hy⟩ := hdvd_loc
  obtain ⟨⟨q, s⟩, hqs⟩ := IsLocalization.surj (Submonoid.powers (PowerSeries.C ϖ)) y
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  have hinj : Function.Injective ι :=
    IsLocalization.injective _
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero
        ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hϖ.ne_zero)))
  refine ⟨m, q, hinj ?_⟩
  calc ι (PowerSeries.C (ϖ ^ m) * P.pAdicLSeries)
      = ι (s : O⟦X⟧) * ι P.pAdicLSeries := by rw [map_mul, ← hm, map_pow]
    _ = ι (s : O⟦X⟧) * (fChar * y) := by rw [hy]
    _ = fChar * (y * ι (s : O⟦X⟧)) := by ring
    _ = fChar * ι q := by rw [hqs]
    _ = ι ((TauCeti.Iwasawa.charPoly O X_inf : O⟦X⟧) * q) := (map_mul _ _ _).symm

/-- **Analytic Rank-Zero Constant-Term Nonvanishing (`cor:cpr-char-poly-divisibility`).**
If in addition `PowerSeries.constantCoeff P.pAdicLSeries ≠ 0` (the analytic rank-zero
specialization $L(E, 1) \neq 0$), then the constant term
`(TauCeti.Iwasawa.charPoly O X_inf).coeff 0` of the characteristic polynomial of `X_inf` is
nonzero in `O`. -/
theorem rubinKato_constantCoeff_charPoly_ne_zero
    (P : PoitouTateSelmerSequence O ϖ H1_glob H1_loc_sing X_inf X_str)
    [Module.Finite O⟦X⟧ X_str]
    {ι_glob : H1_glob →ₗ[O⟦X⟧] O⟦X⟧} (hι_glob : Function.Injective ι_glob)
    (hϖ : Irreducible ϖ)
    (hL0 : PowerSeries.constantCoeff P.pAdicLSeries ≠ 0)
    (hX_str : Module.IsTorsion O⟦X⟧ X_str)
    (hEuler :
      Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ X_str) ∣
        Ideal.map (algebraMap O⟦X⟧ (Localization.Away (PowerSeries.C ϖ)))
          (TauCeti.Iwasawa.charIdeal O⟦X⟧ P.globalZetaQuotient)) :
    (TauCeti.Iwasawa.charPoly O X_inf).coeff 0 ≠ 0 := by
  have hL : P.pAdicLSeries ≠ 0 := by
    intro h0
    apply hL0
    rw [h0, map_zero]
  obtain ⟨_, m, q, hmq⟩ :=
    rubinKato_charPoly_dvd_zetaImage P hι_glob hϖ hL hX_str hEuler
  have hconst := congrArg PowerSeries.constantCoeff hmq
  rw [map_mul, map_mul, PowerSeries.constantCoeff_C, Polynomial.constantCoeff_coe] at hconst
  have hlhs : ϖ ^ m * PowerSeries.constantCoeff P.pAdicLSeries ≠ 0 :=
    mul_ne_zero (pow_ne_zero m hϖ.ne_zero) hL0
  rw [hconst] at hlhs
  exact left_ne_zero_of_mul hlhs

end CompleteDVR

end RubinKatoCancellation

/-! ### 4. Concrete Unconditional Non-Vacuity Witnesses & Sharpness in `ℤ_[p]⟦X⟧` -/

section ConcreteWitnesses

/-- Commutative-ring boundary morphism `A →ₗ[A] (A ⧸ (a)) × (A ⧸ (b))` for concrete Poitou–Tate
witnesses (`prop:cpr-nontrivial-witness`). -/
@[expose] def modelBoundaryMap {A : Type*} [CommRing A] (a b : A) :
    A →ₗ[A] (A ⧸ Ideal.span {a}) × (A ⧸ Ideal.span {b}) :=
  (LinearMap.inl A (A ⧸ Ideal.span {a}) (A ⧸ Ideal.span {b})).comp
    (Submodule.mkQ (Ideal.span {a}))

/-- Exactness at `A` for `modelBoundaryMap` (`prop:cpr-nontrivial-witness`). -/
theorem colemanPerrinRiou_exact_lsmul_modelBoundaryMap {A : Type*} [CommRing A] (a b : A) :
    Function.Exact (LinearMap.lsmul A A a) (modelBoundaryMap a b) := by
  intro y
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have hy : (Submodule.Quotient.mk y : A ⧸ Ideal.span {a}) = 0 :=
      congrArg Prod.fst h0
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp ((Submodule.Quotient.mk_eq_zero _).mp hy)
    refine ⟨r, ?_⟩
    rw [LinearMap.lsmul_apply, smul_eq_mul, mul_comm]
    exact hr
  · rintro ⟨r, rfl⟩
    change (Submodule.Quotient.mk (a * r), (0 : A ⧸ Ideal.span {b})) = (0, 0)
    refine Prod.ext ?_ rfl
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)

/-- Exactness at `(A ⧸ (a)) × (A ⧸ (b))` for `modelBoundaryMap` (`prop:cpr-nontrivial-witness`). -/
theorem colemanPerrinRiou_exact_modelBoundaryMap_snd {A : Type*} [CommRing A] (a b : A) :
    Function.Exact (modelBoundaryMap a b)
      (LinearMap.snd A (A ⧸ Ideal.span {a}) (A ⧸ Ideal.span {b})) := by
  rintro ⟨q₁, q₂⟩
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    have hq₂ : q₂ = 0 := h0
    rw [hq₂]
    exact ⟨y, rfl⟩
  · rintro ⟨y, h⟩
    rw [← h]
    rfl

private theorem X_sub_C_pow_ne_zero (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (X - C ((p : ℤ_[p]) ^ k) : ℤ_[p]⟦X⟧) ≠ 0 := by
  intro h0
  have h1 := congrArg (PowerSeries.coeff 1) h0
  rw [map_sub, PowerSeries.coeff_X, ite_eq_left rfl, PowerSeries.coeff_C,
    ite_eq_right one_ne_zero, sub_zero, map_zero] at h1
  exact one_ne_zero h1

private theorem quotient_X_sub_C_p_pow_nontrivial (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ k)}) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [ne_eq, Ideal.span_singleton_eq_top, PowerSeries.isUnit_iff_constantCoeff]
  simp only [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub]
  intro hu
  have hu_pos : IsUnit ((p : ℤ_[p]) ^ k) := by
    have hneg := hu.neg
    rwa [neg_neg] at hneg
  have hp : IsUnit (p : ℤ_[p]) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ'] at hu_pos
    exact isUnit_of_mul_isUnit_left hu_pos
  exact (PadicInt.irreducible_p (p := p)).not_isUnit hp

/-- **Producer 1 (`prop:cpr-nontrivial-witness`): `ColemanReciprocityBridge` in `ℤ_[p]⟦X⟧` with
non-trivial global zeta index and non-trivial local singular cokernel.**
Here `H1_glob = ℤ_[p]⟦X⟧`, `H1_loc_sing = ℤ_[p]⟦X⟧`, `colMap = id`, `locSing` is multiplication by
`X - p`, and `zetaElem = X - p^2`, so `pAdicLSeries = (X - p)(X - p^2)`. -/
@[expose] noncomputable def padicNontrivialBridge (p : ℕ) [Fact p.Prime] :
    ColemanReciprocityBridge ℤ_[p] (p : ℤ_[p]) ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ :=
  ColemanReciprocityBridge.ofSurjective
    (LinearMap.lsmul ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (X - C (p : ℤ_[p])))
    LinearMap.id
    Function.injective_id
    Function.surjective_id
    (X - C ((p : ℤ_[p]) ^ 2))

/-- **Producer 1 (`prop:cpr-nontrivial-witness`): Explicit 4-term `PoitouTateSelmerSequence` in
`ℤ_[p]⟦X⟧` with non-trivial `Q_glob`, non-trivial `Im_∂`, and non-trivial `X_str`.** -/
@[expose] noncomputable def padicNontrivialSelmerSequence (p : ℕ) [Fact p.Prime] :
    PoitouTateSelmerSequence ℤ_[p] (p : ℤ_[p]) ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧
      ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)}))
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)}) where
  toColemanReciprocityBridge := padicNontrivialBridge p
  ptBoundary := modelBoundaryMap (X - C (p : ℤ_[p])) (X - C ((p : ℤ_[p]) ^ 2))
  strictProj :=
    LinearMap.snd ℤ_[p]⟦X⟧
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])})
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)})
  exact_locSing_ptBoundary :=
    colemanPerrinRiou_exact_lsmul_modelBoundaryMap (X - C (p : ℤ_[p])) (X - C ((p : ℤ_[p]) ^ 2))
  exact_ptBoundary_strictProj :=
    colemanPerrinRiou_exact_modelBoundaryMap_snd (X - C (p : ℤ_[p])) (X - C ((p : ℤ_[p]) ^ 2))
  strictProj_surjective := LinearMap.snd_surjective

/-- **Unconditional Verification of Producer 1 (`prop:cpr-nontrivial-witness`).**
In `padicNontrivialSelmerSequence p`, the global quotient `Q_glob = Λ / (X - p^2)`, the boundary
image `Im_∂ ≃ Λ / (X - p)`, and `X_str = Λ / (X - p^2)` are all non-trivial, `X_inf` is
`ℤ_[p]⟦X⟧`-torsion, and `charIdeal(X_inf)` divides `((X - p)(X - p^2))` in `ℤ_[p]⟦X⟧[1/p]`. -/
theorem colemanPerrinRiou_nontrivial_cancellation (p : ℕ) [Fact p.Prime] :
    let P := padicNontrivialSelmerSequence p
    let ι := algebraMap ℤ_[p]⟦X⟧ (Localization.Away (PowerSeries.C (p : ℤ_[p])))
    Nontrivial P.globalZetaQuotient ∧
      Nontrivial P.boundaryImage ∧
      Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)}) ∧
      Module.IsTorsion ℤ_[p]⟦X⟧
        ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}) ×
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)})) ∧
      (Ideal.map ι
          (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧
            ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}) ×
              (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)}))) ∣
        Ideal.span {ι ((X - C (p : ℤ_[p])) * (X - C ((p : ℤ_[p]) ^ 2)))}) := by
  intro P ι
  have hnt₂ : Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)}) :=
    quotient_X_sub_C_p_pow_nontrivial p (by omega : 1 ≤ 2)
  have hnt₁ : Nontrivial (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}) := by
    simpa [pow_one] using quotient_X_sub_C_p_pow_nontrivial p (le_refl 1)
  have hnt_im : Nontrivial P.boundaryImage := by
    obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])})
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    refine ⟨⟨P.ptBoundary y₁, ⟨y₁, rfl⟩⟩, ⟨P.ptBoundary y₂, ⟨y₂, rfl⟩⟩, ?_⟩
    intro heq
    apply hne
    have hval : P.ptBoundary y₁ = P.ptBoundary y₂ := congrArg Subtype.val heq
    exact congrArg Prod.fst hval
  have hf₁ : (X - C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 := by
    simpa [pow_one] using X_sub_C_pow_ne_zero p 1
  have hf₂ : (X - C ((p : ℤ_[p]) ^ 2) : ℤ_[p]⟦X⟧) ≠ 0 :=
    X_sub_C_pow_ne_zero p 2
  have hL_eq : P.pAdicLSeries = (X - C (p : ℤ_[p])) * (X - C ((p : ℤ_[p]) ^ 2)) := by
    change (X - C (p : ℤ_[p])) * (X - C ((p : ℤ_[p]) ^ 2)) =
      (X - C (p : ℤ_[p])) * (X - C ((p : ℤ_[p]) ^ 2))
    rfl
  have hL_ne : P.pAdicLSeries ≠ 0 := by
    rw [hL_eq]
    exact mul_ne_zero hf₁ hf₂
  have hX_str_tors : Module.IsTorsion ℤ_[p]⟦X⟧
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C ((p : ℤ_[p]) ^ 2)}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hf₂)
  obtain ⟨_, _, hX_inf_tors, hdvd⟩ :=
    rubinKato_cotorsion_and_charIdeal_dvd P
      (ι_glob := LinearMap.id) Function.injective_id
      (PadicInt.irreducible_p (p := p)) hL_ne hX_str_tors dvd_rfl
  rw [hL_eq] at hdvd
  exact ⟨hnt₂, hnt_im, hnt₂, hX_inf_tors, hdvd⟩

/-- **Producer 2 (`prop:cpr-positive-mu-witness`): `ColemanReciprocityBridge` in `ℤ_[p]⟦X⟧` whose
regulator `colMap` is multiplication by `p`, giving positive vertical `μ`-invariant cokernel
`ℤ_[p]⟦X⟧ ⧸ (p)` (`μ = 1 > 0`) that vanishes upon inverting `p`.** -/
@[expose] noncomputable def padicPositiveMuBridge (p : ℕ) [Fact p.Prime] :
    ColemanReciprocityBridge ℤ_[p] (p : ℤ_[p]) ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ where
  locSing := LinearMap.lsmul ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ X
  colMap := LinearMap.lsmul ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (C (p : ℤ_[p]))
  colMap_injective := by
    intro f g hfg
    have hp_ne : (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
      (map_ne_zero_iff _ PowerSeries.C_injective).mpr (PadicInt.irreducible_p (p := p)).ne_zero
    exact mul_left_cancel₀ hp_ne hfg
  cokerExp := 1
  pow_uniformizer_mem_range := by
    refine ⟨1, ?_⟩
    change C (p : ℤ_[p]) * 1 = C ((p : ℤ_[p]) ^ 1)
    rw [mul_one, pow_one]
  zetaElem := X - C (p : ℤ_[p])

/-- **Producer 2 (`prop:cpr-positive-mu-witness`): `PoitouTateSelmerSequence` attached to
`padicPositiveMuBridge p`.** -/
@[expose] noncomputable def padicPositiveMuSelmerSequence (p : ℕ) [Fact p.Prime] :
    PoitouTateSelmerSequence ℤ_[p] (p : ℤ_[p]) ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧
      ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}))
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}) where
  toColemanReciprocityBridge := padicPositiveMuBridge p
  ptBoundary := modelBoundaryMap (X : ℤ_[p]⟦X⟧) (X - C (p : ℤ_[p]))
  strictProj :=
    LinearMap.snd ℤ_[p]⟦X⟧
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)})
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])})
  exact_locSing_ptBoundary :=
    colemanPerrinRiou_exact_lsmul_modelBoundaryMap (X : ℤ_[p]⟦X⟧) (X - C (p : ℤ_[p]))
  exact_ptBoundary_strictProj :=
    colemanPerrinRiou_exact_modelBoundaryMap_snd (X : ℤ_[p]⟦X⟧) (X - C (p : ℤ_[p]))
  strictProj_surjective := LinearMap.snd_surjective

/-- **Unconditional Verification of Producer 2 (`prop:cpr-positive-mu-witness`).**
In `padicPositiveMuSelmerSequence p`, the regulator cokernel `ℤ_[p]⟦X⟧ ⧸ range(colMap)` has
strictly positive `μ`-invariant `μ = 1` (hence is NOT pseudo-null integrally over `ℤ_[p]⟦X⟧`), yet
its characteristic ideal becomes `⊤` in `ℤ_[p]⟦X⟧[1/p]`, and Rubin–Kato cancellation still holds. -/
private theorem colemanPerrinRiou_positive_mu_cokernel_witness (p : ℕ) [Fact p.Prime] :
    let P := padicPositiveMuSelmerSequence p
    let ι := algebraMap ℤ_[p]⟦X⟧ (Localization.Away (PowerSeries.C (p : ℤ_[p])))
    TauCeti.Iwasawa.muInvariant ℤ_[p] P.regulatorCokernel = 1 ∧
      ¬ TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ P.regulatorCokernel ∧
      Ideal.map ι (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧ P.regulatorCokernel) = ⊤ ∧
      Module.IsTorsion ℤ_[p]⟦X⟧
        ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
          (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])})) ∧
      (Ideal.map ι
          (TauCeti.Iwasawa.charIdeal ℤ_[p]⟦X⟧
            ((ℤ_[p]⟦X⟧ ⧸ Ideal.span {(X : ℤ_[p]⟦X⟧)}) ×
              (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}))) ∣
        Ideal.span {ι P.pAdicLSeries}) := by
  intro P ι
  have hrange_eq : LinearMap.range P.colMap = Ideal.span {C (p : ℤ_[p])} := by
    ext f
    rw [LinearMap.mem_range, Ideal.mem_span_singleton']
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
    · change g * C (p : ℤ_[p]) = f
      rw [mul_comm]
      exact hg
    · change C (p : ℤ_[p]) * g = f
      rw [mul_comm]
      exact hg
  have heq_quot := Submodule.quotEquivOfEq _ _ hrange_eq
  have hmu : TauCeti.Iwasawa.muInvariant ℤ_[p] P.regulatorCokernel = 1 := by
    rw [heq_quot.muInvariant_eq]
    have h1 := TauCeti.Iwasawa.muInvariant_quotient_span_C_pow (PadicInt.irreducible_p (p := p)) 1
    rwa [pow_one] at h1
  have hnot_pn : ¬ TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ P.regulatorCokernel := by
    intro hpn
    have hpn' : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {C (p : ℤ_[p])}) :=
      hpn.of_surjective heq_quot.toLinearMap heq_quot.surjective
    have hlt := (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mp hpn'
      ⟨_, PadicInt.isPrime_span_C_p⟩ le_rfl
    exact hlt.ne' PadicInt.height_span_C_p
  have haway_top :=
    (colemanPerrinRiou_regulatorCokernel_charIdeal_away_eq_top
      P.toColemanReciprocityBridge (PadicInt.irreducible_p (p := p))).2
  have hp_ne : (C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 :=
    (map_ne_zero_iff _ PowerSeries.C_injective).mpr (PadicInt.irreducible_p (p := p)).ne_zero
  have hX_ne : (X : ℤ_[p]⟦X⟧) ≠ 0 := PowerSeries.X_ne_zero
  have hf_ne : (X - C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) ≠ 0 := by
    simpa [pow_one] using X_sub_C_pow_ne_zero p 1
  have hL_ne : P.pAdicLSeries ≠ 0 := by
    change C (p : ℤ_[p]) * (X * (X - C (p : ℤ_[p]))) ≠ 0
    exact mul_ne_zero hp_ne (mul_ne_zero hX_ne hf_ne)
  have hX_str_tors : Module.IsTorsion ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {X - C (p : ℤ_[p])}) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
      (mem_nonZeroDivisors_of_ne_zero hf_ne)
  obtain ⟨_, _, hX_inf_tors, hdvd⟩ :=
    rubinKato_cotorsion_and_charIdeal_dvd P
      (ι_glob := LinearMap.id) Function.injective_id
      (PadicInt.irreducible_p (p := p)) hL_ne hX_str_tors dvd_rfl
  exact ⟨hmu, hnot_pn, haway_top, hX_inf_tors, hdvd⟩

/-- **Sharpness Degeneracy (`prop:cpr-zero-zeta-sharpness`): `ColemanReciprocityBridge` with
`zetaElem = 0` (`locSing = 0`, `pAdicLSeries = 0`).** -/
@[expose] noncomputable def padicZeroZetaBridge (p : ℕ) [Fact p.Prime] :
    ColemanReciprocityBridge ℤ_[p] (p : ℤ_[p]) ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ :=
  ColemanReciprocityBridge.ofSurjective
    0
    LinearMap.id
    Function.injective_id
    Function.surjective_id
    0

/-- **Sharpness Degeneracy (`prop:cpr-zero-zeta-sharpness`): Explicit 4-term Poitou–Tate sequence
when `zetaElem = 0`, `locSing = 0`, `X_inf = ℤ_[p]⟦X⟧`, and `X_str = PUnit`.** -/
@[expose] noncomputable def padicZeroZetaSelmerSequence (p : ℕ) [Fact p.Prime] :
    PoitouTateSelmerSequence ℤ_[p] (p : ℤ_[p]) ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ PUnit where
  toColemanReciprocityBridge := padicZeroZetaBridge p
  ptBoundary := LinearMap.id
  strictProj := 0
  exact_locSing_ptBoundary := by
    intro y
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have hy : y = 0 := h0
      rw [hy]
      exact ⟨0, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  exact_ptBoundary_strictProj := by
    intro y
    exact ⟨fun _ ↦ ⟨y, rfl⟩, fun _ ↦ rfl⟩
  strictProj_surjective := by
    intro u
    cases u
    exact ⟨0, rfl⟩

/-- **Sharpness of Rohrlich Nonvanishing (`prop:cpr-zero-zeta-sharpness`).**
When `pAdicLSeries = 0` (`padicZeroZetaSelmerSequence p`), even though `X_str = PUnit` is finitely
generated and `ℤ_[p]⟦X⟧`-torsion and `H1_glob = ℤ_[p]⟦X⟧` is free of rank one, the dual relaxed
Selmer module `X_inf = ℤ_[p]⟦X⟧` is NOT `ℤ_[p]⟦X⟧`-torsion
(`¬ Module.IsTorsion ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧`), showing that Rohrlich's nonvanishing input
`pAdicLSeries ≠ 0` is strictly indispensable for Kato's cotorsion theorem. -/
theorem colemanPerrinRiou_zero_zetaImage_not_isTorsion (p : ℕ) [Fact p.Prime] :
    (padicZeroZetaSelmerSequence p).pAdicLSeries = 0 ∧
      Module.IsTorsion ℤ_[p]⟦X⟧ PUnit ∧
      ¬ Module.IsTorsion ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ := by
  refine ⟨rfl, TauCeti.Iwasawa.IsPseudoNull.of_subsingleton.isTorsion, ?_⟩
  intro htors
  obtain ⟨a, ha⟩ := @htors (1 : ℤ_[p]⟦X⟧)
  rw [Submonoid.smul_def, smul_eq_mul, mul_one] at ha
  exact nonZeroDivisors.ne_zero a.2 ha

end ConcreteWitnesses

end PaperLib.NumberTheory.Iwasawa.KatoSelmer
