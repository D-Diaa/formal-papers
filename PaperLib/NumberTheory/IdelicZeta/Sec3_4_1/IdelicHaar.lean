/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.AdelicSchwartz
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.ArchimedeanZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.FiniteHeckeL
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.LocalZeta
public import PaperLib.NumberTheory.IdelicZeta.Sec3_4_1.QuasiCharacter
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Bases
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Idelic Multiplicative Haar Measure and Tate's Global Zeta Factorization

For a number field `K` and a finite set `S` of finite places of `K`, this module constructs the
canonical multiplicative Haar measure `sIdelesMulHaar S` on the finite-product group
`SIdelesGroup K S = K_∞ˣ × ∏_{v ∈ S} K_vˣ`, the canonical global multiplicative Haar measure
`ideleMulHaar K` on the idele group `IdeleGroup (𝓞 K) K`, and factorizable Schwartz–Bruhat test
functions `FactorizableSchwartz K` on the adele ring `AdeleRing (𝓞 K) K`.

On each open subgroup `sIdeles K S`, `ideleMulHaar K` restricts to the product of
`sIdelesMulHaar S` with the normalized Haar probability measure on the compact outside-`S` unit
group `∏_{v ∉ S} 𝒪_vˣ`. For any `f : FactorizableSchwartz K` and Hecke character `c` with
`1 < c.shift`, the direct idele-group zeta integral `ideleGroupZetaIntegral f c` (aliased as
`globalIdelicZeta` for backward compatibility) converges absolutely and factors both as
`sIdelicZeta S ... * partialHeckeL χ S s` and as the unrestricted Euler product
`archimedeanZeta f.infPart c * ∏' v, localTateZetaAt v (f.finPart v) (c_v)`.

This direct Bochner integral over `IdeleGroup (𝓞 K) K` against the Euler-product-normalized Haar
measure `ideleMulHaar K` is distinct from the canonical split-integral meromorphic continuation
`NumberField.IdelicZeta.globalIdelicZeta` on `IdeleClassGroup (𝓞 K) K` (defined on all of `Ω(C_K)`
for general `AdelicSchwartz K` test functions and an arbitrary finite Haar measure `μ₁` on `C_K¹`).
On standard-finite test functions (in particular `FactorizableSchwartz.standardGaussian K`), we
prove exact pointwise agreement with `NumberField.IdelicZeta.AdelicSchwartz.gaussian K`.

## Main declarations

* `sIdelesMeasurableSpace`, `borelSpace_sIdelesMeasurableSpace`, `sIdelesMulHaar`,
  `isHaarMeasure_sIdelesMulHaar`, `sIdelicZeta`, `factorizableSFunc`,
  `integrable_factorizableSFunc_mul_sComponent`, `sIdelicZeta_factorizable`, `sIdelicZeta_empty`
* `FactorizableSchwartz`, `FactorizableSchwartz.IsCompactOpenIndicator`,
  `FactorizableSchwartz.toFun`, `FactorizableSchwartz.finite_mulSupport_finPart`,
  `FactorizableSchwartz.supportFinset`, `FactorizableSchwartz.toFun_of_mem_sIdeles`,
  `FactorizableSchwartz.standardGaussian`, `differentiableOn_sIdelicZeta_factorizable`
* `secondCountableTopology_ideleGroup`, `ideleMulHaar`, `isHaarMeasure_ideleMulHaar`,
  `integrableOn_sIdeles_iff`, `setIntegral_sIdeles_eq_sIdelicZeta`
* `ideleGroupZetaIntegral`, `globalIdelicZeta`, `integrable_globalIdelicZeta`,
  `multipliable_localTateZetaAt`, `globalIdelicZeta_eq_sIdelicZeta_mul_partialHeckeL`,
  `globalIdelicZeta_eq_archimedeanZeta_mul_tprod` (in `TauCeti.GlobalNumberFields`)
* `factorizableSchwartz_apply_eq_ofBasis_of_supportFinset_empty`,
  `standardGaussian_apply_eq_adelicSchwartz_gaussian`,
  `ideleGroupZetaIntegral_standardGaussian_eq_integral_adelicSchwartz_gaussian`
  (in `NumberField.IdelicZeta`)
-/

public section
noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory NumberField Set
  Topology ValuativeRel
open scoped ENNReal NNReal NumberField RestrictedProduct

attribute [local instance] Classical.propDecidable

namespace TauCeti.GlobalNumberFields

open PaperLib.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Local topological and measure-theoretic helpers -/

private theorem secondCountableTopology_infiniteAdeleUnits :
    SecondCountableTopology (NumberField.InfiniteAdeleRing K)ˣ :=
  (isOpenEmbedding_infiniteUnitsToMixed K).isEmbedding.secondCountableTopology

private theorem locallyCompactSpace_infiniteAdeleUnits :
    LocallyCompactSpace (NumberField.InfiniteAdeleRing K)ˣ :=
  (isOpenEmbedding_infiniteUnitsToMixed K).locallyCompactSpace

private theorem countable_heightOneSpectrum : Countable (HeightOneSpectrum (𝓞 K)) := by
  have hfib : ∀ n : ℕ, Countable {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm v.asIdeal = n} :=
    fun n ↦ ((Ring.HasFiniteQuotients.finite_absNorm_eq (S := 𝓞 K) n).preimage
      (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)).countable.to_subtype
  exact Countable.of_equiv (Σ n : ℕ, {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm v.asIdeal = n})
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨Ideal.absNorm v.asIdeal, ⟨v, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }

private theorem mem_sIdeles_self_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {x : NumberField.IdeleGroup (𝓞 K) K} :
    x ∈ sIdeles K S ↔
      ∀ v ∉ S, Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
  rw [mem_sIdeles_iff]
  refine forall_congr' fun v ↦ imp_congr_left (not_congr <| eq_iff_iff.mp <| congrArg (· ∈ S) ?_)
  ext a
  change algebraMap (𝓞 K) (𝓞 K) a ∈ v.asIdeal ↔ a ∈ v.asIdeal
  have hmap : algebraMap (𝓞 K) (𝓞 K) a = a := Subtype.ext (by simp)
  rw [hmap]

private theorem mem_unitFiltration_zero_iff_valued_eq_one {v : HeightOneSpectrum (𝓞 K)}
    {u : (v.adicCompletion K)ˣ} :
    u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 ↔
      Valued.v (u : v.adicCompletion K) = 1 := by
  rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  simpa using (Valuation.map_sub Valued.v _ _).trans (max_le h.le (Valuation.map_one _).le)

private theorem isOpen_sIdeles (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsOpen (sIdeles K S : Set (NumberField.IdeleGroup (𝓞 K) K)) := by
  have hpre : (sIdeles K S : Set (NumberField.IdeleGroup (𝓞 K) K)) =
      IdeleGroup.toFiniteIdele (𝓞 K) K ⁻¹'
        (FiniteAdeleRing.sIntegralUnits (𝓞 K) K S : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_preimage, mem_sIdeles_self_iff,
      FiniteAdeleRing.mem_sIntegralUnits_iff, IdeleGroup.coe_toFiniteIdele,
      HeightOneSpectrum.coe_ideleFiniteCoord]
  rw [hpre]
  have hcont : Continuous (IdeleGroup.toFiniteIdele (𝓞 K) K) :=
    (continuous_snd.comp Homeomorph.prodUnits.continuous).congr fun x ↦
      Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x).symm
  exact (TauCeti.isOpen_sIntegralUnits (𝓞 K) K S).preimage hcont

/-! ### 2. Canonical Haar measure on `SIdelesGroup K S` and `sIdelicZeta` -/

/-- The product Borel measurable space on `SIdelesGroup K S = K_∞ˣ × ∏_{v ∈ S} K_vˣ`. -/
@[instance_reducible]
def sIdelesMeasurableSpace (S : Finset (HeightOneSpectrum (𝓞 K))) :
    MeasurableSpace (SIdelesGroup K S) :=
  @Prod.instMeasurableSpace _ _ (borel _) (@MeasurableSpace.pi S _ fun _ ↦ borel _)

/-- The measurable space `sIdelesMeasurableSpace S` coincides with the Borel σ-algebra on
`SIdelesGroup K S`. -/
theorem borelSpace_sIdelesMeasurableSpace (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @BorelSpace (SIdelesGroup K S) _ (sIdelesMeasurableSpace S) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    secondCountableTopology_infiniteAdeleUnits
  let _ : ∀ v : S, MeasurableSpace (v.1.adicCompletion K)ˣ := fun _ ↦ borel _
  have _ : ∀ v : S, BorelSpace (v.1.adicCompletion K)ˣ := fun _ ↦ ⟨rfl⟩
  have _ : BorelSpace (∀ v : S, (v.1.adicCompletion K)ˣ) := Pi.borelSpace
  exact Prod.borelSpace

/-- The canonical multiplicative Haar measure on `SIdelesGroup K S`, given by the product of
`infiniteMulHaar K` and the normalized local multiplicative Haar measures `localMulHaarAt v`
for `v ∈ S`. -/
def sIdelesMulHaar (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @MeasureTheory.Measure (SIdelesGroup K S) (sIdelesMeasurableSpace S) :=
  @MeasureTheory.Measure.prod _ _ (borel _) (@MeasurableSpace.pi S _ fun _ ↦ borel _)
    (infiniteMulHaar K)
    (@MeasureTheory.Measure.pi S (fun v ↦ (v.1.adicCompletion K)ˣ) _
      (fun _ ↦ borel _) (fun v ↦ localMulHaarAt v.1))

private theorem sigmaFinite_infiniteMulHaar :
    @MeasureTheory.SigmaFinite _ (borel _) (infiniteMulHaar K) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have _ := secondCountableTopology_infiniteAdeleUnits (K := K)
  have _ := locallyCompactSpace_infiniteAdeleUnits (K := K)
  have _ := isHaarMeasure_infiniteMulHaar K
  exact Measure.IsHaarMeasure.sigmaFinite (infiniteMulHaar K)

private theorem sigmaFinite_localMulHaarAt (v : HeightOneSpectrum (𝓞 K)) :
    @MeasureTheory.SigmaFinite _ (borel _) (localMulHaarAt v) := by
  let _ : MeasurableSpace (v.adicCompletion K)ˣ := borel _
  have _ : BorelSpace (v.adicCompletion K)ˣ := ⟨rfl⟩
  exact TauCeti.instSigmaFiniteLocalMulHaar (v.adicCompletion K)

private theorem isHaarMeasure_localMulHaarAt (v : HeightOneSpectrum (𝓞 K)) :
    @MeasureTheory.Measure.IsHaarMeasure (v.adicCompletion K)ˣ _ _ (borel _)
      (localMulHaarAt v) := by
  let _ : MeasurableSpace (v.adicCompletion K)ˣ := borel _
  have _ : BorelSpace (v.adicCompletion K)ˣ := ⟨rfl⟩
  exact TauCeti.instIsHaarMeasureLocalMulHaar (v.adicCompletion K)

/-- `sIdelesMulHaar S` is a multiplicative Haar measure on `SIdelesGroup K S`. -/
theorem isHaarMeasure_sIdelesMulHaar (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @MeasureTheory.Measure.IsHaarMeasure (SIdelesGroup K S) _ _
      (sIdelesMeasurableSpace S) (sIdelesMulHaar S) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    secondCountableTopology_infiniteAdeleUnits
  have _ : Measure.IsHaarMeasure (infiniteMulHaar K) := isHaarMeasure_infiniteMulHaar K
  let _ : ∀ v : S, MeasurableSpace (v.1.adicCompletion K)ˣ := fun _ ↦ borel _
  have _ : ∀ v : S, BorelSpace (v.1.adicCompletion K)ˣ := fun _ ↦ ⟨rfl⟩
  have _ : ∀ v : S, SigmaFinite (localMulHaarAt v.1) := fun v ↦ sigmaFinite_localMulHaarAt v.1
  have _ : ∀ v : S, Measure.IsHaarMeasure (localMulHaarAt v.1) :=
    fun v ↦ isHaarMeasure_localMulHaarAt v.1
  have _ : BorelSpace (∀ v : S, (v.1.adicCompletion K)ˣ) := Pi.borelSpace
  have _ : Measure.IsHaarMeasure (Measure.pi fun v : S ↦ localMulHaarAt v.1) :=
    Measure.pi.isHaarMeasure _
  exact Measure.prod.instIsHaarMeasure (infiniteMulHaar K)
    (Measure.pi fun v : S ↦ localMulHaarAt v.1)

/-- The `S`-idelic zeta integral of a test function `fS` and a continuous quasicharacter `ψ` on
`SIdelesGroup K S` with respect to `sIdelesMulHaar S`. -/
def sIdelicZeta (S : Finset (HeightOneSpectrum (𝓞 K)))
    (fS : SIdelesGroup K S → ℂ) (ψ : SIdelesGroup K S →ₜ* ℂˣ) : ℂ :=
  @MeasureTheory.integral _ _ _ _ (sIdelesMeasurableSpace S) (sIdelesMulHaar S)
    fun g ↦ fS g * (ψ g : ℂ)

/-- The factorizable test function on `SIdelesGroup K S` formed from an archimedean Schwartz
function `f_inf` and a family `f_fin` of local test functions at the finite places. -/
def factorizableSFunc (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    (f_fin : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    (g : SIdelesGroup K S) : ℂ :=
  f_inf (infiniteUnitsToMixed K g.1) * ∏ v : S, f_fin v.1 (g.2 v : v.1.adicCompletion K)

private theorem factorizableSFunc_mul_sComponent_eq (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    (f_fin : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    (c : HeckeCharacter K) (g : SIdelesGroup K S) :
    factorizableSFunc S f_inf f_fin g * (c.sComponent S g : ℂ) =
      (f_inf (infiniteUnitsToMixed K g.1) * (c.infinitePart g.1 : ℂ)) *
        ∏ v : S, (f_fin v.1 (g.2 v : v.1.adicCompletion K) *
          (c.finiteComponent v.1 (g.2 v) : ℂ)) := by
  simp only [factorizableSFunc, c.sComponent_apply S g, Units.val_mul, Units.coe_prod,
    ← c.infinitePart_apply g.1, Finset.prod_mul_distrib]
  ring

private theorem integral_sIdelesMulHaar_factorizable {𝕜 : Type*} [RCLike 𝕜]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hInf : (NumberField.InfiniteAdeleRing K)ˣ → 𝕜)
    (hFin : ∀ v : S, (v.1.adicCompletion K)ˣ → 𝕜) :
    @MeasureTheory.integral _ _ _ _ (sIdelesMeasurableSpace S) (sIdelesMulHaar S)
        (fun g ↦ hInf g.1 * ∏ v : S, hFin v (g.2 v)) =
      (@MeasureTheory.integral _ _ _ _ (borel _) (infiniteMulHaar K) hInf) *
        ∏ v : S, @MeasureTheory.integral _ _ _ _ (borel _) (localMulHaarAt v.1) (hFin v) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : SigmaFinite (infiniteMulHaar K) := sigmaFinite_infiniteMulHaar
  let _ : ∀ v : S, MeasurableSpace (v.1.adicCompletion K)ˣ := fun _ ↦ borel _
  have _ : ∀ v : S, SigmaFinite (localMulHaarAt v.1) := fun v ↦ sigmaFinite_localMulHaarAt v.1
  exact (integral_prod_mul (μ := infiniteMulHaar K)
    (ν := Measure.pi fun v : S ↦ localMulHaarAt v.1) hInf
    (fun gFin ↦ ∏ v : S, hFin v (gFin v))).trans <| by
      rw [integral_fintype_prod_eq_prod hFin]

/-- For `f_fin v ∈ C_c^∞(K_v)` for `v ∈ S` and a Hecke character `c` with `0 < c.shift`, the
factorizable `S`-idelic zeta integrand is integrable with respect to `sIdelesMulHaar S`. -/
theorem integrable_factorizableSFunc_mul_sComponent (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    (f_fin : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    (hffin : ∀ v ∈ S, f_fin v ∈ TauCeti.localSchwartz (v.adicCompletion K))
    {c : HeckeCharacter K} (hc : 0 < c.shift) :
    @MeasureTheory.Integrable _ _ _ _ (sIdelesMeasurableSpace S)
      (fun g ↦ factorizableSFunc S f_inf f_fin g * (c.sComponent S g : ℂ))
      (sIdelesMulHaar S) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : SigmaFinite (infiniteMulHaar K) := sigmaFinite_infiniteMulHaar
  let _ : ∀ v : S, MeasurableSpace (v.1.adicCompletion K)ˣ := fun _ ↦ borel _
  have _ : ∀ v : S, SigmaFinite (localMulHaarAt v.1) := fun v ↦ sigmaFinite_localMulHaarAt v.1
  have hinf := integrable_archimedeanZeta f_inf hc
  have hfin : Integrable
      (fun gFin : ∀ v : S, (v.1.adicCompletion K)ˣ ↦
        ∏ v : S, (f_fin v.1 (gFin v : v.1.adicCompletion K) *
          (c.finiteComponent v.1 (gFin v) : ℂ)))
      (Measure.pi fun v : S ↦ localMulHaarAt v.1) :=
    Integrable.fintype_prod_dep fun v ↦ integrable_localTateZetaAt c (hffin v.1 v.2) hc
  refine (hinf.mul_prod hfin).congr (Filter.Eventually.of_forall fun g ↦ ?_)
  exact (factorizableSFunc_mul_sComponent_eq S f_inf f_fin c g).symm

/-- **Finite-product Fubini factorization of `sIdelicZeta`**: for a factorizable test function and
a Hecke character `c` with `0 < c.shift`, the `S`-idelic zeta integral factors as the archimedean
zeta integral times the product of the local Tate zeta integrals at `v ∈ S`. -/
theorem sIdelicZeta_factorizable (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    (f_fin : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    (hffin : ∀ v ∈ S, f_fin v ∈ TauCeti.localSchwartz (v.adicCompletion K))
    {c : HeckeCharacter K} (hc : 0 < c.shift) :
    sIdelicZeta S (factorizableSFunc S f_inf f_fin) (c.sComponent S) =
      archimedeanZeta f_inf c *
        ∏ v ∈ S, localTateZetaAt v (f_fin v) (c.finiteComponent v) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : SigmaFinite (infiniteMulHaar K) := sigmaFinite_infiniteMulHaar
  let _ : ∀ v : S, MeasurableSpace (v.1.adicCompletion K)ˣ := fun _ ↦ borel _
  have _ : ∀ v : S, SigmaFinite (localMulHaarAt v.1) := fun v ↦ sigmaFinite_localMulHaarAt v.1
  have hint := integrable_factorizableSFunc_mul_sComponent S f_inf f_fin hffin hc
  change ∫ g : SIdelesGroup K S, factorizableSFunc S f_inf f_fin g * (c.sComponent S g : ℂ)
      ∂((infiniteMulHaar K).prod (Measure.pi fun v : S ↦ localMulHaarAt v.1)) = _
  rw [integral_prod _ hint]
  simp_rw [factorizableSFunc_mul_sComponent_eq S f_inf f_fin c, integral_const_mul,
    integral_fintype_prod_eq_prod
      (fun (v : S) (gv : (v.1.adicCompletion K)ˣ) ↦
        f_fin v.1 (gv : v.1.adicCompletion K) * (c.finiteComponent v.1 gv : ℂ)),
    integral_mul_const, ← archimedeanZeta_def f_inf c,
    ← Finset.prod_coe_sort S fun v ↦ localTateZetaAt v (f_fin v) (c.finiteComponent v)]
  rfl

/-- When `S = ∅`, the factorizable `S`-idelic zeta integral reduces to `archimedeanZeta f_inf c`.
-/
theorem sIdelicZeta_empty (f_inf : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ)
    (f_fin : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ)
    {c : HeckeCharacter K} (hc : 0 < c.shift) :
    sIdelicZeta ∅ (factorizableSFunc ∅ f_inf f_fin) (c.sComponent ∅) =
      archimedeanZeta f_inf c := by
  simpa using sIdelicZeta_factorizable ∅ f_inf f_fin
    (fun _ hv ↦ (Finset.notMem_empty _ hv).elim) hc

/-! ### 3. Factorizable Schwartz–Bruhat functions on `AdeleRing (𝓞 K) K` -/

variable (K) in
/-- A **factorizable Schwartz–Bruhat function** on the adele ring `AdeleRing (𝓞 K) K`, consisting
of an archimedean Schwartz function on `mixedSpace K` and locally constant compactly supported
functions on every finite completion `K_v` equal to `1_{𝒪_v}` at almost all finite places. -/
structure FactorizableSchwartz where
  /-- The archimedean Schwartz component on `mixedSpace K`. -/
  infPart : SchwartzMap (NumberField.mixedEmbedding.mixedSpace K) ℂ
  /-- The local test function at each finite place `v`. -/
  finPart : ∀ v : HeightOneSpectrum (𝓞 K), v.adicCompletion K → ℂ
  /-- Each finite local factor belongs to `TauCeti.localSchwartz (v.adicCompletion K)`. -/
  finPart_mem_localSchwartz : ∀ v, finPart v ∈ TauCeti.localSchwartz (v.adicCompletion K)
  /-- At almost every finite place `v`, the local factor is the indicator of `𝒪_v`. -/
  eventually_eq_indicator : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
    finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1

namespace FactorizableSchwartz

/-- A factorizable Schwartz–Bruhat function has **compact-open indicator finite parts** if every
finite local factor is the indicator function of a compact open subset of `K_v`. -/
def IsCompactOpenIndicator (f : FactorizableSchwartz K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    ∃ U : Set (v.adicCompletion K), IsCompact U ∧ IsOpen U ∧ f.finPart v = U.indicator 1

/-- Evaluation of a factorizable Schwartz–Bruhat function on the adele ring `AdeleRing (𝓞 K) K`.
-/
@[expose] def toFun (f : FactorizableSchwartz K) (x : NumberField.AdeleRing (𝓞 K) K) : ℂ :=
  f.infPart (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), f.finPart v (x.2 v)

instance : CoeFun (FactorizableSchwartz K) fun _ ↦ NumberField.AdeleRing (𝓞 K) K → ℂ :=
  ⟨toFun⟩

/-- Evaluation formula for `f : FactorizableSchwartz K` on an adele `x`. -/
@[simp]
theorem apply_eq (f : FactorizableSchwartz K) (x : NumberField.AdeleRing (𝓞 K) K) :
    f x = f.infPart (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), f.finPart v (x.2 v) := rfl

/-- For any adele `x`, only finitely many finite local factors `f.finPart v (x.2 v)` differ
from `1`. -/
theorem finite_mulSupport_finPart (f : FactorizableSchwartz K)
    (x : NumberField.AdeleRing (𝓞 K) K) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦ f.finPart v (x.2 v)).Finite := by
  refine eventually_cofinite.mp ?_
  filter_upwards [f.eventually_eq_indicator, x.2.2] with v hv hx
  have hx' : x.2 v ∈ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := hx
  rw [hv, Set.indicator_of_mem hx', Pi.one_apply]

/-- The finite set of finite places where `f.finPart v` differs from the indicator of `𝒪_v`. -/
def supportFinset (f : FactorizableSchwartz K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (Filter.eventually_cofinite.mp f.eventually_eq_indicator).toFinset

/-- A finite place `v` belongs to `f.supportFinset` iff `f.finPart v ≠ 1_{𝒪_v}`. -/
@[simp]
theorem mem_supportFinset_iff (f : FactorizableSchwartz K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ f.supportFinset ↔
      f.finPart v ≠ (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 :=
  Set.Finite.mem_toFinset _

/-- Outside `f.supportFinset`, the finite local factor `f.finPart v` equals `1_{𝒪_v}`. -/
theorem eq_indicator_of_notMem_supportFinset (f : FactorizableSchwartz K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ f.supportFinset) :
    f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 :=
  not_not.mp ((f.mem_supportFinset_iff v).not.mp hv)

/-- On an `S`-idele `x ∈ sIdeles K S`, if `f.finPart v = 1_{𝒪_v}` for all `v ∉ S`, then
`f (x : AdeleRing (𝓞 K) K)` agrees with `factorizableSFunc S f.infPart f.finPart` applied to
`SIdelesGroup.proj S ⟨x, hx⟩`. -/
theorem toFun_of_mem_sIdeles (f : FactorizableSchwartz K)
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {x : NumberField.IdeleGroup (𝓞 K) K}
    (hx : x ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    f (x : NumberField.AdeleRing (𝓞 K) K) =
      factorizableSFunc S f.infPart f.finPart (SIdelesGroup.proj S ⟨x, hx⟩) := by
  have hsupp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      f.finPart v ((x : AdeleRing (𝓞 K) K).2 v)) ⊆ (S : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    by_contra hvS
    have hval1 : Valued.v ((x : AdeleRing (𝓞 K) K).2 v) = 1 := by
      simpa only [HeightOneSpectrum.coe_ideleFiniteCoord] using
        mem_sIdeles_self_iff.mp hx v (Finset.mem_coe.not.mpr hvS)
    have hint : (x : AdeleRing (𝓞 K) K).2 v ∈
        (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
      rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers]; exact hval1.le
    refine hv ?_
    dsimp only
    rw [hS v (Finset.mem_coe.not.mpr hvS), Set.indicator_of_mem hint, Pi.one_apply]
  rw [apply_eq, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    ← Finset.prod_coe_sort S fun v ↦ f.finPart v ((x : AdeleRing (𝓞 K) K).2 v)]
  simp only [factorizableSFunc, infiniteUnitsToMixed_apply, SIdelesGroup.proj_fst,
    SIdelesGroup.proj_snd, HeightOneSpectrum.coe_ideleFiniteCoord]
  rfl

variable (K) in
/-- The standard global Gaussian Schwartz–Bruhat function on `AdeleRing (𝓞 K) K`, with archimedean
component `archGaussianSchwartz 1` and finite local components `1_{𝒪_v}` at every finite place. -/
def standardGaussian : FactorizableSchwartz K where
  infPart := TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)
  finPart v := (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1
  finPart_mem_localSchwartz v := by
    rw [coe_adicCompletionIntegers_eq_valuationSubring v]
    exact TauCeti.localSchwartz_indicator_isCompact_isOpen
      (IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion K) 1)
      Valuation.isOpen_integer (1 : ℂ)
  eventually_eq_indicator := Filter.Eventually.of_forall fun _ ↦ rfl

/-- The archimedean component of `standardGaussian K` is `archGaussianSchwartz 1`. -/
@[simp]
theorem standardGaussian_infPart :
    (standardGaussian K).infPart =
      TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one) := by
  rfl

/-- Every finite component of `standardGaussian K` is the indicator of `𝒪_v`. -/
@[simp]
theorem standardGaussian_finPart (v : HeightOneSpectrum (𝓞 K)) :
    (standardGaussian K).finPart v =
      (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 := by
  rfl

/-- Every finite local factor of `standardGaussian K` is the indicator of a compact open set. -/
theorem standardGaussian_isCompactOpenIndicator :
    (standardGaussian K).IsCompactOpenIndicator := fun v ↦ by
  refine ⟨(v.adicCompletionIntegers K : Set (v.adicCompletion K)), ?_, ?_, rfl⟩
  · rw [coe_adicCompletionIntegers_eq_valuationSubring v]
    exact IsNonarchimedeanLocalField.isCompact_closedBall (v.adicCompletion K) 1
  · rw [coe_adicCompletionIntegers_eq_valuationSubring v]
    exact Valuation.isOpen_integer

/-- `standardGaussian K` has empty non-standard support finset. -/
@[simp]
theorem standardGaussian_supportFinset : (standardGaussian K).supportFinset = ∅ := by
  ext v
  simp [standardGaussian]

end FactorizableSchwartz

private theorem differentiableOn_finset_prod {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ}
    {U : Set ℂ} (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun s ↦ ∏ i ∈ S, f i s) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a S ha ih =>
    have hprod : (fun s ↦ ∏ i ∈ insert a S, f i s) = fun s ↦ f a s * ∏ i ∈ S, f i s := by
      ext s; exact Finset.prod_insert ha
    rw [hprod]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For any factorizable Schwartz–Bruhat function `f` and Hecke character `χ`, the twisted
`S`-idelic zeta function `s ↦ sIdelicZeta S ... ((χ * normPow K s).sComponent S)` is complex
differentiable on `{s : ℂ | -χ.shift < s.re}`. -/
theorem differentiableOn_sIdelicZeta_factorizable (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : FactorizableSchwartz K) (χ : HeckeCharacter K) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ sIdelicZeta S (factorizableSFunc S f.infPart f.finPart)
        ((χ * HeckeCharacter.normPow K s).sComponent S))
      {s : ℂ | -χ.shift < s.re} := by
  have hprod : DifferentiableOn ℂ
      (fun s : ℂ ↦ archimedeanZeta f.infPart (χ * HeckeCharacter.normPow K s) *
        ∏ v ∈ S, localTateZetaAt v (f.finPart v)
          ((χ * HeckeCharacter.normPow K s).finiteComponent v))
      {s : ℂ | -χ.shift < s.re} :=
    (differentiableOn_archimedeanZeta f.infPart χ).mul <|
      differentiableOn_finset_prod S fun v _ ↦
        differentiableOn_localTateZetaAt χ (f.finPart_mem_localSchwartz v)
  refine hprod.congr fun s hs ↦ ?_
  have hshift : 0 < (χ * HeckeCharacter.normPow K s).shift := by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow]
    linarith [Set.mem_ofPred_eq.mp hs]
  exact sIdelicZeta_factorizable S f.infPart f.finPart
    (fun v _ ↦ f.finPart_mem_localSchwartz v) hshift

/-! ### 4. Topological splitting of `sIdeles K S` and global idele Haar measure -/

variable (K) in
private abbrev OutsideUnits (S : Finset (HeightOneSpectrum (𝓞 K))) : Type _ :=
  ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
    TauCeti.unitFiltration (v.1.adicCompletion K) 0

private def sIdelesEquiv (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ≃ₜ*
      SIdelesGroup K S × OutsideUnits K S := by
  classical
  let toFun : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) →
      SIdelesGroup K S × OutsideUnits K S :=
    fun x ↦ (SIdelesGroup.proj S x, fun v ↦
      ⟨v.1.ideleFiniteCoord x.1, mem_unitFiltration_zero_iff_valued_eq_one.mpr <|
        mem_sIdeles_self_iff.mp x.2 v.1 (Finset.mem_coe.not.mpr v.2)⟩)
  let mkFin (p : SIdelesGroup K S × OutsideUnits K S) :
      FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set (HeightOneSpectrum (𝓞 K))) := by
    let z : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
      fun v ↦ if hv : v ∈ S then p.1.2 ⟨v, hv⟩ else (p.2 ⟨v, hv⟩ : (v.adicCompletion K)ˣ)
    have hz_val : ∀ v ∉ S, Valued.v (z v : v.adicCompletion K) = 1 := fun v hv ↦ by
      simp only [z, dite_eq_right hv]
      exact mem_unitFiltration_zero_iff_valued_eq_one.mp (p.2 ⟨v, hv⟩).2
    have hz_mem : ∀ᶠ v in Filter.cofinite,
        z v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
      filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
      exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mpr
        (hz_val v (Finset.mem_coe.not.mp hv))
    let a : (FiniteAdeleRing (𝓞 K) K)ˣ :=
      (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm (RestrictedProduct.mk z hz_mem)
    refine ⟨a, FiniteAdeleRing.mem_sIntegralUnits_iff.mpr fun v hv ↦ ?_⟩
    rw [FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply]
    exact hz_val v (Finset.mem_coe.not.mp hv)
  have hmkFin_apply (p : SIdelesGroup K S × OutsideUnits K S) (v : HeightOneSpectrum (𝓞 K)) :
      ((mkFin p).1 : FiniteAdeleRing (𝓞 K) K) v =
        if hv : v ∈ S then (p.1.2 ⟨v, hv⟩ : v.adicCompletion K)
        else ((p.2 ⟨v, hv⟩ : (v.adicCompletion K)ˣ) : v.adicCompletion K) := by
    dsimp only [mkFin]
    rw [FiniteAdeleRing.unitsContinuousMulEquiv_symm_apply_apply]
    change (((if hv : v ∈ S then p.1.2 ⟨v, hv⟩ else (p.2 ⟨v, hv⟩ : (v.adicCompletion K)ˣ)) :
        (v.adicCompletion K)ˣ) : v.adicCompletion K) = _
    split_ifs <;> rfl
  let invFun : SIdelesGroup K S × OutsideUnits K S →
      sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) :=
    fun p ↦ ⟨Homeomorph.prodUnits.symm (p.1.1, (mkFin p).1),
      mem_sIdeles_self_iff.mpr fun v hv ↦ by
        rw [HeightOneSpectrum.coe_ideleFiniteCoord]
        exact FiniteAdeleRing.mem_sIntegralUnits_iff.mp (mkFin p).2 v hv⟩
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    apply Subtype.ext
    refine IdeleGroup.ext (fun w ↦ Units.ext ?_) (fun v ↦ Units.ext ?_)
    · simp only [InfinitePlace.coe_ideleInfiniteCoord, invFun, toFun]
      change (((SIdelesGroup.proj S x).1 : InfiniteAdeleRing K) w) = _
      rw [SIdelesGroup.proj_fst]; rfl
    · simp only [HeightOneSpectrum.coe_ideleFiniteCoord, invFun]
      change ((mkFin (toFun x)).1 : FiniteAdeleRing (𝓞 K) K) v = _
      rw [hmkFin_apply]
      split_ifs with hv
      · simp [toFun, HeightOneSpectrum.coe_ideleFiniteCoord]
      · simp [toFun, HeightOneSpectrum.coe_ideleFiniteCoord]
  have hright : Function.RightInverse invFun toFun := fun ⟨g, u⟩ ↦ by
    refine Prod.ext (Prod.ext (Units.ext ?_) (funext fun v ↦ Units.ext ?_))
      (funext fun v ↦ Subtype.ext (Units.ext ?_))
    · simp only [toFun, SIdelesGroup.proj_fst, invFun]; rfl
    · simp only [toFun, SIdelesGroup.proj_snd, HeightOneSpectrum.coe_ideleFiniteCoord, invFun]
      change ((mkFin (g, u)).1 : FiniteAdeleRing (𝓞 K) K) v.1 = _
      rw [hmkFin_apply, dite_eq_left v.2]
    · simp only [toFun, HeightOneSpectrum.coe_ideleFiniteCoord, invFun]
      change ((mkFin (g, u)).1 : FiniteAdeleRing (𝓞 K) K) v.1 = _
      rw [hmkFin_apply, dite_eq_right v.2]
  have hcont_to : Continuous toFun := by
    refine (SIdelesGroup.proj S).continuous.prodMk
      (continuous_pi fun v ↦ Continuous.subtype_mk ?_ _)
    have hcoord : (fun x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ↦
        v.1.ideleFiniteCoord x.1) =
        fun x ↦ (IdeleGroup.localUnitsEquiv (𝓞 K) K x.1).2 v.1 :=
      funext fun x ↦ (IdeleGroup.localUnitsEquiv_apply_snd x.1 v.1).symm
    rw [hcoord]
    exact (RestrictedProduct.continuous_eval v.1).comp
      (continuous_snd.comp ((IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous.comp
        continuous_subtype_val))
  have hcont_mkFin : Continuous mkFin := by
    rw [(FiniteAdeleRing.isEmbedding_coe_sIntegralUnits (R := 𝓞 K) (K := K)
      S.finite_toSet).continuous_iff]
    refine continuous_pi fun v ↦ ?_
    have heq : (fun p : SIdelesGroup K S × OutsideUnits K S ↦
        ((fun x : FiniteAdeleRing.sIntegralUnits (𝓞 K) K (S : Set _) ↦
          ⇑(FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K x.1)) ∘ mkFin) p v) =
        if hv : v ∈ S then fun p ↦ p.1.2 ⟨v, hv⟩ else fun p ↦ (p.2 ⟨v, hv⟩ : _) := by
      funext p; apply Units.ext
      change ((FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K (mkFin p).1 v :
          (v.adicCompletion K)ˣ) : v.adicCompletion K) = _
      rw [FiniteAdeleRing.coe_unitsContinuousMulEquiv_apply, hmkFin_apply]
      split_ifs <;> rfl
    rw [heq]
    split_ifs with hv
    · exact (continuous_apply (⟨v, hv⟩ : S)).comp (continuous_snd.comp continuous_fst)
    · exact continuous_subtype_val.comp
        ((continuous_apply (⟨v, hv⟩ : {v : HeightOneSpectrum (𝓞 K) // v ∉ S})).comp continuous_snd)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_mul' := fun x y ↦ Prod.ext (map_mul _ _ _) (funext fun v ↦ Subtype.ext (map_mul _ _ _))
      continuous_toFun := hcont_to
      continuous_invFun := Continuous.subtype_mk
        (Homeomorph.prodUnits.symm.continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_subtype_val.comp hcont_mkFin)))
        _ }

private theorem secondCountableTopology_outsideUnits (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SecondCountableTopology (OutsideUnits K S) := by
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum
  have _ : Countable {v : HeightOneSpectrum (𝓞 K) // v ∉ S} := inferInstance
  have _ : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
      SecondCountableTopology (TauCeti.unitFiltration (v.1.adicCompletion K) 0) :=
    fun _ ↦ Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact inferInstance

private theorem compactSpace_outsideUnits (S : Finset (HeightOneSpectrum (𝓞 K))) :
    CompactSpace (OutsideUnits K S) := by
  have _ : ∀ v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
      CompactSpace (TauCeti.unitFiltration (v.1.adicCompletion K) 0) :=
    fun _ ↦ isCompact_iff_compactSpace.mp (TauCeti.isCompact_unitFiltration 0)
  exact Pi.compactSpace

private theorem secondCountableTopology_sIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SecondCountableTopology (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) := by
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    secondCountableTopology_infiniteAdeleUnits
  have _ : SecondCountableTopology (OutsideUnits K S) := secondCountableTopology_outsideUnits S
  exact (sIdelesEquiv S).toHomeomorph.isEmbedding.secondCountableTopology

/-- The idele group `IdeleGroup (𝓞 K) K` of a number field is second countable. -/
theorem secondCountableTopology_ideleGroup :
    SecondCountableTopology (NumberField.IdeleGroup (𝓞 K) K) := by
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum
  have _ : Countable (Finset (HeightOneSpectrum (𝓞 K))) := inferInstance
  have _ : ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      SecondCountableTopology (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) :
        Set (IdeleGroup (𝓞 K) K)) :=
    fun S ↦ secondCountableTopology_sIdeles S
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun S : Finset (HeightOneSpectrum (𝓞 K)) ↦
      (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K)))
    (fun S ↦ isOpen_sIdeles (S : Set (HeightOneSpectrum (𝓞 K)))) ?_
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨S, -, hS⟩ := exists_finset_mem_sIdeles (K := K) (L := K) ∅ x
  exact ⟨S, hS⟩

variable (K) in
private def infiniteUnitBox :
    TopologicalSpace.PositiveCompacts (NumberField.InfiniteAdeleRing K)ˣ := by
  let B : Set (mixedEmbedding.mixedSpace K) :=
    Metric.closedBall (1 : mixedEmbedding.mixedSpace K) (1 / 2)
  have hB_sub : B ⊆ Set.range (infiniteUnitsToMixed K) := by
    intro x hx
    rw [range_infiniteUnitsToMixed, Set.mem_ofPred_eq,
      TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero,
      ne_eq, mixedEmbedding.norm_eq_zero_iff]
    rintro ⟨w, hw⟩
    have hdist : ‖x - 1‖ ≤ 1 / 2 := by simpa [B, dist_eq_norm] using hx
    rcases w.isReal_or_isComplex with hr | hc
    · rw [mixedEmbedding.normAtPlace_apply_of_isReal hr, norm_eq_zero] at hw
      have hle : ‖x.1 ⟨w, hr⟩ - 1‖ ≤ 1 / 2 :=
        (norm_le_pi_norm (x.1 - 1) ⟨w, hr⟩).trans
          ((le_max_left ‖x.1 - 1‖ ‖x.2 - 1‖).trans hdist)
      rw [hw, zero_sub, norm_neg, norm_one] at hle; norm_num at hle
    · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hc, norm_eq_zero] at hw
      have hle : ‖x.2 ⟨w, hc⟩ - 1‖ ≤ 1 / 2 :=
        (norm_le_pi_norm (x.2 - 1) ⟨w, hc⟩).trans
          ((le_max_right ‖x.1 - 1‖ ‖x.2 - 1‖).trans hdist)
      rw [hw, zero_sub, norm_neg, norm_one] at hle; norm_num at hle
  have hcomp : IsCompact ((infiniteUnitsToMixed K) ⁻¹' B) :=
    (isOpenEmbedding_infiniteUnitsToMixed K).isEmbedding.toIsInducing.isCompact_preimage'
      (isCompact_closedBall _ _) hB_sub
  have hint : (interior ((infiniteUnitsToMixed K) ⁻¹' B)).Nonempty :=
    ⟨1, mem_interior.mpr ⟨(infiniteUnitsToMixed K) ⁻¹' Metric.ball 1 (1 / 2),
      Set.preimage_mono Metric.ball_subset_closedBall,
      Metric.isOpen_ball.preimage (isOpenEmbedding_infiniteUnitsToMixed K).continuous,
      by simp [infiniteUnitsToMixed_one]⟩⟩
  exact ⟨⟨(infiniteUnitsToMixed K) ⁻¹' B, hcomp⟩, hint⟩

private theorem infiniteMulHaar_infiniteUnitBox_pos :
    0 < infiniteMulHaar K (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (infiniteMulHaar K) := isHaarMeasure_infiniteMulHaar K
  exact Measure.measure_pos_of_nonempty_interior (infiniteMulHaar K)
    (infiniteUnitBox K).interior_nonempty

private theorem infiniteMulHaar_infiniteUnitBox_ne_top :
    infiniteMulHaar K (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) ≠ ∞ := by
  let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
  have _ : BorelSpace (InfiniteAdeleRing K)ˣ := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (infiniteMulHaar K) := isHaarMeasure_infiniteMulHaar K
  exact (infiniteUnitBox K).isCompact.measure_lt_top.ne

variable (K) in
private def ideleUnitBox :
    TopologicalSpace.PositiveCompacts (NumberField.IdeleGroup (𝓞 K) K) := by
  let U : Set ((InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) ×ˢ
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
  have hcomp : IsCompact (Homeomorph.prodUnits.symm '' U) :=
    ((infiniteUnitBox K).isCompact.prod (TauCeti.isCompact_integralUnits (𝓞 K) K)).image
      Homeomorph.prodUnits.symm.continuous
  have hint : (interior (Homeomorph.prodUnits.symm '' U)).Nonempty := by
    let V : Set ((InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ) :=
      interior (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) ×ˢ
        (FiniteAdeleRing.integralUnits (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
    obtain ⟨g₀, hg₀⟩ := (infiniteUnitBox K).interior_nonempty
    refine ⟨Homeomorph.prodUnits.symm (g₀, 1), mem_interior.mpr ⟨Homeomorph.prodUnits.symm '' V,
      Set.image_mono (Set.prod_mono interior_subset Subset.rfl),
      Homeomorph.prodUnits.symm.isOpenMap _
        (isOpen_interior.prod (TauCeti.isOpen_integralUnits (𝓞 K) K)),
      ⟨(g₀, 1), ⟨hg₀, one_mem _⟩, rfl⟩⟩⟩
  exact ⟨⟨Homeomorph.prodUnits.symm '' U, hcomp⟩, hint⟩

private theorem mem_ideleUnitBox_iff (x : NumberField.IdeleGroup (𝓞 K) K) :
    x ∈ (ideleUnitBox K : Set (NumberField.IdeleGroup (𝓞 K) K)) ↔
      Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x ∈
          (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) ∧
        IdeleGroup.toFiniteIdele (𝓞 K) K x ∈ FiniteAdeleRing.integralUnits (𝓞 K) K := by
  change x ∈ Homeomorph.prodUnits.symm '' _ ↔ _
  rw [Homeomorph.image_symm, Set.mem_preimage, Set.mem_prod]
  have h1 : (Homeomorph.prodUnits x).1 =
      Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x :=
    Units.ext rfl
  have h2 : (Homeomorph.prodUnits x).2 = IdeleGroup.toFiniteIdele (𝓞 K) K x :=
    Units.ext (IdeleGroup.coe_toFiniteIdele (𝓞 K) K x).symm
  rw [h1, h2]
  rfl

variable (K) in
/-- The canonical global multiplicative Haar measure on `IdeleGroup (𝓞 K) K` with respect to its
Borel σ-algebra, normalized so that on every open subgroup `sIdeles K S` it matches the product of
`sIdelesMulHaar S` with the probability Haar measure on `∏_{v ∉ S} 𝒪_vˣ`. -/
def ideleMulHaar : @MeasureTheory.Measure (NumberField.IdeleGroup (𝓞 K) K) (borel _) :=
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  infiniteMulHaar K (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) •
    MeasureTheory.Measure.haarMeasure (ideleUnitBox K)

variable (K) in
/-- `ideleMulHaar K` is a multiplicative Haar measure on `IdeleGroup (𝓞 K) K`. -/
theorem isHaarMeasure_ideleMulHaar :
    @MeasureTheory.Measure.IsHaarMeasure (NumberField.IdeleGroup (𝓞 K) K) _ _ (borel _)
      (ideleMulHaar K) := by
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  have _ : Measure.IsHaarMeasure (Measure.haarMeasure (ideleUnitBox K)) :=
    Measure.isHaarMeasure_haarMeasure (ideleUnitBox K)
  exact Measure.IsHaarMeasure.smul (Measure.haarMeasure (ideleUnitBox K))
    (infiniteMulHaar_infiniteUnitBox_pos (K := K)).ne'
    (infiniteMulHaar_infiniteUnitBox_ne_top (K := K))

private theorem ideleMulHaar_ideleUnitBox :
    ideleMulHaar K (ideleUnitBox K : Set (NumberField.IdeleGroup (𝓞 K) K)) =
      infiniteMulHaar K (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) := by
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  rw [ideleMulHaar, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.haarMeasure_self, mul_one]

private def outsideUnitsHaar (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @MeasureTheory.Measure (OutsideUnits K S) (borel _) :=
  let _ : MeasurableSpace (OutsideUnits K S) := borel _
  have _ : BorelSpace (OutsideUnits K S) := ⟨rfl⟩
  let _ : CompactSpace (OutsideUnits K S) := compactSpace_outsideUnits S
  MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (OutsideUnits K S))

private theorem isHaarMeasure_outsideUnitsHaar (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @Measure.IsHaarMeasure (OutsideUnits K S) _ _ (borel _) (outsideUnitsHaar S) := by
  let _ : MeasurableSpace (OutsideUnits K S) := borel _
  have _ : BorelSpace (OutsideUnits K S) := ⟨rfl⟩
  let _ : CompactSpace (OutsideUnits K S) := compactSpace_outsideUnits S
  exact Measure.isHaarMeasure_haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (OutsideUnits K S))

private theorem outsideUnitsHaar_univ (S : Finset (HeightOneSpectrum (𝓞 K))) :
    outsideUnitsHaar S Set.univ = 1 := by
  let _ : MeasurableSpace (OutsideUnits K S) := borel _
  have _ : BorelSpace (OutsideUnits K S) := ⟨rfl⟩
  let _ : CompactSpace (OutsideUnits K S) := compactSpace_outsideUnits S
  exact Measure.haarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (OutsideUnits K S)))

private theorem map_sIdelesEquiv_comap_ideleMulHaar (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @Measure.map _ _ (borel _)
        (@Prod.instMeasurableSpace _ _ (sIdelesMeasurableSpace S) (borel _))
        (sIdelesEquiv S)
        (@Measure.comap _ _ (borel _) (borel _)
          ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K)
          (ideleMulHaar K)) =
      @Measure.prod _ _ (sIdelesMeasurableSpace S) (borel _)
        (sIdelesMulHaar S) (outsideUnitsHaar S) := by
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  have _ : SecondCountableTopology (IdeleGroup (𝓞 K) K) := secondCountableTopology_ideleGroup
  have hmul_idele : @MeasurableMul (IdeleGroup (𝓞 K) K) (borel _) _ := ContinuousMul.measurableMul
  have _ : Measure.IsHaarMeasure (ideleMulHaar K) := isHaarMeasure_ideleMulHaar K
  let _ : MeasurableSpace (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) := borel _
  have _ : BorelSpace (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) := ⟨rfl⟩
  have _ : SecondCountableTopology (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
    secondCountableTopology_sIdeles S
  have hopen_emb : Topology.IsOpenEmbedding
      ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K) :=
    (isOpen_sIdeles (S : Set (HeightOneSpectrum (𝓞 K)))).isOpenEmbedding_subtypeVal
  have _ : LocallyCompactSpace (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
    hopen_emb.locallyCompactSpace
  let _ : MeasurableSpace (SIdelesGroup K S) := sIdelesMeasurableSpace S
  have _ : BorelSpace (SIdelesGroup K S) := borelSpace_sIdelesMeasurableSpace S
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    secondCountableTopology_infiniteAdeleUnits
  have _ : Measure.IsHaarMeasure (sIdelesMulHaar S) := isHaarMeasure_sIdelesMulHaar S
  let _ : MeasurableSpace (OutsideUnits K S) := borel _
  have _ : BorelSpace (OutsideUnits K S) := ⟨rfl⟩
  have _ : CompactSpace (OutsideUnits K S) := compactSpace_outsideUnits S
  have _ : SecondCountableTopology (OutsideUnits K S) := secondCountableTopology_outsideUnits S
  have _ : Measure.IsHaarMeasure (outsideUnitsHaar S) := isHaarMeasure_outsideUnitsHaar S
  have hU_univ : outsideUnitsHaar S Set.univ = 1 := outsideUnitsHaar_univ S
  have _ : IsProbabilityMeasure (outsideUnitsHaar S) := ⟨hU_univ⟩
  have _ : BorelSpace (SIdelesGroup K S × OutsideUnits K S) := Prod.borelSpace
  let μ₁ : Measure (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
    (ideleMulHaar K).comap Subtype.val
  let ν : Measure (SIdelesGroup K S × OutsideUnits K S) :=
    (sIdelesMulHaar S).prod (outsideUnitsHaar S)
  let μ₂ : Measure (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
    ν.map (sIdelesEquiv S).symm
  have _ : Measure.IsHaarMeasure μ₁ :=
    @Measure.IsHaarMeasure.comap _ _ _ (borel _) _ _ _ _ _ _ _ hmul_idele (ideleMulHaar K) _
      (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))).subtype hopen_emb
  have _ : Measure.IsHaarMeasure ν :=
    Measure.prod.instIsHaarMeasure (sIdelesMulHaar S) (outsideUnitsHaar S)
  have _ : Measure.IsHaarMeasure μ₂ :=
    ContinuousMulEquiv.isHaarMeasure_map ν (sIdelesEquiv S).symm
  have _ : SigmaFinite μ₁ := Measure.IsHaarMeasure.sigmaFinite μ₁
  have _ : SigmaFinite μ₂ := Measure.IsHaarMeasure.sigmaFinite μ₂
  have hsub : (ideleUnitBox K : Set (IdeleGroup (𝓞 K) K)) ⊆
      (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K)) := fun x hx ↦
    mem_sIdeles_self_iff.mpr fun v _ ↦ by
      simpa [HeightOneSpectrum.coe_ideleFiniteCoord] using
        FiniteAdeleRing.mem_integralUnits_iff.mp ((mem_ideleUnitBox_iff x).mp hx).2 v
  let B_S : TopologicalSpace.PositiveCompacts (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
    ⟨⟨Subtype.val ⁻¹' (ideleUnitBox K : Set (IdeleGroup (𝓞 K) K)),
        hopen_emb.isEmbedding.toIsInducing.isCompact_preimage' (ideleUnitBox K).isCompact
          (by rwa [Subtype.range_coe_subtype])⟩, by
      obtain ⟨x₀, hx₀⟩ := (ideleUnitBox K).interior_nonempty
      refine ⟨⟨x₀, hsub (interior_subset hx₀)⟩,
        mem_interior.mpr ⟨Subtype.val ⁻¹' interior (ideleUnitBox K),
          Set.preimage_mono interior_subset, isOpen_interior.preimage continuous_subtype_val,
          hx₀⟩⟩⟩
  have hμ₁_B : μ₁ B_S = infiniteMulHaar K (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) := by
    change (ideleMulHaar K).comap
      ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K) (B_S : Set _) = _
    rw [hopen_emb.measurableEmbedding.comap_apply]
    have himg : Subtype.val '' (B_S : Set (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))))) =
        (ideleUnitBox K : Set (IdeleGroup (𝓞 K) K)) :=
      Set.image_preimage_eq_iff.mpr (by rwa [Subtype.range_coe_subtype])
    rw [himg, ideleMulHaar_ideleUnitBox]
  have hmeas_symm : Measurable (sIdelesEquiv S).symm := (sIdelesEquiv S).symm.continuous.measurable
  have hmeas_fwd : Measurable (sIdelesEquiv S) := (sIdelesEquiv S).continuous.measurable
  have hμ₂_B : μ₂ B_S = infiniteMulHaar K (infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) := by
    change (ν.map (sIdelesEquiv S).symm) (B_S : Set _) = _
    rw [Measure.map_apply hmeas_symm B_S.isCompact.measurableSet]
    have hpre : (sIdelesEquiv S).symm ⁻¹' (B_S : Set _) =
        ((infiniteUnitBox K : Set (InfiniteAdeleRing K)ˣ) ×ˢ
          Set.univ.pi (fun v : S ↦ (TauCeti.unitFiltration (v.1.adicCompletion K) 0 :
            Set (v.1.adicCompletion K)ˣ))) ×ˢ (Set.univ : Set (OutsideUnits K S)) := by
      ext ⟨⟨gInf, gFin⟩, u⟩
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, Set.mem_pi,
        SetLike.mem_coe, B_S, TopologicalSpace.PositiveCompacts.coe_mk,
        TopologicalSpace.Compacts.coe_mk]
      have hmem := mem_ideleUnitBox_iff ((sIdelesEquiv S).symm ((gInf, gFin), u)).1
      rw [← SetLike.mem_coe, hmem, FiniteAdeleRing.mem_integralUnits_iff]
      have hproj : SIdelesGroup.proj S ((sIdelesEquiv S).symm ((gInf, gFin), u)) =
          (gInf, gFin) :=
        congrArg Prod.fst ((sIdelesEquiv S).apply_symm_apply ((gInf, gFin), u))
      have hfst : Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
          ((sIdelesEquiv S).symm ((gInf, gFin), u)).1 = gInf := by
        rw [← SIdelesGroup.proj_fst S, hproj]
      have hcoordS (v : S) : v.1.ideleFiniteCoord ((sIdelesEquiv S).symm ((gInf, gFin), u)).1 =
          gFin v := by
        rw [← SIdelesGroup.proj_snd S _ v, hproj]
      rw [hfst]
      refine and_congr_right fun _ ↦ ⟨fun h v _ ↦ ?_, fun h v ↦ ?_⟩
      · rw [mem_unitFiltration_zero_iff_valued_eq_one, ← hcoordS v]
        simpa [HeightOneSpectrum.coe_ideleFiniteCoord] using h v.1
      · by_cases hv : v ∈ S
        · have hv' := mem_unitFiltration_zero_iff_valued_eq_one.mp (h ⟨v, hv⟩ trivial)
          simpa [HeightOneSpectrum.coe_ideleFiniteCoord, ← hcoordS ⟨v, hv⟩] using hv'
        · have hv' := mem_sIdeles_self_iff.mp ((sIdelesEquiv S).symm ((gInf, gFin), u)).2 v
            (Finset.mem_coe.not.mpr hv)
          simpa [HeightOneSpectrum.coe_ideleFiniteCoord] using hv'
    rw [hpre, Measure.prod_prod, hU_univ, mul_one]
    let _ : MeasurableSpace (InfiniteAdeleRing K)ˣ := borel _
    let _ : ∀ v : S, MeasurableSpace (v.1.adicCompletion K)ˣ := fun _ ↦ borel _
    have _ : ∀ v : S, BorelSpace (v.1.adicCompletion K)ˣ := fun _ ↦ ⟨rfl⟩
    have _ : ∀ v : S, SigmaFinite (localMulHaarAt v.1) := fun v ↦ sigmaFinite_localMulHaarAt v.1
    rw [show sIdelesMulHaar S _ = ((infiniteMulHaar K).prod (Measure.pi fun v : S ↦
        localMulHaarAt v.1)) _ from rfl, Measure.prod_prod, Measure.pi_pi]
    have hones : ∀ v : S,
        localMulHaarAt v.1 (TauCeti.unitFiltration (v.1.adicCompletion K) 0 :
          Set (v.1.adicCompletion K)ˣ) = 1 :=
      fun v ↦ TauCeti.localMulHaar_unitFiltration_zero_raw (v.1.adicCompletion K)
    rw [Finset.prod_eq_one (fun v _ ↦ hones v), mul_one]
  have hμ_eq : μ₁ = μ₂ := by
    rw [Measure.haarMeasure_unique μ₁ B_S, Measure.haarMeasure_unique μ₂ B_S, hμ₁_B, hμ₂_B]
  change μ₁.map (sIdelesEquiv S) = ν
  rw [hμ_eq, show μ₂ = ν.map (sIdelesEquiv S).symm from rfl,
    Measure.map_map hmeas_fwd hmeas_symm]
  simp

private theorem sigmaFinite_sIdelesMulHaar (S : Finset (HeightOneSpectrum (𝓞 K))) :
    @MeasureTheory.SigmaFinite _ (sIdelesMeasurableSpace S) (sIdelesMulHaar S) := by
  let _ : MeasurableSpace (SIdelesGroup K S) := sIdelesMeasurableSpace S
  have _ : BorelSpace (SIdelesGroup K S) := borelSpace_sIdelesMeasurableSpace S
  have _ : SecondCountableTopology (InfiniteAdeleRing K)ˣ :=
    secondCountableTopology_infiniteAdeleUnits
  have _ : LocallyCompactSpace (InfiniteAdeleRing K)ˣ :=
    locallyCompactSpace_infiniteAdeleUnits
  have _ : Measure.IsHaarMeasure (sIdelesMulHaar S) := isHaarMeasure_sIdelesMulHaar S
  exact Measure.IsHaarMeasure.sigmaFinite (sIdelesMulHaar S)

/-- **Integrability comparison on `sIdeles K S`**: a function `F` on `IdeleGroup (𝓞 K) K` that
factors through `SIdelesGroup.proj S` as `G` on `sIdeles K S` is integrable on `sIdeles K S`
with respect to `ideleMulHaar K` if and only if `G` is integrable with respect to
`sIdelesMulHaar S`. -/
theorem integrableOn_sIdeles_iff {E : Type*} [NormedAddCommGroup E]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {F : NumberField.IdeleGroup (𝓞 K) K → E} {G : SIdelesGroup K S → E}
    (hFG : ∀ x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))),
      F x.1 = G (SIdelesGroup.proj S x)) :
    @MeasureTheory.IntegrableOn _ _ (borel _) _ _ F
        (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set (NumberField.IdeleGroup (𝓞 K) K))
        (ideleMulHaar K) ↔
      @MeasureTheory.Integrable _ _ _ _ (sIdelesMeasurableSpace S) G (sIdelesMulHaar S) := by
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  let _ : MeasurableSpace (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) := borel _
  have _ : BorelSpace (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) := ⟨rfl⟩
  let _ : MeasurableSpace (SIdelesGroup K S) := sIdelesMeasurableSpace S
  have _ : BorelSpace (SIdelesGroup K S) := borelSpace_sIdelesMeasurableSpace S
  have _ : SigmaFinite (sIdelesMulHaar S) := sigmaFinite_sIdelesMulHaar S
  let _ : MeasurableSpace (OutsideUnits K S) := borel _
  have _ : BorelSpace (OutsideUnits K S) := ⟨rfl⟩
  have _ : SecondCountableTopology (OutsideUnits K S) := secondCountableTopology_outsideUnits S
  have _ : BorelSpace (SIdelesGroup K S × OutsideUnits K S) := Prod.borelSpace
  have _ : IsProbabilityMeasure (outsideUnitsHaar S) := ⟨outsideUnitsHaar_univ S⟩
  have hme : MeasurableEmbedding
      ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K) :=
    (isOpen_sIdeles (S : Set (HeightOneSpectrum (𝓞 K)))).isOpenEmbedding_subtypeVal
      |>.measurableEmbedding
  have hrestrict :
      ((ideleMulHaar K).comap
          ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K)).map
          ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K) =
        (ideleMulHaar K).restrict (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set _) := by
    rw [hme.map_comap, Subtype.range_coe_subtype]; rfl
  have h1 : IntegrableOn F (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set _)
        (ideleMulHaar K) ↔
      Integrable (F ∘ ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K))
        ((ideleMulHaar K).comap
          ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K)) := by
    rw [IntegrableOn, ← hrestrict, hme.integrable_map_iff]
  have h2 : Integrable
        (F ∘ ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K))
        ((ideleMulHaar K).comap
          ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K)) ↔
      Integrable (fun p : SIdelesGroup K S × OutsideUnits K S ↦ G p.1)
        ((sIdelesMulHaar S).prod (outsideUnitsHaar S)) := by
    rw [← map_sIdelesEquiv_comap_ideleMulHaar S]
    have hmeE : MeasurableEmbedding (sIdelesEquiv S) :=
      (sIdelesEquiv S).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [hmeE.integrable_map_iff]
    exact integrable_congr (Filter.Eventually.of_forall fun x ↦ hFG x)
  rw [h1, h2]
  constructor
  · intro h
    have hae := ((integrable_prod_iff' h.aestronglyMeasurable).mp h).1
    have _ : (ae (outsideUnitsHaar S)).NeBot :=
      ae_neBot.mpr (IsProbabilityMeasure.ne_zero _)
    obtain ⟨_, hG⟩ := hae.exists
    exact hG
  · exact fun hG ↦ hG.comp_fst (outsideUnitsHaar S)

/-- **Integral comparison on `sIdeles K S`**: for any function `F` on `IdeleGroup (𝓞 K) K`
factoring through `SIdelesGroup.proj S` as `G` on `sIdeles K S`, the integral of `F` over
`sIdeles K S` with respect to `ideleMulHaar K` equals the integral of `G` over `SIdelesGroup K S`
with respect to `sIdelesMulHaar S`. -/
theorem setIntegral_sIdeles_eq_sIdelicZeta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    {F : NumberField.IdeleGroup (𝓞 K) K → E} {G : SIdelesGroup K S → E}
    (hFG : ∀ x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))),
      F x.1 = G (SIdelesGroup.proj S x)) :
    @MeasureTheory.integral _ _ _ _ (borel _)
        ((ideleMulHaar K).restrict
          (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set (NumberField.IdeleGroup (𝓞 K) K)))
        F =
      @MeasureTheory.integral _ _ _ _ (sIdelesMeasurableSpace S) (sIdelesMulHaar S) G := by
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  let _ : MeasurableSpace (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) := borel _
  have _ : BorelSpace (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) := ⟨rfl⟩
  let _ : MeasurableSpace (SIdelesGroup K S) := sIdelesMeasurableSpace S
  have _ : BorelSpace (SIdelesGroup K S) := borelSpace_sIdelesMeasurableSpace S
  have _ : SigmaFinite (sIdelesMulHaar S) := sigmaFinite_sIdelesMulHaar S
  let _ : MeasurableSpace (OutsideUnits K S) := borel _
  have _ : BorelSpace (OutsideUnits K S) := ⟨rfl⟩
  have _ : SecondCountableTopology (OutsideUnits K S) := secondCountableTopology_outsideUnits S
  have _ : BorelSpace (SIdelesGroup K S × OutsideUnits K S) := Prod.borelSpace
  have _ : IsProbabilityMeasure (outsideUnitsHaar S) := ⟨outsideUnitsHaar_univ S⟩
  by_cases hG : Integrable G (sIdelesMulHaar S)
  · have hme : MeasurableEmbedding
        ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K) :=
      (isOpen_sIdeles (S : Set (HeightOneSpectrum (𝓞 K)))).isOpenEmbedding_subtypeVal
        |>.measurableEmbedding
    have hmeE : MeasurableEmbedding (sIdelesEquiv S) :=
      (sIdelesEquiv S).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hrestrict :
        ((ideleMulHaar K).comap
            ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K)).map
            ((↑) : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) → IdeleGroup (𝓞 K) K) =
          (ideleMulHaar K).restrict (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set _) := by
      rw [hme.map_comap, Subtype.range_coe_subtype]; rfl
    rw [← hrestrict, hme.integral_map,
      show ∫ x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))),
          F x.1 ∂((ideleMulHaar K).comap Subtype.val) =
        ∫ x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))),
          G (sIdelesEquiv S x).1 ∂((ideleMulHaar K).comap Subtype.val) from
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ hFG x),
      ← hmeE.integral_map (fun p : SIdelesGroup K S × OutsideUnits K S ↦ G p.1),
      map_sIdelesEquiv_comap_ideleMulHaar S]
    have hmap_fst : ((sIdelesMulHaar S).prod (outsideUnitsHaar S)).map Prod.fst =
        sIdelesMulHaar S := by
      rw [Measure.map_fst_prod, outsideUnitsHaar_univ S, one_smul]
    exact (MeasureTheory.integral_map measurable_fst.aemeasurable
      (hmap_fst.symm ▸ hG.aestronglyMeasurable)).symm.trans (by rw [hmap_fst])
  · have hF : ¬ IntegrableOn F (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set _)
        (ideleMulHaar K) := mt (integrableOn_sIdeles_iff S hFG).mp hG
    rw [integral_undef hF, integral_undef hG]

/-! ### 5. Direct idele-group zeta integral, integrability, and Tate factorization -/

/-- The **direct idele-group zeta integral** of `f : FactorizableSchwartz K` and
`c : HeckeCharacter K` over `IdeleGroup (𝓞 K) K` against `ideleMulHaar K`, converging for
`1 < c.shift` to the local Tate Euler product. Distinct from
`NumberField.IdelicZeta.globalIdelicZeta` (the meromorphic continuation on `C_K`). -/
def ideleGroupZetaIntegral (f : FactorizableSchwartz K) (c : HeckeCharacter K) : ℂ :=
  @MeasureTheory.integral _ _ _ _ (borel _) (ideleMulHaar K)
    fun x ↦ f (x : NumberField.AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk x) : ℂ)

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `ideleGroupZetaIntegral`, retained for callers of the direct
idele-group multiplicative Haar integral. -/
abbrev globalIdelicZeta (f : FactorizableSchwartz K) (c : HeckeCharacter K) : ℂ :=
  ideleGroupZetaIntegral f c

private theorem exists_monotone_finset_exhaustion (S₀ : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S : ℕ → Finset (HeightOneSpectrum (𝓞 K)),
      (∀ n, S₀ ⊆ S n) ∧ Monotone S ∧ Filter.Tendsto S Filter.atTop Filter.atTop := by
  classical
  have _ : Countable (HeightOneSpectrum (𝓞 K)) := countable_heightOneSpectrum
  have _ : Countable (Finset (HeightOneSpectrum (𝓞 K))) := inferInstance
  obtain ⟨T, hT⟩ := exists_surjective_nat (Finset (HeightOneSpectrum (𝓞 K)))
  refine ⟨fun n ↦ S₀ ∪ (Finset.range n).biUnion T, fun _ ↦ Finset.subset_union_left,
    fun m n hmn ↦ Finset.union_subset_union_right
      (Finset.biUnion_subset_biUnion_of_subset_left T (Finset.range_mono hmn)), ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro F
  obtain ⟨k, hk⟩ := hT F
  refine ⟨k + 1, fun n hn ↦ ?_⟩
  have hmem : k ∈ Finset.range n :=
    Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hn)
  exact (hk ▸ Finset.subset_biUnion_of_mem T hmem).trans Finset.subset_union_right

private theorem continuous_globalIdelicZeta_integrand (f : FactorizableSchwartz K)
    (c : HeckeCharacter K) :
    Continuous (fun x : NumberField.IdeleGroup (𝓞 K) K ↦
      f (x : NumberField.AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk x) : ℂ)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨S, hS0, hxS⟩ := exists_finset_mem_sIdeles (K := K) (L := K)
    (f.supportFinset ∪ c.ramifiedPlaces) x
  have hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 :=
    fun v hv ↦ f.eq_indicator_of_notMem_supportFinset fun h ↦ hv (hS0 (Finset.mem_union_left _ h))
  have hS_ram : c.ramifiedPlaces ⊆ S := Finset.subset_union_right.trans hS0
  have hcont_G : Continuous (fun g : SIdelesGroup K S ↦
      factorizableSFunc S f.infPart f.finPart g * (c.sComponent S g : ℂ)) :=
    ((f.infPart.continuous.comp ((isOpenEmbedding_infiniteUnitsToMixed K).continuous.comp
        continuous_fst)).mul
      (continuous_finsetProd Finset.univ fun v _ ↦
        (f.finPart_mem_localSchwartz v.1).1.continuous.comp
          (Units.continuous_val.comp ((continuous_apply v).comp continuous_snd)))).mul
      (Units.continuous_val.comp (c.sComponent S).continuous)
  have hcont_on : ContinuousOn
      (fun y : IdeleGroup (𝓞 K) K ↦ f (y : AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk y) : ℂ))
      (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hcont_G.comp (SIdelesGroup.proj S).continuous).congr fun y ↦ ?_
    change factorizableSFunc S f.infPart f.finPart (SIdelesGroup.proj S y) *
        (c.sComponent S (SIdelesGroup.proj S y) : ℂ) =
      f (y.1 : AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk y.1) : ℂ)
    rw [f.toFun_of_mem_sIdeles hS_fin y.2, c.sComponent_proj_eq hS_ram y]
  exact hcont_on.continuousAt ((isOpen_sIdeles (S : Set (HeightOneSpectrum (𝓞 K)))).mem_nhds hxS)

private theorem norm_sIdeles_integral_eq (S : Finset (HeightOneSpectrum (𝓞 K)))
    (f : FactorizableSchwartz K) (c : HeckeCharacter K) :
    @MeasureTheory.integral _ _ _ _ (sIdelesMeasurableSpace S) (sIdelesMulHaar S)
        (fun g ↦ ‖factorizableSFunc S f.infPart f.finPart g * (c.sComponent S g : ℂ)‖) =
      (@MeasureTheory.integral _ _ _ _ (borel _) (infiniteMulHaar K)
          fun gInf ↦ ‖f.infPart (infiniteUnitsToMixed K gInf) * (c.infinitePart gInf : ℂ)‖) *
        ∏ v ∈ S, @MeasureTheory.integral _ _ _ _ (borel _) (localMulHaarAt v)
          fun gv ↦ ‖f.finPart v (gv : v.adicCompletion K) * (c.finiteComponent v gv : ℂ)‖ := by
  have hpt (g : SIdelesGroup K S) :
      ‖factorizableSFunc S f.infPart f.finPart g * (c.sComponent S g : ℂ)‖ =
        ‖f.infPart (infiniteUnitsToMixed K g.1) * (c.infinitePart g.1 : ℂ)‖ *
          ∏ v : S, ‖f.finPart v.1 (g.2 v : v.1.adicCompletion K) *
            (c.finiteComponent v.1 (g.2 v) : ℂ)‖ := by
    rw [factorizableSFunc_mul_sComponent_eq S f.infPart f.finPart c g, norm_mul, norm_prod]
  simp_rw [hpt]
  rw [integral_sIdelesMulHaar_factorizable S
    (fun gInf ↦ ‖f.infPart (infiniteUnitsToMixed K gInf) * (c.infinitePart gInf : ℂ)‖)
    (fun v gv ↦ ‖f.finPart v.1 (gv : v.1.adicCompletion K) * (c.finiteComponent v.1 gv : ℂ)‖),
    Finset.prod_coe_sort S fun v ↦ @MeasureTheory.integral _ _ _ _ (borel _) (localMulHaarAt v)
      fun gv ↦ ‖f.finPart v (gv : v.adicCompletion K) * (c.finiteComponent v gv : ℂ)‖]

/-- **Global integrability of the idelic zeta integrand**: for any factorizable Schwartz–Bruhat
function `f` and Hecke character `c` with `1 < c.shift`, `x ↦ f x * c (QuotientGroup.mk x)` is
integrable on `IdeleGroup (𝓞 K) K` with respect to `ideleMulHaar K`. -/
theorem integrable_globalIdelicZeta (f : FactorizableSchwartz K) {c : HeckeCharacter K}
    (hc : 1 < c.shift) :
    @MeasureTheory.Integrable _ _ _ _ (borel _)
      (fun x : NumberField.IdeleGroup (𝓞 K) K ↦
        f (x : NumberField.AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk x) : ℂ))
      (ideleMulHaar K) := by
  classical
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  let Φ : IdeleGroup (𝓞 K) K → ℂ :=
    fun x ↦ f (x : AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk x) : ℂ)
  have hΦ_cont : Continuous Φ := continuous_globalIdelicZeta_integrand f c
  refine ⟨hΦ_cont.aestronglyMeasurable, ?_⟩
  let S₀ : Finset (HeightOneSpectrum (𝓞 K)) := f.supportFinset ∪ c.ramifiedPlaces
  obtain ⟨S, hS₀, hS_mono, hS_top⟩ := exists_monotone_finset_exhaustion S₀
  let U : ℕ → Set (IdeleGroup (𝓞 K) K) :=
    fun n ↦ (sIdeles K (S n : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K))
  have hU_meas (n : ℕ) : MeasurableSet (U n) :=
    (isOpen_sIdeles (S n : Set (HeightOneSpectrum (𝓞 K)))).measurableSet
  have hU_mono : Monotone U := fun m n hmn ↦ sIdeles_mono (Finset.coe_subset.mpr (hS_mono hmn))
  have hsup : (fun x : IdeleGroup (𝓞 K) K ↦ ‖Φ x‖ₑ) =
      fun x ↦ ⨆ n : ℕ, (U n).indicator (fun y ↦ ‖Φ y‖ₑ) x := by
    ext x
    obtain ⟨F, -, hF⟩ := exists_finset_mem_sIdeles (K := K) (L := K) ∅ x
    obtain ⟨n₀, hn₀⟩ := Filter.tendsto_atTop_atTop.mp hS_top F
    refine le_antisymm (le_iSup_of_le n₀ ?_) (iSup_le fun n ↦ ?_)
    · rw [Set.indicator_of_mem (sIdeles_mono (Finset.coe_subset.mpr (hn₀ n₀ le_rfl)) hF)]
    · by_cases hx : x ∈ U n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; exact zero_le
  have hmeas_ind (n : ℕ) : Measurable ((U n).indicator fun y ↦ ‖Φ y‖ₑ) :=
    hΦ_cont.eNorm.measurable.indicator (hU_meas n)
  have hmono_ind : Monotone (fun n ↦ (U n).indicator fun y ↦ ‖Φ y‖ₑ) := fun m n hmn x ↦ by
    dsimp only
    by_cases hx : x ∈ U m
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hU_mono hmn hx)]
    · rw [Set.indicator_of_notMem hx]; exact zero_le
  let C_inf : ℝ := @MeasureTheory.integral _ _ _ _ (borel _) (infiniteMulHaar K)
    fun gInf ↦ ‖f.infPart (infiniteUnitsToMixed K gInf) * (c.infinitePart gInf : ℂ)‖
  let C_S₀ : ℝ := ∏ v ∈ S₀, @MeasureTheory.integral _ _ _ _ (borel _) (localMulHaarAt v)
    fun gv ↦ ‖f.finPart v (gv : v.adicCompletion K) * (c.finiteComponent v gv : ℂ)‖
  let C_tail : ℝ := Real.exp (∑' v : HeightOneSpectrum (𝓞 K),
    -Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-c.shift)))
  have hC_nn : 0 ≤ C_inf * C_S₀ :=
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  have hbound (n : ℕ) :
      ∫⁻ x in U n, ‖Φ x‖ₑ ∂(ideleMulHaar K) ≤ ENNReal.ofReal (C_inf * C_S₀ * C_tail) := by
    have hS_fin : ∀ v ∉ S n,
        f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 :=
      fun v hv ↦ f.eq_indicator_of_notMem_supportFinset fun h ↦
        hv (hS₀ n (Finset.mem_union_left _ h))
    have hS_ram : c.ramifiedPlaces ⊆ S n := Finset.subset_union_right.trans (hS₀ n)
    have hFG : ∀ x : sIdeles K (S n : Set (HeightOneSpectrum (𝓞 K))),
        Φ x.1 = factorizableSFunc (S n) f.infPart f.finPart (SIdelesGroup.proj (S n) x) *
          (c.sComponent (S n) (SIdelesGroup.proj (S n) x) : ℂ) := fun x ↦ by
      change f (x.1 : AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk x.1) : ℂ) = _
      rw [f.toFun_of_mem_sIdeles hS_fin x.2, c.sComponent_proj_eq hS_ram x]
    have hint_n : IntegrableOn Φ (U n) (ideleMulHaar K) :=
      (integrableOn_sIdeles_iff (S n)
        (G := fun g ↦ factorizableSFunc (S n) f.infPart f.finPart g * (c.sComponent (S n) g : ℂ))
        hFG).mpr
        (integrable_factorizableSFunc_mul_sComponent (S n) f.infPart f.finPart
          (fun v _ ↦ f.finPart_mem_localSchwartz v) (zero_lt_one.trans hc))
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint_n]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnorm_eq : ∫ x in U n, ‖Φ x‖ ∂(ideleMulHaar K) =
        C_inf * ∏ v ∈ S n, @MeasureTheory.integral _ _ _ _ (borel _) (localMulHaarAt v)
          fun gv ↦ ‖f.finPart v (gv : v.adicCompletion K) * (c.finiteComponent v gv : ℂ)‖ := by
      rw [setIntegral_sIdeles_eq_sIdelicZeta (S n)
        (G := fun g ↦ ‖factorizableSFunc (S n) f.infPart f.finPart g *
          (c.sComponent (S n) g : ℂ)‖)
        (fun x ↦ congrArg norm (hFG x)), norm_sIdeles_integral_eq (S n) f c]
    rw [hnorm_eq, ← Finset.prod_sdiff (hS₀ n), mul_comm (∏ v ∈ S n \ S₀, _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC_nn
    have htail_eq :
        ∏ v ∈ S n \ S₀,
            (@MeasureTheory.integral _ _ _ _ (borel _) (localMulHaarAt v)
              fun gv ↦ ‖f.finPart v (gv : v.adicCompletion K) * (c.finiteComponent v gv : ℂ)‖) =
          Real.exp (∑ v ∈ S n \ S₀,
            -Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-c.shift))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv_not : v ∉ f.supportFinset := fun h ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ h)
      have hfv : f.finPart v =
          (𝒪[v.adicCompletion K] : Set (v.adicCompletion K)).indicator 1 := by
        rw [f.eq_indicator_of_notMem_supportFinset hv_not,
          coe_adicCompletionIntegers_eq_valuationSubring v]
      have hint_v := @TauCeti.integral_norm_indicator_integer_mul_char (v.adicCompletion K) _ _ _ _
        (borel _) (@BorelSpace.mk _ _ (borel _) rfl) (c.finiteComponent v)
        (localCharShift_finiteComponent c v ▸ (zero_lt_one.trans hc))
      rw [localCharShift_finiteComponent c v, v.natCard_residueField_adicCompletion_eq_absNorm]
        at hint_v
      have hpos : 0 < 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-c.shift) := by
        linarith [v.absNorm_rpow_neg_le_half hc.le]
      rw [hfv]
      let _ : MeasurableSpace (v.adicCompletion K)ˣ := borel _
      have _ : BorelSpace (v.adicCompletion K)ˣ := ⟨rfl⟩
      change ∫ u : (v.adicCompletion K)ˣ,
          ‖((𝒪[v.adicCompletion K] : Set (v.adicCompletion K)).indicator
            (1 : v.adicCompletion K → ℂ) (u : v.adicCompletion K)) *
            (c.finiteComponent v u : ℂ)‖ ∂(TauCeti.localMulHaar (v.adicCompletion K)) = _
      rw [hint_v, Real.exp_neg, Real.exp_log hpos]
    rw [htail_eq]
    refine Real.exp_le_exp.mpr <|
      (TauCeti.summable_neg_log_one_sub_absNorm_rpow hc).sum_le_tsum (S n \ S₀) fun v _ ↦ ?_
    have hpos : 0 < 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-c.shift) := by
      linarith [v.absNorm_rpow_neg_le_half hc.le]
    have hle1 : 1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-c.shift) ≤ 1 := by
      linarith [Real.rpow_nonneg (Nat.cast_nonneg (Ideal.absNorm v.asIdeal)) (-c.shift)]
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
  rw [HasFiniteIntegral, hsup, lintegral_iSup hmeas_ind hmono_ind]
  refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.ofReal_lt_top (r := C_inf * C_S₀ * C_tail))
  rw [lintegral_indicator (hU_meas n)]
  exact hbound n

private theorem localTateZetaAt_eq_eulerFactor_of_unramified (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} {s : ℂ} (hs : 0 < s.re) (hχ : χ.shift = 0)
    {v : HeightOneSpectrum (𝓞 K)} (hv_ram : v ∉ χ.ramifiedPlaces)
    (hv_fin : f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1) :
    localTateZetaAt v (f.finPart v) ((χ * HeckeCharacter.normPow K s).finiteComponent v) =
      (1 - primeIdealHeckeCharVal χ v * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹ := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hcond_χ : χ.conductorExponent v = 0 :=
    not_ne_iff.mp ((χ.mem_ramifiedPlaces_iff v).not.mp hv_ram)
  have hcond_c : (χ * HeckeCharacter.normPow K s).conductorExponent v = 0 := by
    rw [HeckeCharacter.conductorExponent_mul_normPow, hcond_χ]
  have hshift_c : 0 < (χ * HeckeCharacter.normPow K s).shift := by
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow, hχ, zero_add]; exact hs
  rw [hv_fin, localTateZetaAt_indicator_integers (χ * HeckeCharacter.normPow K s) hcond_c
    hshift_c hπ]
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

private theorem hasProd_localTateZetaAt_of_unitary (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS_ram : χ.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        localTateZetaAt v (f.finPart v) ((χ * HeckeCharacter.normPow K s).finiteComponent v))
      ((∏ v ∈ S, localTateZetaAt v (f.finPart v)
          ((χ * HeckeCharacter.normPow K s).finiteComponent v)) *
        partialHeckeL χ S s) := by
  classical
  have hpart := hasProd_partialHeckeL S χ hχ hs
  have hS : HasProd
      (fun v : HeightOneSpectrum (𝓞 K) ↦
        if v ∈ S then
          localTateZetaAt v (f.finPart v) ((χ * HeckeCharacter.normPow K s).finiteComponent v)
        else 1)
      (∏ v ∈ S, localTateZetaAt v (f.finPart v)
        ((χ * HeckeCharacter.normPow K s).finiteComponent v)) := by
    have h := hasProd_prod_of_ne_finset_one (s := S) (L := SummationFilter.unconditional _)
      (f := fun v : HeightOneSpectrum (𝓞 K) ↦
        if v ∈ S then
          localTateZetaAt v (f.finPart v) ((χ * HeckeCharacter.normPow K s).finiteComponent v)
        else 1)
      (fun v hv ↦ by simp [hv])
    rwa [Finset.prod_ite_mem, Finset.inter_self] at h
  refine (hS.mul hpart).congr_fun fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp [hv]
  · simp only [hv, ↓reduceIte, one_mul]
    exact localTateZetaAt_eq_eulerFactor_of_unramified f (zero_lt_one.trans hs) hχ
      (fun h ↦ hv (hS_ram h)) (hS_fin v hv)

private theorem tendsto_globalIdelicZeta_sIdelicZeta (f : FactorizableSchwartz K)
    {c : HeckeCharacter K} (hc : 1 < c.shift)
    {S : ℕ → Finset (HeightOneSpectrum (𝓞 K))}
    (hS_fin : ∀ n, ∀ v ∉ S n,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    (hS_ram : ∀ n, c.ramifiedPlaces ⊆ S n)
    (hS_top : Filter.Tendsto S Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ archimedeanZeta f.infPart c *
        ∏ v ∈ S n, localTateZetaAt v (f.finPart v) (c.finiteComponent v))
      Filter.atTop (𝓝 (globalIdelicZeta f c)) := by
  let _ : MeasurableSpace (IdeleGroup (𝓞 K) K) := borel _
  have _ : BorelSpace (IdeleGroup (𝓞 K) K) := ⟨rfl⟩
  let Φ : IdeleGroup (𝓞 K) K → ℂ :=
    fun x ↦ f (x : AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk x) : ℂ)
  let U : ℕ → Set (IdeleGroup (𝓞 K) K) :=
    fun n ↦ (sIdeles K (S n : Set (HeightOneSpectrum (𝓞 K))) : Set (IdeleGroup (𝓞 K) K))
  have hint := integrable_globalIdelicZeta f hc
  have hlim : Filter.Tendsto
      (fun n ↦ ∫ x, (U n).indicator Φ x ∂(ideleMulHaar K))
      Filter.atTop (𝓝 (∫ x, Φ x ∂(ideleMulHaar K))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Φ x‖) ?_ hint.norm ?_ ?_
    · exact fun n ↦ hint.aestronglyMeasurable.indicator
        (isOpen_sIdeles (S n : Set (HeightOneSpectrum (𝓞 K)))).measurableSet
    · refine fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ U n
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      obtain ⟨F, -, hF⟩ := exists_finset_mem_sIdeles (K := K) (L := K) ∅ x
      obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hS_top F
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      rw [Set.indicator_of_mem (sIdeles_mono (Finset.coe_subset.mpr (hN n hn)) hF)]
  refine hlim.congr fun n ↦ ?_
  rw [integral_indicator (isOpen_sIdeles (S n : Set (HeightOneSpectrum (𝓞 K)))).measurableSet]
  have hFG : ∀ x : sIdeles K (S n : Set (HeightOneSpectrum (𝓞 K))),
      Φ x.1 = factorizableSFunc (S n) f.infPart f.finPart (SIdelesGroup.proj (S n) x) *
        (c.sComponent (S n) (SIdelesGroup.proj (S n) x) : ℂ) := fun x ↦ by
    change f (x.1 : AdeleRing (𝓞 K) K) * (c (QuotientGroup.mk x.1) : ℂ) = _
    rw [f.toFun_of_mem_sIdeles (hS_fin n) x.2, c.sComponent_proj_eq (hS_ram n) x]
  rw [setIntegral_sIdeles_eq_sIdelicZeta (S n)
    (G := fun g ↦ factorizableSFunc (S n) f.infPart f.finPart g * (c.sComponent (S n) g : ℂ)) hFG]
  exact sIdelicZeta_factorizable (S n) f.infPart f.finPart
    (fun v _ ↦ f.finPart_mem_localSchwartz v) (zero_lt_one.trans hc)

/-- **Unconditional convergence of the local Euler product**: for any `f : FactorizableSchwartz K`
and any Hecke character `c` with `1 < c.shift`, the family of local Tate zeta integrals
`v ↦ localTateZetaAt v (f.finPart v) (c.finiteComponent v)` is multipliable. -/
theorem multipliable_localTateZetaAt (f : FactorizableSchwartz K) {c : HeckeCharacter K}
    (hc : 1 < c.shift) :
    Multipliable fun v : HeightOneSpectrum (𝓞 K) ↦
      localTateZetaAt v (f.finPart v) (c.finiteComponent v) := by
  classical
  have hprod := hasProd_localTateZetaAt_of_unitary f c.shift_unitaryPart
    (S := f.supportFinset ∪ c.unitaryPart.ramifiedPlaces) Finset.subset_union_right
    (fun v hv ↦ f.eq_indicator_of_notMem_supportFinset fun h ↦ hv (Finset.mem_union_left _ h))
    (s := (c.shift : ℂ)) (by simpa using hc)
  rw [c.unitaryPart_mul_normPow_shift] at hprod
  exact hprod.multipliable

/-- **Tate's global factorization into `S`-idelic zeta integral and partial Hecke L-function**:
for `f : FactorizableSchwartz K`, a unitary Hecke character `χ`, a finite set `S` containing all
ramified places of `χ` and all places where `f.finPart v ≠ 1_{𝒪_v}`, and `1 < s.re`,
`globalIdelicZeta f (χ * ‖·‖ ^ s) = sIdelicZeta S ... * partialHeckeL χ S s`. -/
theorem globalIdelicZeta_eq_sIdelicZeta_mul_partialHeckeL (f : FactorizableSchwartz K)
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS_ram : χ.ramifiedPlaces ⊆ S)
    (hS_fin : ∀ v ∉ S,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1)
    {s : ℂ} (hs : 1 < s.re) :
    globalIdelicZeta f (χ * HeckeCharacter.normPow K s) =
      sIdelicZeta S (factorizableSFunc S f.infPart f.finPart)
        ((χ * HeckeCharacter.normPow K s).sComponent S) * partialHeckeL χ S s := by
  let c : HeckeCharacter K := χ * HeckeCharacter.normPow K s
  have hc : 1 < c.shift := by
    rw [show c = χ * HeckeCharacter.normPow K s from rfl, HeckeCharacter.shift_mul,
      HeckeCharacter.shift_normPow, hχ, zero_add]
    exact hs
  obtain ⟨S_seq, hS_sub, -, hS_top⟩ := exists_monotone_finset_exhaustion S
  have hlim1 := tendsto_globalIdelicZeta_sIdelicZeta f hc
    (fun n v hv ↦ hS_fin v fun h ↦ hv (hS_sub n h))
    (fun n ↦ by
      rw [show c = χ * HeckeCharacter.normPow K s from rfl,
        HeckeCharacter.ramifiedPlaces_mul_normPow]
      exact hS_ram.trans (hS_sub n))
    hS_top
  have hlim2 : Filter.Tendsto
      (fun n ↦ archimedeanZeta f.infPart c *
        ∏ v ∈ S_seq n, localTateZetaAt v (f.finPart v) (c.finiteComponent v))
      Filter.atTop
      (𝓝 (archimedeanZeta f.infPart c *
        ((∏ v ∈ S, localTateZetaAt v (f.finPart v) (c.finiteComponent v)) *
          partialHeckeL χ S s))) :=
    ((hasProd_localTateZetaAt_of_unitary f hχ hS_ram hS_fin hs).comp hS_top).const_mul
      (archimedeanZeta f.infPart c)
  rw [tendsto_nhds_unique hlim1 hlim2, ← mul_assoc,
    ← sIdelicZeta_factorizable S f.infPart f.finPart
      (fun v _ ↦ f.finPart_mem_localSchwartz v) (zero_lt_one.trans hc)]

/-- **Global Euler product factorization of `globalIdelicZeta`**: for any
`f : FactorizableSchwartz K` and any Hecke character `c` with `1 < c.shift`,
`globalIdelicZeta f c = archimedeanZeta f.infPart c * ∏' v, localTateZetaAt v (f.finPart v) c_v`.
-/
theorem globalIdelicZeta_eq_archimedeanZeta_mul_tprod (f : FactorizableSchwartz K)
    {c : HeckeCharacter K} (hc : 1 < c.shift) :
    globalIdelicZeta f c =
      archimedeanZeta f.infPart c *
        ∏' v : HeightOneSpectrum (𝓞 K),
          localTateZetaAt v (f.finPart v) (c.finiteComponent v) := by
  classical
  let S₀ : Finset (HeightOneSpectrum (𝓞 K)) := f.supportFinset ∪ c.unitaryPart.ramifiedPlaces
  have hS_fin : ∀ v ∉ S₀,
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 :=
    fun v hv ↦ f.eq_indicator_of_notMem_supportFinset fun h ↦ hv (Finset.mem_union_left _ h)
  have hprod := hasProd_localTateZetaAt_of_unitary f c.shift_unitaryPart
    Finset.subset_union_right hS_fin (s := (c.shift : ℂ)) (by simpa using hc)
  have hglob := globalIdelicZeta_eq_sIdelicZeta_mul_partialHeckeL f c.shift_unitaryPart
    Finset.subset_union_right hS_fin (s := (c.shift : ℂ)) (by simpa using hc)
  rw [c.unitaryPart_mul_normPow_shift] at hprod hglob
  rw [hglob, sIdelicZeta_factorizable S₀ f.infPart f.finPart
      (fun v _ ↦ f.finPart_mem_localSchwartz v) (zero_lt_one.trans hc),
    mul_assoc, hprod.tprod_eq]

end TauCeti.GlobalNumberFields

namespace NumberField.IdelicZeta

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- Every `f : FactorizableSchwartz K` with `f.supportFinset = ∅` agrees pointwise on
`AdeleRing (𝓞 K) K` with `AdelicSchwartz.ofBasis ⟨f.infPart, 0, 1, 0⟩`. -/
theorem factorizableSchwartz_apply_eq_ofBasis_of_supportFinset_empty
    {f : FactorizableSchwartz K} (hf : f.supportFinset = ∅) (x : AdeleRing (𝓞 K) K) :
    f x = AdelicSchwartz.ofBasis ⟨f.infPart, 0, 1, 0⟩ x := by
  have hfin : ∀ v : HeightOneSpectrum (𝓞 K),
      f.finPart v = (v.adicCompletionIntegers K : Set (v.adicCompletion K)).indicator 1 :=
    fun v ↦ f.eq_indicator_of_notMem_supportFinset (by simp [hf])
  rw [FactorizableSchwartz.apply_eq, AdelicSchwartz.ofBasis_apply, AdelicBasisElem.eval_def]
  have hmem : x ∈ {y : AdeleRing (𝓞 K) K |
      (((1 : (FiniteAdeleRing (𝓞 K) K)ˣ)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).1 * (y.2 - 0)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K} ↔
      ∀ v : HeightOneSpectrum (𝓞 K), x.2 v ∈ (v.adicCompletionIntegers K : Set _) := by
    simp [FiniteAdeleRing.mem_integralAdeles]
  by_cases hx : ∀ v : HeightOneSpectrum (𝓞 K), x.2 v ∈ (v.adicCompletionIntegers K : Set _)
  · rw [Set.indicator_of_mem (hmem.mpr hx), zero_mul, finiteAddChar_zero, mul_one,
      finprod_eq_one_of_forall_eq_one fun v ↦ by rw [hfin v, Set.indicator_of_mem (hx v)]; rfl,
      mul_one]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx)]
    obtain ⟨v₀, hv₀⟩ := not_forall.mp hx
    have hzero : f.finPart v₀ (x.2 v₀) = 0 := by rw [hfin v₀, Set.indicator_of_notMem hv₀]
    rw [finprod_eq_prod_of_mulSupport_subset _
        (fun v hv ↦ (f.finite_mulSupport_finPart x).mem_toFinset.mpr hv),
      Finset.prod_eq_zero ((f.finite_mulSupport_finPart x).mem_toFinset.mpr
        (by rw [Function.mem_mulSupport, hzero]; exact zero_ne_one)) hzero, mul_zero]

/-- Pointwise agreement of `FactorizableSchwartz.standardGaussian K` with
`AdelicSchwartz.gaussian K` on `AdeleRing (𝓞 K) K`. -/
theorem standardGaussian_apply_eq_adelicSchwartz_gaussian (x : AdeleRing (𝓞 K) K) :
    (FactorizableSchwartz.standardGaussian K) x = AdelicSchwartz.gaussian K x := by
  rw [factorizableSchwartz_apply_eq_ofBasis_of_supportFinset_empty
      FactorizableSchwartz.standardGaussian_supportFinset x,
    FactorizableSchwartz.standardGaussian_infPart, AdelicSchwartz.gaussian_def]

/-- On `standardGaussian K`, `ideleGroupZetaIntegral` integrates `AdelicSchwartz.gaussian K`
against the Euler-product Haar measure `ideleMulHaar K` on `IdeleGroup (𝓞 K) K`. -/
theorem ideleGroupZetaIntegral_standardGaussian_eq_integral_adelicSchwartz_gaussian
    (c : HeckeCharacter K) :
    ideleGroupZetaIntegral (FactorizableSchwartz.standardGaussian K) c =
      @MeasureTheory.integral _ _ _ _ (borel _) (ideleMulHaar K)
        fun x ↦ AdelicSchwartz.gaussian K (x : AdeleRing (𝓞 K) K) *
          (c (QuotientGroup.mk x) : ℂ) := by
  simp_rw [ideleGroupZetaIntegral, ← standardGaussian_apply_eq_adelicSchwartz_gaussian]

end NumberField.IdelicZeta
