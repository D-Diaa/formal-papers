/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# S-local adele ring, idele group, norm splitting, and S-unit cocompactness

For a number field `K` and a finite set `S` of finite places of `K`, the `S`-local adele ring is
`𝔸_{K, S} = K_∞ × ∏_{v ∈ S} K_v` (`NumberField.AdelicTheta.Sec243.SLocalAdeleRing`), and the
`S`-local idele group is its unit group `𝔸_{K, S}ˣ`
(`NumberField.AdelicTheta.Sec243.SLocalIdeleGroup`). Both are locally compact, Hausdorff, and
second countable.

The `S`-local idele norm `|·|_{K, S} : 𝔸_{K, S}ˣ →* ℝ>0`
(`NumberField.AdelicTheta.Sec243.sLocalIdeleNorm`) multiplies the normalized archimedean
absolute values at every infinite place by the `v`-adic norms at every `v ∈ S`. Its kernel is the
closed norm-one subgroup `(𝔸_{K, S}ˣ)¹` (`NumberField.AdelicTheta.Sec243.sLocalIdeleNormOne`).
Scaling every infinite coordinate uniformly by the positive real number `t ^ ([K : ℚ]⁻¹)` and
acting trivially at `S` gives a canonical continuous section `ℝ>0 →ₜ* 𝔸_{K, S}ˣ`
(`NumberField.AdelicTheta.Sec243.sLocalNormSection`) whose action on the Minkowski mixed space
is real scalar multiplication (`ringEquiv_mixedSpace_sLocalNormSection_mul`), yielding a
topological group splitting `𝔸_{K, S}ˣ ≃ₜ* (𝔸_{K, S}ˣ)¹ × ℝ>0` (`sLocalNormOneProdEquiv`).

By the product formula for `S`-units, the diagonal embedding of the `S`-units lands inside the
norm-one subgroup (`sUnitNormOneEmbedding`). Cocompactness of the `S`-unit logarithmic lattice
produces a compact subset `E ⊆ (𝔸_{K, S}ˣ)¹` with nonempty interior whose `S`-unit translates
cover `(𝔸_{K, S}ˣ)¹` (`exists_isCompact_sLocalIdeleNormOne_sUnit_cover`), and every compact subset
of `(𝔸_{K, S}ˣ)¹` has uniform positive lower and upper bounds on all local norms and on the
Minkowski mixed-space action (`exists_bounds_of_isCompact_sLocalIdeleNormOne`).

## Main definitions

* `NumberField.AdelicTheta.Sec243.SLocalFiniteRing`: the finite-place product `∏_{v ∈ S} K_v`.
* `NumberField.AdelicTheta.Sec243.SLocalAdeleRing`: the `S`-local adele ring
  `K_∞ × ∏_{v ∈ S} K_v`.
* `NumberField.AdelicTheta.Sec243.SLocalIdeleGroup`: the `S`-local idele group `(𝔸_{K, S})ˣ`.
* `NumberField.AdelicTheta.Sec243.sLocalIdeleNorm`: the `S`-local idele norm `𝔸_{K, S}ˣ →* ℝ>0`.
* `NumberField.AdelicTheta.Sec243.sLocalIdeleNormOne`: the closed norm-one subgroup
  `(𝔸_{K, S}ˣ)¹`.
* `NumberField.AdelicTheta.Sec243.sLocalNormSection`: the canonical diagonal real section
  `ℝ>0 →ₜ* 𝔸_{K, S}ˣ`.
* `NumberField.AdelicTheta.Sec243.sLocalNormOneProdEquiv`: the topological group splitting
  `𝔸_{K, S}ˣ ≃ₜ* (𝔸_{K, S}ˣ)¹ × ℝ>0`.
* `NumberField.AdelicTheta.Sec243.sUnitEmbedding` and
  `NumberField.AdelicTheta.Sec243.sUnitNormOneEmbedding`: the diagonal embeddings of the
  `S`-units into `𝔸_{K, S}ˣ` and `(𝔸_{K, S}ˣ)¹`.

## Main results

* `NumberField.AdelicTheta.Sec243.continuous_sLocalIdeleNorm`: the `S`-local idele norm is
  continuous.
* `NumberField.AdelicTheta.Sec243.isClosed_sLocalIdeleNormOne`: the norm-one subgroup is closed.
* `NumberField.AdelicTheta.Sec243.ringEquiv_mixedSpace_sLocalNormSection_mul`: multiplication by
  the canonical section acts on the mixed space by scalar multiplication by `t ^ ([K : ℚ]⁻¹)`.
* `NumberField.AdelicTheta.Sec243.sLocalIdeleNorm_sLocalNormSection` and
  `NumberField.AdelicTheta.Sec243.sLocalIdeleNorm_surjective`: the section is right inverse to
  the norm.
* `NumberField.AdelicTheta.Sec243.sLocalIdeleNorm_sUnitEmbedding`: every `S`-unit has `S`-local
  idele norm `1`.
* `NumberField.AdelicTheta.Sec243.exists_isCompact_sLocalIdeleNormOne_sUnit_cover`: existence of
  a compact subset of `(𝔸_{K, S}ˣ)¹` with nonempty interior whose `S`-unit translates cover
  `(𝔸_{K, S}ˣ)¹`.
* `NumberField.AdelicTheta.Sec243.exists_bounds_of_isCompact_sLocalIdeleNormOne`: uniform
  positive lower and upper bounds on local norms and on the mixed-space action over any compact
  subset of `(𝔸_{K, S}ˣ)¹`.

## Source correspondence

Reusable local-adelic infrastructure for adelic theta integrals over a finite set of places `S`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal

namespace NumberField.AdelicTheta.Sec243

/-! ### S-local adele ring and S-local idele group -/

/-- The finite-place component `∏_{v ∈ S} K_v` of the `S`-local adele ring of `K`. -/
abbrev SLocalFiniteRing (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ∀ v : S, v.1.adicCompletion K

/-- The `S`-local adele ring `K_∞ × ∏_{v ∈ S} K_v` of a number field `K`. -/
abbrev SLocalAdeleRing (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  NumberField.InfiniteAdeleRing K × SLocalFiniteRing K S

/-- The `S`-local idele group `(K_∞ × ∏_{v ∈ S} K_v)ˣ` of a number field `K`. -/
abbrev SLocalIdeleGroup (K : Type*) [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (SLocalAdeleRing K S)ˣ

section

variable {K : Type*} [Field K] [NumberField K]

/-- The infinite adele ring of a number field is second countable, via its homeomorphism with the
Minkowski mixed space. -/
instance instSecondCountableTopologyInfiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing K) :=
  (InfiniteAdeleRing.homeomorphMixedSpace K).secondCountableTopology

/-- The `S`-local idele group of a number field is second countable. -/
instance instSecondCountableTopologySLocalIdeleGroup
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SecondCountableTopology (SLocalIdeleGroup K S) := by
  have : SecondCountableTopology (SLocalAdeleRing K S)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.isInducing.secondCountableTopology

/-- The `S`-local idele group of a number field is Hausdorff. -/
instance instT2SpaceSLocalIdeleGroup (S : Finset (HeightOneSpectrum (𝓞 K))) :
    T2Space (SLocalIdeleGroup K S) :=
  Units.isEmbedding_embedProduct.t2Space

/- Verify local compactness, Hausdorffness, and second countability on all three carriers. -/
example (S : Finset (HeightOneSpectrum (𝓞 K))) : LocallyCompactSpace (SLocalFiniteRing K S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 K))) : T2Space (SLocalFiniteRing K S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 K))) : SecondCountableTopology (SLocalFiniteRing K S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 K))) : LocallyCompactSpace (SLocalAdeleRing K S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 K))) : T2Space (SLocalAdeleRing K S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 K))) : SecondCountableTopology (SLocalAdeleRing K S) :=
  inferInstance

example (S : Finset (HeightOneSpectrum (𝓞 K))) : LocallyCompactSpace (SLocalIdeleGroup K S) :=
  inferInstance

/-! ### The S-local idele norm and its norm-one subgroup -/

private lemma sLocalIdeleGroup_fst_mul_inv {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) (w : InfinitePlace K) :
    (g : SLocalAdeleRing K S).1 w * ((g⁻¹ : SLocalIdeleGroup K S) :
      SLocalAdeleRing K S).1 w = 1 := by
  have h : (g : SLocalAdeleRing K S) * ((g⁻¹ : SLocalIdeleGroup K S) : SLocalAdeleRing K S) = 1 :=
    g.mul_inv
  exact congrFun (congrArg Prod.fst h) w

private lemma sLocalIdeleGroup_snd_mul_inv {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) (v : S) :
    (g : SLocalAdeleRing K S).2 v * ((g⁻¹ : SLocalIdeleGroup K S) :
      SLocalAdeleRing K S).2 v = 1 := by
  have h : (g : SLocalAdeleRing K S) * ((g⁻¹ : SLocalIdeleGroup K S) : SLocalAdeleRing K S) = 1 :=
    g.mul_inv
  exact congrFun (congrArg Prod.snd h) v

private lemma sLocalIdeleGroup_fst_ne_zero {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) (w : InfinitePlace K) :
    (g : SLocalAdeleRing K S).1 w ≠ 0 := by
  intro h0
  have hmul := sLocalIdeleGroup_fst_mul_inv g w
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

private lemma sLocalIdeleGroup_snd_ne_zero {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) (v : S) :
    (g : SLocalAdeleRing K S).2 v ≠ 0 := by
  intro h0
  have hmul := sLocalIdeleGroup_snd_mul_inv g v
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

private lemma completionNormalizedAbsValue_sLocalIdele_pos
    {S : Finset (HeightOneSpectrum (𝓞 K))} (g : SLocalIdeleGroup K S) (w : InfinitePlace K) :
    0 < completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) := by
  rw [completionNormalizedAbsValue_apply]
  exact pow_pos (norm_pos_iff.mpr (sLocalIdeleGroup_fst_ne_zero g w)) _

private lemma norm_sLocalIdele_snd_pos {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) (v : S) :
    0 < ‖(g : SLocalAdeleRing K S).2 v‖ :=
  norm_pos_iff.mpr (sLocalIdeleGroup_snd_ne_zero g v)

private def sLocalIdeleNormAux {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) : ℝ :=
  (∏ w : InfinitePlace K, completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w)) *
    ∏ v : S, ‖(g : SLocalAdeleRing K S).2 v‖

private lemma sLocalIdeleNormAux_nonneg {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) : 0 ≤ sLocalIdeleNormAux g :=
  mul_nonneg
    (Finset.prod_nonneg fun w _ ↦ (completionNormalizedAbsValue_sLocalIdele_pos g w).le)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma sLocalIdeleNormAux_one {S : Finset (HeightOneSpectrum (𝓞 K))} :
    sLocalIdeleNormAux (1 : SLocalIdeleGroup K S) = 1 := by
  have hinf : ∀ w : InfinitePlace K,
      completionNormalizedAbsValue w (((1 : SLocalIdeleGroup K S) : SLocalAdeleRing K S).1 w) =
        1 := fun w ↦ by
    change completionNormalizedAbsValue w (1 : w.Completion) = 1
    exact map_one _
  have hfin : ∀ v : S,
      ‖((1 : SLocalIdeleGroup K S) : SLocalAdeleRing K S).2 v‖ = 1 := fun v ↦ by
    change ‖(1 : v.1.adicCompletion K)‖ = 1
    exact norm_one
  rw [sLocalIdeleNormAux, Finset.prod_eq_one fun w _ ↦ hinf w,
    Finset.prod_eq_one fun v _ ↦ hfin v, mul_one]

private lemma sLocalIdeleNormAux_mul {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g h : SLocalIdeleGroup K S) :
    sLocalIdeleNormAux (g * h) = sLocalIdeleNormAux g * sLocalIdeleNormAux h := by
  have hinf : ∀ w : InfinitePlace K,
      completionNormalizedAbsValue w (((g * h : SLocalIdeleGroup K S) : SLocalAdeleRing K S).1 w) =
        completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) *
          completionNormalizedAbsValue w ((h : SLocalAdeleRing K S).1 w) := fun w ↦ by
    change completionNormalizedAbsValue w
        ((g : SLocalAdeleRing K S).1 w * (h : SLocalAdeleRing K S).1 w) = _
    exact map_mul _ _ _
  have hfin : ∀ v : S,
      ‖((g * h : SLocalIdeleGroup K S) : SLocalAdeleRing K S).2 v‖ =
        ‖(g : SLocalAdeleRing K S).2 v‖ * ‖(h : SLocalAdeleRing K S).2 v‖ := fun v ↦ by
    change ‖(g : SLocalAdeleRing K S).2 v * (h : SLocalAdeleRing K S).2 v‖ = _
    exact norm_mul _ _
  simp only [sLocalIdeleNormAux, hinf, hfin, Finset.prod_mul_distrib]
  ring

variable (K) in
private lemma continuous_sLocalIdeleNormAux (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (sLocalIdeleNormAux (K := K) (S := S)) := by
  have hinf : Continuous fun g : SLocalIdeleGroup K S ↦
      ∏ w : InfinitePlace K, completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) :=
    continuous_finsetProd _ fun w _ ↦
      (continuous_completionNormalizedAbsValue w).comp <|
        ((continuous_apply w).comp continuous_fst).comp Units.continuous_val
  have hfin : Continuous fun g : SLocalIdeleGroup K S ↦
      ∏ v : S, ‖(g : SLocalAdeleRing K S).2 v‖ :=
    continuous_finsetProd _ fun v _ ↦
      continuous_norm.comp <|
        ((continuous_apply v).comp continuous_snd).comp Units.continuous_val
  exact hinf.mul hfin

variable (K) in
/-- The `S`-local idele norm `|·|_{K, S} : 𝔸_{K, S}ˣ →* ℝ>0`, multiplying the normalized
archimedean absolute values at all infinite places by the `v`-adic norms at all `v ∈ S`. -/
def sLocalIdeleNorm (S : Finset (HeightOneSpectrum (𝓞 K))) : SLocalIdeleGroup K S →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (sLocalIdeleNormAux g).toNNReal
      map_one' := by rw [sLocalIdeleNormAux_one, Real.toNNReal_one]
      map_mul' g h := by
        rw [sLocalIdeleNormAux_mul, Real.toNNReal_mul (sLocalIdeleNormAux_nonneg g)] }

/-- The `S`-local idele norm evaluated as a real number is the product of the normalized
archimedean absolute values and the `v`-adic norms for `v ∈ S`. -/
theorem coe_sLocalIdeleNorm {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) :
    ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace K, completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w)) *
        ∏ v : S, ‖(g : SLocalAdeleRing K S).2 v‖ :=
  Real.coe_toNNReal _ (sLocalIdeleNormAux_nonneg g)

/-- The `S`-local idele norm of every `S`-local idele is strictly positive. -/
theorem sLocalIdeleNorm_pos {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) :
    0 < ((sLocalIdeleNorm K S g : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (sLocalIdeleNorm K S g).ne_zero.bot_lt

variable (K) in
/-- The `S`-local idele norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_sLocalIdeleNorm (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (sLocalIdeleNorm K S) := by
  have h : Continuous fun g : SLocalIdeleGroup K S ↦ (sLocalIdeleNorm K S g : ℝ≥0) :=
    continuous_real_toNNReal.comp (continuous_sLocalIdeleNormAux K S)
  exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ by simp⟩

variable (K) in
/-- The norm-one subgroup `(𝔸_{K, S}ˣ)¹` of the `S`-local idele group, defined as the kernel of
`sLocalIdeleNorm K S`. -/
def sLocalIdeleNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (SLocalIdeleGroup K S) :=
  (sLocalIdeleNorm K S).ker

@[simp]
theorem mem_sLocalIdeleNormOne_iff {S : Finset (HeightOneSpectrum (𝓞 K))}
    {g : SLocalIdeleGroup K S} :
    g ∈ sLocalIdeleNormOne K S ↔ sLocalIdeleNorm K S g = 1 :=
  MonoidHom.mem_ker

variable (K) in
/-- The norm-one subgroup `(𝔸_{K, S}ˣ)¹` is closed in the `S`-local idele group. -/
theorem isClosed_sLocalIdeleNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsClosed (sLocalIdeleNormOne K S : Set (SLocalIdeleGroup K S)) :=
  isClosed_singleton.preimage (continuous_sLocalIdeleNorm K S)

/-- The norm-one subgroup `(𝔸_{K, S}ˣ)¹` is locally compact, as a closed subgroup of the locally
compact `S`-local idele group. -/
instance instLocallyCompactSpaceSLocalIdeleNormOne
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (sLocalIdeleNormOne K S) :=
  (isClosed_sLocalIdeleNormOne K S).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-! ### Canonical 1-parameter section and topological splitting -/

variable (K) in
private def sLocalNormSectionHom (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ℝ≥0 →* SLocalAdeleRing K S where
  toFun r :=
    (fun w : InfinitePlace K ↦
        InfinitePlace.Completion.ofReal w (((r ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ)),
      1)
  map_one' := by
    refine Prod.ext (funext fun w ↦ ?_) rfl
    change InfinitePlace.Completion.ofReal w
        (((1 ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ)) = (1 : w.Completion)
    simp
  map_mul' r₁ r₂ := by
    refine Prod.ext (funext fun w ↦ ?_) (one_mul 1).symm
    change InfinitePlace.Completion.ofReal w
        (((r₁ * r₂) ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ) =
      InfinitePlace.Completion.ofReal w ((r₁ ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ) *
        InfinitePlace.Completion.ofReal w ((r₂ ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ)
    rw [NNReal.mul_rpow, NNReal.coe_mul, map_mul]

variable (K) in
private lemma continuous_sLocalNormSectionHom (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (sLocalNormSectionHom K S) := by
  have hinf : Continuous fun r : ℝ≥0 ↦
      (fun w : InfinitePlace K ↦
        InfinitePlace.Completion.ofReal w (((r ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ)) :
        InfiniteAdeleRing K) :=
    continuous_pi fun w ↦
      (InfinitePlace.Completion.continuous_ofReal w).comp <|
        NNReal.continuous_coe.comp <| NNReal.continuous_rpow_const (by positivity)
  exact hinf.prodMk continuous_const

variable (K) in
/-- The canonical continuous `1`-parameter section `ℝ>0 →ₜ* 𝔸_{K, S}ˣ`, acting by the positive
real scalar `t ^ ([K : ℚ]⁻¹)` at every infinite place and by `1` at every finite place in `S`. -/
def sLocalNormSection (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ℝ≥0ˣ →ₜ* SLocalIdeleGroup K S where
  toMonoidHom := Units.map (sLocalNormSectionHom K S)
  continuous_toFun := Continuous.units_map _ (continuous_sLocalNormSectionHom K S)

@[simp]
theorem sLocalNormSection_fst_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ℝ≥0ˣ) (w : InfinitePlace K) :
    (sLocalNormSection K S t : SLocalAdeleRing K S).1 w =
      InfinitePlace.Completion.ofReal w (((t : ℝ≥0) ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ) := by
  rfl

@[simp]
theorem sLocalNormSection_snd_apply {S : Finset (HeightOneSpectrum (𝓞 K))}
    (t : ℝ≥0ˣ) (v : S) :
    (sLocalNormSection K S t : SLocalAdeleRing K S).2 v = 1 := by
  rfl

/-- Under `InfiniteAdeleRing.ringEquiv_mixedSpace K`, multiplying an infinite adele by the
archimedean part of `sLocalNormSection K S t` is real scalar multiplication by
`t ^ ([K : ℚ]⁻¹)`. -/
theorem ringEquiv_mixedSpace_sLocalNormSection_mul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (t : ℝ≥0ˣ) (x : InfiniteAdeleRing K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((sLocalNormSection K S t : SLocalAdeleRing K S).1 * x) =
      ((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹ •
        InfiniteAdeleRing.ringEquiv_mixedSpace K x := by
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · change InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        ((sLocalNormSection K S t : SLocalAdeleRing K S).1 w.1 * x w.1) =
      ((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹ •
        InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (x w.1)
    rw [map_mul, sLocalNormSection_fst_apply,
      InfinitePlace.Completion.extensionEmbeddingOfIsReal_ofReal w.2, NNReal.coe_rpow,
      smul_eq_mul]
  · change InfinitePlace.Completion.extensionEmbedding w.1
        ((sLocalNormSection K S t : SLocalAdeleRing K S).1 w.1 * x w.1) =
      ((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ K : ℝ)⁻¹ •
        InfinitePlace.Completion.extensionEmbedding w.1 (x w.1)
    rw [map_mul, sLocalNormSection_fst_apply,
      InfinitePlace.Completion.extensionEmbedding_ofReal w.1, NNReal.coe_rpow, Complex.real_smul]

variable (K) in
/-- The canonical section is right inverse to the `S`-local idele norm. -/
@[simp]
theorem sLocalIdeleNorm_sLocalNormSection (S : Finset (HeightOneSpectrum (𝓞 K))) (t : ℝ≥0ˣ) :
    sLocalIdeleNorm K S (sLocalNormSection K S t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sLocalIdeleNorm]
  have hfin : (∏ v : S, ‖(sLocalNormSection K S t : SLocalAdeleRing K S).2 v‖) = 1 := by
    simp
  rw [hfin, mul_one]
  calc
    ∏ w : InfinitePlace K,
        completionNormalizedAbsValue w ((sLocalNormSection K S t : SLocalAdeleRing K S).1 w)
      = ∏ w : InfinitePlace K,
          (((t : ℝ≥0) ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ) ^ w.mult := by
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          rw [sLocalNormSection_fst_apply, completionNormalizedAbsValue_ofReal, NNReal.abs_eq]
    _ = (((t : ℝ≥0) ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ) ^
          ∑ w : InfinitePlace K, w.mult := Finset.prod_pow_eq_pow_sum _ _ _
    _ = (((t : ℝ≥0) ^ (Module.finrank ℚ K : ℝ)⁻¹ : ℝ≥0) : ℝ) ^ Module.finrank ℚ K := by
          rw [InfinitePlace.sum_mult_eq]
    _ = (t : ℝ≥0) := by
          rw [← NNReal.coe_pow, NNReal.rpow_inv_natCast_pow _ Module.finrank_pos.ne']

variable (K) in
/-- The `S`-local idele norm is surjective onto `ℝ>0`. -/
theorem sLocalIdeleNorm_surjective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (sLocalIdeleNorm K S) :=
  Function.RightInverse.surjective (sLocalIdeleNorm_sLocalNormSection K S)

variable (K) in
/-- The canonical topological group splitting `𝔸_{K, S}ˣ ≃ₜ* (𝔸_{K, S}ˣ)¹ × ℝ>0` induced by the
`S`-local idele norm and its diagonal real section `sLocalNormSection K S`. -/
def sLocalNormOneProdEquiv (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SLocalIdeleGroup K S ≃ₜ* sLocalIdeleNormOne K S × ℝ≥0ˣ :=
  let f : SLocalIdeleGroup K S →ₜ* ℝ≥0ˣ :=
    .mk (sLocalIdeleNorm K S) (continuous_sLocalIdeleNorm K S)
  have hs : Function.RightInverse (sLocalNormSection K S) f :=
    sLocalIdeleNorm_sLocalNormSection K S
  have hN (g : SLocalIdeleGroup K S) : g ∈ sLocalIdeleNormOne K S ↔ f g = 1 :=
    mem_sLocalIdeleNormOne_iff
  ContinuousMulEquiv.kerProdOfRightInverse f (sLocalNormSection K S) hs hN

@[simp]
theorem coe_sLocalNormOneProdEquiv_fst {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) :
    ((sLocalNormOneProdEquiv K S g).1 : SLocalIdeleGroup K S) =
      g * (sLocalNormSection K S (sLocalIdeleNorm K S g))⁻¹ := by
  rw [sLocalNormOneProdEquiv, ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst]
  rfl

@[simp]
theorem sLocalNormOneProdEquiv_snd {S : Finset (HeightOneSpectrum (𝓞 K))}
    (g : SLocalIdeleGroup K S) :
    (sLocalNormOneProdEquiv K S g).2 = sLocalIdeleNorm K S g := by
  rw [sLocalNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_apply_snd]
  rfl

@[simp]
theorem sLocalNormOneProdEquiv_symm_apply {S : Finset (HeightOneSpectrum (𝓞 K))}
    (p : sLocalIdeleNormOne K S × ℝ≥0ˣ) :
    (sLocalNormOneProdEquiv K S).symm p = p.1 * sLocalNormSection K S p.2 := by
  rw [sLocalNormOneProdEquiv, ContinuousMulEquiv.kerProdOfRightInverse_symm_apply]

/-! ### Diagonal embedding of S-units -/

variable (K) in
/-- The diagonal embedding of the `S`-units of `K` into the `S`-local idele group `𝔸_{K, S}ˣ`. -/
def sUnitEmbedding (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) →* SLocalIdeleGroup K S :=
  (Units.map (RingHom.prod (algebraMap K (InfiniteAdeleRing K))
      (RingHom.pi fun v : S ↦ algebraMap K (v.1.adicCompletion K))).toMonoidHom).comp
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).subtype

@[simp]
theorem sUnitEmbedding_fst_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (w : InfinitePlace K) :
    (sUnitEmbedding K S u : SLocalAdeleRing K S).1 w =
      algebraMap K w.Completion ((u : Kˣ) : K) := by
  rfl

@[simp]
theorem sUnitEmbedding_snd_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (v : S) :
    (sUnitEmbedding K S u : SLocalAdeleRing K S).2 v =
      algebraMap K (v.1.adicCompletion K) ((u : Kˣ) : K) := by
  rfl

private lemma norm_algebraMap_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    ‖algebraMap K (v.adicCompletion K) x‖ = FinitePlace.mk v x := by
  rw [FinitePlace.mk_apply, FinitePlace.embedding_apply,
    HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
    Algebra.algebraMap_self_apply]

/-- **The product formula for `S`-units**: every `S`-unit has `S`-local idele norm `1`. -/
@[simp]
theorem sLocalIdeleNorm_sUnitEmbedding (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    sLocalIdeleNorm K S (sUnitEmbedding K S u) = 1 := by
  apply Units.ext
  apply NNReal.eq
  have hpos : 0 < ((sLocalIdeleNorm K S (sUnitEmbedding K S u) : ℝ≥0) : ℝ) :=
    sLocalIdeleNorm_pos (sUnitEmbedding K S u)
  have hx : ((u : Kˣ) : K) ≠ 0 := (u : Kˣ).ne_zero
  have hposInf (w : InfinitePlace K) : 0 < w ((u : Kˣ) : K) := InfinitePlace.pos_iff.mpr hx
  have hposFin (v : S) : 0 < FinitePlace.mk v.1 ((u : Kˣ) : K) := FinitePlace.pos_iff.mpr hx
  refine Real.eq_one_of_pos_of_log_eq_zero hpos ?_
  rw [coe_sLocalIdeleNorm]
  have hinf :
      (∏ w : InfinitePlace K,
          completionNormalizedAbsValue w ((sUnitEmbedding K S u : SLocalAdeleRing K S).1 w)) =
        ∏ w : InfinitePlace K, w ((u : Kˣ) : K) ^ w.mult := by
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [sUnitEmbedding_fst_apply, completionNormalizedAbsValue_algebraMap]
  have hfin :
      (∏ v : S, ‖(sUnitEmbedding K S u : SLocalAdeleRing K S).2 v‖) =
        ∏ v : S, FinitePlace.mk v.1 ((u : Kˣ) : K) := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [sUnitEmbedding_snd_apply, norm_algebraMap_adicCompletion]
  rw [hinf, hfin,
    Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (pow_pos (hposInf w) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hposFin v).ne'),
    Real.log_prod (fun w _ ↦ (pow_pos (hposInf w) _).ne'),
    Real.log_prod (fun v _ ↦ (hposFin v).ne')]
  simp_rw [Real.log_pow]
  exact TauCeti.NumberField.SUnit.sum_mult_mul_log_add_sum_log_finitePlace S u

variable (K) in
/-- The diagonal embedding of the `S`-units into the norm-one `S`-local idele group
`(𝔸_{K, S}ˣ)¹`. -/
def sUnitNormOneEmbedding (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit K) →* sLocalIdeleNormOne K S :=
  (sUnitEmbedding K S).codRestrict (sLocalIdeleNormOne K S) fun u ↦
    mem_sLocalIdeleNormOne_iff.mpr (sLocalIdeleNorm_sUnitEmbedding S u)

@[simp]
theorem coe_sUnitNormOneEmbedding (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    (sUnitNormOneEmbedding K S u : SLocalIdeleGroup K S) = sUnitEmbedding K S u := by
  rfl

/-! ### Compact fundamental cover of `(𝔸_{K, S}ˣ)¹` and uniform bounds -/

omit [NumberField K] in
private lemma isCompact_closedBall_infiniteCompletion (w : InfinitePlace K) (M : ℝ) :
    IsCompact (Metric.closedBall (0 : w.Completion) M) := by
  have : ProperSpace w.Completion :=
    .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace w.Completion
  exact isCompact_closedBall (0 : w.Completion) M

open Valued.integer in
private lemma isCompact_closedBall_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (M : ℝ) :
    IsCompact (Metric.closedBall (0 : v.adicCompletion K) M) := by
  have hfinRes : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  have : ProperSpace (v.adicCompletion K) :=
    (@properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (v.adicCompletion K) (WithZero (Multiplicative ℤ)) _ _
      (inferInstance : Valued (v.adicCompletion K) (WithZero (Multiplicative ℤ)))
      inferInstance).mpr
      ⟨inferInstance,
        inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers K)),
        hfinRes⟩
  exact isCompact_closedBall (0 : v.adicCompletion K) M

private lemma norm_le_of_pow_le {x M : ℝ} {n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (h : x ^ n ≤ M) : x ≤ M := by
  rcases le_or_gt x 1 with hx1 | hx1
  · exact hx1.trans hM
  · calc
      x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ n := pow_le_pow_right₀ hx1.le hn
      _ ≤ M := h

private lemma isCompact_sLocalIdeleBox (S : Finset (HeightOneSpectrum (𝓞 K))) {R' : ℝ}
    (hR' : 0 ≤ R') :
    IsCompact { g : SLocalIdeleGroup K S |
      (∀ w : InfinitePlace K,
        Real.exp (-R') ≤ completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) ∧
        completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) ≤ Real.exp R') ∧
      (∀ v : S,
        Real.exp (-R') ≤ ‖(g : SLocalAdeleRing K S).2 v‖ ∧
        ‖(g : SLocalAdeleRing K S).2 v‖ ≤ Real.exp R') } := by
  set M : ℝ := Real.exp R'
  have hM : 1 ≤ M := Real.one_le_exp hR'
  let Binf : Set (InfiniteAdeleRing K) :=
    Set.univ.pi fun w : InfinitePlace K ↦ Metric.closedBall (0 : w.Completion) M
  let Bfin : Set (SLocalFiniteRing K S) :=
    Set.univ.pi fun v : S ↦ Metric.closedBall (0 : v.1.adicCompletion K) M
  let B : Set (SLocalAdeleRing K S) := Binf ×ˢ Bfin
  have hB : IsCompact B :=
    (isCompact_univ_pi fun w ↦ isCompact_closedBall_infiniteCompletion w M).prod
      (isCompact_univ_pi fun v ↦ isCompact_closedBall_adicCompletion v.1 M)
  have hpre : IsCompact (Units.embedProduct (SLocalAdeleRing K S) ⁻¹'
      (B ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' B))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hB.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hB))
  have hclosed : IsClosed { g : SLocalIdeleGroup K S |
      (∀ w : InfinitePlace K,
        Real.exp (-R') ≤ completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) ∧
        completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) ≤ Real.exp R') ∧
      (∀ v : S,
        Real.exp (-R') ≤ ‖(g : SLocalAdeleRing K S).2 v‖ ∧
        ‖(g : SLocalAdeleRing K S).2 v‖ ≤ Real.exp R') } := by
    have hinf : IsClosed (⋂ w : InfinitePlace K,
        (fun g : SLocalIdeleGroup K S ↦
          completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w)) ⁻¹'
          Set.Icc (Real.exp (-R')) (Real.exp R')) :=
      isClosed_iInter fun w ↦ isClosed_Icc.preimage <|
        (continuous_completionNormalizedAbsValue w).comp <|
          ((continuous_apply w).comp continuous_fst).comp Units.continuous_val
    have hfin : IsClosed (⋂ v : S,
        (fun g : SLocalIdeleGroup K S ↦ ‖(g : SLocalAdeleRing K S).2 v‖) ⁻¹'
          Set.Icc (Real.exp (-R')) (Real.exp R')) :=
      isClosed_iInter fun v ↦ isClosed_Icc.preimage <|
        continuous_norm.comp <|
          ((continuous_apply v).comp continuous_snd).comp Units.continuous_val
    simpa [Set.ofPred_and, Set.iInter_ofPred] using hinf.inter hfin
  refine hpre.of_isClosed_subset hclosed ?_
  intro g hg
  have hval : (g : SLocalAdeleRing K S) ∈ B := by
    refine ⟨fun w _ ↦ ?_, fun v _ ↦ ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hpow : ‖(g : SLocalAdeleRing K S).1 w‖ ^ w.mult ≤ M := by
        simpa only [completionNormalizedAbsValue_apply] using (hg.1 w).2
      exact norm_le_of_pow_le hM (Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero) hpow
    · rw [mem_closedBall_zero_iff]
      exact (hg.2 v).2
  have hinv : ((g⁻¹ : SLocalIdeleGroup K S) : SLocalAdeleRing K S) ∈ B := by
    refine ⟨fun w _ ↦ ?_, fun v _ ↦ ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hmul : completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) *
          completionNormalizedAbsValue w (((g⁻¹ : SLocalIdeleGroup K S) :
            SLocalAdeleRing K S).1 w) = 1 := by
        rw [← map_mul, sLocalIdeleGroup_fst_mul_inv g w, map_one]
      have hle : completionNormalizedAbsValue w (((g⁻¹ : SLocalIdeleGroup K S) :
          SLocalAdeleRing K S).1 w) ≤ M := by
        have h1 : completionNormalizedAbsValue w (((g⁻¹ : SLocalIdeleGroup K S) :
            SLocalAdeleRing K S).1 w) =
          (completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w))⁻¹ :=
          eq_inv_of_mul_eq_one_right hmul
        rw [h1]
        calc
          (completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w))⁻¹
            ≤ (Real.exp (-R'))⁻¹ := inv_anti₀ (Real.exp_pos (-R')) (hg.1 w).1
          _ = M := by rw [Real.exp_neg, inv_inv]
      have hpow : ‖((g⁻¹ : SLocalIdeleGroup K S) : SLocalAdeleRing K S).1 w‖ ^ w.mult ≤ M := by
        simpa only [completionNormalizedAbsValue_apply] using hle
      exact norm_le_of_pow_le hM (Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero) hpow
    · rw [mem_closedBall_zero_iff]
      have hmul : ‖(g : SLocalAdeleRing K S).2 v‖ *
          ‖((g⁻¹ : SLocalIdeleGroup K S) : SLocalAdeleRing K S).2 v‖ = 1 := by
        rw [← norm_mul, sLocalIdeleGroup_snd_mul_inv g v, norm_one]
      have h1 : ‖((g⁻¹ : SLocalIdeleGroup K S) : SLocalAdeleRing K S).2 v‖ =
          ‖(g : SLocalAdeleRing K S).2 v‖⁻¹ := eq_inv_of_mul_eq_one_right hmul
      rw [h1]
      calc
        ‖(g : SLocalAdeleRing K S).2 v‖⁻¹ ≤ (Real.exp (-R'))⁻¹ :=
          inv_anti₀ (Real.exp_pos (-R')) (hg.2 v).1
        _ = M := by rw [Real.exp_neg, inv_inv]
  exact ⟨hval, hinv⟩

variable (K) in
/-- **Cocompactness of `S`-units in the norm-one `S`-local idele group.** There is a compact subset
`E ⊆ (𝔸_{K, S}ˣ)¹` with nonempty interior such that every element of `E` has strictly positive
normalized absolute value at every infinite place and the `S`-unit translates of `E` cover all of
`(𝔸_{K, S}ˣ)¹`. -/
theorem exists_isCompact_sLocalIdeleNormOne_sUnit_cover
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ E : Set (sLocalIdeleNormOne K S),
      IsCompact E ∧
      (interior E).Nonempty ∧
      (∀ g ∈ E, ∀ w, 0 < completionNormalizedAbsValue w ((g.1 : SLocalAdeleRing K S).1 w)) ∧
      ∀ g : sLocalIdeleNormOne K S,
        ∃ u : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
          sUnitNormOneEmbedding K S u * g ∈ E := by
  classical
  obtain ⟨R, hR, happrox⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le (K := K) S
  set R' : ℝ := R + 1
  have hR'pos : 0 < R' := by linarith
  let E₀ : Set (SLocalIdeleGroup K S) :=
    { g : SLocalIdeleGroup K S |
      (∀ w : InfinitePlace K,
        Real.exp (-R') ≤ completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) ∧
        completionNormalizedAbsValue w ((g : SLocalAdeleRing K S).1 w) ≤ Real.exp R') ∧
      (∀ v : S,
        Real.exp (-R') ≤ ‖(g : SLocalAdeleRing K S).2 v‖ ∧
        ‖(g : SLocalAdeleRing K S).2 v‖ ≤ Real.exp R') }
  let E : Set (sLocalIdeleNormOne K S) := Subtype.val ⁻¹' E₀
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · exact (isClosed_sLocalIdeleNormOne K S).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_sLocalIdeleBox S hR'pos.le)
  · let U : Set (sLocalIdeleNormOne K S) :=
      (⋂ w : InfinitePlace K,
        (fun g : sLocalIdeleNormOne K S ↦
          completionNormalizedAbsValue w ((g.1 : SLocalAdeleRing K S).1 w)) ⁻¹'
          Set.Ioo (Real.exp (-R')) (Real.exp R')) ∩
      (⋂ v : S,
        (fun g : sLocalIdeleNormOne K S ↦ ‖(g.1 : SLocalAdeleRing K S).2 v‖) ⁻¹'
          Set.Ioo (Real.exp (-R')) (Real.exp R'))
    have hUopen : IsOpen U :=
      (isOpen_iInter_of_finite fun w ↦ isOpen_Ioo.preimage <|
        (continuous_completionNormalizedAbsValue w).comp <|
          (((continuous_apply w).comp continuous_fst).comp Units.continuous_val).comp
            continuous_subtype_val).inter
      (isOpen_iInter_of_finite fun v ↦ isOpen_Ioo.preimage <|
        continuous_norm.comp <|
          (((continuous_apply v).comp continuous_snd).comp Units.continuous_val).comp
            continuous_subtype_val)
    have hUE : U ⊆ E := by
      intro g hg
      refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
      · have hw := Set.mem_iInter.mp hg.1 w
        exact ⟨hw.1.le, hw.2.le⟩
      · have hv := Set.mem_iInter.mp hg.2 v
        exact ⟨hv.1.le, hv.2.le⟩
    have h1U : (1 : sLocalIdeleNormOne K S) ∈ U := by
      refine ⟨Set.mem_iInter.mpr fun w ↦ ?_, Set.mem_iInter.mpr fun v ↦ ?_⟩
      · change Real.exp (-R') < completionNormalizedAbsValue w (1 : w.Completion) ∧
          completionNormalizedAbsValue w (1 : w.Completion) < Real.exp R'
        rw [map_one]
        exact ⟨Real.exp_lt_one_iff.mpr (by linarith), Real.one_lt_exp_iff.mpr hR'pos⟩
      · change Real.exp (-R') < ‖(1 : v.1.adicCompletion K)‖ ∧
          ‖(1 : v.1.adicCompletion K)‖ < Real.exp R'
        rw [norm_one]
        exact ⟨Real.exp_lt_one_iff.mpr (by linarith), Real.one_lt_exp_iff.mpr hR'pos⟩
    exact ⟨1, mem_interior.mpr ⟨U, hUE, hUopen, h1U⟩⟩
  · intro g hg w
    exact (Real.exp_pos (-R')).trans_le (hg.1 w).1
  · intro g
    let z : InfinitePlace K → ℝ :=
      fun w ↦ -Real.log (completionNormalizedAbsValue w ((g.1 : SLocalAdeleRing K S).1 w))
    let z' : HeightOneSpectrum (𝓞 K) → ℝ :=
      fun v ↦ if hv : v ∈ S then -Real.log ‖(g.1 : SLocalAdeleRing K S).2 ⟨v, hv⟩‖ else 0
    have hsum : ∑ w : InfinitePlace K, z w + ∑ v ∈ S, z' v = 0 := by
      have hg1 : ((sLocalIdeleNorm K S g.1 : ℝ≥0) : ℝ) = 1 := by
        rw [mem_sLocalIdeleNormOne_iff.mp g.2, Units.val_one, NNReal.coe_one]
      rw [coe_sLocalIdeleNorm] at hg1
      have hlog := congrArg Real.log hg1
      rw [Real.log_mul
          (Finset.prod_ne_zero_iff.mpr fun w _ ↦
            (completionNormalizedAbsValue_sLocalIdele_pos g.1 w).ne')
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (norm_sLocalIdele_snd_pos g.1 v).ne'),
        Real.log_prod fun w _ ↦ (completionNormalizedAbsValue_sLocalIdele_pos g.1 w).ne',
        Real.log_prod fun v _ ↦ (norm_sLocalIdele_snd_pos g.1 v).ne',
        Real.log_one] at hlog
      have hz' : ∑ v ∈ S, z' v = -∑ v : S, Real.log ‖(g.1 : SLocalAdeleRing K S).2 v‖ := by
        rw [← Finset.sum_coe_sort S, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [z', v.2]
      rw [hz', Finset.sum_neg_distrib]
      linarith
    obtain ⟨u, huInf, huFin⟩ := happrox z z' hsum
    refine ⟨u, fun w ↦ ?_, fun v ↦ ?_⟩
    · have hpos : 0 < completionNormalizedAbsValue w
          (((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).1 w) :=
        completionNormalizedAbsValue_sLocalIdele_pos (sUnitNormOneEmbedding K S u * g).1 w
      have hlogeq :
          Real.log (completionNormalizedAbsValue w
            (((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).1 w)) =
            w.mult * Real.log (w ((u : Kˣ) : K)) - z w := by
        have hmul :
            completionNormalizedAbsValue w
              (((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).1 w) =
              w ((u : Kˣ) : K) ^ w.mult *
                completionNormalizedAbsValue w ((g.1 : SLocalAdeleRing K S).1 w) := by
          change completionNormalizedAbsValue w
              ((sUnitEmbedding K S u : SLocalAdeleRing K S).1 w *
                (g.1 : SLocalAdeleRing K S).1 w) = _
          rw [map_mul, sUnitEmbedding_fst_apply, completionNormalizedAbsValue_algebraMap]
        rw [hmul, Real.log_mul (pow_pos (InfinitePlace.pos_iff.mpr (u : Kˣ).ne_zero) _).ne'
            (completionNormalizedAbsValue_sLocalIdele_pos g.1 w).ne', Real.log_pow]
        simp [z, sub_eq_add_neg]
      have habs : |Real.log (completionNormalizedAbsValue w
          (((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).1 w))| ≤ R' := by
        rw [hlogeq]
        exact (huInf w).trans (by linarith)
      obtain ⟨hl, hu'⟩ := abs_le.mp habs
      exact ⟨(Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hpos),
        (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hu')⟩
    · have hpos : 0 < ‖((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).2 v‖ :=
        norm_sLocalIdele_snd_pos (sUnitNormOneEmbedding K S u * g).1 v
      have hlogeq :
          Real.log ‖((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).2 v‖ =
            Real.log (FinitePlace.mk v.1 ((u : Kˣ) : K)) - z' v.1 := by
        have hmul :
            ‖((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).2 v‖ =
              FinitePlace.mk v.1 ((u : Kˣ) : K) * ‖(g.1 : SLocalAdeleRing K S).2 v‖ := by
          change ‖(sUnitEmbedding K S u : SLocalAdeleRing K S).2 v *
              (g.1 : SLocalAdeleRing K S).2 v‖ = _
          rw [norm_mul, sUnitEmbedding_snd_apply, norm_algebraMap_adicCompletion]
        rw [hmul, Real.log_mul (FinitePlace.pos_iff.mpr (u : Kˣ).ne_zero).ne'
            (norm_sLocalIdele_snd_pos g.1 v).ne']
        simp [z', v.2, sub_eq_add_neg]
      have habs : |Real.log ‖((sUnitNormOneEmbedding K S u * g).1 : SLocalAdeleRing K S).2 v‖| ≤
          R' := by
        rw [hlogeq]
        exact (huFin v.1 v.2).trans (by linarith)
      obtain ⟨hl, hu'⟩ := abs_le.mp habs
      exact ⟨(Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hpos),
        (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hu')⟩

private lemma norm_ringEquiv_mixedSpace_mul_bounds
    [DecidablePred (fun w : InfinitePlace K ↦ w.IsReal)]
    [DecidablePred (fun w : InfinitePlace K ↦ w.IsComplex)]
    {a : InfiniteAdeleRing K} {c C : ℝ}
    (hc : 0 < c) (hbound : ∀ w : InfinitePlace K, c ≤ ‖a w‖ ∧ ‖a w‖ ≤ C)
    (x : mixedEmbedding.mixedSpace K) :
    c * ‖x‖ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace K a * x‖ ∧
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace K a * x‖ ≤ C * ‖x‖ := by
  have hC : 0 ≤ C := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact hc.le.trans ((hbound w).1.trans (hbound w).2)
  have hreal (w : {w : InfinitePlace K // w.IsReal}) :
      ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K a * x).1 w‖ = ‖a w.1‖ * ‖x.1 w‖ := by
    change ‖InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2 (a w.1) * x.1 w‖ = _
    rw [norm_mul,
      (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal w.2).norm_map_of_map_zero
        (map_zero _)]
  have hcomplex (w : {w : InfinitePlace K // w.IsComplex}) :
      ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K a * x).2 w‖ = ‖a w.1‖ * ‖x.2 w‖ := by
    change ‖InfinitePlace.Completion.extensionEmbedding w.1 (a w.1) * x.2 w‖ = _
    rw [norm_mul,
      (InfinitePlace.Completion.isometry_extensionEmbedding w.1).norm_map_of_map_zero (map_zero _)]
  constructor
  · rw [← le_div_iff₀' hc, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hc.le)).mpr fun w ↦ ?_,
      (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hc.le)).mpr fun w ↦ ?_⟩
    · rw [le_div_iff₀' hc]
      calc
        c * ‖x.1 w‖ ≤ ‖a w.1‖ * ‖x.1 w‖ :=
          mul_le_mul_of_nonneg_right (hbound w.1).1 (norm_nonneg _)
        _ = ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K a * x).1 w‖ := (hreal w).symm
        _ ≤ ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K a * x).1‖ := norm_le_pi_norm _ w
        _ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace K a * x‖ := norm_fst_le _
    · rw [le_div_iff₀' hc]
      calc
        c * ‖x.2 w‖ ≤ ‖a w.1‖ * ‖x.2 w‖ :=
          mul_le_mul_of_nonneg_right (hbound w.1).1 (norm_nonneg _)
        _ = ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K a * x).2 w‖ := (hcomplex w).symm
        _ ≤ ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K a * x).2‖ := norm_le_pi_norm _ w
        _ ≤ ‖InfiniteAdeleRing.ringEquiv_mixedSpace K a * x‖ := norm_snd_le _
  · rw [Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr fun w ↦ ?_,
      (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr fun w ↦ ?_⟩
    · rw [hreal w]
      calc
        ‖a w.1‖ * ‖x.1 w‖ ≤ C * ‖x.1 w‖ :=
          mul_le_mul_of_nonneg_right (hbound w.1).2 (norm_nonneg _)
        _ ≤ C * ‖x.1‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ w) hC
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left (norm_fst_le _) hC
    · rw [hcomplex w]
      calc
        ‖a w.1‖ * ‖x.2 w‖ ≤ C * ‖x.2 w‖ :=
          mul_le_mul_of_nonneg_right (hbound w.1).2 (norm_nonneg _)
        _ ≤ C * ‖x.2‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ w) hC
        _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left (norm_snd_le _) hC

/-- Every compact subset `E ⊆ (𝔸_{K, S}ˣ)¹` admits uniform constants `0 < c ≤ C` bounding every
archimedean local norm, every `v`-adic norm for `v ∈ S`, and the multiplicative action on the
Minkowski mixed space from both below and above. -/
theorem exists_bounds_of_isCompact_sLocalIdeleNormOne
    [DecidablePred (fun w : InfinitePlace K ↦ w.IsReal)]
    [DecidablePred (fun w : InfinitePlace K ↦ w.IsComplex)]
    {S : Finset (HeightOneSpectrum (𝓞 K))}
    {E : Set (sLocalIdeleNormOne K S)} (hE : IsCompact E) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ g ∈ E,
      (∀ w : InfinitePlace K,
        c ≤ ‖(g.1 : SLocalAdeleRing K S).1 w‖ ∧ ‖(g.1 : SLocalAdeleRing K S).1 w‖ ≤ C) ∧
      (∀ v : S,
        c ≤ ‖(g.1 : SLocalAdeleRing K S).2 v‖ ∧ ‖(g.1 : SLocalAdeleRing K S).2 v‖ ≤ C) ∧
      (∀ x : mixedEmbedding.mixedSpace K,
        c * ‖x‖ ≤
          ‖InfiniteAdeleRing.ringEquiv_mixedSpace K (g.1 : SLocalAdeleRing K S).1 * x‖ ∧
        ‖InfiniteAdeleRing.ringEquiv_mixedSpace K (g.1 : SLocalAdeleRing K S).1 * x‖ ≤
          C * ‖x‖) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hEne
  · exact ⟨1, 1, one_pos, le_rfl, fun _ hg ↦ hg.elim⟩
  let f : InfinitePlace K ⊕ S → sLocalIdeleNormOne K S → ℝ := fun p g ↦
    match p with
    | .inl w => ‖(g.1 : SLocalAdeleRing K S).1 w‖
    | .inr v => ‖(g.1 : SLocalAdeleRing K S).2 v‖
  have hf_cont (p : InfinitePlace K ⊕ S) : Continuous (f p) := by
    cases p with
    | inl w =>
      exact continuous_norm.comp <|
        (((continuous_apply w).comp continuous_fst).comp Units.continuous_val).comp
          continuous_subtype_val
    | inr v =>
      exact continuous_norm.comp <|
        (((continuous_apply v).comp continuous_snd).comp Units.continuous_val).comp
          continuous_subtype_val
  have hf_pos (p : InfinitePlace K ⊕ S) (g : sLocalIdeleNormOne K S) : 0 < f p g := by
    cases p with
    | inl w => exact norm_pos_iff.mpr (sLocalIdeleGroup_fst_ne_zero g.1 w)
    | inr v => exact norm_sLocalIdele_snd_pos g.1 v
  have hmin (p : InfinitePlace K ⊕ S) : ∃ g ∈ E, IsMinOn (f p) E g :=
    hE.exists_isMinOn hEne (hf_cont p).continuousOn
  have hmax (p : InfinitePlace K ⊕ S) : ∃ g ∈ E, IsMaxOn (f p) E g :=
    hE.exists_isMaxOn hEne (hf_cont p).continuousOn
  choose gmin hgmin_mem hgmin using hmin
  choose gmax hgmax_mem hgmax using hmax
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have huniv : (Finset.univ : Finset (InfinitePlace K ⊕ S)).Nonempty :=
    ⟨Sum.inl w₀, Finset.mem_univ _⟩
  let c : ℝ := Finset.univ.inf' huniv fun p ↦ f p (gmin p)
  let C : ℝ := Finset.univ.sup' huniv fun p ↦ f p (gmax p)
  have hc : 0 < c := (Finset.lt_inf'_iff huniv).mpr fun p _ ↦ hf_pos p (gmin p)
  obtain ⟨g₀, hg₀⟩ := hEne
  have hcC : c ≤ C :=
    (Finset.inf'_le (f := fun p ↦ f p (gmin p)) (Finset.mem_univ (Sum.inl w₀))).trans <|
      (hgmin (Sum.inl w₀) hg₀).trans <|
        (hgmax (Sum.inl w₀) hg₀).trans
          (Finset.le_sup' (f := fun p ↦ f p (gmax p)) (Finset.mem_univ (Sum.inl w₀)))
  refine ⟨c, C, hc, hcC, fun g hg ↦ ?_⟩
  have hinf (w : InfinitePlace K) :
      c ≤ ‖(g.1 : SLocalAdeleRing K S).1 w‖ ∧ ‖(g.1 : SLocalAdeleRing K S).1 w‖ ≤ C :=
    ⟨(Finset.inf'_le (f := fun p ↦ f p (gmin p)) (Finset.mem_univ (Sum.inl w))).trans
        (hgmin (Sum.inl w) hg),
      (hgmax (Sum.inl w) hg).trans
        (Finset.le_sup' (f := fun p ↦ f p (gmax p)) (Finset.mem_univ (Sum.inl w)))⟩
  have hfin (v : S) :
      c ≤ ‖(g.1 : SLocalAdeleRing K S).2 v‖ ∧ ‖(g.1 : SLocalAdeleRing K S).2 v‖ ≤ C :=
    ⟨(Finset.inf'_le (f := fun p ↦ f p (gmin p)) (Finset.mem_univ (Sum.inr v))).trans
        (hgmin (Sum.inr v) hg),
      (hgmax (Sum.inr v) hg).trans
        (Finset.le_sup' (f := fun p ↦ f p (gmax p)) (Finset.mem_univ (Sum.inr v)))⟩
  exact ⟨hinf, hfin, norm_ringEquiv_mixedSpace_mul_bounds hc hinf⟩

end

/-! ### Non-vacuity sanity check on `ℚ` with `S = ∅` -/

/-- On `K = ℚ` with `S = ∅`, the `S`-local norm-one subgroup is nontrivial (containing the image of
`-1` alongside `1`) and the canonical section attains norm `2`. -/
theorem rat_empty_nonvacuity :
    Nontrivial (sLocalIdeleNormOne ℚ ∅) ∧
      ((sLocalIdeleNorm ℚ ∅ (sLocalNormSection ℚ ∅ (Units.mk0 2 two_ne_zero)) : ℝ≥0) : ℝ) = 2 := by
  constructor
  · have hmem : (-1 : ℚˣ) ∈ ((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
      intro v _
      change v.valuation ℚ (-1 : ℚ) = 1
      simp
    refine ⟨⟨sUnitNormOneEmbedding ℚ ∅ ⟨-1, hmem⟩, 1, fun h ↦ ?_⟩⟩
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
    have hw := congrFun (congrArg (fun g : sLocalIdeleNormOne ℚ ∅ ↦
      (g.1 : SLocalAdeleRing ℚ ∅).1) h) w
    change algebraMap ℚ w.Completion (-1 : ℚ) = 1 at hw
    have hw' := congrArg (InfinitePlace.Completion.extensionEmbedding w) hw
    rw [map_neg, map_one, map_one] at hw'
    norm_num at hw'
  · rw [sLocalIdeleNorm_sLocalNormSection, Units.val_mk0]
    norm_num

end NumberField.AdelicTheta.Sec243
