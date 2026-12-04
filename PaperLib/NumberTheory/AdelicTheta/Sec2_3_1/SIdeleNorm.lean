/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_4.SAdelicGroup
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Places.Height
import TauCeti.NumberTheory.NumberField.SUnits.Lattice
import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

/-!
# $S$-Idelic Norm, Fundamental Domains, and Lattice Summability for $S$-Units

This module develops the $S$-idelic norm, its continuous homomorphic sections, the diagonal
$S$-unit subgroup, the compact norm-one $S$-idele class group, and lattice summability bounds
for $S$-units with bounded $S$-adic denominators:

1. **The $S$-idelic norm and its sections**:
   - `sIdeleNorm : SIdeleGroup F S →* ℝ≥0ˣ`, its continuity, surjectivity, and kernel
     `sIdeleNormOne F S`.
   - The single-place section `sIdeleNormSection F S w` and the canonical balanced archimedean
     section `sIdeleNormBalancedSection F S : ℝ≥0ˣ →ₜ* SIdeleGroup F S` scaling every infinite
     place by `t ^ (1 / [F : ℚ])`.
   - The topological group splitting `sIdeleNormSplittingEquiv` associated with any continuous
     homomorphic section $\tau : \mathbb{R}_{>0} \to \mathrm{GL}_1(A_{F,S})$.
2. **$S$-units and compact fundamental sets**:
   - The diagonal embedding `sUnitEmbedding F S : (S : Set _).unit F →* SIdeleGroup F S`, its
     product formula `sIdeleNorm_sUnitEmbedding`, discreteness and closedness in
     `SIdeleGroup F S` and `sIdeleNormOne F S`.
   - Existence of a compact fundamental set $E_{F,S}^1 \subseteq \mathrm{GL}_1(A_{F,S})^1$
     (`exists_isCompact_sIdeleNormOne_fundamentalSet`) and compactness of the Hausdorff norm-one
     $S$-idele class group $J_{F,S}^1 = \mathrm{GL}_1(A_{F,S})^1 / \mathcal{O}_{F,S}^\times$
     (`compactSpace_sIdeleClassNormOne`).
3. **Lattice clearing and power-sum convergence for bounded-denominator $S$-units**:
   - `exists_integer_mul_mem_ringOfIntegers_of_sUnit`: any $S$-units bounded at all $v \in S$
     clear into $\mathcal{O}_F \setminus \{0\}$ by a single nonzero algebraic integer $d$.
   - `summable_inv_norm_mixedEmbedding_pow_of_sUnit`: for $r > [F : \mathbb{Q}]$, the series
     $\sum_{\xi} \|\mathrm{mixedEmbedding}_F(\xi)\|^{-r}$ converges over all $S$-units satisfying
     a uniform bound at every $v \in S$.

## Main declarations

- `NumberField.AdelicTheta.sIdeleNorm`, `NumberField.AdelicTheta.sIdeleNormSection`,
  `NumberField.AdelicTheta.sIdeleNormBalancedSection`, `NumberField.AdelicTheta.sIdeleNormOne`,
  `NumberField.AdelicTheta.sIdeleNormSplittingEquiv`.
- `NumberField.AdelicTheta.sUnitEmbedding`, `NumberField.AdelicTheta.sUnitSubgroup`,
  `NumberField.AdelicTheta.sUnitNormOneSubgroup`, `NumberField.AdelicTheta.SIdeleClassNormOne`,
  `NumberField.AdelicTheta.SIdeleClassGroup`.
- `NumberField.AdelicTheta.exists_isCompact_sIdeleNormOne_fundamentalSet`,
  `NumberField.AdelicTheta.compactSpace_sIdeleClassNormOne`,
  `NumberField.AdelicTheta.exists_sUnit_mul_mem_section_mul_fundamentalSet`.
- `NumberField.AdelicTheta.summable_inv_norm_mixedEmbedding_pow_of_sUnit`.
-/

public section
noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.NumberField.SUnit Topology
open scoped NNReal Pointwise

namespace NumberField.AdelicTheta

open NumberField.AdelicTheta.SUnitDecay
  (SFiniteAdeleRing SAdeleRing SIdeleGroup sFiniteAdeleAlgebraMap sAdeleRingAlgebraMap
   sAdeleRingAlgebraMap_fst sAdeleRingAlgebraMap_snd sAdeleRingAlgebraMap_injective
   sIdeleInfinitePart sIdeleFinitePart coe_sIdeleInfinitePart coe_sIdeleFinitePart
   sIdeleInfiniteCoord sIdeleFiniteCoord coe_sIdeleInfiniteCoord coe_sIdeleFiniteCoord
   continuous_sIdeleInfiniteCoord continuous_sIdeleFiniteCoord sIdeleGroup_ext
   sIdeleLocalUnitsEquiv sIdeleLocalUnitsEquiv_apply_fst sIdeleLocalUnitsEquiv_apply_snd
   sIdeleOfLocalUnits sIdeleInfiniteCoord_sIdeleOfLocalUnits
   sIdeleFiniteCoord_sIdeleOfLocalUnits sIdeleOfInfiniteCoord
   sIdeleInfiniteCoord_sIdeleOfInfiniteCoord_self sIdeleInfiniteCoord_sIdeleOfInfiniteCoord_ne
   sIdeleFiniteCoord_sIdeleOfInfiniteCoord locallyCompactSpace_sFiniteAdeleRing
   secondCountableTopology_sFiniteAdeleRing secondCountableTopology_infiniteAdeleRing
   locallyCompactSpace_sAdeleRing secondCountableTopology_sAdeleRing
   locallyCompactSpace_sIdeleGroup secondCountableTopology_sIdeleGroup)
open scoped NumberField.AdelicTheta.SUnitDecay

variable {F : Type*} [Field F] [NumberField F]

/-! ### Classical decidability for real and complex infinite places -/

section MixedSpaceInstances

/-- Classical decidability of `InfinitePlace.IsReal` matching `Classical.propDecidable`, so that
`Subtype.fintype` yields the exact canonical `NormedAddCommGroup (mixedEmbedding.mixedSpace F)`
used across Mathlib. -/
scoped instance instDecidablePredIsReal : DecidablePred (InfinitePlace.IsReal (K := F)) :=
  fun _ ↦ Classical.propDecidable _

/-- Classical decidability of `InfinitePlace.IsComplex` matching `Classical.propDecidable`, so
that `Subtype.fintype` yields the exact canonical `NormedAddCommGroup (mixedEmbedding.mixedSpace F)`
used across Mathlib. -/
scoped instance instDecidablePredIsComplex : DecidablePred (InfinitePlace.IsComplex (K := F)) :=
  fun _ ↦ Classical.propDecidable _

end MixedSpaceInstances

/-! ### The $S$-idelic norm and its splitting -/

section SIdeleNorm

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Raw real-valued $S$-idelic norm
$|g|_{F,S} = \prod_{w \mid \infty} |g_w|_w \cdot \prod_{v \in S} \|g_v\|_v$,
forwarded transparently to `SUnitDecay.sIdeleNormAux`. -/
abbrev sIdeleNormReal (g : SIdeleGroup F S) : ℝ :=
  SUnitDecay.sIdeleNormAux g

/-- Positivity of the raw real-valued $S$-idelic norm `sIdeleNormReal`. -/
lemma sIdeleNormReal_pos (g : SIdeleGroup F S) : 0 < sIdeleNormReal F S g :=
  SUnitDecay.sIdeleNormAux_pos g

/-- Multiplicativity of the raw real-valued $S$-idelic norm `sIdeleNormReal`. -/
lemma sIdeleNormReal_mul (g₁ g₂ : SIdeleGroup F S) :
    sIdeleNormReal F S (g₁ * g₂) = sIdeleNormReal F S g₁ * sIdeleNormReal F S g₂ :=
  SUnitDecay.sIdeleNormAux_mul g₁ g₂

/-- Continuity of the raw real-valued $S$-idelic norm `sIdeleNormReal`. -/
lemma continuous_sIdeleNormReal : Continuous (sIdeleNormReal F S) :=
  SUnitDecay.continuous_sIdeleNormAux S

/-- The $S$-idelic norm homomorphism $|\cdot|_{F,S} : \mathrm{GL}_1(A_{F,S}) \to \mathbb{R}_{>0}$
(valued in `ℝ≥0ˣ`), forwarded from `SUnitDecay.sIdeleNorm`. -/
abbrev sIdeleNorm : SIdeleGroup F S →* ℝ≥0ˣ :=
  (SUnitDecay.sIdeleNorm (F := F) (S := S)).toMonoidHom

/-- Explicit formula for the real value of the $S$-idelic norm. -/
theorem coe_sIdeleNorm (g : SIdeleGroup F S) :
    ((sIdeleNorm F S g : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace F, completionNormalizedAbsValue w (sIdeleInfiniteCoord w g)) *
        ∏ v : S, ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ :=
  SUnitDecay.coe_sIdeleNorm g

/-- The real value of the $S$-idelic norm is strictly positive. -/
theorem coe_sIdeleNorm_pos (g : SIdeleGroup F S) :
    0 < ((sIdeleNorm F S g : ℝ≥0) : ℝ) :=
  SUnitDecay.sIdeleNorm_pos g

/-- The $S$-idelic norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleNorm : Continuous (sIdeleNorm F S) :=
  (SUnitDecay.sIdeleNorm (F := F) (S := S)).continuous

/-- The real-valued $S$-idelic norm is continuous. -/
@[continuity, fun_prop]
theorem continuous_coe_sIdeleNorm :
    Continuous fun g : SIdeleGroup F S ↦ ((sIdeleNorm F S g : ℝ≥0) : ℝ) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp (continuous_sIdeleNorm F S))

/-- The continuous homomorphic section $\tau_w : \mathbb{R}_{>0} \to \mathrm{GL}_1(A_{F,S})$
of the $S$-idelic norm supported at an infinite place `w`, forwarding transparently to
`SUnitDecay.sIdeleNormSection`. -/
abbrev sIdeleNormSection (w : InfinitePlace F) : ℝ≥0ˣ →ₜ* SIdeleGroup F S :=
  SUnitDecay.sIdeleNormSection w

/-- Evaluation of `sIdeleNormSection`. -/
theorem sIdeleNormSection_apply (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleNormSection F S w t = sIdeleOfInfiniteCoord F S w (completionNormSection w t) := by
  classical
  apply sIdeleGroup_ext
  · intro w'
    by_cases hw : w' = w
    · subst hw
      simp [sIdeleNormSection]
    · simp [sIdeleNormSection, hw]
  · intro v
    simp [sIdeleNormSection]

/-- The section `sIdeleNormSection` is a right inverse to `sIdeleNorm`. -/
@[grind =]
theorem sIdeleNorm_sIdeleNormSection (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    sIdeleNorm F S (sIdeleNormSection F S w t) = t :=
  SUnitDecay.sIdeleNorm_sIdeleNormSection w t

/-- Continuous homomorphism `ℝ≥0ˣ →ₜ* w.Completionˣ` sending `t` to
`ofReal w (t ^ (1 / [F : ℚ]))`. -/
def balancedArchCoord (w : InfinitePlace F) : ℝ≥0ˣ →ₜ* w.Completionˣ where
  toMonoidHom := Units.map <|
    ((InfinitePlace.Completion.ofReal w).toMonoidHom.comp NNReal.toRealHom.toMonoidHom).comp
      (NNReal.rpowMonoidHom (Module.finrank ℚ F : ℝ)⁻¹)
  continuous_toFun := Continuous.units_map _ <|
    (InfinitePlace.Completion.continuous_ofReal w).comp <| NNReal.continuous_coe.comp <|
      NNReal.continuous_rpow_const (by positivity)

/-- The canonical balanced archimedean section
$\tau_{\mathrm{bal}} : \mathbb{R}_{>0} \to \mathrm{GL}_1(A_{F,S})$ of the $S$-idelic norm,
putting the scalar $t^{1/[F:\mathbb{Q}]}$ at every infinite place and `1` at every $v \in S$. -/
def sIdeleNormBalancedSection : ℝ≥0ˣ →ₜ* SIdeleGroup F S where
  toMonoidHom :=
    (sIdeleLocalUnitsEquiv F S).symm.toMonoidHom.comp <|
      MonoidHom.prod (MonoidHom.pi fun w ↦ (balancedArchCoord F w).toMonoidHom) 1
  continuous_toFun :=
    (sIdeleLocalUnitsEquiv F S).symm.continuous.comp <|
      (continuous_pi fun w ↦ (balancedArchCoord F w).continuous).prodMk continuous_const

/-- Infinite coordinate of the balanced archimedean section `sIdeleNormBalancedSection`. -/
theorem coe_sIdeleInfiniteCoord_sIdeleNormBalancedSection (w : InfinitePlace F) (t : ℝ≥0ˣ) :
    (sIdeleInfiniteCoord w (sIdeleNormBalancedSection F S t) : w.Completion) =
      InfinitePlace.Completion.ofReal w (((t : ℝ≥0) : ℝ) ^ (Module.finrank ℚ F : ℝ)⁻¹) := by
  have hcoord : sIdeleInfiniteCoord w (sIdeleNormBalancedSection F S t) =
      balancedArchCoord F w t := by
    rw [← sIdeleLocalUnitsEquiv_apply_fst]
    exact congrFun (congrArg Prod.fst
      ((sIdeleLocalUnitsEquiv F S).apply_symm_apply
        (fun w' ↦ balancedArchCoord F w' t, 1))) w
  rw [hcoord]
  change (InfinitePlace.Completion.ofReal w) (((t : ℝ≥0) ^ (Module.finrank ℚ F : ℝ)⁻¹ : ℝ≥0) : ℝ) =
    _
  rw [NNReal.coe_rpow]

/-- Finite coordinate of the balanced archimedean section `sIdeleNormBalancedSection`. -/
@[simp, grind =]
theorem sIdeleFiniteCoord_sIdeleNormBalancedSection (v : S) (t : ℝ≥0ˣ) :
    sIdeleFiniteCoord v (sIdeleNormBalancedSection F S t) = 1 := by
  rw [← sIdeleLocalUnitsEquiv_apply_snd]
  exact congrFun (congrArg Prod.snd
    ((sIdeleLocalUnitsEquiv F S).apply_symm_apply
      (fun w' ↦ balancedArchCoord F w' t, 1))) v

/-- The balanced section `sIdeleNormBalancedSection` is a right inverse to `sIdeleNorm`. -/
@[grind =]
theorem sIdeleNorm_sIdeleNormBalancedSection (t : ℝ≥0ˣ) :
    sIdeleNorm F S (sIdeleNormBalancedSection F S t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm]
  have hfin : ∏ v : S,
      ‖(sIdeleFiniteCoord v (sIdeleNormBalancedSection F S t) : v.1.adicCompletion F)‖ = 1 :=
    Finset.prod_eq_one fun v _ ↦ by simp
  rw [hfin, mul_one]
  have ht_pos : 0 < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  have hdeg : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hinf : ∏ w : InfinitePlace F,
      completionNormalizedAbsValue w (sIdeleInfiniteCoord w (sIdeleNormBalancedSection F S t)) =
      ∏ w : InfinitePlace F, ((t : ℝ≥0) : ℝ) ^ ((w.mult : ℝ) * (Module.finrank ℚ F : ℝ)⁻¹) := by
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [coe_sIdeleInfiniteCoord_sIdeleNormBalancedSection, completionNormalizedAbsValue_ofReal,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul ht_pos.le, mul_comm]
  rw [hinf, ← Real.rpow_sum_of_pos ht_pos, ← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq,
    mul_inv_cancel₀ hdeg, Real.rpow_one]

/-- The $S$-idelic norm is surjective onto `ℝ≥0ˣ`. -/
theorem sIdeleNorm_surjective : Function.Surjective (sIdeleNorm F S) :=
  SUnitDecay.sIdeleNorm_surjective S

/-- The norm-one subgroup $\mathrm{GL}_1(A_{F, S})^1 = \ker(|\cdot|_{F, S})$, forwarded
transparently to `SUnitDecay.sIdeleNormOne`. -/
abbrev sIdeleNormOne : Subgroup (SIdeleGroup F S) :=
  SUnitDecay.sIdeleNormOne F S

/-- Membership in `sIdeleNormOne F S`. -/
@[grind =]
theorem mem_sIdeleNormOne_iff {g : SIdeleGroup F S} :
    g ∈ sIdeleNormOne F S ↔ sIdeleNorm F S g = 1 :=
  SUnitDecay.mem_sIdeleNormOne_iff

/-- `sIdeleNormOne F S` is a closed subgroup of `SIdeleGroup F S`. -/
theorem isClosed_sIdeleNormOne : IsClosed (sIdeleNormOne F S : Set (SIdeleGroup F S)) :=
  SUnitDecay.isClosed_sIdeleNormOne S

/-- Splitting $\mathrm{GL}_1(A_{F,S}) \simeq_{t*} \mathrm{GL}_1(A_{F,S})^1 \times \mathbb{R}_{>0}$
for any continuous homomorphic section $\tau : \mathbb{R}_{>0} \to \mathrm{GL}_1(A_{F,S})$ of
`sIdeleNorm F S`, forwarded transparently to `SUnitDecay.sIdeleNormProdEquivOfSection`. -/
abbrev sIdeleNormSplittingEquiv (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (hτ : Function.RightInverse τ (sIdeleNorm F S)) :
    SIdeleGroup F S ≃ₜ* sIdeleNormOne F S × ℝ≥0ˣ :=
  SUnitDecay.sIdeleNormProdEquivOfSection τ hτ

/-- First projection of `sIdeleNormSplittingEquiv`. -/
@[grind =]
theorem coe_sIdeleNormSplittingEquiv_fst (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (hτ : Function.RightInverse τ (sIdeleNorm F S)) (g : SIdeleGroup F S) :
    ((sIdeleNormSplittingEquiv F S τ hτ g).1 : SIdeleGroup F S) =
      g * (τ (sIdeleNorm F S g))⁻¹ :=
  SUnitDecay.coe_sIdeleNormProdEquivOfSection_fst τ hτ g

/-- Second projection of `sIdeleNormSplittingEquiv`. -/
@[grind =]
theorem sIdeleNormSplittingEquiv_snd (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (hτ : Function.RightInverse τ (sIdeleNorm F S)) (g : SIdeleGroup F S) :
    (sIdeleNormSplittingEquiv F S τ hτ g).2 = sIdeleNorm F S g :=
  SUnitDecay.sIdeleNormProdEquivOfSection_snd τ hτ g

/-- Inverse of `sIdeleNormSplittingEquiv`. -/
@[grind =]
theorem sIdeleNormSplittingEquiv_symm_apply (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S)
    (hτ : Function.RightInverse τ (sIdeleNorm F S)) (p : sIdeleNormOne F S × ℝ≥0ˣ) :
    (sIdeleNormSplittingEquiv F S τ hτ).symm p = (p.1 : SIdeleGroup F S) * τ p.2 :=
  SUnitDecay.sIdeleNormProdEquivOfSection_symm_apply τ hτ p

end SIdeleNorm

/-! ### Diagonal $S$-units, discreteness, and compact fundamental set -/

section SUnits

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Diagonal embedding $\mathcal{O}_{F, S}^\times \hookrightarrow \mathrm{GL}_1(A_{F, S})$ of the
$S$-unit group into the $S$-idele group, forwarded transparently to `SUnitDecay.sUnitEmbedding`. -/
abbrev sUnitEmbedding : (S : Set (HeightOneSpectrum (𝓞 F))).unit F →* SIdeleGroup F S :=
  SUnitDecay.sUnitEmbedding

/-- Coercion of `sUnitEmbedding` to `SAdeleRing F S`. -/
@[simp, grind =]
theorem coe_sUnitEmbedding (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sUnitEmbedding F S ξ : SAdeleRing F S) =
      sAdeleRingAlgebraMap (F := F) (S := S) ((ξ : Fˣ) : F) := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun v ↦ ?_)
  · rw [← coe_sIdeleInfiniteCoord, SUnitDecay.coe_sIdeleInfiniteCoord_sUnitEmbedding,
      sAdeleRingAlgebraMap_fst]
    rfl
  · rw [← coe_sIdeleFiniteCoord, SUnitDecay.coe_sIdeleFiniteCoord_sUnitEmbedding,
      sAdeleRingAlgebraMap_snd]

/-- Infinite coordinate of `sUnitEmbedding`. -/
@[simp, grind =]
theorem sIdeleInfiniteCoord_sUnitEmbedding (w : InfinitePlace F)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdeleInfiniteCoord w (sUnitEmbedding F S ξ) =
      Units.map (algebraMap F w.Completion).toMonoidHom (ξ : Fˣ) := by
  apply Units.ext
  rw [coe_sIdeleInfiniteCoord, coe_sUnitEmbedding, sAdeleRingAlgebraMap_fst]
  rfl

/-- Finite coordinate of `sUnitEmbedding`. -/
@[simp, grind =]
theorem sIdeleFiniteCoord_sUnitEmbedding (v : S)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdeleFiniteCoord v (sUnitEmbedding F S ξ) =
      Units.map (algebraMap F (v.1.adicCompletion F)).toMonoidHom (ξ : Fˣ) := by
  apply Units.ext
  rw [coe_sIdeleFiniteCoord, coe_sUnitEmbedding, sAdeleRingAlgebraMap_snd]
  rfl

/-- `sUnitEmbedding` is injective. -/
theorem sUnitEmbedding_injective : Function.Injective (sUnitEmbedding F S) :=
  SUnitDecay.sUnitEmbedding_injective

/-- Norm of the infinite coordinate of a diagonally embedded $S$-unit. -/
theorem norm_sIdeleInfiniteCoord_sUnitEmbedding (w : InfinitePlace F)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ‖(sIdeleInfiniteCoord w (sUnitEmbedding F S ξ) : w.Completion)‖ = w ((ξ : Fˣ) : F) :=
  SUnitDecay.norm_sIdeleInfiniteCoord_sUnitEmbedding w ξ

/-- Normalized absolute value of the infinite coordinate of a diagonally embedded $S$-unit. -/
theorem completionNormalizedAbsValue_sIdeleInfiniteCoord_sUnitEmbedding (w : InfinitePlace F)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    completionNormalizedAbsValue w (sIdeleInfiniteCoord w (sUnitEmbedding F S ξ)) =
      w ((ξ : Fˣ) : F) ^ w.mult := by
  rw [completionNormalizedAbsValue_apply, norm_sIdeleInfiniteCoord_sUnitEmbedding]

/-- Norm of the finite coordinate of a diagonally embedded $S$-unit at $v \in S$. -/
theorem norm_sIdeleFiniteCoord_sUnitEmbedding (v : S)
    (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ =
      FinitePlace.mk v.1 ((ξ : Fˣ) : F) :=
  SUnitDecay.norm_sIdeleFiniteCoord_sUnitEmbedding v ξ

/-- **Product formula for $S$-units**: every $S$-unit has $S$-idelic norm equal to `1`. -/
@[grind =]
theorem sIdeleNorm_sUnitEmbedding (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    sIdeleNorm F S (sUnitEmbedding F S ξ) = 1 :=
  SUnitDecay.sIdeleNorm_sUnitEmbedding ξ

/-- The image of $\mathcal{O}_{F, S}^\times$ inside $\mathrm{GL}_1(A_{F, S})$, forwarded
transparently to `SUnitDecay.sUnitSubgroup`. -/
abbrev sUnitSubgroup : Subgroup (SIdeleGroup F S) :=
  SUnitDecay.sUnitSubgroup F S

/-- Every element of `sUnitSubgroup F S` has $S$-idelic norm `1`. -/
theorem sUnitSubgroup_le_sIdeleNormOne :
    sUnitSubgroup F S ≤ sIdeleNormOne F S := by
  rintro g hg
  rw [mem_sIdeleNormOne_iff]
  exact SUnitDecay.sUnitSubgroup_le_ker_sIdeleNorm S hg

/-- Diagonal embedding of $\mathcal{O}_{F, S}^\times$ into $\mathrm{GL}_1(A_{F, S})^1$. -/
@[expose] def sUnitNormOneEmbedding :
    (S : Set (HeightOneSpectrum (𝓞 F))).unit F →* sIdeleNormOne F S :=
  (sUnitEmbedding F S).codRestrict (sIdeleNormOne F S)
    fun ξ ↦ (mem_sIdeleNormOne_iff F S).mpr (sIdeleNorm_sUnitEmbedding F S ξ)

/-- Underlying $S$-idele of `sUnitNormOneEmbedding`. -/
@[simp, grind =]
theorem coe_sUnitNormOneEmbedding (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    (sUnitNormOneEmbedding F S ξ : SIdeleGroup F S) = sUnitEmbedding F S ξ :=
  rfl

/-- The subgroup of diagonal $S$-units inside $\mathrm{GL}_1(A_{F, S})^1$. -/
@[expose] def sUnitNormOneSubgroup : Subgroup (sIdeleNormOne F S) :=
  (sUnitNormOneEmbedding F S).range

/-- The norm-one $S$-idele class group
$J_{F, S}^1 = \mathrm{GL}_1(A_{F, S})^1 / \mathcal{O}_{F, S}^\times$. -/
abbrev SIdeleClassNormOne : Type _ :=
  sIdeleNormOne F S ⧸ sUnitNormOneSubgroup F S

/-- The $S$-idele class group
$J_{F, S} = \mathrm{GL}_1(A_{F, S}) / \mathcal{O}_{F, S}^\times$, forwarded transparently to
`SUnitDecay.SIdeleClassGroup`. -/
abbrev SIdeleClassGroup : Type _ :=
  SUnitDecay.SIdeleClassGroup F S

/-- Every $S$-unit whose image in $A_{F,S}$ lies in a fixed bounded box at all infinite places and
all finite places in $S$ belongs to a finite set. -/
theorem finite_sUnit_of_forall_norm_le (R_inf : ℝ) (R_fin : ℝ) :
    {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      (∀ w : InfinitePlace F,
        ‖(sIdeleInfiniteCoord w (sUnitEmbedding F S ξ) : w.Completion)‖ ≤ R_inf) ∧
      (∀ v : S,
        ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) :
          v.1.adicCompletion F)‖ ≤ R_fin)}.Finite := by
  classical
  set B : ℝ := max R_inf (max R_fin 1)
  have hB1 : 1 ≤ B := le_trans (le_max_right R_fin 1) (le_max_right R_inf _)
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hfin_set : {x : F | Height.logHeight₁ x ≤
      ((Module.finrank ℚ F : ℝ) + (S.card : ℝ)) * Real.log B}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le (K := F) _
  refine (hfin_set.preimage ((Units.val_injective.comp Subtype.val_injective).injOn)).subset ?_
  intro ξ ⟨hinf, hfin⟩
  change Height.logHeight₁ ((ξ : Fˣ) : F) ≤
    ((Module.finrank ℚ F : ℝ) + (S.card : ℝ)) * Real.log B
  have houtside (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S) :
      HeightOneSpectrum.adicAbv F v ((ξ : Fˣ) : F) = 1 := by
    have hv1 := Set.unit_valuation_eq_one (S : Set (HeightOneSpectrum (𝓞 F))) F ξ hv
    rw [HeightOneSpectrum.adicAbv_def, hv1]
    simp
  have hinf_le (w : InfinitePlace F) : w ((ξ : Fˣ) : F) ≤ B := by
    have h0 := hinf w
    rw [norm_sIdeleInfiniteCoord_sUnitEmbedding] at h0
    exact h0.trans (le_max_left _ _)
  have hfin_le (v : S) : HeightOneSpectrum.adicAbv F v.1 ((ξ : Fˣ) : F) ≤ B := by
    have h0 := hfin v
    rw [norm_sIdeleFiniteCoord_sUnitEmbedding, FinitePlace.mk_apply,
      FinitePlace.norm_embedding] at h0
    exact h0.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  rw [logHeight₁_eq_finsum_posLog_normalizedAbsValue]
  have hpos_eq :
      ∑ᶠ v : Place F, Real.posLog (normalizedAbsValue v ((ξ : Fˣ) : F)) =
        ∑ v ∈ S, Real.posLog (HeightOneSpectrum.adicAbv F v ((ξ : Fˣ) : F)) +
          ∑ w : InfinitePlace F, Real.posLog (w ((ξ : Fˣ) : F) ^ w.mult) := by
    have h := finsum_comp_log_normalizedAbsValue_eq_sum S (x := ((ξ : Fˣ) : F))
      (f := max 0) (max_self 0) houtside
    refine (finsum_congr fun v ↦ Real.posLog_apply).trans (h.trans ?_)
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun v _ ↦ Real.posLog_apply.symm
    · exact Finset.sum_congr rfl fun w _ ↦ by rw [Real.posLog_apply, Real.log_pow]
  rw [hpos_eq]
  have hfin_sum : ∑ v ∈ S, Real.posLog (HeightOneSpectrum.adicAbv F v ((ξ : Fˣ) : F)) ≤
      (S.card : ℝ) * Real.log B := by
    calc ∑ v ∈ S, Real.posLog (HeightOneSpectrum.adicAbv F v ((ξ : Fˣ) : F))
        ≤ ∑ _v ∈ S, Real.log B := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          rw [Real.posLog_apply]
          refine max_le hlogB ?_
          have hpos_v : 0 < HeightOneSpectrum.adicAbv F v ((ξ : Fˣ) : F) := by
            have := normalizedAbsValue_pos (Sum.inl v) (ξ : Fˣ).ne_zero
            rwa [normalizedAbsValue_inl] at this
          exact Real.log_le_log hpos_v (hfin_le ⟨v, hv⟩)
      _ = (S.card : ℝ) * Real.log B := by simp
  have hinf_sum : ∑ w : InfinitePlace F, Real.posLog (w ((ξ : Fˣ) : F) ^ w.mult) ≤
      (Module.finrank ℚ F : ℝ) * Real.log B := by
    calc ∑ w : InfinitePlace F, Real.posLog (w ((ξ : Fˣ) : F) ^ w.mult)
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log B := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [Real.posLog_apply, Real.log_pow]
          refine max_le (mul_nonneg (Nat.cast_nonneg _) hlogB) ?_
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_log (InfinitePlace.pos_iff.mpr (ξ : Fˣ).ne_zero) (hinf_le w))
            (Nat.cast_nonneg _)
      _ = (∑ w : InfinitePlace F, (w.mult : ℝ)) * Real.log B := (Finset.sum_mul _ _ _).symm
      _ = (Module.finrank ℚ F : ℝ) * Real.log B := by
          rw [← Nat.cast_sum, sum_mult_eq]
  linarith

/-- The diagonal $S$-unit subgroup `sUnitSubgroup F S` is discrete in `SIdeleGroup F S`. -/
theorem discreteTopology_sUnitSubgroup : DiscreteTopology (sUnitSubgroup F S) :=
  SUnitDecay.discreteTopology_sUnitSubgroup S

/-- `sUnitSubgroup F S` is closed in `SIdeleGroup F S`. -/
theorem isClosed_sUnitSubgroup : IsClosed (sUnitSubgroup F S : Set (SIdeleGroup F S)) :=
  SUnitDecay.isClosed_sUnitSubgroup S

/-- `sUnitNormOneSubgroup F S` is discrete in `sIdeleNormOne F S`. -/
instance discreteTopology_sUnitNormOneSubgroup :
    DiscreteTopology (sUnitNormOneSubgroup F S) := by
  let f : sUnitNormOneSubgroup F S → sUnitSubgroup F S :=
    fun x ↦ ⟨x.1.1, by
      rcases x.2 with ⟨ξ, hξ⟩
      exact SUnitDecay.mem_sUnitSubgroup_iff.mpr ⟨ξ, congrArg Subtype.val hξ⟩⟩
  have hf_inj : Function.Injective f := fun x y h ↦
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : sUnitSubgroup F S → SIdeleGroup F S) h))
  have hf_cont : Continuous f :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact DiscreteTopology.of_continuous_injective hf_cont hf_inj

/-- `sUnitNormOneSubgroup F S` is closed in `sIdeleNormOne F S`. -/
theorem isClosed_sUnitNormOneSubgroup :
    IsClosed (sUnitNormOneSubgroup F S : Set (sIdeleNormOne F S)) :=
  Subgroup.isClosed_of_discreteTopology

/-- The norm-one $S$-idele class group `SIdeleClassNormOne F S` is Hausdorff and regular. -/
instance t3Space_sIdeleClassNormOne : T3Space (SIdeleClassNormOne F S) := by
  have _ : IsClosed (sUnitNormOneSubgroup F S : Set (sIdeleNormOne F S)) :=
    isClosed_sUnitNormOneSubgroup F S
  infer_instance

/-- **Existence of a compact fundamental set $E_{F,S}^1 \subseteq \mathrm{GL}_1(A_{F,S})^1$**
meeting every $\mathcal{O}_{F,S}^\times$-orbit in $\mathrm{GL}_1(A_{F,S})^1$. -/
theorem exists_isCompact_sIdeleNormOne_fundamentalSet :
    ∃ E : Set (SIdeleGroup F S), IsCompact E ∧ E ⊆ (sIdeleNormOne F S : Set (SIdeleGroup F S)) ∧
      ∀ g ∈ sIdeleNormOne F S,
        ∃ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F, sUnitEmbedding F S ξ * g ∈ E := by
  classical
  obtain ⟨R, hR0, hR⟩ := exists_forall_abs_log_sub_le S (K := F)
  set c : ℝ := Real.exp R
  have hc_pos : 0 < c := Real.exp_pos R
  have hc_ge : 1 ≤ c := Real.one_le_exp hR0
  -- At each infinite place `w`, the closed annulus `c⁻¹ ≤ |z|_w ≤ c` is compact.
  have hcomp_inf (w : InfinitePlace F) :
      IsCompact {u : w.Completionˣ |
        c⁻¹ ≤ completionNormalizedAbsValue w u ∧ completionNormalizedAbsValue w u ≤ c} := by
    have hcomp_shell : IsCompact {z : w.Completion |
        c⁻¹ ≤ completionNormalizedAbsValue w z ∧ completionNormalizedAbsValue w z ≤ c} := by
      have hbd : IsCompact {z : w.Completion | ‖z‖ ≤ c} := by
        rcases InfinitePlace.isReal_or_isComplex w with hw | hw
        · let he := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
          have hpre : {z : w.Completion | ‖z‖ ≤ c} = he ⁻¹' Metric.closedBall (0 : ℝ) c := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
            have h0 : he 0 = 0 := map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
            have hd : ‖he z‖ = ‖z‖ := by
              simpa [dist_zero_right, h0] using he.isometry.dist_eq z 0
            rw [hd]
          rw [hpre]
          exact he.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 c)
        · let he := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
          have hpre : {z : w.Completion | ‖z‖ ≤ c} = he ⁻¹' Metric.closedBall (0 : ℂ) c := by
            ext z
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
            have h0 : he 0 = 0 :=
              map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
            have hd : ‖he z‖ = ‖z‖ := by
              simpa [dist_zero_right, h0] using he.isometry.dist_eq z 0
            rw [hd]
          rw [hpre]
          exact he.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 c)
      refine hbd.of_isClosed_subset ?_ fun z hz ↦ ?_
      · exact (isClosed_le continuous_const (continuous_completionNormalizedAbsValue w)).inter
          (isClosed_le (continuous_completionNormalizedAbsValue w) continuous_const)
      · have hle : ‖z‖ ^ w.mult ≤ c := by
          simpa [completionNormalizedAbsValue_apply] using hz.2
        by_cases h1 : ‖z‖ ≤ 1
        · exact h1.trans hc_ge
        · push Not at h1
          exact (le_self_pow₀ h1.le w.mult_ne_zero).trans hle
    have hsub : {u : w.Completionˣ |
        c⁻¹ ≤ completionNormalizedAbsValue w u ∧ completionNormalizedAbsValue w u ≤ c} =
        Units.embedProduct w.Completion ⁻¹'
          ({z : w.Completion |
            c⁻¹ ≤ completionNormalizedAbsValue w z ∧ completionNormalizedAbsValue w z ≤ c} ×ˢ
          (MulOpposite.op '' {z : w.Completion |
            c⁻¹ ≤ completionNormalizedAbsValue w z ∧ completionNormalizedAbsValue w z ≤ c})) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod,
        Set.mem_image]
      refine ⟨fun h ↦ ⟨h, ((u⁻¹ : w.Completionˣ) : w.Completion), ?_, rfl⟩, fun h ↦ h.1⟩
      have hpos : 0 < completionNormalizedAbsValue w (u : w.Completion) :=
        lt_of_lt_of_le (inv_pos.mpr hc_pos) h.1
      have hinv : completionNormalizedAbsValue w ((u⁻¹ : w.Completionˣ) : w.Completion) =
          (completionNormalizedAbsValue w (u : w.Completion))⁻¹ := by
        rw [completionNormalizedAbsValue_apply, completionNormalizedAbsValue_apply, ← inv_pow]
        congr 1
        have hmul : ‖(u : w.Completion)‖ * ‖((u⁻¹ : w.Completionˣ) : w.Completion)‖ = 1 := by
          rw [← norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, norm_one]
        exact eq_inv_of_mul_eq_one_right hmul
      rw [hinv]
      exact ⟨inv_anti₀ hpos h.2, (inv_le_comm₀ hpos hc_pos).mpr h.1⟩
    rw [hsub]
    exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hcomp_shell.prod (hcomp_shell.image MulOpposite.continuous_op))
  -- At each finite place `v ∈ S`, the closed shell `c⁻¹ ≤ ‖z‖ ≤ c` is compact.
  have hcomp_fin (v : S) :
      IsCompact {u : (v.1.adicCompletion F)ˣ |
        c⁻¹ ≤ ‖(u : v.1.adicCompletion F)‖ ∧ ‖(u : v.1.adicCompletion F)‖ ≤ c} := by
    have _ : IsNonarchimedeanLocalField (v.1.adicCompletion F) := inferInstance
    have hcomp_shell : IsCompact {z : v.1.adicCompletion F | c⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ c} := by
      obtain ⟨N : ℤ, hN⟩ : ∃ N : ℤ, c ≤ (v.1.asIdeal.absNorm : ℝ) ^ N := by
        have hq : (1 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
          exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.1
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c hq
        exact ⟨n, by simpa only [zpow_natCast] using hn.le⟩
      have hball : IsCompact {z : v.1.adicCompletion F |
          Valued.v z ≤ WithZero.exp N} := by
        obtain ⟨π, hπ⟩ := v.1.valuedAdicCompletion_surjective F (WithZero.exp N)
        have hπ0 : π ≠ 0 := (Valued.v).ne_zero_iff.mp (by rw [hπ]; exact WithZero.exp_ne_zero)
        have heq : {z : v.1.adicCompletion F | Valued.v z ≤ WithZero.exp N} =
            (π * ·) '' (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
            HeightOneSpectrum.mem_adicCompletionIntegers]
          constructor
          · intro hz
            refine ⟨π⁻¹ * z, ?_, mul_inv_cancel_left₀ hπ0 z⟩
            rw [map_mul, map_inv₀, hπ]
            have hle : (WithZero.exp N)⁻¹ * Valued.v z ≤ (WithZero.exp N)⁻¹ * WithZero.exp N :=
              mul_le_mul_of_nonneg_left hz zero_le
            rwa [inv_mul_cancel₀ WithZero.exp_ne_zero] at hle
          · rintro ⟨y, hy, rfl⟩
            rw [map_mul, hπ]
            exact (mul_le_mul_of_nonneg_left hy zero_le).trans_eq (mul_one _)
        rw [heq]
        have hO_comp : IsCompact (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
          have : CompactSpace (v.1.adicCompletionIntegers F) := inferInstance
          have himg : ((↑) : v.1.adicCompletionIntegers F → v.1.adicCompletion F) '' Set.univ =
              (v.1.adicCompletionIntegers F : Set (v.1.adicCompletion F)) := by
            rw [Set.image_univ, Subtype.range_coe]
          rw [← himg]
          exact isCompact_univ.image continuous_subtype_val
        exact hO_comp.image (continuous_const.mul continuous_id)
      refine hball.of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz ↦ ?_
      change Valued.v z ≤ WithZero.exp N
      by_cases hz0 : z = 0
      · simp [hz0]
      · have hz2 : ‖z‖ ≤ c := hz.2
        rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v.1 hz0] at hz2
        have hq : (1 : ℝ) < (v.1.asIdeal.absNorm : ℝ) := by
          exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.1
        have hlog_le : WithZero.log (Valued.v z) ≤ N :=
          (zpow_le_zpow_iff_right₀ hq).mp (hz2.trans hN)
        have hv_ne : Valued.v z ≠ 0 := (Valued.v).ne_zero_iff.mpr hz0
        rw [← WithZero.exp_log hv_ne]
        exact WithZero.exp_le_exp.mpr hlog_le
    have hsub : {u : (v.1.adicCompletion F)ˣ |
        c⁻¹ ≤ ‖(u : v.1.adicCompletion F)‖ ∧ ‖(u : v.1.adicCompletion F)‖ ≤ c} =
        Units.embedProduct (v.1.adicCompletion F) ⁻¹'
          ({z : v.1.adicCompletion F | c⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ c} ×ˢ
          (MulOpposite.op '' {z : v.1.adicCompletion F | c⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ c})) := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod,
        Set.mem_image]
      refine ⟨fun h ↦ ⟨h, ((u⁻¹ : (v.1.adicCompletion F)ˣ) : v.1.adicCompletion F), ?_, rfl⟩,
        fun h ↦ h.1⟩
      have hpos : 0 < ‖(u : v.1.adicCompletion F)‖ := lt_of_lt_of_le (inv_pos.mpr hc_pos) h.1
      have hinv : ‖((u⁻¹ : (v.1.adicCompletion F)ˣ) : v.1.adicCompletion F)‖ =
          ‖(u : v.1.adicCompletion F)‖⁻¹ := by
        have hmul : ‖(u : v.1.adicCompletion F)‖ *
            ‖((u⁻¹ : (v.1.adicCompletion F)ˣ) : v.1.adicCompletion F)‖ = 1 := by
          rw [← norm_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, norm_one]
        exact eq_inv_of_mul_eq_one_right hmul
      rw [hinv]
      exact ⟨inv_anti₀ hpos h.2, (inv_le_comm₀ hpos hc_pos).mpr h.1⟩
    rw [hsub]
    exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hcomp_shell.prod (hcomp_shell.image MulOpposite.continuous_op))
  let E_box : Set (SIdeleGroup F S) :=
    (sIdeleLocalUnitsEquiv F S).symm ''
      ((Set.pi Set.univ fun w : InfinitePlace F ↦
          {u : w.Completionˣ |
            c⁻¹ ≤ completionNormalizedAbsValue w u ∧ completionNormalizedAbsValue w u ≤ c}) ×ˢ
       (Set.pi Set.univ fun v : S ↦
          {u : (v.1.adicCompletion F)ˣ |
            c⁻¹ ≤ ‖(u : v.1.adicCompletion F)‖ ∧ ‖(u : v.1.adicCompletion F)‖ ≤ c}))
  have hE_box_comp : IsCompact E_box :=
    ((isCompact_univ_pi hcomp_inf).prod (isCompact_univ_pi hcomp_fin)).image
      (sIdeleLocalUnitsEquiv F S).symm.continuous
  let E : Set (SIdeleGroup F S) := E_box ∩ (sIdeleNormOne F S : Set (SIdeleGroup F S))
  refine ⟨E, hE_box_comp.inter_right (isClosed_sIdeleNormOne F S), Set.inter_subset_right, ?_⟩
  intro g hg
  have hgnorm : ((sIdeleNorm F S g : ℝ≥0) : ℝ) = 1 := by
    rw [(mem_sIdeleNormOne_iff F S).mp hg, Units.val_one, NNReal.coe_one]
  let z_inf : InfinitePlace F → ℝ :=
    fun w ↦ -Real.log (completionNormalizedAbsValue w (sIdeleInfiniteCoord w g))
  let z_fin : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v ↦ if hv : v ∈ S then -Real.log ‖(sIdeleFiniteCoord ⟨v, hv⟩ g : v.adicCompletion F)‖ else 0
  have hpos_inf (w : InfinitePlace F) :
      0 < completionNormalizedAbsValue w (sIdeleInfiniteCoord w g) := by
    rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (sIdeleInfiniteCoord w g).ne_zero) _
  have hpos_fin (v : S) : 0 < ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ :=
    norm_pos_iff.mpr (sIdeleFiniteCoord v g).ne_zero
  have hsum_zero : ∑ w : InfinitePlace F, z_inf w + ∑ v ∈ S, z_fin v = 0 := by
    have hprod := coe_sIdeleNorm F S g
    rw [hgnorm] at hprod
    have hlog := congrArg Real.log hprod.symm
    rw [Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hpos_inf w).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hpos_fin v).ne'),
      Real.log_prod (fun w _ ↦ (hpos_inf w).ne'),
      Real.log_prod (fun v _ ↦ (hpos_fin v).ne')] at hlog
    have hfin_eq : ∑ v ∈ S, z_fin v =
        -∑ v : S, Real.log ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ := by
      rw [← Finset.sum_coe_sort S, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [z_fin, v.2]
    have hinf_eq : ∑ w : InfinitePlace F, z_inf w =
        -∑ w : InfinitePlace F,
          Real.log (completionNormalizedAbsValue w (sIdeleInfiniteCoord w g)) := by
      rw [← Finset.sum_neg_distrib]
    rw [hinf_eq, hfin_eq]
    linarith
  obtain ⟨ξ, hξ_inf, hξ_fin⟩ := hR z_inf z_fin hsum_zero
  refine ⟨ξ, ?_, ?_⟩
  · refine ⟨sIdeleLocalUnitsEquiv F S (sUnitEmbedding F S ξ * g), ⟨?_, ?_⟩,
      (sIdeleLocalUnitsEquiv F S).symm_apply_apply _⟩
    · intro w _
      change c⁻¹ ≤ completionNormalizedAbsValue w ((sIdeleLocalUnitsEquiv F S
        (sUnitEmbedding F S ξ * g)).1 w) ∧
        completionNormalizedAbsValue w ((sIdeleLocalUnitsEquiv F S
          (sUnitEmbedding F S ξ * g)).1 w) ≤ c
      rw [sIdeleLocalUnitsEquiv_apply_fst, map_mul, Units.val_mul, map_mul,
        completionNormalizedAbsValue_sIdeleInfiniteCoord_sUnitEmbedding]
      have hpos : 0 < w ((ξ : Fˣ) : F) ^ w.mult *
          completionNormalizedAbsValue w (sIdeleInfiniteCoord w g) :=
        mul_pos (pow_pos (InfinitePlace.pos_iff.mpr (ξ : Fˣ).ne_zero) _) (hpos_inf w)
      have habs : |Real.log (w ((ξ : Fˣ) : F) ^ w.mult *
          completionNormalizedAbsValue w (sIdeleInfiniteCoord w g))| ≤ R := by
        rw [Real.log_mul (pow_pos (InfinitePlace.pos_iff.mpr (ξ : Fˣ).ne_zero) _).ne'
          (hpos_inf w).ne', Real.log_pow]
        simpa [z_inf, sub_neg_eq_add] using hξ_inf w
      have ⟨hle1, hle2⟩ := abs_le.mp habs
      refine ⟨?_, ?_⟩
      · rw [← Real.exp_neg]
        exact (Real.exp_le_exp.mpr hle1).trans_eq (Real.exp_log hpos)
      · exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hle2)
    · intro v _
      change c⁻¹ ≤ ‖((sIdeleLocalUnitsEquiv F S
        (sUnitEmbedding F S ξ * g)).2 v : v.1.adicCompletion F)‖ ∧
        ‖((sIdeleLocalUnitsEquiv F S
          (sUnitEmbedding F S ξ * g)).2 v : v.1.adicCompletion F)‖ ≤ c
      rw [sIdeleLocalUnitsEquiv_apply_snd, map_mul, Units.val_mul, norm_mul,
        norm_sIdeleFiniteCoord_sUnitEmbedding]
      have hpos : 0 < FinitePlace.mk v.1 ((ξ : Fˣ) : F) *
          ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖ :=
        mul_pos (FinitePlace.pos_iff.mpr (ξ : Fˣ).ne_zero) (hpos_fin v)
      have habs : |Real.log (FinitePlace.mk v.1 ((ξ : Fˣ) : F) *
          ‖(sIdeleFiniteCoord v g : v.1.adicCompletion F)‖)| ≤ R := by
        rw [Real.log_mul (FinitePlace.pos_iff.mpr (ξ : Fˣ).ne_zero).ne' (hpos_fin v).ne']
        simpa [z_fin, v.2, sub_neg_eq_add] using hξ_fin v.1 v.2
      have ⟨hle1, hle2⟩ := abs_le.mp habs
      refine ⟨?_, ?_⟩
      · rw [← Real.exp_neg]
        exact (Real.exp_le_exp.mpr hle1).trans_eq (Real.exp_log hpos)
      · exact (Real.exp_log hpos).symm.trans_le (Real.exp_le_exp.mpr hle2)
  · rw [SetLike.mem_coe, mem_sIdeleNormOne_iff, map_mul, sIdeleNorm_sUnitEmbedding, one_mul]
    exact (mem_sIdeleNormOne_iff F S).mp hg

/-- **The norm-one $S$-idele class group $J_{F,S}^1$ is compact.** -/
instance compactSpace_sIdeleClassNormOne : CompactSpace (SIdeleClassNormOne F S) := by
  obtain ⟨E, hE_comp, _, hE_cov⟩ := exists_isCompact_sIdeleNormOne_fundamentalSet F S
  have hE1_comp : IsCompact (((↑) : sIdeleNormOne F S → SIdeleGroup F S) ⁻¹' E) :=
    (isClosed_sIdeleNormOne F S).isClosedEmbedding_subtypeVal.isCompact_preimage hE_comp
  have hq : Continuous (QuotientGroup.mk : sIdeleNormOne F S → SIdeleClassNormOne F S) :=
    continuous_quot_mk
  rw [← isCompact_univ_iff]
  refine (hE1_comp.image hq).of_isClosed_subset isClosed_univ fun q _ ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨ξ, hξ⟩ := hE_cov g.1 g.2
  refine ⟨⟨sUnitEmbedding F S ξ * g.1,
    (mem_sIdeleNormOne_iff F S).mpr (by rw [map_mul, sIdeleNorm_sUnitEmbedding, one_mul,
      (mem_sIdeleNormOne_iff F S).mp g.2])⟩, hξ, ?_⟩
  rw [QuotientGroup.eq]
  refine ⟨ξ⁻¹, ?_⟩
  apply Subtype.ext
  change sUnitEmbedding F S ξ⁻¹ = (sUnitEmbedding F S ξ * g.1)⁻¹ * g.1
  rw [map_inv, mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]

/-- Every $S$-idele $g \in \mathrm{GL}_1(A_{F,S})$ can be translated by an $S$-unit into
$\tau(\mathbb{R}_{>0}) \cdot E$, where $E \subseteq \mathrm{GL}_1(A_{F,S})^1$ is a compact
fundamental set. -/
theorem exists_sUnit_mul_mem_section_mul_fundamentalSet
    (τ : ℝ≥0ˣ →ₜ* SIdeleGroup F S) (hτ : Function.RightInverse τ (sIdeleNorm F S))
    {E : Set (SIdeleGroup F S)}
    (hE_cov : ∀ g ∈ sIdeleNormOne F S,
      ∃ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F, sUnitEmbedding F S ξ * g ∈ E)
    (g : SIdeleGroup F S) :
    ∃ (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) (e : SIdeleGroup F S),
      e ∈ E ∧ sUnitEmbedding F S ξ * g = τ (sIdeleNorm F S g) * e := by
  let g₁ : SIdeleGroup F S := g * (τ (sIdeleNorm F S g))⁻¹
  have hg₁ : g₁ ∈ sIdeleNormOne F S := by
    rw [mem_sIdeleNormOne_iff, map_mul, map_inv, hτ, mul_inv_cancel]
  obtain ⟨ξ, hξ⟩ := hE_cov g₁ hg₁
  refine ⟨ξ, sUnitEmbedding F S ξ * g₁, hξ, ?_⟩
  simp only [g₁]
  rw [mul_left_comm (τ (sIdeleNorm F S g)), mul_comm (τ (sIdeleNorm F S g)),
    mul_assoc, inv_mul_cancel, mul_one]

end SUnits

/-! ### Denominator clearing and lattice summability for bounded-denominator $S$-units -/

section LatticeSummability

variable (F) (S : Finset (HeightOneSpectrum (𝓞 F)))

/-- Given nonnegative bounds `R v` at all places `v ∈ S`, there exists a nonzero algebraic integer
`d ∈ 𝓞 F` such that `d * ξ ∈ 𝓞 F` for every $S$-unit `ξ` satisfying `‖ξ‖_v ≤ R v` at all `v ∈ S`. -/
theorem exists_integer_mul_mem_ringOfIntegers_of_sUnit {R : S → ℝ} (hR : ∀ v : S, 0 ≤ R v) :
    ∃ d : 𝓞 F, d ≠ 0 ∧
      ∀ ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
        (∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤ R v) →
        ∃ y : 𝓞 F, (y : F) = (d : F) * ((ξ : Fˣ) : F) := by
  classical
  let T : Finset (FinitePlace F) := S.image FinitePlace.mk
  let R' : FinitePlace F → ℝ := fun u ↦
    if hu : u.maximalIdeal ∈ S then R ⟨u.maximalIdeal, hu⟩ else 0
  have hR' : ∀ u ∈ T, 0 ≤ R' u := by
    intro u _
    dsimp only [R']
    split_ifs with hu
    · exact hR ⟨u.maximalIdeal, hu⟩
    · exact le_rfl
  obtain ⟨d, hd0, hd⟩ := FinitePlace.exists_ne_zero_forall_mul_apply_le T hR'
  refine ⟨d, hd0, fun ξ hξ ↦ ?_⟩
  have hval : ∀ v : HeightOneSpectrum (𝓞 F),
      v.valuation F ((d : F) * ((ξ : Fˣ) : F)) ≤ 1 := by
    intro v
    rw [← FinitePlace.mk_apply_le_one_iff, map_mul]
    by_cases hv : v ∈ S
    · have huT : FinitePlace.mk v ∈ T := Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have hdv : FinitePlace.mk v (d : F) * R ⟨v, hv⟩ ≤ 1 := by
        simpa [R', FinitePlace.maximalIdeal_mk, hv] using hd (FinitePlace.mk v) huT
      have hξv : FinitePlace.mk v ((ξ : Fˣ) : F) ≤ R ⟨v, hv⟩ := by
        have h0 := hξ ⟨v, hv⟩
        rwa [norm_sIdeleFiniteCoord_sUnitEmbedding] at h0
      exact (mul_le_mul_of_nonneg_left hξv (apply_nonneg (FinitePlace.mk v) (d : F))).trans hdv
    · have hξv : FinitePlace.mk v ((ξ : Fˣ) : F) = 1 := by
        have hv1 := Set.unit_valuation_eq_one (S : Set (HeightOneSpectrum (𝓞 F))) F ξ hv
        rw [FinitePlace.mk_apply, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def, hv1]
        simp
      rw [hξv, mul_one]
      exact (FinitePlace.mk_apply_le_one_iff v (d : F)).mpr (v.valuation_le_one d)
  exact HeightOneSpectrum.mem_integers_of_valuation_le_one F ((d : F) * ((ξ : Fˣ) : F)) hval

/-- The mixed-space norm of a diagonally embedded $S$-unit is strictly positive. -/
theorem norm_mixedEmbedding_sUnit_pos (ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    0 < ‖mixedEmbedding F ((ξ : Fˣ) : F)‖ :=
  norm_pos_iff.mpr <| by
    intro h0
    have h1 := (mixedEmbedding F).injective (h0.trans (map_zero (mixedEmbedding F)).symm)
    exact (ξ : Fˣ).ne_zero h1

/-- For any exponent `r > [F : ℚ]` and any uniform upper bound `R v` at all places `v ∈ S`, the
inverse $r$-th power `‖mixedEmbedding F ξ‖ ^ (-r)` is summable over the $S$-units satisfying
`‖ξ‖_v ≤ R v` for all `v ∈ S`. -/
theorem summable_inv_norm_mixedEmbedding_pow_of_sUnit {R : S → ℝ} (hR : ∀ v : S, 0 ≤ R v)
    {r : ℕ} (hr : Module.finrank ℚ F < r) :
    Summable fun ξ : {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F //
      ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤ R v} ↦
      (‖mixedEmbedding F ((ξ.1 : Fˣ) : F)‖ ^ r)⁻¹ := by
  classical
  obtain ⟨d, hd0, hd⟩ := exists_integer_mul_mem_ringOfIntegers_of_sUnit F S hR
  have hd_ne : (d : F) ≠ 0 := by
    intro h
    exact hd0 (RingOfIntegers.coe_eq_zero_iff.mp h)
  have hd_norm_pos : 0 < ‖mixedEmbedding F (d : F)‖ :=
    norm_pos_iff.mpr fun h0 ↦
      hd_ne ((mixedEmbedding F).injective (h0.trans (map_zero (mixedEmbedding F)).symm))
  have hrank : Module.finrank ℤ (mixedEmbedding.integerLattice F) = Module.finrank ℚ F := by
    rw [ZLattice.rank ℝ (mixedEmbedding.integerLattice F), mixedEmbedding.finrank]
  have hlat_sum : Summable fun ℓ : mixedEmbedding.integerLattice F ↦
      (‖(ℓ : mixedSpace F)‖ ^ r)⁻¹ := by
    refine (ZLattice.summable_norm_pow_inv (mixedEmbedding.integerLattice F) r
      (hrank ▸ hr)).congr fun ℓ ↦ ?_
    rw [inv_pow]
    rfl
  let toLat : {ξ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F //
      ∀ v : S, ‖(sIdeleFiniteCoord v (sUnitEmbedding F S ξ) : v.1.adicCompletion F)‖ ≤ R v} →
      mixedEmbedding.integerLattice F :=
    fun ξ ↦ ⟨mixedEmbedding F ((d : F) * ((ξ.1 : Fˣ) : F)), by
      obtain ⟨y, hy⟩ := hd ξ.1 ξ.2
      exact ⟨y, by change mixedEmbedding F (y : F) = _; rw [hy]⟩⟩
  have htoLat_inj : Function.Injective toLat := by
    intro ξ₁ ξ₂ h
    have h1 : mixedEmbedding F ((d : F) * ((ξ₁.1 : Fˣ) : F)) =
        mixedEmbedding F ((d : F) * ((ξ₂.1 : Fˣ) : F)) := congrArg Subtype.val h
    have h2 : (d : F) * ((ξ₁.1 : Fˣ) : F) = (d : F) * ((ξ₂.1 : Fˣ) : F) :=
      (mixedEmbedding F).injective h1
    have h3 : ((ξ₁.1 : Fˣ) : F) = ((ξ₂.1 : Fˣ) : F) := mul_left_cancel₀ hd_ne h2
    exact Subtype.ext (Subtype.ext (Units.ext h3))
  have hcomp_sum : Summable fun ξ ↦
      (‖mixedEmbedding F (d : F)‖ ^ r) * (‖(toLat ξ : mixedSpace F)‖ ^ r)⁻¹ :=
    (hlat_sum.comp_injective htoLat_inj).mul_left (‖mixedEmbedding F (d : F)‖ ^ r)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ξ ↦ ?_) hcomp_sum
  have hsubmul : ‖(toLat ξ : mixedSpace F)‖ ≤
      ‖mixedEmbedding F (d : F)‖ * ‖mixedEmbedding F ((ξ.1 : Fˣ) : F)‖ := by
    change ‖mixedEmbedding F ((d : F) * ((ξ.1 : Fˣ) : F))‖ ≤ _
    rw [map_mul]
    exact norm_mul_le _ _
  have htoLat_pos : 0 < ‖(toLat ξ : mixedSpace F)‖ :=
    norm_pos_iff.mpr fun h0 ↦ mul_ne_zero hd_ne (ξ.1 : Fˣ).ne_zero
      ((mixedEmbedding F).injective (h0.trans (map_zero (mixedEmbedding F)).symm))
  have hpow : ‖(toLat ξ : mixedSpace F)‖ ^ r ≤
      ‖mixedEmbedding F (d : F)‖ ^ r * ‖mixedEmbedding F ((ξ.1 : Fˣ) : F)‖ ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ htoLat_pos.le hsubmul r
  calc (‖mixedEmbedding F ((ξ.1 : Fˣ) : F)‖ ^ r)⁻¹
      = ‖mixedEmbedding F (d : F)‖ ^ r *
          (‖mixedEmbedding F (d : F)‖ ^ r * ‖mixedEmbedding F ((ξ.1 : Fˣ) : F)‖ ^ r)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hd_norm_pos r).ne', one_mul]
    _ ≤ ‖mixedEmbedding F (d : F)‖ ^ r * (‖(toLat ξ : mixedSpace F)‖ ^ r)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos htoLat_pos r) hpow) (by positivity)

/-- Lower bound comparing the `mixedSpace` norm of `a * b` with the minimum local norm of `a`
across all infinite places. -/
theorem mul_norm_le_norm_ringEquiv_mixedSpace_mul (a b : InfiniteAdeleRing F)
    {c : ℝ} (ha : ∀ w : InfinitePlace F, c ≤ ‖a w‖) :
    c * ‖InfiniteAdeleRing.ringEquiv_mixedSpace F b‖ ≤
      ‖InfiniteAdeleRing.ringEquiv_mixedSpace F (a * b)‖ := by
  classical
  have hnormAt (x : InfiniteAdeleRing F) (w : InfinitePlace F) :
      mixedEmbedding.normAtPlace w (InfiniteAdeleRing.ringEquiv_mixedSpace F x) = ‖x w‖ := by
    rcases InfinitePlace.isReal_or_isComplex w with hw | hw
    · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw,
        InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
        (map_zero _) (x w)
    · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw,
        InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
        (map_zero _) (x w)
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace, mixedEmbedding.norm_eq_sup'_normAtPlace]
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun w ↦ mixedEmbedding.normAtPlace w (InfiniteAdeleRing.ringEquiv_mixedSpace F b))
  rw [hw]
  refine le_trans ?_ (Finset.le_sup' (f := fun w' ↦
    mixedEmbedding.normAtPlace w' (InfiniteAdeleRing.ringEquiv_mixedSpace F (a * b)))
    (Finset.mem_univ w))
  rw [hnormAt b w, hnormAt (a * b) w, Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (ha w) (norm_nonneg _)

end LatticeSummability

end NumberField.AdelicTheta
