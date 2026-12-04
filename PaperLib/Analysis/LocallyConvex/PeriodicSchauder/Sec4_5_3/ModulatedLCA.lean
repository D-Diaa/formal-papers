/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact

/-!
# Modulated Locally Compact Abelian Groups, Splittings, and Monogenic Character Fibers

This module defines $\mathbb{R}_{>0}$-modulated locally compact abelian groups (`ModulatedLCA`)
and develops their canonical topological group splittings, monogenic quotient geometry, and
annihilator character-fiber parametrization:

1. **Modulated LCA groups (`ModulatedLCA`)**: a Hausdorff, locally compact, commutative topological
   group $G$ equipped with a continuous proper surjective norm homomorphism
   $|\cdot|_G : G \to \mathbb{R}_{>0}$ (`NNRealˣ`) and a continuous homomorphic section
   $\tau : \mathbb{R}_{>0} \to G$, with compact norm-one kernel $G_1 = \ker |\cdot|_G$
   (including constructor `ModulatedLCA.ofCompactKer` deriving properness from compactness of
   $\ker |\cdot|_G$).
2. **Product splittings $G \simeq_t^* G_1 \times \mathbb{R}_{>0}$ and
   $G \simeq_t G_1 \times \mathbb{R}$**: via $G_1 = \ker |\cdot|_G$ and $\log \circ |\cdot|_G$,
   giving `ModulatedLCA.prodNormEquiv` and `ModulatedLCA.prodRealEquiv` with explicit translation
   and power formulas, plus the logarithmic isomorphism
   `ModulatedLCA.nnrealUnitsLogEquiv : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ`.
3. **Monogenic subgroups and compact quotients**: for $\gamma \in G$ with $|\gamma|_G > 1$, the
   subgroup $\gamma^{\mathbb{Z}}$ is closed and discrete, $G / \gamma^{\mathbb{Z}}$ is compact
   and Hausdorff (`ModulatedLCA.compactSpace_quotientZPowers`), and when $\pi_1(\gamma) = 1$,
   $G / \gamma^{\mathbb{Z}} \simeq_t G_1 \times \mathbb{R} / (\log |\gamma|_G)\mathbb{Z}$
   (`ModulatedLCA.quotientZPowersEquiv`), alongside the general continuous quotient projection
   `ModulatedLCA.quotientCircleMap`.
4. **Unitary character fibers on $(\gamma^{\mathbb{Z}})^\perp_\chi$**: classification of
   $G_1$-trivial characters as $g \mapsto |g|_G^{i t}$
   (`ModulatedLCA.existsUnique_normPowerChar_of_eq_one_on_normOne`) and the explicit
   $\mathbb{Z}$-parametrization `ModulatedLCA.fiberEquiv` of the $\chi|_{G_1}$-fiber
   $(\gamma^{\mathbb{Z}})^\perp_\chi$ whenever $\log |\gamma|_G \neq 0$.
5. **Canonical instances**: `ModulatedLCA.ofReal` on $\mathbb{R}_{>0}$ (`ℝ≥0ˣ`),
   `ModulatedLCA.ofCompactProd` on $K \times \mathbb{R}_{>0}$, and `ModulatedLCA.ofNumberField`
   on the idele class group $C_K = \mathbb{I}_K / K^\times$ of any number field $K$.

## Main definitions

* `PaperLib.PeriodicSchauder.ModulatedLCA`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.ofCompactKer`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.normOne`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.normVal`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.logNorm`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.expNNRealUnit`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.nnrealUnitsLogEquiv`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.expSection`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.projNormOne`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.prodNormEquiv`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.prodRealEquiv`
* `PaperLib.PeriodicSchauder.ModulatedLCA.zpowers`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.logPeriod`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.quotientZPowersEquiv`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.quotientCircleMap`
* `PaperLib.PeriodicSchauder.ModulatedLCA.normPowerChar`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.annihilatorFiber`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.phaseParam`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.fiberCharacter`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.fiberEquiv`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.monogenicAnnihilator`
* `PaperLib.PeriodicSchauder.ModulatedLCA.ofReal`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.ofCompactProd`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.ofNumberField`

## Main results

* `PaperLib.PeriodicSchauder.ModulatedLCA.isClosed_normOne`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.isCompact_normOne`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.eq_projNormOne_mul_expSection`
* `PaperLib.PeriodicSchauder.ModulatedLCA.zpow_injective`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.isClosed_zpowers`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.discreteTopology_zpowers`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.compactSpace_quotientZPowers`
* `PaperLib.PeriodicSchauder.ModulatedLCA.existsUnique_normPowerChar_of_eq_one_on_normOne`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.fiberCharacter_mem_annihilatorFiber`,
  `PaperLib.PeriodicSchauder.ModulatedLCA.existsUnique_fiberCharacter_eq`

## References

* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*,
  London Math. Soc. Lecture Note Ser. 29, Cambridge Univ. Press, 1977,
  `doi:10.1017/cbo9780511600722`.
* W. Rudin, *Fourier Analysis on Groups*, Wiley Classics Library, John Wiley & Sons, 1990,
  `doi:10.1002/9781118165621`.
* H. Reiter and J. D. Stegeman, *Classical Harmonic Analysis and Locally Compact Groups*,
  London Math. Soc. Monogr. 22, Clarendon Press, Oxford, 2000,
  `doi:10.1093/oso/9780198511892.001.0001`.
* M. S. Osborne, *On the Schwartz-Bruhat space and the Paley-Wiener theorem for locally compact
  abelian groups*, J. Funct. Anal. 19 (1975), 40–49, `doi:10.1016/0022-1236(75)90005-1`.
* R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. 127 (2005), 519–595, `doi:10.1215/s0012-7094-04-12734-4`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder NNReal Real

namespace PaperLib.PeriodicSchauder

/-! ### 1. Modulated locally compact abelian groups -/

/-- An $\mathbb{R}_{>0}$-modulated locally compact abelian group: a Hausdorff, locally compact
commutative topological group $G$ equipped with a continuous proper surjective norm homomorphism
`norm : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic section `sectionHom` right inverse to `norm`. -/
structure ModulatedLCA (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] where
  /-- The continuous norm homomorphism $|\cdot|_G : G \to \mathbb{R}_{>0}$. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The norm homomorphism is proper (in particular, its kernel $G_1$ is compact). -/
  isProper_norm : IsProperMap norm
  /-- The continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse property $|\tau(t)|_G = t$. -/
  norm_sectionHom : Function.RightInverse sectionHom norm

namespace ModulatedLCA

section PosRealLog

/-- Positive real exponential as a unit of `ℝ≥0`. -/
@[expose] def expNNRealUnit (t : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨Real.exp t, (Real.exp_pos t).le⟩ (by
    intro h
    have : Real.exp t = 0 := congrArg NNReal.toReal h
    exact (Real.exp_pos t).ne' this)

@[simp]
theorem coe_expNNRealUnit (t : ℝ) : ((expNNRealUnit t : ℝ≥0) : ℝ) = Real.exp t := rfl

@[simp]
theorem expNNRealUnit_zero : expNNRealUnit 0 = 1 := by
  apply Units.ext
  apply NNReal.eq
  simp

@[simp]
theorem expNNRealUnit_add (s t : ℝ) :
    expNNRealUnit (s + t) = expNNRealUnit s * expNNRealUnit t := by
  apply Units.ext
  apply NNReal.eq
  simp [Real.exp_add]

@[simp]
theorem expNNRealUnit_neg (t : ℝ) : expNNRealUnit (-t) = (expNNRealUnit t)⁻¹ := by
  apply Units.ext
  apply NNReal.eq
  simp [Real.exp_neg]

/-- Continuity of `expNNRealUnit : ℝ → ℝ≥0ˣ`. -/
@[fun_prop]
theorem continuous_expNNRealUnit : Continuous expNNRealUnit := by
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · exact Continuous.subtype_mk Real.continuous_exp _
  · have hinv : (fun t : ℝ ↦ ((expNNRealUnit t)⁻¹ : ℝ≥0)) =
        fun t : ℝ ↦ ⟨Real.exp (-t), (Real.exp_pos (-t)).le⟩ := by
      ext t
      change ((expNNRealUnit t : ℝ≥0) : ℝ)⁻¹ = Real.exp (-t)
      simp [Real.exp_neg]
    exact MulOpposite.continuous_op.comp
      (hinv ▸ Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _)

/-- Continuous topological group isomorphism `ℝ≥0ˣ ≃ₜ* Multiplicative ℝ` sending
`t ↦ log t`. -/
@[expose] def nnrealUnitsLogEquiv : ℝ≥0ˣ ≃ₜ* Multiplicative ℝ where
  toFun t := Multiplicative.ofAdd (Real.log (t : ℝ))
  invFun x := expNNRealUnit (Multiplicative.toAdd x)
  left_inv t := by
    ext
    exact Real.exp_log (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt)
  right_inv x := by
    change Multiplicative.ofAdd (Real.log (Real.exp (Multiplicative.toAdd x))) = x
    rw [Real.log_exp]
    rfl
  map_mul' s t := by
    change Multiplicative.ofAdd (Real.log ((s : ℝ) * (t : ℝ))) =
      Multiplicative.ofAdd (Real.log (s : ℝ)) * Multiplicative.ofAdd (Real.log (t : ℝ))
    rw [Real.log_mul (NNReal.coe_pos.mpr (Units.ne_zero s).bot_lt).ne'
      (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt).ne', ← ofAdd_add]
  continuous_toFun := by
    have hcont : Continuous (fun t : ℝ≥0ˣ ↦ Real.log (t : ℝ)) :=
      Real.continuousOn_log.comp_continuous (NNReal.continuous_coe.comp Units.continuous_val)
        fun t ↦ (NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt).ne'
    exact continuous_ofAdd.comp hcont
  continuous_invFun := continuous_expNNRealUnit.comp continuous_toAdd

/-- Value of `nnrealUnitsLogEquiv` under `Multiplicative.toAdd`. -/
theorem nnrealUnitsLogEquiv_apply (t : ℝ≥0ˣ) :
    Multiplicative.toAdd (nnrealUnitsLogEquiv t) = Real.log (t : ℝ) := rfl

/-- Real value of `nnrealUnitsLogEquiv.symm`. -/
theorem nnrealUnitsLogEquiv_symm_coe (x : Multiplicative ℝ) :
    ((nnrealUnitsLogEquiv.symm x : ℝ≥0ˣ) : ℝ) = Real.exp (Multiplicative.toAdd x) := rfl

end PosRealLog

section CompactKerCtor

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Construct a `ModulatedLCA G` from a continuous norm homomorphism, a continuous homomorphic
right-inverse section, and compactness of the norm-one kernel `norm.ker` (properness of `norm`
follows from the splitting `G ≃ₜ* norm.ker × ℝ≥0ˣ`). -/
@[expose] def ofCompactKer (norm : G →ₜ* ℝ≥0ˣ) (sectionHom : ℝ≥0ˣ →ₜ* G)
    (norm_sectionHom : Function.RightInverse sectionHom norm)
    (isCompact_ker : IsCompact (norm.ker : Set G)) : ModulatedLCA G where
  norm := norm
  isProper_norm := by
    have : CompactSpace norm.ker := isCompact_iff_compactSpace.mp isCompact_ker
    let e : G ≃ₜ* norm.ker × ℝ≥0ˣ :=
      ContinuousMulEquiv.kerProdOfRightInverse norm sectionHom norm_sectionHom
        (fun _ ↦ Iff.rfl)
    have hcomp : (fun g : G ↦ norm g) = (Prod.snd : norm.ker × ℝ≥0ˣ → ℝ≥0ˣ) ∘ e := by
      funext g
      exact (ContinuousMulEquiv.kerProdOfRightInverse_apply_snd norm sectionHom norm_sectionHom
        (fun _ ↦ Iff.rfl) g).symm
    change IsProperMap (fun g ↦ norm g)
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap
  sectionHom := sectionHom
  norm_sectionHom := norm_sectionHom

end CompactKerCtor

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedLCA G)

/-- The norm-one subgroup $G_1 = \ker(|\cdot|_G) \le G$. -/
@[expose] def normOne : Subgroup G :=
  M.norm.toMonoidHom.ker

/-- Definitional characterization of `normOne`. -/
theorem normOne_def : M.normOne = M.norm.toMonoidHom.ker := rfl

@[simp, grind =]
theorem mem_normOne_iff {g : G} : g ∈ M.normOne ↔ M.norm g = 1 :=
  Iff.rfl

/-- The norm homomorphism is surjective (from its right inverse `sectionHom`). -/
theorem norm_surjective : Function.Surjective M.norm :=
  M.norm_sectionHom.surjective

/-- The positive real value $|g|_G \in (0, \infty)$ of `M.norm g`. -/
@[expose] def normVal (g : G) : ℝ :=
  ((M.norm g : ℝ≥0) : ℝ)

theorem normVal_def (g : G) : M.normVal g = ((M.norm g : ℝ≥0) : ℝ) := rfl

@[simp]
theorem normVal_pos (g : G) : 0 < M.normVal g :=
  NNReal.coe_pos.mpr (Units.ne_zero (M.norm g)).bot_lt

/-- The real-valued norm `M.normVal g` is never zero. -/
theorem normVal_ne_zero (g : G) : M.normVal g ≠ 0 :=
  (M.normVal_pos g).ne'

@[simp]
theorem normVal_one : M.normVal 1 = 1 := by
  simp [normVal]

@[simp]
theorem normVal_mul (g h : G) : M.normVal (g * h) = M.normVal g * M.normVal h := by
  simp [normVal, map_mul]

@[simp]
theorem normVal_inv (g : G) : M.normVal g⁻¹ = (M.normVal g)⁻¹ := by
  simp [normVal, map_inv]

@[simp]
theorem normVal_zpow (g : G) (n : ℤ) : M.normVal (g ^ n) = (M.normVal g) ^ n := by
  simp [normVal, map_zpow]

@[simp]
theorem normVal_coe (u : M.normOne) : M.normVal (u : G) = 1 := by
  have hu : M.norm (u : G) = 1 := u.2
  simp [normVal, hu]

/-- Continuity of the real-valued norm `M.normVal`. -/
@[fun_prop]
theorem continuous_normVal : Continuous M.normVal :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.norm.continuous)

/-- The logarithmic norm homomorphism $\log |\cdot|_G : G \to \mathbb{R}$. -/
@[expose] def logNorm (g : G) : ℝ :=
  Real.log (M.normVal g)

theorem logNorm_def (g : G) : M.logNorm g = Real.log (M.normVal g) := rfl

@[simp]
theorem logNorm_one : M.logNorm 1 = 0 := by
  simp [logNorm]

@[simp]
theorem logNorm_mul (g h : G) : M.logNorm (g * h) = M.logNorm g + M.logNorm h := by
  simp only [logNorm, normVal_mul]
  exact Real.log_mul (M.normVal_pos g).ne' (M.normVal_pos h).ne'

@[simp]
theorem logNorm_inv (g : G) : M.logNorm g⁻¹ = -M.logNorm g := by
  simp [logNorm, normVal_inv]

@[simp]
theorem logNorm_zpow (g : G) (n : ℤ) : M.logNorm (g ^ n) = n * M.logNorm g := by
  simp [logNorm, normVal_zpow]

@[simp]
theorem logNorm_sectionHom (t : ℝ≥0ˣ) :
    M.logNorm (M.sectionHom t) = Real.log (t : ℝ) := by
  simp [logNorm, normVal, M.norm_sectionHom t]

@[simp]
theorem logNorm_coe (u : M.normOne) : M.logNorm (u : G) = 0 := by
  simp [logNorm]

/-- Continuity of the logarithmic norm `M.logNorm`. -/
@[fun_prop]
theorem continuous_logNorm : Continuous M.logNorm :=
  Real.continuous_log.comp (M.continuous_normVal.subtype_mk fun g ↦ (M.normVal_pos g).ne')

/-- The exponential section $\tau \circ \exp : \mathbb{R} \to G$. -/
@[expose] def expSection (t : ℝ) : G :=
  M.sectionHom (expNNRealUnit t)

theorem expSection_def (t : ℝ) : M.expSection t = M.sectionHom (expNNRealUnit t) := rfl

@[simp]
theorem expSection_zero : M.expSection 0 = 1 := by
  simp [expSection]

@[simp]
theorem expSection_add (s t : ℝ) :
    M.expSection (s + t) = M.expSection s * M.expSection t := by
  simp [expSection, map_mul]

@[simp]
theorem expSection_neg (t : ℝ) : M.expSection (-t) = (M.expSection t)⁻¹ := by
  simp [expSection, map_inv]

@[simp]
theorem norm_expSection (t : ℝ) : M.norm (M.expSection t) = expNNRealUnit t :=
  M.norm_sectionHom (expNNRealUnit t)

@[simp]
theorem normVal_expSection (t : ℝ) : M.normVal (M.expSection t) = Real.exp t := by
  simp [normVal]

@[simp]
theorem logNorm_expSection (t : ℝ) : M.logNorm (M.expSection t) = t := by
  simp [logNorm]

/-- Continuity of the exponential section `M.expSection`. -/
@[fun_prop]
theorem continuous_expSection : Continuous M.expSection :=
  M.sectionHom.continuous.comp continuous_expNNRealUnit

/-- The norm-one subgroup $G_1$ is closed in $G$. -/
theorem isClosed_normOne : IsClosed (M.normOne : Set G) := by
  change IsClosed (M.norm ⁻¹' {(1 : ℝ≥0ˣ)})
  exact isClosed_singleton.preimage M.norm.continuous

/-- The norm-one subgroup $G_1$ is compact (as the preimage of `{1}` under the proper map
`M.norm`). -/
theorem isCompact_normOne : IsCompact (M.normOne : Set G) := by
  change IsCompact (M.norm ⁻¹' {(1 : ℝ≥0ˣ)})
  exact M.isProper_norm.isCompact_preimage isCompact_singleton

/-- `CompactSpace` instance on $G_1 = \ker(|\cdot|_G)$. -/
instance compactSpace_normOne : CompactSpace M.normOne :=
  isCompact_iff_compactSpace.mp M.isCompact_normOne

/-- The `G₁`-projection $g \mapsto g \cdot \tau(|g|_G)^{-1} \in G_1$. -/
@[expose] def projNormOne (g : G) : M.normOne :=
  ⟨g * (M.sectionHom (M.norm g))⁻¹, by
    simp [mem_normOne_iff, map_mul, map_inv, M.norm_sectionHom (M.norm g)]⟩

@[simp]
theorem coe_projNormOne (g : G) :
    (M.projNormOne g : G) = g * (M.sectionHom (M.norm g))⁻¹ := rfl

@[simp]
theorem projNormOne_one : M.projNormOne 1 = 1 := by
  ext; simp

@[simp]
theorem projNormOne_mul (g h : G) :
    M.projNormOne (g * h) = M.projNormOne g * M.projNormOne h := by
  ext
  simp only [coe_projNormOne, Subgroup.coe_mul, map_mul, mul_inv]
  exact mul_mul_mul_comm g h _ _

@[simp]
theorem projNormOne_coe (u : M.normOne) : M.projNormOne (u : G) = u := by
  ext
  have hu : M.norm (u : G) = 1 := u.2
  simp [hu]

@[simp]
theorem projNormOne_expSection (t : ℝ) : M.projNormOne (M.expSection t) = 1 := by
  ext
  simp only [coe_projNormOne, expSection, OneMemClass.coe_one]
  rw [M.norm_sectionHom (expNNRealUnit t), mul_inv_cancel]

/-- Continuity of the `G₁`-projection `M.projNormOne`. -/
@[fun_prop]
theorem continuous_projNormOne : Continuous M.projNormOne :=
  Continuous.subtype_mk
    (continuous_id.mul (M.sectionHom.continuous.comp M.norm.continuous).inv) _

/-- Topological group splitting $G \simeq_t^* G_1 \times \mathbb{R}_{>0}$ via
`kerProdOfRightInverse`. -/
@[expose] def prodNormEquiv : G ≃ₜ* M.normOne × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sectionHom M.norm_sectionHom
    (fun _ ↦ M.mem_normOne_iff)

@[simp]
theorem prodNormEquiv_apply (g : G) :
    M.prodNormEquiv g = (M.projNormOne g, M.norm g) := by
  ext1
  · exact Subtype.ext (ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst M.norm M.sectionHom
      M.norm_sectionHom (fun _ ↦ M.mem_normOne_iff) g)
  · exact ContinuousMulEquiv.kerProdOfRightInverse_apply_snd M.norm M.sectionHom
      M.norm_sectionHom (fun _ ↦ M.mem_normOne_iff) g

@[simp]
theorem prodNormEquiv_symm_apply (p : M.normOne × ℝ≥0ˣ) :
    M.prodNormEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply M.norm M.sectionHom
    M.norm_sectionHom (fun _ ↦ M.mem_normOne_iff) p

/-- The canonical homeomorphism $G \simeq_t G_1 \times \mathbb{R}$ sending
$g \mapsto (g \cdot \tau(|g|_G)^{-1}, \log |g|_G)$, with inverse
$(u, t) \mapsto u \cdot \tau(e^t)$. -/
@[expose] def prodRealEquiv : G ≃ₜ M.normOne × ℝ where
  toFun g := (M.projNormOne g, M.logNorm g)
  invFun p := (p.1 : G) * M.expSection p.2
  left_inv g := by
    have hsec : M.expSection (M.logNorm g) = M.sectionHom (M.norm g) := by
      simp only [expSection, logNorm]
      congr 1
      apply Units.ext
      apply NNReal.eq
      change Real.exp (Real.log (M.normVal g)) = M.normVal g
      exact Real.exp_log (M.normVal_pos g)
    simp [hsec]
  right_inv p := by
    ext1
    · change M.projNormOne ((p.1 : G) * M.expSection p.2) = p.1
      rw [M.projNormOne_mul, M.projNormOne_coe, M.projNormOne_expSection, mul_one]
    · have hp : M.normVal (p.1 : G) = 1 := by
        have h1 : M.norm (p.1 : G) = 1 := p.1.2
        simp [normVal, h1]
      change M.logNorm ((p.1 : G) * M.expSection p.2) = p.2
      rw [M.logNorm_mul, M.logNorm_def (p.1 : G), hp, Real.log_one, zero_add,
        M.logNorm_expSection]
  continuous_toFun := M.continuous_projNormOne.prodMk M.continuous_logNorm
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_fst).mul
      (M.continuous_expSection.comp continuous_snd)

@[simp]
theorem prodRealEquiv_apply (g : G) :
    M.prodRealEquiv g = (M.projNormOne g, M.logNorm g) := rfl

@[simp]
theorem prodRealEquiv_symm_apply (p : M.normOne × ℝ) :
    M.prodRealEquiv.symm p = (p.1 : G) * M.expSection p.2 := rfl

/-- Decomposition of any element `g : G` into its norm-one part and exponential section. -/
theorem eq_projNormOne_mul_expSection (g : G) :
    g = (M.projNormOne g : G) * M.expSection (M.logNorm g) :=
  (M.prodRealEquiv.left_inv g).symm

/-- Multiplicativity of `prodRealEquiv` into `(· * ·, · + ·)`. -/
theorem prodRealEquiv_mul (g h : G) :
    M.prodRealEquiv (g * h) =
      (M.projNormOne g * M.projNormOne h, M.logNorm g + M.logNorm h) := by
  simp

/-- Homomorphism law for `prodRealEquiv.symm`. -/
theorem prodRealEquiv_symm_mul (u₁ u₂ : M.normOne) (t₁ t₂ : ℝ) :
    M.prodRealEquiv.symm (u₁ * u₂, t₁ + t₂) =
      M.prodRealEquiv.symm (u₁, t₁) * M.prodRealEquiv.symm (u₂, t₂) := by
  simp only [prodRealEquiv_symm_apply, Subgroup.coe_mul, expSection_add]
  exact mul_mul_mul_comm (u₁ : G) (u₂ : G) (M.expSection t₁) (M.expSection t₂)

/-- Integer-power compatibility of `prodRealEquiv.symm`. -/
theorem prodRealEquiv_symm_zpow (u : M.normOne) (t : ℝ) (n : ℤ) :
    M.prodRealEquiv.symm (u ^ n, n * t) = (M.prodRealEquiv.symm (u, t)) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, Int.cast_add, Int.cast_one, add_mul, one_mul,
      prodRealEquiv_symm_mul, ih]
  | pred k ih =>
    have hinv : M.prodRealEquiv.symm (u⁻¹, -t) = (M.prodRealEquiv.symm (u, t))⁻¹ := by
      simp [mul_inv_rev, mul_comm]
    rw [zpow_sub_one, zpow_sub_one, Int.cast_sub, Int.cast_one, sub_mul, one_mul,
      sub_eq_add_neg, prodRealEquiv_symm_mul, ih, hinv]

/-! ### 2. Monogenic subgroups $\gamma^{\mathbb{Z}}$ and quotient $G / \gamma^{\mathbb{Z}}$ -/

section Monogenic

variable (γ : G)

/-- The cyclic subgroup $\gamma^{\mathbb{Z}} \le G$. -/
abbrev zpowers : Subgroup G :=
  Subgroup.zpowers γ

/-- The positive logarithmic period $a_\gamma = \log |\gamma|_G$. -/
@[expose] def logPeriod : ℝ :=
  M.logNorm γ

theorem logPeriod_def : M.logPeriod γ = M.logNorm γ := rfl

/-- Positivity of `logPeriod γ` when `1 < M.normVal γ`. -/
theorem logPeriod_pos (hγ : 1 < M.normVal γ) : 0 < M.logPeriod γ :=
  Real.log_pos hγ

@[simp, grind =]
theorem logPeriod_pos_iff : 0 < M.logPeriod γ ↔ 1 < M.normVal γ :=
  Real.log_pos_iff (M.normVal_pos γ).le

/-- Homomorphism law of `projNormOne` under integer powers. -/
theorem projNormOne_zpow (g : G) (n : ℤ) :
    M.projNormOne (g ^ n) = (M.projNormOne g) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, projNormOne_mul, ih]
  | pred k ih =>
    have hinv : M.projNormOne g⁻¹ = (M.projNormOne g)⁻¹ := by
      apply mul_left_cancel (a := M.projNormOne g)
      rw [← projNormOne_mul, mul_inv_cancel, projNormOne_one, mul_inv_cancel]
    rw [zpow_sub_one, zpow_sub_one, projNormOne_mul, ih, hinv]

/-- In the splitting $G \simeq_t G_1 \times \mathbb{R}$, multiplying by $\gamma^n$ shifts the
$\mathbb{R}$-coordinate by $n \cdot \log |\gamma|_G$ and multiplies the $G_1$-coordinate by
$\pi_1(\gamma)^n$. -/
theorem prodRealEquiv_mul_zpow (g : G) (n : ℤ) :
    M.prodRealEquiv (g * γ ^ n) =
      (M.projNormOne g * (M.projNormOne γ) ^ n, M.logNorm g + n * M.logPeriod γ) := by
  simp only [prodRealEquiv_apply, projNormOne_mul, projNormOne_zpow, logNorm_mul,
    logNorm_zpow, logPeriod]

/-- When $|\gamma|_G > 1$, the map $\mathbb{Z} \to G$, $n \mapsto \gamma^n$ is injective. -/
theorem zpow_injective (hγ : 1 < M.normVal γ) : Function.Injective (fun n : ℤ ↦ γ ^ n) := by
  intro m n h
  have hlog := congrArg M.logNorm h
  simp only [logNorm_zpow] at hlog
  have ha : M.logNorm γ ≠ 0 := (Real.log_pos hγ).ne'
  have hcast : (m : ℝ) = (n : ℝ) := mul_right_cancel₀ ha hlog
  exact Int.cast_injective hcast

/-- When $|\gamma|_G > 1$, the cyclic subgroup $\gamma^{\mathbb{Z}}$ is closed in $G$. -/
theorem isClosed_zpowers (hγ : 1 < M.normVal γ) :
    IsClosed (Subgroup.zpowers γ : Set G) := by
  have ha : 0 < M.logPeriod γ := M.logPeriod_pos γ hγ
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  let k : ℤ := round (M.logNorm x / M.logPeriod γ)
  by_cases hkx : x = γ ^ k
  · exact absurd (hkx ▸ Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩) hx
  · obtain ⟨U₀, V₀, hU₀, _, hxU₀, hkV₀, hdisj⟩ := t2_separation hkx
    let δ : ℝ := M.logPeriod γ / 3
    have hδ : 0 < δ := by positivity
    let S : Set G := M.logNorm ⁻¹' Set.Ioo (M.logNorm x - δ) (M.logNorm x + δ)
    have hS_open : IsOpen S := isOpen_Ioo.preimage M.continuous_logNorm
    have hxS : x ∈ S := by
      simp [S, hδ]
    refine ⟨U₀ ∩ S, ?_, hU₀.inter hS_open, hxU₀, hxS⟩
    intro y ⟨hyU₀, hyS⟩ hyz
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hyz
    by_cases hnk : n = k
    · subst hnk
      exact Set.disjoint_left.mp hdisj hyU₀ hkV₀
    · have hround : |M.logNorm x / M.logPeriod γ - (k : ℝ)| ≤ 1 / 2 :=
        abs_sub_round (M.logNorm x / M.logPeriod γ)
      have hne_int : (1 : ℝ) ≤ |(n : ℝ) - (k : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |n - k| := Int.one_le_abs (sub_ne_zero.mpr hnk)
        exact_mod_cast h1
      have htri : |(n : ℝ) - M.logNorm x / M.logPeriod γ| ≥ 1 / 2 := by
        have hsub : ((n : ℝ) - (k : ℝ)) =
            ((n : ℝ) - M.logNorm x / M.logPeriod γ) + (M.logNorm x / M.logPeriod γ - (k : ℝ)) := by
          ring
        have := abs_add_le ((n : ℝ) - M.logNorm x / M.logPeriod γ)
          (M.logNorm x / M.logPeriod γ - (k : ℝ))
        rw [← hsub] at this
        linarith
      have hmul : |M.logNorm (γ ^ n) - M.logNorm x| ≥ M.logPeriod γ / 2 := by
        rw [logNorm_zpow]
        have hper : M.logNorm γ = M.logPeriod γ := rfl
        rw [hper]
        have hrew : (n : ℝ) * M.logPeriod γ - M.logNorm x =
            M.logPeriod γ * ((n : ℝ) - M.logNorm x / M.logPeriod γ) := by
          field_simp [ha.ne']
        rw [hrew, abs_mul, abs_of_pos ha]
        nlinarith
      have hy_abs : |M.logNorm (γ ^ n) - M.logNorm x| < M.logPeriod γ / 3 := by
        rw [Set.mem_preimage, Set.mem_Ioo] at hyS
        rw [abs_lt]
        exact ⟨by dsimp only [δ] at hyS; linarith, by dsimp only [δ] at hyS; linarith⟩
      linarith

/-- When $|\gamma|_G > 1$, $\gamma^{\mathbb{Z}}$ carries the discrete subspace topology. -/
theorem discreteTopology_zpowers (hγ : 1 < M.normVal γ) :
    DiscreteTopology (Subgroup.zpowers γ) := by
  have ha : 0 < M.logPeriod γ := M.logPeriod_pos γ hγ
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨y, hy⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [isOpen_induced_iff]
  refine ⟨M.logNorm ⁻¹' Set.Ioo ((n : ℝ) * M.logPeriod γ - M.logPeriod γ / 2)
      ((n : ℝ) * M.logPeriod γ + M.logPeriod γ / 2),
    isOpen_Ioo.preimage M.continuous_logNorm, ?_⟩
  ext ⟨z, hz⟩
  simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff, Subtype.ext_iff]
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  rw [logNorm_zpow]
  have hper : M.logNorm γ = M.logPeriod γ := rfl
  rw [hper]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlt : |(m : ℝ) - (n : ℝ)| < 1 / 2 := by
      have habs : |((m : ℝ) - (n : ℝ)) * M.logPeriod γ| < M.logPeriod γ / 2 := by
        rw [sub_mul, abs_lt]
        exact ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos ha] at habs
      nlinarith
    have hmn : m = n := by
      by_contra hne
      have h1 : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hne)
      have h1' : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by exact_mod_cast h1
      linarith
    rw [hmn]
  · intro heq
    have hmn : m = n := M.zpow_injective γ hγ heq
    rw [hmn]
    constructor <;> linarith

/-- The quotient $G / \gamma^{\mathbb{Z}}$ is Hausdorff when $|\gamma|_G > 1$. -/
theorem t2Space_quotientZPowers (hγ : 1 < M.normVal γ) :
    T2Space (G ⧸ Subgroup.zpowers γ) := by
  have : IsClosed (Subgroup.zpowers γ : Set G) := M.isClosed_zpowers γ hγ
  infer_instance

/-- The quotient $G / \gamma^{\mathbb{Z}}$ is compact whenever $|\gamma|_G > 1$. -/
theorem compactSpace_quotientZPowers (hγ : 1 < M.normVal γ) :
    CompactSpace (G ⧸ Subgroup.zpowers γ) := by
  have ha : 0 < M.logPeriod γ := M.logPeriod_pos γ hγ
  let K : Set (M.normOne × ℝ) := Set.univ ×ˢ Set.Icc (0 : ℝ) (M.logPeriod γ)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  let f : M.normOne × ℝ → G ⧸ Subgroup.zpowers γ :=
    QuotientGroup.mk ∘ M.prodRealEquiv.symm
  have hf_cont : Continuous f := QuotientGroup.continuous_mk.comp M.prodRealEquiv.symm.continuous
  have hf_surj : f '' K = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let n : ℤ := ⌊M.logNorm g / M.logPeriod γ⌋
    let g' : G := g * γ ^ (-n)
    have hlog_g' : M.logNorm g' = M.logNorm g - n * M.logPeriod γ := by
      simp only [g', logNorm_mul, logNorm_zpow, Int.cast_neg, neg_mul]
      rfl
    have hlo : 0 ≤ M.logNorm g' := by
      rw [hlog_g']
      have hfl : (n : ℝ) ≤ M.logNorm g / M.logPeriod γ := Int.floor_le _
      have := (le_div_iff₀ ha).mp hfl
      linarith
    have hhi : M.logNorm g' ≤ M.logPeriod γ := by
      rw [hlog_g']
      have hfl : M.logNorm g / M.logPeriod γ < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have := (div_lt_iff₀ ha).mp hfl
      linarith
    refine ⟨M.prodRealEquiv g', ⟨Set.mem_univ _, hlo, hhi⟩, ?_⟩
    simp only [f, Function.comp_apply, Homeomorph.symm_apply_apply]
    rw [QuotientGroup.eq]
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
    simp only [g', mul_inv_rev, zpow_neg, inv_inv]
    group
  rw [← isCompact_univ_iff, ← hf_surj]
  exact hK.image hf_cont

/-- When $\gamma$ lies in the image of the section $\tau$ (i.e. $\pi_1(\gamma) = 1$), the quotient
$G / \gamma^{\mathbb{Z}}$ splits as a topological group $G_1 \times \mathbb{R}/a_\gamma\mathbb{Z}$
(`M.normOne × AddCircle (M.logPeriod γ)`). -/
@[expose] def quotientZPowersEquiv (hγ : 1 < M.normVal γ) (hγ_sec : M.projNormOne γ = 1) :
    (G ⧸ Subgroup.zpowers γ) ≃ₜ M.normOne × AddCircle (M.logPeriod γ) := by
  have ha : 0 < M.logPeriod γ := M.logPeriod_pos γ hγ
  have : Fact (0 < M.logPeriod γ) := ⟨ha⟩
  let toProd : G → M.normOne × AddCircle (M.logPeriod γ) :=
    fun g ↦ (M.projNormOne g, (M.logNorm g : AddCircle (M.logPeriod γ)))
  have htoProd_cont : Continuous toProd :=
    M.continuous_projNormOne.prodMk (QuotientAddGroup.continuous_mk.comp M.continuous_logNorm)
  have htoProd_eq : ∀ g₁ g₂ : G,
      (QuotientGroup.mk g₁ : G ⧸ Subgroup.zpowers γ) = QuotientGroup.mk g₂ ↔
        toProd g₁ = toProd g₂ := by
    intro g₁ g₂
    rw [QuotientGroup.eq]
    constructor
    · rintro hmem
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hg₂ : g₂ = g₁ * γ ^ n := by
        rw [hn]; group
      rw [hg₂]
      ext1
      · change M.projNormOne g₁ = M.projNormOne (g₁ * γ ^ n)
        have := congrArg Prod.fst (M.prodRealEquiv_mul_zpow γ g₁ n)
        simp only [prodRealEquiv_apply, hγ_sec, one_zpow, mul_one] at this
        exact this.symm
      · change (M.logNorm g₁ : AddCircle (M.logPeriod γ)) =
          (M.logNorm (g₁ * γ ^ n) : AddCircle (M.logPeriod γ))
        rw [logNorm_mul, logNorm_zpow]
        symm
        rw [QuotientAddGroup.eq, neg_add_eq_sub]
        have hsub : M.logNorm g₁ - (M.logNorm g₁ + ↑n * M.logNorm γ) =
            (-n : ℤ) • M.logPeriod γ := by
          simp [zsmul_eq_mul, logPeriod]
        rw [hsub]
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, rfl⟩
    · intro h
      have h1 : M.projNormOne g₁ = M.projNormOne g₂ := congrArg Prod.fst h
      have h2 : (M.logNorm g₁ : AddCircle (M.logPeriod γ)) =
          (M.logNorm g₂ : AddCircle (M.logPeriod γ)) := congrArg Prod.snd h
      rw [QuotientAddGroup.eq] at h2
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h2
      refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
      have hmul := M.prodRealEquiv_mul_zpow γ g₁ n
      rw [hγ_sec, one_zpow, mul_one] at hmul
      have hlog : M.logNorm g₂ = M.logNorm g₁ + n * M.logPeriod γ := by
        simp only [zsmul_eq_mul] at hn
        linarith
      have h2eq : g₂ = g₁ * γ ^ n := by
        apply M.prodRealEquiv.injective
        rw [hmul, prodRealEquiv_apply, h1, hlog]
      rw [h2eq]; group
  let fwd : G ⧸ Subgroup.zpowers γ → M.normOne × AddCircle (M.logPeriod γ) :=
    Quotient.lift toProd fun g₁ g₂ h ↦ (htoProd_eq g₁ g₂).mp (Quotient.sound h)
  have hfwd_cont : Continuous fwd :=
    continuous_quot_lift _ htoProd_cont
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · intro q₁ q₂ hq
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      exact (htoProd_eq g₁ g₂).mpr hq
    · rintro ⟨u, θ⟩
      obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
      refine ⟨QuotientGroup.mk (M.prodRealEquiv.symm (u, t)), ?_⟩
      change toProd (M.prodRealEquiv.symm (u, t)) = (u, (t : AddCircle (M.logPeriod γ)))
      have hpair := M.prodRealEquiv.apply_symm_apply (u, t)
      rw [prodRealEquiv_apply] at hpair
      have h1 : M.projNormOne (M.prodRealEquiv.symm (u, t)) = u := congrArg Prod.fst hpair
      have h2 : M.logNorm (M.prodRealEquiv.symm (u, t)) = t := congrArg Prod.snd hpair
      exact Prod.ext h1 (congrArg QuotientAddGroup.mk h2)
  have : CompactSpace (G ⧸ Subgroup.zpowers γ) := M.compactSpace_quotientZPowers γ hγ
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd hfwd_bij) hfwd_cont

/-- Evaluation of `quotientZPowersEquiv` on a coset `⟦g⟧`. -/
@[simp]
theorem quotientZPowersEquiv_mk (hγ : 1 < M.normVal γ) (hγ_sec : M.projNormOne γ = 1) (g : G) :
    M.quotientZPowersEquiv γ hγ hγ_sec (QuotientGroup.mk g) =
      (M.projNormOne g, (M.logNorm g : AddCircle (M.logPeriod γ))) := rfl

@[simp]
theorem quotientZPowersEquiv_symm_mk (hγ : 1 < M.normVal γ) (hγ_sec : M.projNormOne γ = 1)
    (u : M.normOne) (t : ℝ) :
    (M.quotientZPowersEquiv γ hγ hγ_sec).symm (u, (t : AddCircle (M.logPeriod γ))) =
      QuotientGroup.mk (M.prodRealEquiv.symm (u, t)) := by
  apply (M.quotientZPowersEquiv γ hγ hγ_sec).injective
  simp only [Homeomorph.apply_symm_apply, quotientZPowersEquiv_mk]
  have hpair := M.prodRealEquiv.apply_symm_apply (u, t)
  rw [prodRealEquiv_apply] at hpair
  exact Prod.ext (congrArg Prod.fst hpair).symm
    (congrArg (fun x : ℝ ↦ (x : AddCircle (M.logPeriod γ))) (congrArg Prod.snd hpair).symm)

/-- Continuous projection from $G$ to the compact abelian product group
$G_1 \times \mathrm{AddCircle}\,(\log|\gamma|_G)$ sending
$g \mapsto (g \cdot \tau(|g|_G)^{-1}, \log|g|_G \bmod \log|\gamma|_G)$. -/
@[expose] def quotientCircleMap (γ : G) :
    G → M.normOne × AddCircle (M.logNorm γ) :=
  fun g ↦ (M.projNormOne g, (M.logNorm g : AddCircle (M.logNorm γ)))

/-- Continuity of `M.quotientCircleMap γ`. -/
@[fun_prop]
theorem continuous_quotientCircleMap (γ : G) : Continuous (M.quotientCircleMap γ) :=
  M.continuous_projNormOne.prodMk
    ((AddCircle.continuous_mk' (M.logNorm γ)).comp M.continuous_logNorm)

end Monogenic

/-! ### 3. Unitary characters and the annihilator fiber $(\gamma^{\mathbb{Z}})^\perp_\chi$ -/

section CharacterFiber

/-- The purely imaginary unitary character `g ↦ |g|_G^{i t}` on a modulated LCA group `G`,
valued in `Circle`. -/
@[expose] def normPowerChar (t : ℝ) : PontryaginDual G where
  toFun g := Circle.exp (t * M.logNorm g)
  map_one' := by simp
  map_mul' g h := by
    rw [M.logNorm_mul, mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul M.continuous_logNorm)

/-- Evaluation of `M.normPowerChar t` in `Circle`. -/
theorem normPowerChar_apply_circle (t : ℝ) (g : G) :
    M.normPowerChar t g = Circle.exp (t * M.logNorm g) := rfl

/-- Evaluation of `M.normPowerChar t` in `ℂ`. -/
theorem normPowerChar_apply (t : ℝ) (g : G) :
    (M.normPowerChar t g : ℂ) =
      Complex.exp (Complex.I * ((t * M.logNorm g : ℝ) : ℂ)) := by
  rw [normPowerChar_apply_circle, Circle.coe_exp, mul_comm]

/-- `M.normPowerChar t` is trivial on the norm-one subgroup `M.normOne`. -/
@[simp]
theorem normPowerChar_on_normOne (t : ℝ) (k : M.normOne) :
    M.normPowerChar t (k : G) = 1 := by
  ext
  have hk : M.logNorm (k : G) = 0 := M.logNorm_coe k
  simp [normPowerChar_apply_circle, hk]

@[simp]
theorem normPowerChar_add (s t : ℝ) :
    M.normPowerChar (s + t) = M.normPowerChar s * M.normPowerChar t := by
  ext g
  change (Circle.exp ((s + t) * M.logNorm g) : ℂ) =
    (Circle.exp (s * M.logNorm g) : ℂ) * (Circle.exp (t * M.logNorm g) : ℂ)
  rw [add_mul, Circle.exp_add, Circle.coe_mul]

@[simp]
theorem normPowerChar_zero : M.normPowerChar 0 = 1 := by
  ext g
  rw [normPowerChar_apply_circle, zero_mul, Circle.exp_zero, PontryaginDual.one_apply]

/-- Every unitary character `ξ : PontryaginDual G` that is trivial on `G₁` is uniquely of the form
`M.normPowerChar t` for some `t : ℝ`. -/
theorem existsUnique_normPowerChar_of_eq_one_on_normOne
    (ξ : PontryaginDual G) (hξ : ∀ k : M.normOne, ξ (k : G) = 1) :
    ∃! t : ℝ, ξ = M.normPowerChar t := by
  have hcont : Continuous (fun u : ℝ ↦ ξ (M.expSection u)) :=
    ξ.continuous.comp M.continuous_expSection
  have hadd : ∀ u v : ℝ, ξ (M.expSection (u + v)) = ξ (M.expSection u) * ξ (M.expSection v) := by
    intro u v
    rw [M.expSection_add, map_mul]
  have hpi2 : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hopen : IsOpen ((fun u : ℝ ↦ ξ (M.expSection u)) ⁻¹' Circle.centeredArc (Real.pi / 2)) :=
    (Circle.isOpen_centeredArc (Real.pi / 2)).preimage hcont
  have hmem0 : (0 : ℝ) ∈ (fun u : ℝ ↦ ξ (M.expSection u)) ⁻¹' Circle.centeredArc (Real.pi / 2) := by
    rw [Set.mem_preimage, M.expSection_zero, map_one, Circle.mem_centeredArc hpi2]
    simp [Real.pi_pos]
  obtain ⟨δ, hδpos, hδball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδpos
  set h : ℝ := 1 / ((N : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  let argFun : ℝ → ℝ := fun u ↦ Complex.arg (ξ (M.expSection u) : ℂ)
  have harg_lt : ∀ u : ℝ, |u| < δ → |argFun u| < Real.pi / 2 := fun u hu ↦ by
    have hmem : ξ (M.expSection u) ∈ Circle.centeredArc (Real.pi / 2) :=
      hδball (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
    exact (Circle.mem_centeredArc hpi2).mp hmem
  have harg_add : ∀ u v : ℝ, |u| < δ → |v| < δ → argFun (u + v) = argFun u + argFun v := by
    intro u v hu hv
    have hu' := harg_lt u hu
    have hv' := harg_lt v hv
    have hsum : argFun u + argFun v ∈ Set.Ioc (-Real.pi) Real.pi := by
      constructor <;> linarith [abs_lt.mp hu', abs_lt.mp hv']
    change Complex.arg (ξ (M.expSection (u + v)) : ℂ) = _
    rw [hadd u v, Circle.coe_mul]
    exact Complex.arg_mul (Circle.coe_ne_zero _) (Circle.coe_ne_zero _) hsum
  have harg_nsmul : ∀ (k : ℕ) (u : ℝ), (∀ j ≤ k, |(j : ℝ) * u| < δ) →
      argFun ((k : ℝ) * u) = (k : ℝ) * argFun u := by
    intro k u hku
    induction k with
    | zero => simp [argFun]
    | succ k ih =>
      have hk1 : ((k + 1 : ℕ) : ℝ) * u = (k : ℝ) * u + u := by push_cast; ring
      rw [hk1, harg_add ((k : ℝ) * u) u (hku k (Nat.le_succ k))
        (by simpa using hku 1 (Nat.succ_le_succ (Nat.zero_le k))),
        ih (fun j hj ↦ hku j (hj.trans (Nat.le_succ k)))]
      push_cast; ring
  set s : ℝ := h / 2 with hs_def
  have hs_pos : 0 < s := by positivity
  have hs_lt : s < δ := by linarith
  set t : ℝ := argFun s / s with ht_def
  have hdyadic : ∀ n : ℕ, argFun (s / (2 : ℝ) ^ n) = t * (s / (2 : ℝ) ^ n) := by
    intro n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hstep : ∀ j : ℕ, j ≤ 2 ^ n → |(j : ℝ) * (s / (2 : ℝ) ^ n)| < δ := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hj
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) (div_pos hs_pos h2pos).le)]
      calc (j : ℝ) * (s / (2 : ℝ) ^ n) ≤ (2 : ℝ) ^ n * (s / (2 : ℝ) ^ n) := by gcongr
        _ = s := mul_div_cancel₀ s h2pos.ne'
        _ < δ := hs_lt
    have hmul := harg_nsmul (2 ^ n) (s / (2 : ℝ) ^ n) hstep
    have hcast : ((2 ^ n : ℕ) : ℝ) * (s / (2 : ℝ) ^ n) = s := by
      push_cast; exact mul_div_cancel₀ s h2pos.ne'
    rw [hcast] at hmul
    have hcast2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
    rw [hcast2] at hmul
    have hdiv : argFun (s / (2 : ℝ) ^ n) = argFun s / (2 : ℝ) ^ n := by
      rw [eq_div_iff h2pos.ne', mul_comm]
      exact hmul.symm
    rw [hdiv, ht_def]
    field_simp [hs_pos.ne', h2pos.ne']
  have hexp_dyadic : ∀ (n : ℕ) (k : ℤ),
      ξ (M.expSection ((k : ℝ) * (s / (2 : ℝ) ^ n))) =
        Circle.exp (t * ((k : ℝ) * (s / (2 : ℝ) ^ n))) := by
    intro n k
    have hbase : ξ (M.expSection (s / (2 : ℝ) ^ n)) = Circle.exp (t * (s / (2 : ℝ) ^ n)) := by
      ext
      rw [Circle.coe_exp, ← hdyadic n]
      have hnorm : ‖(ξ (M.expSection (s / (2 : ℝ) ^ n)) : ℂ)‖ = 1 := Circle.norm_coe _
      have hpolar := Complex.norm_mul_exp_arg_mul_I (ξ (M.expSection (s / (2 : ℝ) ^ n)) : ℂ)
      rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar.symm
    have hhom : ∀ m : ℤ, ξ (M.expSection ((m : ℝ) * (s / (2 : ℝ) ^ n))) =
        (ξ (M.expSection (s / (2 : ℝ) ^ n))) ^ m := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have h1 : (((m + 1 : ℤ) : ℝ)) * (s / (2 : ℝ) ^ n) =
            ((m : ℤ) : ℝ) * (s / (2 : ℝ) ^ n) + (s / (2 : ℝ) ^ n) := by push_cast; ring
        rw [h1, hadd, ih, zpow_add_one]
      | pred m ih =>
        have h1 : (((-m - 1 : ℤ) : ℝ)) * (s / (2 : ℝ) ^ n) =
            ((-m : ℤ) : ℝ) * (s / (2 : ℝ) ^ n) + -(s / (2 : ℝ) ^ n) := by push_cast; ring
        rw [h1, hadd, M.expSection_neg, map_inv, ih, zpow_sub_one]
    rw [hhom k, hbase]
    ext
    simp only [Circle.coe_zpow, Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hexp_all : ∀ u : ℝ, ξ (M.expSection u) = Circle.exp (t * u) := by
    intro u
    let seq : ℕ → ℝ := fun n ↦ ((⌊u / (s / (2 : ℝ) ^ n)⌋ : ℤ) : ℝ) * (s / (2 : ℝ) ^ n)
    have hseq_tend : Tendsto seq atTop (𝓝 u) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (s / ε)
      refine ⟨n₀, fun n hn ↦ ?_⟩
      have hsn_pos : 0 < s / (2 : ℝ) ^ n := by positivity
      have hfloor := Int.floor_le (u / (s / (2 : ℝ) ^ n))
      have hlt := Int.lt_floor_add_one (u / (s / (2 : ℝ) ^ n))
      have hle1 : seq n ≤ u := (le_div_iff₀ hsn_pos).mp hfloor
      have hlt2 : u < seq n + s / (2 : ℝ) ^ n := by
        have hmul := (div_lt_iff₀ hsn_pos).mp hlt
        dsimp only [seq]
        linarith
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      have hpow : (n₀ : ℝ) ≤ (2 : ℝ) ^ n := by
        have h2 : n < 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast (hn.trans_lt h2).le
      have hdiv_lt : s / (2 : ℝ) ^ n < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        have := (div_lt_iff₀ hε).mp hn₀
        nlinarith
      linarith
    have h1 : Tendsto (fun n ↦ ξ (M.expSection (seq n))) atTop (𝓝 (ξ (M.expSection u))) :=
      (hcont.tendsto u).comp hseq_tend
    have h2 : Tendsto (fun n ↦ Circle.exp (t * seq n)) atTop (𝓝 (Circle.exp (t * u))) :=
      ((Circle.exp.continuous.comp (continuous_const.mul continuous_id)).tendsto u).comp hseq_tend
    have heq : (fun n ↦ ξ (M.expSection (seq n))) = (fun n ↦ Circle.exp (t * seq n)) :=
      funext fun n ↦ hexp_dyadic n _
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨t, ?_, ?_⟩
  · ext g
    rw [M.normPowerChar_apply_circle]
    conv_lhs => rw [M.eq_projNormOne_mul_expSection g]
    rw [map_mul, hξ (M.projNormOne g), one_mul, hexp_all (M.logNorm g)]
  · intro t' ht'
    have hval : ∀ u : ℝ, Circle.exp (t' * u) = Circle.exp (t * u) := fun u ↦ by
      have hg := congr_arg (fun χ : PontryaginDual G ↦ χ (M.expSection u)) ht'
      rw [hexp_all u, M.normPowerChar_apply_circle, M.logNorm_expSection u] at hg
      exact hg.symm
    by_contra hne
    have hdiff : t' - t ≠ 0 := sub_ne_zero.mpr hne
    have hpi := hval (Real.pi / (t' - t))
    have h1 : Circle.exp ((t' - t) * (Real.pi / (t' - t))) = 1 := by
      rw [sub_mul, Circle.exp_sub, hpi, div_self']
    rw [mul_div_cancel₀ _ hdiff] at h1
    have hc := congr_arg (Subtype.val : Circle → ℂ) h1
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at hc
    norm_num at hc

/-- The **$\chi|_{G_1}$-fiber of the annihilator**
$(\gamma^{\mathbb{Z}})^\perp_\chi =
\{\xi \in \widehat{G} \mid \xi(\gamma) = 1 \text{ and } \xi|_{G_1} = \chi|_{G_1}\}$. -/
@[expose] def annihilatorFiber (γ : G) (χ : PontryaginDual G) :
    Set (PontryaginDual G) :=
  {ξ : PontryaginDual G | ξ γ = 1 ∧ ∀ k : M.normOne, ξ (k : G) = χ (k : G)}

theorem annihilatorFiber_def (γ : G) (χ : PontryaginDual G) :
    M.annihilatorFiber γ χ =
      {ξ : PontryaginDual G | ξ γ = 1 ∧ ∀ k : M.normOne, ξ (k : G) = χ (k : G)} := rfl

@[grind =]
theorem mem_annihilatorFiber_iff (γ : G) (χ ξ : PontryaginDual G) :
    ξ ∈ M.annihilatorFiber γ χ ↔ ξ γ = 1 ∧ ∀ k : M.normOne, ξ (k : G) = χ (k : G) :=
  Iff.rfl

/-- The real phase parameter $t_0(\chi) = \arg(\chi(\gamma)) / \log|\gamma|_G \in \mathbb{R}$
satisfying $\chi(\gamma) = e^{i t_0(\chi) \log|\gamma|_G}$ when $\log|\gamma|_G \neq 0$. -/
@[expose] def phaseParam (γ : G) (χ : PontryaginDual G) : ℝ :=
  Complex.arg (χ γ : ℂ) / M.logNorm γ

theorem phaseParam_def (γ : G) (χ : PontryaginDual G) :
    M.phaseParam γ χ = Complex.arg (χ γ : ℂ) / M.logNorm γ := rfl

/-- Exact phase identity `Circle.exp (t₀(χ) * log |γ|_G) = χ γ` whenever `log |γ|_G ≠ 0`. -/
theorem circle_exp_phaseParam_mul_logNorm {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) :
    Circle.exp (M.phaseParam γ χ * M.logNorm γ) = χ γ := by
  ext
  rw [phaseParam, div_mul_cancel₀ _ hγ, Circle.coe_exp]
  have hnorm : ‖(χ γ : ℂ)‖ = 1 := Circle.norm_coe _
  have hpolar := Complex.norm_mul_exp_arg_mul_I (χ γ : ℂ)
  rw [hnorm, Complex.ofReal_one, one_mul] at hpolar
  exact hpolar

/-- The $m$-th character in the annihilator fiber $(\gamma^{\mathbb{Z}})^\perp_\chi$:
$\xi_{\chi, m}(g) = \chi(g) \cdot |g|_G^{i(2\pi m / \log|\gamma|_G - t_0(\chi))}$. -/
@[expose] def fiberCharacter (γ : G) (χ : PontryaginDual G) (m : ℤ) :
    PontryaginDual G :=
  χ * M.normPowerChar (2 * Real.pi * (m : ℝ) / M.logNorm γ - M.phaseParam γ χ)

theorem fiberCharacter_def (γ : G) (χ : PontryaginDual G) (m : ℤ) :
    M.fiberCharacter γ χ m =
      χ * M.normPowerChar (2 * Real.pi * (m : ℝ) / M.logNorm γ - M.phaseParam γ χ) := rfl

@[simp, grind =]
theorem fiberCharacter_apply (γ : G) (χ : PontryaginDual G) (m : ℤ) (g : G) :
    (M.fiberCharacter γ χ m g : ℂ) =
      (χ g : ℂ) *
        Complex.exp (Complex.I *
          (((2 * Real.pi * (m : ℝ) / M.logNorm γ - M.phaseParam γ χ) *
            M.logNorm g : ℝ) : ℂ)) := by
  change (χ g * M.normPowerChar _ g : ℂ) = _
  rw [M.normPowerChar_apply]

/-- Every `fiberCharacter γ χ m` belongs to the annihilator fiber
$(\gamma^{\mathbb{Z}})^\perp_\chi$ provided `log |γ|_G ≠ 0`. -/
theorem fiberCharacter_mem_annihilatorFiber {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) (m : ℤ) :
    M.fiberCharacter γ χ m ∈ M.annihilatorFiber γ χ := by
  refine ⟨?_, ?_⟩
  · ext
    rw [M.fiberCharacter_apply]
    have hmul : (2 * Real.pi * (m : ℝ) / M.logNorm γ - M.phaseParam γ χ) * M.logNorm γ =
        2 * Real.pi * (m : ℝ) - M.phaseParam γ χ * M.logNorm γ := by
      rw [sub_mul, div_mul_cancel₀ _ hγ]
    rw [hmul, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    have h2pi : Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hphase :
        Complex.exp (Complex.I * ((M.phaseParam γ χ * M.logNorm γ : ℝ) : ℂ)) = (χ γ : ℂ) := by
      have h := congr_arg (Subtype.val : Circle → ℂ) (M.circle_exp_phaseParam_mul_logNorm hγ χ)
      rw [Circle.coe_exp, mul_comm] at h
      exact h
    rw [h2pi, hphase, mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
    rfl
  · intro k
    change χ (k : G) * M.normPowerChar _ (k : G) = χ (k : G)
    rw [M.normPowerChar_on_normOne, mul_one]

/-- **Bijective $\mathbb{Z}$-parametrization of $(\gamma^{\mathbb{Z}})^\perp_\chi$**:
when $\log|\gamma|_G \neq 0$, every character $\xi \in (\gamma^{\mathbb{Z}})^\perp_\chi$ is
uniquely of the form `fiberCharacter γ χ m` for a unique integer $m \in \mathbb{Z}$. -/
theorem existsUnique_fiberCharacter_eq {γ : G}
    (hγ : M.logNorm γ ≠ 0) (χ : PontryaginDual G) {ξ : PontryaginDual G}
    (hξ : ξ ∈ M.annihilatorFiber γ χ) :
    ∃! m : ℤ, M.fiberCharacter γ χ m = ξ := by
  have hquot : ∀ k : M.normOne, (ξ * χ⁻¹) (k : G) = 1 := fun k ↦ by
    change ξ (k : G) * (χ (k : G))⁻¹ = 1
    rw [hξ.2 k, mul_inv_cancel]
  obtain ⟨t, ht, ht_uniq⟩ := M.existsUnique_normPowerChar_of_eq_one_on_normOne (ξ * χ⁻¹) hquot
  have hγ_val : Circle.exp ((t + M.phaseParam γ χ) * M.logNorm γ) = 1 := by
    rw [add_mul, Circle.exp_add, M.circle_exp_phaseParam_mul_logNorm hγ χ]
    have hnp : Circle.exp (t * M.logNorm γ) = (ξ * χ⁻¹) γ := by
      have := congr_arg (fun ψ : PontryaginDual G ↦ ψ γ) ht.symm
      exact this
    rw [hnp]
    change (ξ γ * (χ γ)⁻¹) * χ γ = 1
    rw [hξ.1, one_mul, inv_mul_cancel]
  have hexp1 : Complex.exp (((t + M.phaseParam γ χ) * M.logNorm γ : ℝ) * Complex.I) = 1 := by
    have := congr_arg (Subtype.val : Circle → ℂ) hγ_val
    simpa [Circle.coe_exp] using this
  rw [Complex.exp_eq_one_iff] at hexp1
  obtain ⟨m, hm⟩ := hexp1
  have hm_real : (t + M.phaseParam γ χ) * M.logNorm γ = 2 * Real.pi * (m : ℝ) := by
    have h1 := congr_arg Complex.im hm
    simp at h1
    linarith
  have ht_eq : t = 2 * Real.pi * (m : ℝ) / M.logNorm γ - M.phaseParam γ χ := by
    have : t + M.phaseParam γ χ = 2 * Real.pi * (m : ℝ) / M.logNorm γ :=
      eq_div_of_mul_eq hγ hm_real
    linarith
  refine ⟨m, ?_, ?_⟩
  · dsimp only
    rw [fiberCharacter_def, ← ht_eq, ← ht, mul_comm ξ χ⁻¹, mul_inv_cancel_left]
  · intro m' hm'
    have heq : M.normPowerChar (2 * Real.pi * (m' : ℝ) / M.logNorm γ - M.phaseParam γ χ) =
        ξ * χ⁻¹ := by
      rw [← hm', fiberCharacter_def, mul_comm χ, mul_inv_cancel_right]
    have ht' := ht_uniq _ heq.symm
    have hmul : 2 * Real.pi * (m' : ℝ) = 2 * Real.pi * (m : ℝ) := by
      have hsub : 2 * Real.pi * (m' : ℝ) / M.logNorm γ =
          2 * Real.pi * (m : ℝ) / M.logNorm γ := by
        linarith
      exact (div_left_inj₀ hγ).mp hsub
    have hcast : (m' : ℝ) = (m : ℝ) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne') hmul
    exact_mod_cast hcast

/-- Bijection `ℤ ≃ M.annihilatorFiber γ χ` sending `m ↦ fiberCharacter γ χ m`. -/
@[expose] def fiberEquiv {γ : G} (hγ : M.logNorm γ ≠ 0)
    (χ : PontryaginDual G) : ℤ ≃ M.annihilatorFiber γ χ :=
  Equiv.ofBijective
    (fun m ↦ ⟨M.fiberCharacter γ χ m, M.fiberCharacter_mem_annihilatorFiber hγ χ m⟩)
    ⟨fun m₁ m₂ h ↦ by
      have hval : M.fiberCharacter γ χ m₁ = M.fiberCharacter γ χ m₂ := congr_arg Subtype.val h
      obtain ⟨_, _, huniq⟩ := M.existsUnique_fiberCharacter_eq hγ χ
        (M.fiberCharacter_mem_annihilatorFiber hγ χ m₂)
      exact (huniq m₁ hval).trans (huniq m₂ rfl).symm,
     fun ⟨ξ, hξ⟩ ↦ by
      obtain ⟨m, hm, _⟩ := M.existsUnique_fiberCharacter_eq hγ χ hξ
      exact ⟨m, Subtype.ext hm⟩⟩

@[simp, grind =]
theorem fiberEquiv_apply {γ : G} (hγ : M.logNorm γ ≠ 0)
    (χ : PontryaginDual G) (m : ℤ) :
    ((M.fiberEquiv hγ χ m : M.annihilatorFiber γ χ) : PontryaginDual G) =
      M.fiberCharacter γ χ m := rfl

end CharacterFiber

end Basic

section Annihilator

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

/-- The **annihilator**
$(\gamma^{\mathbb{Z}})^\perp = \{\xi \in \widehat{G} \mid \xi(\gamma) = 1\}$. -/
@[expose] def monogenicAnnihilator (γ : G) : Subgroup (PontryaginDual G) where
  carrier := {ξ : PontryaginDual G | ξ γ = 1}
  mul_mem' {ξ₁ ξ₂} h₁ h₂ := by change ξ₁ γ * ξ₂ γ = 1; rw [h₁, h₂, mul_one]
  one_mem' := rfl
  inv_mem' {ξ} h := by change (ξ γ)⁻¹ = 1; rw [h, inv_one]

@[simp, grind =]
theorem mem_monogenicAnnihilator_iff (γ : G) (ξ : PontryaginDual G) :
    ξ ∈ monogenicAnnihilator γ ↔ ξ γ = 1 := Iff.rfl

end Annihilator

/-! ### 4. Canonical instances: `ℝ≥0ˣ`, `K × ℝ≥0ˣ`, and the idele class group `C_K` -/

/-- `ℝ≥0ˣ` is second-countable, via its homeomorphism `nnrealUnitsLogEquiv` with
`Multiplicative ℝ`. -/
scoped instance instSecondCountableTopologyNNRealUnits :
    SecondCountableTopology ℝ≥0ˣ :=
  nnrealUnitsLogEquiv.toHomeomorph.isEmbedding.secondCountableTopology

/-- The positive multiplicative reals $\mathbb{R}_{>0}$ (`NNRealˣ`) form a modulated LCA group
with identity norm and identity section (and trivial norm-one subgroup $G_1 = \{1\}$). -/
@[expose] def ofReal : ModulatedLCA ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  isProper_norm := isProperMap_id
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sectionHom _ := rfl

@[simp]
theorem ofReal_normVal (t : ℝ≥0ˣ) : ofReal.normVal t = ((t : ℝ≥0) : ℝ) := rfl

@[simp]
theorem ofReal_logNorm (t : ℝ≥0ˣ) : ofReal.logNorm t = Real.log ((t : ℝ≥0) : ℝ) := rfl

/-- The positive real `2 : ℝ≥0ˣ` has nonzero logarithmic module `log 2 > 0`. -/
theorem ofReal_logNorm_two_ne_zero :
    ofReal.logNorm (Units.mk0 (2 : ℝ≥0) (by norm_num)) ≠ 0 := by
  rw [ofReal_logNorm]
  exact ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))

/-- The product $K \times \mathbb{R}_{>0}$ of any compact Hausdorff commutative topological group
$K$ with $\mathbb{R}_{>0}$ is a modulated LCA group. This covers tori, finite abelian groups,
profinite abelian groups, and idele class groups alike. -/
@[expose] def ofCompactProd (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] :
    ModulatedLCA (K × ℝ≥0ˣ) where
  norm := ⟨MonoidHom.snd K ℝ≥0ˣ, continuous_snd⟩
  isProper_norm := isProperMap_snd_of_compactSpace
  sectionHom := ⟨MonoidHom.inr K ℝ≥0ˣ, continuous_const.prodMk continuous_id⟩
  norm_sectionHom _ := rfl

@[simp]
theorem ofCompactProd_normVal {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (p : K × ℝ≥0ˣ) :
    (ofCompactProd K).normVal p = ((p.2 : ℝ≥0) : ℝ) := rfl

/-- The idele class group $C_K = \mathbb{I}_K / K^\times$ of any number field $K$, equipped with
the idele class norm and the section at a chosen infinite place $w$, is a modulated LCA group. -/
@[expose] def ofNumberField (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) :
    ModulatedLCA (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  norm :=
    { toMonoidHom := TauCeti.GlobalNumberFields.ideleClassNorm
      continuous_toFun := TauCeti.GlobalNumberFields.continuous_ideleClassNorm }
  isProper_norm := by
    let e := TauCeti.GlobalNumberFields.normOneProdEquiv w
    have : CompactSpace (TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K) :=
      TauCeti.GlobalNumberFields.IdeleClassGroup.compactSpace_normOne K
    have hcomp :
        (fun c : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K ↦
          TauCeti.GlobalNumberFields.ideleClassNorm c) =
          (Prod.snd : TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K × ℝ≥0ˣ → ℝ≥0ˣ) ∘ e := by
      funext c
      exact (TauCeti.GlobalNumberFields.normOneProdEquiv_snd w c).symm
    change IsProperMap (fun c ↦ TauCeti.GlobalNumberFields.ideleClassNorm c)
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap
  sectionHom := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  norm_sectionHom := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w

end ModulatedLCA

end PaperLib.PeriodicSchauder
