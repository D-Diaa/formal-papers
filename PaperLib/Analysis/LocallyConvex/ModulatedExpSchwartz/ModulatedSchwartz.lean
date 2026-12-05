/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ModulatedExpSchwartz.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_2.ModulatedGroup
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Exponentially Rapidly Decreasing Schwartz Functions on Modulated Groups

This module defines the Fréchet space `PaperLib.LocallyConvex.ModulatedExpSchwartz M` ($S_E(G)$)
of continuous functions on a modulated group `G` whose logarithmic slices lie in
`PaperLib.LocallyConvex.ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ)`, together with:

- its canonical Fréchet topology, pointwise evaluation, exponential decay estimates, and
  left-translation automorphisms `leftTranslateCLM`;
- compactly supported closed submodules `supportedInSubmodule M K` ($S_K(G)$) and monotonicity /
  translation equivalences;
- `M.kerSubgroup`-isotypic closed submodules `isotypicSubmodule M χ₁` ($S_E(G)(\chi_1)$),
  including the Haar-averaging isotypic projector `isotypicProjectorCLM` (when `M.kerSubgroup`
  carries its Borel structure), the canonical Fréchet isomorphism
  `isotypicEquiv M χ₁ : isotypicSubmodule M χ₁ ≃L[ℂ] ExpSchwartzMap ℝ ℂ`, and Lie-quotient
  smoothness of isotypic elements;
- compactly supported isotypic spaces `supportedInIsotypicSubmodule M K χ₁` ($S_K(G)(\chi_1)$),
  including `supportedInIsotypicEquiv M hK χ₁ : supportedInIsotypicSubmodule M K χ₁ ≃L[ℂ]
  𝓓^{⊤}_{M.logNormBand K}(ℝ, ℂ)` for every compact kernel-invariant set `K`.

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.LocallyConvex.ExpSchwartzMap.postcompCLM`: post-composition of `ExpSchwartzMap E F₁`
  by a continuous linear map `T : F₁ →L[𝕜] F₂`.
- `PaperLib.LocallyConvex.ModulatedExpSchwartz`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.splittingCLE`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.leftTranslateCLM`: exponentially decaying Schwartz
  space on `G`, logarithmic splitting equivalence, and continuous left-translation action.
- `PaperLib.LocallyConvex.ModulatedExpSchwartz.supportedInSubmodule`, `supportedInInclCLM`,
  `supportedInMonoCLM`, `supportedInTranslateEquiv`: compactly supported subspaces and functorial
  maps.
- `PaperLib.LocallyConvex.ModulatedGroup.restrictToKer`,
  `PaperLib.LocallyConvex.ModulatedExpSchwartz.isotypicSubmodule`, `isotypicProjectorCLM`,
  `isotypicEquiv`, `isotypicTranslateEquiv`: kernel-character restriction, isotypic closed
  subspaces, Haar projector, 1D Fréchet equivalence, and translation action.
- `PaperLib.LocallyConvex.ModulatedExpSchwartz.supportedInIsotypicSubmodule`,
  `supportedInIsotypicInclCLM`, `supportedInIsotypicMonoCLM`,
  `supportedInIsotypicTranslateEquiv`, `PaperLib.LocallyConvex.ModulatedGroup.logNormBand`,
  `supportedInIsotypicEquiv`: compactly supported isotypic subspaces, their identifications with 1D
  test functions `𝓓^{⊤}_{I}(ℝ, ℂ)`, and nonvanishing Gaussian witnesses.

## References

- G. B. Folland, *A Course in Abstract Harmonic Analysis*, Textbooks in Mathematics, CRC Press,
  Boca Raton, FL (2015), doi:10.1201/b19172.
- R. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Graduate Texts in
  Mathematics **2**, Clarendon Press, Oxford (1997), doi:10.1093/oso/9780198514855.001.0001.
- F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes p-adiques*, Bull. Soc. Math. France (1961),
  doi:10.24033/bsmf.1559.
- R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*, Duke Math. J. (2005), doi:10.1215/s0012-7094-04-12734-4.
- M. S. Osborne, *On the Schwartz-Bruhat space and the Paley-Wiener theorem for locally compact
  abelian groups*, J. Functional Analysis (1975), doi:10.1016/0022-1236(75)90005-1.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction Distributions NNReal Pointwise Uniformity

namespace PaperLib.LocallyConvex

/-! ### Additional utilities for `ModulatedGroup` -/

section ModulatedGroupUtils

variable {G : Type*} [CommGroup G] [TopologicalSpace G] (M : ModulatedGroup G)

/-- Restriction of a continuous character `χ : PontryaginDual G` to the compact kernel subgroup
`M.kerSubgroup`. -/
noncomputable def ModulatedGroup.restrictToKer :
    PontryaginDual G →* PontryaginDual M.kerSubgroup where
  toFun χ :=
    { toMonoidHom := χ.toMonoidHom.comp M.kerSubgroup.subtype
      continuous_toFun := χ.continuous.comp continuous_subtype_val }
  map_one' := by ext h; rfl
  map_mul' _ _ := by ext h; rfl

/-- Evaluation formula for `ModulatedGroup.restrictToKer`. -/
@[simp]
theorem ModulatedGroup.restrictToKer_apply (χ : PontryaginDual G) (h : M.kerSubgroup) :
    M.restrictToKer χ h = χ (h : G) := by rfl

/-- The compact logarithmic norm image `M.logNorm '' (K : Set G)` of a compact subset `K` of `G`.
-/
@[expose]
noncomputable def ModulatedGroup.logNormBand (K : TopologicalSpace.Compacts G) :
    TopologicalSpace.Compacts ℝ where
  carrier := M.logNorm '' (K : Set G)
  isCompact' := K.isCompact.image M.continuous_logNorm

/-- Membership criterion for `ModulatedGroup.logNormBand`. -/
@[simp]
theorem ModulatedGroup.mem_logNormBand_iff (K : TopologicalSpace.Compacts G) (x : ℝ) :
    x ∈ M.logNormBand K ↔ x ∈ M.logNorm '' (K : Set G) := by rfl

/-- The union (`⊔`) of two kernel-invariant compact sets is kernel-invariant. -/
theorem ModulatedGroup.isKerInvariant_sup {K₁ K₂ : TopologicalSpace.Compacts G}
    (h₁ : M.IsKerInvariant (K₁ : Set G)) (h₂ : M.IsKerInvariant (K₂ : Set G)) :
    M.IsKerInvariant ((K₁ ⊔ K₂ : TopologicalSpace.Compacts G) : Set G) := by
  rw [TopologicalSpace.Compacts.coe_sup]
  exact M.isKerInvariant_union h₁ h₂

section

variable [IsTopologicalGroup G]

/-- The logarithmic norm band of `M.bandCompact a b` is the closed interval `[a, b]`. -/
@[simp]
theorem ModulatedGroup.logNormBand_bandCompact (a b : ℝ) :
    M.logNormBand (M.bandCompact a b) = ⟨Set.Icc a b, isCompact_Icc⟩ := by
  ext x
  simpa [ModulatedGroup.mem_logNormBand_iff] using
    (congrArg (x ∈ ·) (M.logNorm_image_bandCompact a b))

end

end ModulatedGroupUtils

/-! ### Post-composition on `ExpSchwartzMap` -/

namespace ExpSchwartzMap

section Postcomp

variable {𝕜 E F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedSpace 𝕜 F₁] [SMulCommClass ℝ 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [NormedSpace 𝕜 F₂] [SMulCommClass ℝ 𝕜 F₂]
  [LinearMap.CompatibleSMul F₁ F₂ ℝ 𝕜]

omit [SMulCommClass ℝ 𝕜 F₁] [SMulCommClass ℝ 𝕜 F₂] in
private theorem postcomp_decay_bound (T : F₁ →L[𝕜] F₂) (f : ExpSchwartzMap E F₁)
    (k n : ℕ) (x : E) :
    Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n ((T.restrictScalars ℝ) ∘ f) x‖ ≤
      ‖T.restrictScalars ℝ‖ * ExpSchwartzMap.seminorm ℝ k n f := by
  have hcomp := (T.restrictScalars ℝ).iteratedFDeriv_comp_left (f.smooth ⊤).contDiffAt
    (mod_cast le_top : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞)) (x := x)
  rw [hcomp]
  have hnorm : ‖(T.restrictScalars ℝ).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)‖ ≤
      ‖T.restrictScalars ℝ‖ * ‖iteratedFDeriv ℝ n f x‖ :=
    (T.restrictScalars ℝ).norm_compContinuousMultilinearMap_le _
  calc
    Real.exp ((k : ℝ) * ‖x‖) *
        ‖(T.restrictScalars ℝ).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)‖
        ≤ Real.exp ((k : ℝ) * ‖x‖) * (‖T.restrictScalars ℝ‖ * ‖iteratedFDeriv ℝ n f x‖) :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = ‖T.restrictScalars ℝ‖ * (Real.exp ((k : ℝ) * ‖x‖) * ‖iteratedFDeriv ℝ n f x‖) := by ring
    _ ≤ ‖T.restrictScalars ℝ‖ * ExpSchwartzMap.seminorm ℝ k n f :=
          mul_le_mul_of_nonneg_left (f.le_seminorm ℝ k n x) (norm_nonneg _)

/-- Post-composition of an exponentially rapidly decreasing smooth map `ExpSchwartzMap E F₁` by a
continuous linear map `T : F₁ →L[𝕜] F₂`. -/
noncomputable def postcompCLM (T : F₁ →L[𝕜] F₂) :
    ExpSchwartzMap E F₁ →L[𝕜] ExpSchwartzMap E F₂ where
  toFun f :=
    { toFun := fun x ↦ T (f x)
      smooth' := (T.restrictScalars ℝ).contDiff.comp (f.smooth ⊤)
      decay' := fun k n ↦
        ⟨‖T.restrictScalars ℝ‖ * ExpSchwartzMap.seminorm ℝ k n f, postcomp_decay_bound T f k n⟩ }
  map_add' f g := by
    ext x
    rw [add_apply]
    change T ((f + g) x) = T (f x) + T (g x)
    rw [add_apply, map_add]
  map_smul' c f := by
    ext x
    rw [RingHom.id_apply, smul_apply]
    change T ((c • f) x) = c • T (f x)
    rw [smul_apply, map_smul]
  cont := by
    let L : ExpSchwartzMap E F₁ →ₗ[𝕜] ExpSchwartzMap E F₂ :=
      { toFun := fun f ↦
          { toFun := fun x ↦ T (f x)
            smooth' := (T.restrictScalars ℝ).contDiff.comp (f.smooth ⊤)
            decay' := fun k n ↦
              ⟨‖T.restrictScalars ℝ‖ * ExpSchwartzMap.seminorm ℝ k n f,
                postcomp_decay_bound T f k n⟩ }
        map_add' := fun f g ↦ by
          ext x
          rw [add_apply]
          change T ((f + g) x) = T (f x) + T (g x)
          rw [add_apply, map_add]
        map_smul' := fun c f ↦ by
          ext x
          rw [RingHom.id_apply, smul_apply]
          change T ((c • f) x) = c • T (f x)
          rw [smul_apply, map_smul] }
    refine WithSeminorms.continuous_of_isBounded (withSeminorms 𝕜) (withSeminorms 𝕜) L
      (.of_real fun ⟨k, n⟩ ↦ ⟨{(k, n)}, ‖T.restrictScalars ℝ‖, fun f ↦ ?_⟩)
    simpa only [Seminorm.comp_apply, Finset.sup_singleton, seminorm_apply_eq_real] using
      seminorm_le_bound 𝕜 k n (L f) (mul_nonneg (norm_nonneg _) (apply_nonneg _ _))
        (postcomp_decay_bound T f k n)

/-- Pointwise evaluation formula for `ExpSchwartzMap.postcompCLM`. -/
@[simp]
theorem postcompCLM_apply (T : F₁ →L[𝕜] F₂) (f : ExpSchwartzMap E F₁) (x : E) :
    postcompCLM T f x = T (f x) := by rfl

end Postcomp

end ExpSchwartzMap

/-! ### Exponential Schwartz functions on a modulated group -/

/-- The space $S_E(G)$ of continuous functions on a modulated group `G` whose logarithmic slices
along `M.logSplittingHomeomorph` belong to `ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ)`. -/
structure ModulatedExpSchwartz {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (M : ModulatedGroup G) where
  /-- The exponential Schwartz slice `x ↦ (k ↦ f (k * M.expSec x))` on `ℝ`. -/
  slice : ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ)

namespace ModulatedExpSchwartz

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable {M : ModulatedGroup G}

/-- Coercion from `ModulatedExpSchwartz M` to functions `G → ℂ`. -/
@[macro_inline]
instance instFunLike : FunLike (ModulatedExpSchwartz M) G ℂ where
  coe f g := f.slice (M.logNorm g) (M.kerPart g)
  coe_injective f g h := by
    cases f with | mk sf => cases g with | mk sg =>
    congr 1
    ext x k
    have hval := congrFun h ((k : G) * M.expSec x)
    have hlog : M.logNorm ((k : G) * M.expSec x) = x := by simp
    have hker : M.kerPart ((k : G) * M.expSec x) = k := by simp
    simpa only [hlog, hker] using hval

/-- Extensionality for `ModulatedExpSchwartz M` by pointwise equality on `G`. -/
@[ext]
theorem ext {f g : ModulatedExpSchwartz M} (h : ∀ a : G, f a = g a) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of `⟨φ⟩ : ModulatedExpSchwartz M` at `g : G`. -/
theorem coe_mk_apply (φ : ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ)) (g : G) :
    ({ slice := φ } : ModulatedExpSchwartz M) g = φ (M.logNorm g) (M.kerPart g) := by rfl

/-- Evaluation of the slice `f.slice x k` recovers `f ((k : G) * M.expSec x)`. -/
theorem slice_apply (f : ModulatedExpSchwartz M) (x : ℝ) (k : M.kerSubgroup) :
    f.slice x k = f ((k : G) * M.expSec x) := by
  change f.slice x k = f.slice (M.logNorm ((k : G) * M.expSec x))
    (M.kerPart ((k : G) * M.expSec x))
  simp

/-- Evaluation of `f.slice x 1` recovers `f (M.expSec x)`. -/
theorem slice_apply_one (f : ModulatedExpSchwartz M) (x : ℝ) :
    f.slice x 1 = f (M.expSec x) := by
  simpa using f.slice_apply x 1

/-- Every function in `ModulatedExpSchwartz M` is continuous on `G`. -/
@[continuity, fun_prop]
protected theorem continuous (f : ModulatedExpSchwartz M) : Continuous (f : G → ℂ) :=
  continuous_eval.comp ((f.slice.continuous.comp M.continuous_logNorm).prodMk M.continuous_kerPart)

/-- Views `f : ModulatedExpSchwartz M` as a continuous map `C(G, ℂ)`. -/
noncomputable def toContinuousMap (f : ModulatedExpSchwartz M) : C(G, ℂ) :=
  ⟨f, f.continuous⟩

@[simp]
theorem toContinuousMap_apply (f : ModulatedExpSchwartz M) (g : G) :
    f.toContinuousMap g = f g := by rfl

/-! ### Algebraic structure -/

/-- Zero function in `ModulatedExpSchwartz M`. -/
noncomputable instance instZero : Zero (ModulatedExpSchwartz M) := ⟨⟨0⟩⟩

noncomputable instance instInhabited : Inhabited (ModulatedExpSchwartz M) := ⟨0⟩

instance instIsZeroApply : IsZeroApply (ModulatedExpSchwartz M) where
  zero_apply x := by
    change (0 : ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ)) (M.logNorm x) (M.kerPart x) = 0
    simp

/-- Addition in `ModulatedExpSchwartz M`. -/
noncomputable instance instAdd : Add (ModulatedExpSchwartz M) := ⟨fun f g ↦ ⟨f.slice + g.slice⟩⟩

instance instIsAddApply : IsAddApply (ModulatedExpSchwartz M) where
  add_apply f g x := by
    change (f.slice + g.slice) (M.logNorm x) (M.kerPart x) = f x + g x
    simp
    rfl

/-- Negation in `ModulatedExpSchwartz M`. -/
noncomputable instance instNeg : Neg (ModulatedExpSchwartz M) := ⟨fun f ↦ ⟨-f.slice⟩⟩

instance instIsNegApply : IsNegApply (ModulatedExpSchwartz M) where
  neg_apply f x := by
    change (-f.slice) (M.logNorm x) (M.kerPart x) = -f x
    simp
    rfl

/-- Subtraction in `ModulatedExpSchwartz M`. -/
noncomputable instance instSub : Sub (ModulatedExpSchwartz M) := ⟨fun f g ↦ ⟨f.slice - g.slice⟩⟩

instance instIsSubApply : IsSubApply (ModulatedExpSchwartz M) where
  sub_apply f g x := by
    change (f.slice - g.slice) (M.logNorm x) (M.kerPart x) = f x - g x
    simp
    rfl

/-- Natural scalar multiplication on `ModulatedExpSchwartz M`. -/
noncomputable instance instNSMul : SMul ℕ (ModulatedExpSchwartz M) := ⟨fun n f ↦ ⟨n • f.slice⟩⟩

instance instIsNSMulApply : IsSMulApply ℕ (ModulatedExpSchwartz M) where
  smul_apply f n x := by
    change (n • f.slice) (M.logNorm x) (M.kerPart x) = n • f x
    rw [smul_apply, ContinuousMap.smul_apply]
    rfl

/-- Integer scalar multiplication on `ModulatedExpSchwartz M`. -/
noncomputable instance instZSMul : SMul ℤ (ModulatedExpSchwartz M) := ⟨fun n f ↦ ⟨n • f.slice⟩⟩

instance instIsZSMulApply : IsSMulApply ℤ (ModulatedExpSchwartz M) where
  smul_apply f n x := by
    change (n • f.slice) (M.logNorm x) (M.kerPart x) = n • f x
    rw [smul_apply, ContinuousMap.smul_apply]
    rfl

/-- Scalar multiplication on `ModulatedExpSchwartz M` by a normed field acting on `ℂ`. -/
noncomputable instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] : SMul 𝕜 (ModulatedExpSchwartz M) := ⟨fun c f ↦ ⟨c • f.slice⟩⟩

instance instIsSMulApply {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    IsSMulApply 𝕜 (ModulatedExpSchwartz M) where
  smul_apply f c x := by
    change (c • f.slice) (M.logNorm x) (M.kerPart x) = c • f x
    simp
    rfl

instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMul 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] : IsScalarTower 𝕜 𝕜' (ModulatedExpSchwartz M) :=
  FunLike.isScalarTower

instance instSMulCommClass {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMulCommClass 𝕜 𝕜' ℂ] :
    SMulCommClass 𝕜 𝕜' (ModulatedExpSchwartz M) :=
  FunLike.smulCommClass

/-- Additive commutative group structure on `ModulatedExpSchwartz M`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ModulatedExpSchwartz M) :=
  fast_instance% FunLike.addCommGroup

/-- `𝕜`-module structure on `ModulatedExpSchwartz M`. -/
noncomputable instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] : Module 𝕜 (ModulatedExpSchwartz M) :=
  fast_instance% FunLike.module

/-! ### Uniformity, seminorms, and Fréchet topology -/

private def sliceLM (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    ModulatedExpSchwartz M →ₗ[𝕜] ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ) where
  toFun f := f.slice
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem slice_injective :
    Function.Injective (ModulatedExpSchwartz.slice (M := M)) := fun f g h ↦ by
  cases f; cases g; cases h; rfl

/-- Canonical uniform space structure on `ModulatedExpSchwartz M` induced by the slice map into
`ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ)`. -/
noncomputable instance instUniformSpace : UniformSpace (ModulatedExpSchwartz M) :=
  fast_instance% UniformSpace.comap ModulatedExpSchwartz.slice inferInstance

/-- `ModulatedExpSchwartz M` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (ModulatedExpSchwartz M) :=
  IsUniformAddGroup.comap (sliceLM ℝ).toAddMonoidHom

private theorem isUniformInducing_slice :
    IsUniformInducing (ModulatedExpSchwartz.slice (M := M)) := ⟨rfl⟩

/-- The `(k, n)`-seminorm on `ModulatedExpSchwartz M`, pulled back from `ExpSchwartzMap`. -/
noncomputable def seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (k n : ℕ) : Seminorm 𝕜 (ModulatedExpSchwartz M) :=
  (ExpSchwartzMap.seminorm 𝕜 k n).comp (sliceLM 𝕜)

/-- Evaluation of `ModulatedExpSchwartz.seminorm` in terms of `ExpSchwartzMap.seminorm` on the
logarithmic slice. -/
theorem seminorm_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (k n : ℕ) (f : ModulatedExpSchwartz M) :
    ModulatedExpSchwartz.seminorm 𝕜 k n f = ExpSchwartzMap.seminorm 𝕜 k n f.slice := by rfl

/-- The generating family of exponential seminorms on `ModulatedExpSchwartz M`. -/
theorem withSeminorms (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    WithSeminorms (fun kn : ℕ × ℕ ↦ ModulatedExpSchwartz.seminorm (M := M) 𝕜 kn.1 kn.2) :=
  LinearMap.withSeminorms_induced (ExpSchwartzMap.withSeminorms 𝕜) (sliceLM 𝕜)

/-- Scalar multiplication on `ModulatedExpSchwartz M` is jointly continuous. -/
instance instContinuousSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    ContinuousSMul 𝕜 (ModulatedExpSchwartz M) :=
  (withSeminorms 𝕜).continuousSMul

/-- `ModulatedExpSchwartz M` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ModulatedExpSchwartz M) :=
  (withSeminorms ℝ).toLocallyConvexSpace

/-- `ModulatedExpSchwartz M` is first-countable. -/
instance instFirstCountableTopology : FirstCountableTopology (ModulatedExpSchwartz M) :=
  (withSeminorms ℝ).firstCountableTopology

/-- `ModulatedExpSchwartz M` is Hausdorff. -/
instance instT2Space : T2Space (ModulatedExpSchwartz M) :=
  T2Space.of_injective_continuous slice_injective continuous_induced_dom

/-- `ModulatedExpSchwartz M` is uniformly complete. -/
instance instCompleteSpace : CompleteSpace (ModulatedExpSchwartz M) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map uniformContinuous_comap)
  exact ⟨⟨g⟩, isUniformInducing_slice.isInducing.tendsto_nhds_iff.mpr hg⟩

/-- `ModulatedExpSchwartz M` is a Fréchet space over `𝕜`. -/
instance instIsFrechetSpace {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] : IsFrechetSpace 𝕜 (ModulatedExpSchwartz M) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms 𝕜)

variable (M) in
/-- Canonical continuous `ℂ`-linear equivalence `ModulatedExpSchwartz M ≃L[ℂ] ExpSchwartzMap ℝ
C(M.kerSubgroup, ℂ)` given by taking logarithmic slices. -/
noncomputable def splittingCLE :
    ModulatedExpSchwartz M ≃L[ℂ] ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ) where
  toLinearMap := sliceLM ℂ
  invFun φ := ⟨φ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp]
theorem splittingCLE_apply (f : ModulatedExpSchwartz M) : splittingCLE M f = f.slice := by rfl

@[simp]
theorem splittingCLE_symm_apply (φ : ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ)) (g : G) :
    (splittingCLE M).symm φ g = φ (M.logNorm g) (M.kerPart g) := by rfl

/-- Pointwise exponential decay estimate on `ModulatedExpSchwartz M`:
`exp (k * |M.logNorm g|) * ‖f g‖ ≤ seminorm ℂ k 0 f`. -/
theorem exp_mul_norm_le_seminorm (f : ModulatedExpSchwartz M) (k : ℕ) (g : G) :
    Real.exp ((k : ℝ) * |M.logNorm g|) * ‖f g‖ ≤ ModulatedExpSchwartz.seminorm ℂ k 0 f := by
  have h1 : ‖f g‖ ≤ ‖f.slice (M.logNorm g)‖ :=
    ContinuousMap.norm_coe_le_norm (f.slice (M.logNorm g)) (M.kerPart g)
  have h2 := ExpSchwartzMap.le_seminorm ℂ k 0 f.slice (M.logNorm g)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h2
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans h2

/-- Pointwise evaluation `f ↦ f g` as a continuous `ℂ`-linear functional on
`ModulatedExpSchwartz M`. -/
noncomputable def evalCLM (M : ModulatedGroup G) (g : G) : ModulatedExpSchwartz M →L[ℂ] ℂ where
  toFun f := f g
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := by
    let L : ModulatedExpSchwartz M →ₗ[ℂ] ℂ :=
      { toFun := fun f ↦ f g
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    refine WithSeminorms.continuous_of_isBounded (withSeminorms ℂ)
      (norm_withSeminorms ℂ ℂ) L (.of_real fun _ ↦ ⟨{(0, 0)}, 1, fun f ↦ ?_⟩)
    have h0 := exp_mul_norm_le_seminorm f 0 g
    simp only [Nat.cast_zero, zero_mul, Real.exp_zero, one_mul] at h0
    simp only [coe_normSeminorm, Finset.sup_singleton, one_mul]
    exact h0

@[simp]
theorem evalCLM_apply (g : G) (f : ModulatedExpSchwartz M) : evalCLM M g f = f g := by rfl

end Basic

/-! ### Left-translation automorphisms -/

section LeftTranslation

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

private noncomputable def kerLeftTranslateCLM (h₀ : M.kerSubgroup) :
    C(M.kerSubgroup, ℂ) →L[ℂ] C(M.kerSubgroup, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨fun k ↦ ψ (h₀⁻¹ * k), ψ.continuous.comp (continuous_const.mul continuous_id)⟩
      map_add' := fun _ _ ↦ by ext k; rfl
      map_smul' := fun _ _ ↦ by ext k; rfl }
    1 fun ψ ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg ψ)]
      intro k
      exact ψ.norm_coe_le_norm (h₀⁻¹ * k)

private noncomputable def sliceTranslateCLM (a : G) :
    ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ) →L[ℂ] ExpSchwartzMap ℝ C(M.kerSubgroup, ℂ) :=
  (ExpSchwartzMap.postcompCLM (kerLeftTranslateCLM M (M.kerPart a))).comp
    (ExpSchwartzMap.translateCLM ℂ (M.logNorm a)).toContinuousLinearMap

private theorem sliceTranslateCLM_coe (a : G) (f : ModulatedExpSchwartz M) (g : G) :
    ({ slice := sliceTranslateCLM M a f.slice } : ModulatedExpSchwartz M) g = f (a⁻¹ * g) := by
  rw [coe_mk_apply, sliceTranslateCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ExpSchwartzMap.postcompCLM_apply,
    ExpSchwartzMap.translateCLM_apply]
  change (f.slice (M.logNorm g - M.logNorm a)) ((M.kerPart a)⁻¹ * M.kerPart g) =
    f.slice (M.logNorm (a⁻¹ * g)) (M.kerPart (a⁻¹ * g))
  simp [sub_eq_add_neg, add_comm]

/-- Left-translation automorphism `f ↦ (g ↦ f (a⁻¹ * g))` on `ModulatedExpSchwartz M`. -/
noncomputable def leftTranslateCLM (a : G) : ModulatedExpSchwartz M ≃L[ℂ] ModulatedExpSchwartz M :=
  let fwd : ModulatedExpSchwartz M →L[ℂ] ModulatedExpSchwartz M :=
    (splittingCLE M).symm.toContinuousLinearMap.comp
      ((sliceTranslateCLM M a).comp (splittingCLE M).toContinuousLinearMap)
  let bwd : ModulatedExpSchwartz M →L[ℂ] ModulatedExpSchwartz M :=
    (splittingCLE M).symm.toContinuousLinearMap.comp
      ((sliceTranslateCLM M a⁻¹).comp (splittingCLE M).toContinuousLinearMap)
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun f ↦ by
      ext g
      change (bwd (fwd f)) g = f g
      change ((⟨sliceTranslateCLM M a⁻¹ (sliceTranslateCLM M a f.slice)⟩ :
        ModulatedExpSchwartz M)) g = f g
      rw [sliceTranslateCLM_coe, sliceTranslateCLM_coe, inv_inv, inv_mul_cancel_left]
    right_inv := fun f ↦ by
      ext g
      change (fwd (bwd f)) g = f g
      change ((⟨sliceTranslateCLM M a (sliceTranslateCLM M a⁻¹ f.slice)⟩ :
        ModulatedExpSchwartz M)) g = f g
      rw [sliceTranslateCLM_coe, sliceTranslateCLM_coe, inv_inv, mul_inv_cancel_left]
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- Pointwise evaluation formula for `leftTranslateCLM`. -/
@[simp]
theorem leftTranslateCLM_apply (a : G) (f : ModulatedExpSchwartz M) (g : G) :
    leftTranslateCLM M a f g = f (a⁻¹ * g) :=
  sliceTranslateCLM_coe M a f g

/-- Pointwise evaluation formula for the inverse of `leftTranslateCLM`. -/
@[simp]
theorem leftTranslateCLM_symm_apply (a : G) (f : ModulatedExpSchwartz M) (g : G) :
    (leftTranslateCLM M a).symm f g = f (a * g) := by
  change ({ slice := sliceTranslateCLM M a⁻¹ f.slice } : ModulatedExpSchwartz M) g = f (a * g)
  rw [sliceTranslateCLM_coe, inv_inv]

/-- Left translation defines a group homomorphism into continuous linear automorphisms:
`leftTranslateCLM M (a * b) f = leftTranslateCLM M a (leftTranslateCLM M b f)`. -/
theorem leftTranslateCLM_mul (a b : G) (f : ModulatedExpSchwartz M) :
    leftTranslateCLM M (a * b) f = leftTranslateCLM M a (leftTranslateCLM M b f) := by
  ext g
  simp [mul_assoc]

/-- Left translation by `1` is the identity automorphism. -/
@[simp]
theorem leftTranslateCLM_one :
    leftTranslateCLM M 1 = ContinuousLinearEquiv.refl ℂ (ModulatedExpSchwartz M) := by
  ext f g
  simp

end LeftTranslation

/-! ### Compactly supported subspaces $S_K(G)$ -/

section SupportedIn

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- The closed `ℂ`-subspace $S_K(G) \le S_E(G)$ of exponential Schwartz functions vanishing
outside a compact subset `K : TopologicalSpace.Compacts G`. -/
@[expose]
def supportedInSubmodule (K : TopologicalSpace.Compacts G) :
    Submodule ℂ (ModulatedExpSchwartz M) where
  carrier := { f : ModulatedExpSchwartz M | ∀ g : G, g ∉ (K : Set G) → f g = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg g hgK := by simp [hf g hgK, hg g hgK]
  smul_mem' c f hf g hgK := by simp [hf g hgK]

/-- Membership criterion for `supportedInSubmodule M K`. -/
theorem mem_supportedInSubmodule_iff {K : TopologicalSpace.Compacts G}
    {f : ModulatedExpSchwartz M} :
    f ∈ supportedInSubmodule M K ↔ ∀ g : G, g ∉ (K : Set G) → f g = 0 := by rfl

/-- `supportedInSubmodule M K` is a closed subspace of `ModulatedExpSchwartz M`. -/
theorem isClosed_supportedInSubmodule (K : TopologicalSpace.Compacts G) :
    IsClosed (supportedInSubmodule M K : Set (ModulatedExpSchwartz M)) := by
  have heq : (supportedInSubmodule M K : Set (ModulatedExpSchwartz M)) =
      ⋂ g ∈ (K : Set G)ᶜ, { f : ModulatedExpSchwartz M | evalCLM M g f = 0 } := by
    ext f
    simp [mem_supportedInSubmodule_iff]
  rw [heq]
  exact isClosed_biInter fun g _ ↦ isClosed_eq (evalCLM M g).continuous continuous_const

/-- `supportedInSubmodule M K` is a Fréchet space. -/
instance isFrechetSpace_supportedInSubmodule (K : TopologicalSpace.Compacts G) :
    IsFrechetSpace ℂ (supportedInSubmodule M K) :=
  IsFrechetSpace.submodule_of_isClosed (isClosed_supportedInSubmodule M K)

/-- Canonical continuous linear inclusion `supportedInSubmodule M K →L[ℂ] ModulatedExpSchwartz M`.
-/
noncomputable def supportedInInclCLM (K : TopologicalSpace.Compacts G) :
    supportedInSubmodule M K →L[ℂ] ModulatedExpSchwartz M :=
  (supportedInSubmodule M K).subtypeL

@[simp]
theorem supportedInInclCLM_apply (K : TopologicalSpace.Compacts G)
    (f : supportedInSubmodule M K) (g : G) :
    supportedInInclCLM M K f g = (f : ModulatedExpSchwartz M) g := by rfl

/-- `supportedInInclCLM M K` is a closed topological embedding. -/
theorem isClosedEmbedding_supportedInInclCLM (K : TopologicalSpace.Compacts G) :
    IsClosedEmbedding (supportedInInclCLM M K) :=
  (isClosed_supportedInSubmodule M K).isClosedEmbedding_subtypeVal

/-- Continuous linear inclusion `supportedInSubmodule M K₁ →L[ℂ] supportedInSubmodule M K₂` when
`K₁ ≤ K₂`. -/
noncomputable def supportedInMonoCLM {K₁ K₂ : TopologicalSpace.Compacts G} (hK : K₁ ≤ K₂) :
    supportedInSubmodule M K₁ →L[ℂ] supportedInSubmodule M K₂ :=
  ((supportedInInclCLM M K₁).codRestrict (supportedInSubmodule M K₂)
    fun f g hg ↦ f.2 g fun hgK₁ ↦ hg (hK hgK₁))

@[simp]
theorem supportedInMonoCLM_apply {K₁ K₂ : TopologicalSpace.Compacts G} (hK : K₁ ≤ K₂)
    (f : supportedInSubmodule M K₁) :
    (supportedInMonoCLM M hK f : ModulatedExpSchwartz M) = (f : ModulatedExpSchwartz M) := by rfl

/-- Left translation by `a` induces a topological linear isomorphism
`supportedInSubmodule M K ≃L[ℂ] supportedInSubmodule M (M.leftTranslateCompact a K)`. -/
noncomputable def supportedInTranslateEquiv (a : G) (K : TopologicalSpace.Compacts G) :
    supportedInSubmodule M K ≃L[ℂ] supportedInSubmodule M (M.leftTranslateCompact a K) :=
  let fwd : supportedInSubmodule M K →L[ℂ] supportedInSubmodule M (M.leftTranslateCompact a K) :=
    ((leftTranslateCLM M a).toContinuousLinearMap.comp (supportedInInclCLM M K)).codRestrict
      (supportedInSubmodule M (M.leftTranslateCompact a K)) fun f g hg ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        change leftTranslateCLM M a (f : ModulatedExpSchwartz M) g = 0
        rw [leftTranslateCLM_apply]
        exact f.2 (a⁻¹ * g) fun hmem ↦ hg ((M.mem_leftTranslateCompact_iff a K g).mpr hmem)
  let bwd : supportedInSubmodule M (M.leftTranslateCompact a K) →L[ℂ] supportedInSubmodule M K :=
    ((leftTranslateCLM M a).symm.toContinuousLinearMap.comp
      (supportedInInclCLM M (M.leftTranslateCompact a K))).codRestrict
      (supportedInSubmodule M K) fun f g hg ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        change (leftTranslateCLM M a).symm (f : ModulatedExpSchwartz M) g = 0
        rw [leftTranslateCLM_symm_apply]
        refine f.2 (a * g) fun hmem ↦ hg ?_
        rw [SetLike.mem_coe, M.mem_leftTranslateCompact_iff] at hmem
        simpa using hmem
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun f ↦ Subtype.ext (by
      change (leftTranslateCLM M a).symm (leftTranslateCLM M a (f : ModulatedExpSchwartz M)) = f
      simp)
    right_inv := fun f ↦ Subtype.ext (by
      change leftTranslateCLM M a ((leftTranslateCLM M a).symm (f : ModulatedExpSchwartz M)) = f
      simp)
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem supportedInTranslateEquiv_apply (a : G) (K : TopologicalSpace.Compacts G)
    (f : supportedInSubmodule M K) (g : G) :
    (supportedInTranslateEquiv M a K f : ModulatedExpSchwartz M) g =
      (f : ModulatedExpSchwartz M) (a⁻¹ * g) :=
  leftTranslateCLM_apply M a (f : ModulatedExpSchwartz M) g

end SupportedIn

/-! ### Kernel-isotypic subspaces $S_E(G)(\chi_1)$ and Haar projection -/

section Isotypic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- The `χ₁`-isotypic closed `ℂ`-subspace $S_E(G)(\chi_1) \le S_E(G)$ consisting of functions
satisfying `f ((h : G) * g) = (χ₁ h : ℂ) * f g` for all `h : M.kerSubgroup` and `g : G`. -/
@[expose]
def isotypicSubmodule (χ₁ : PontryaginDual M.kerSubgroup) :
    Submodule ℂ (ModulatedExpSchwartz M) where
  carrier := { f : ModulatedExpSchwartz M |
    ∀ (h : M.kerSubgroup) (g : G), f ((h : G) * g) = (χ₁ h : ℂ) * f g }
  zero_mem' _ _ := by simp
  add_mem' hf hg h g := by simp [hf h g, hg h g, mul_add]
  smul_mem' c f hf h g := by simp [hf h g]; ring

/-- Membership criterion for `isotypicSubmodule M χ₁`. -/
theorem mem_isotypicSubmodule_iff {χ₁ : PontryaginDual M.kerSubgroup}
    {f : ModulatedExpSchwartz M} :
    f ∈ isotypicSubmodule M χ₁ ↔
      ∀ (h : M.kerSubgroup) (g : G), f ((h : G) * g) = (χ₁ h : ℂ) * f g := by rfl

/-- `isotypicSubmodule M χ₁` is a closed subspace of `ModulatedExpSchwartz M`. -/
theorem isClosed_isotypicSubmodule (χ₁ : PontryaginDual M.kerSubgroup) :
    IsClosed (isotypicSubmodule M χ₁ : Set (ModulatedExpSchwartz M)) := by
  have heq : (isotypicSubmodule M χ₁ : Set (ModulatedExpSchwartz M)) =
      ⋂ p : M.kerSubgroup × G,
        { f : ModulatedExpSchwartz M |
          evalCLM M ((p.1 : G) * p.2) f = (χ₁ p.1 : ℂ) * evalCLM M p.2 f } := by
    ext f
    simp [mem_isotypicSubmodule_iff, Prod.forall]
  rw [heq]
  exact isClosed_iInter fun p ↦
    isClosed_eq (evalCLM M _).continuous (continuous_const.mul (evalCLM M p.2).continuous)

/-- `isotypicSubmodule M χ₁` is a Fréchet space. -/
instance isFrechetSpace_isotypicSubmodule (χ₁ : PontryaginDual M.kerSubgroup) :
    IsFrechetSpace ℂ (isotypicSubmodule M χ₁) :=
  IsFrechetSpace.submodule_of_isClosed (isClosed_isotypicSubmodule M χ₁)

section HaarProjector

omit [T2Space G] in
private theorem integrable_star_char_mul [MeasurableSpace M.kerSubgroup] [BorelSpace M.kerSubgroup]
    (χ₁ : PontryaginDual M.kerSubgroup) (ψ : C(M.kerSubgroup, ℂ)) :
    Integrable (fun h : M.kerSubgroup ↦ star (χ₁ h : ℂ) * ψ h)
      (TauCeti.haarProb M.kerSubgroup) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
  exact (continuous_star.comp (continuous_subtype_val.comp (map_continuous χ₁))).mul
    (map_continuous ψ)

private noncomputable def haarProjFunctionalCLM [MeasurableSpace M.kerSubgroup]
    [BorelSpace M.kerSubgroup] (χ₁ : PontryaginDual M.kerSubgroup) :
    C(M.kerSubgroup, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ∫ h : M.kerSubgroup, star (χ₁ h : ℂ) * ψ h ∂(TauCeti.haarProb M.kerSubgroup)
      map_add' := fun ψ₁ ψ₂ ↦ by
        simp only [ContinuousMap.add_apply, mul_add]
        exact integral_add (integrable_star_char_mul M χ₁ ψ₁) (integrable_star_char_mul M χ₁ ψ₂)
      map_smul' := fun c ψ ↦ by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun h : M.kerSubgroup ↦ star (χ₁ h : ℂ) * (c * ψ h)) =
            fun h ↦ c * (star (χ₁ h : ℂ) * ψ h) from funext fun _ ↦ by ring,
          integral_const_mul] }
    1 fun ψ ↦ by
      rw [one_mul]
      calc
        ‖∫ h : M.kerSubgroup, star (χ₁ h : ℂ) * ψ h ∂(TauCeti.haarProb M.kerSubgroup)‖
            ≤ ∫ h : M.kerSubgroup, ‖star (χ₁ h : ℂ) * ψ h‖ ∂(TauCeti.haarProb M.kerSubgroup) :=
              norm_integral_le_integral_norm _
        _ ≤ ∫ _ : M.kerSubgroup, ‖ψ‖ ∂(TauCeti.haarProb M.kerSubgroup) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (integrable_const ‖ψ‖) (Eventually.of_forall fun h ↦ ?_)
              dsimp only
              rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
              exact ψ.norm_coe_le_norm h
        _ = ‖ψ‖ := by simp

private noncomputable def charMulCLM (χ₁ : PontryaginDual M.kerSubgroup) :
    ℂ →L[ℂ] C(M.kerSubgroup, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦
        ⟨fun k ↦ c * (χ₁ k : ℂ),
          continuous_const.mul (continuous_subtype_val.comp (map_continuous χ₁))⟩
      map_add' := fun c₁ c₂ ↦ by ext k; exact add_mul c₁ c₂ _
      map_smul' := fun a c ↦ by ext k; exact mul_assoc a c _ }
    1 fun c ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg c)]
      intro k
      change ‖c * (χ₁ k : ℂ)‖ ≤ ‖c‖
      rw [norm_mul, Circle.norm_coe, mul_one]

private noncomputable def kerIsotypicProjCLM [MeasurableSpace M.kerSubgroup]
    [BorelSpace M.kerSubgroup] (χ₁ : PontryaginDual M.kerSubgroup) :
    C(M.kerSubgroup, ℂ) →L[ℂ] C(M.kerSubgroup, ℂ) :=
  (charMulCLM M χ₁).comp (haarProjFunctionalCLM M χ₁)

/-- When `M.kerSubgroup` carries its Borel $\sigma$-algebra, the Haar-averaging isotypic
projector onto `isotypicSubmodule M χ₁`. -/
noncomputable def isotypicProjectorCLM [MeasurableSpace M.kerSubgroup] [BorelSpace M.kerSubgroup]
    (χ₁ : PontryaginDual M.kerSubgroup) : ModulatedExpSchwartz M →L[ℂ] ModulatedExpSchwartz M :=
  (splittingCLE M).symm.toContinuousLinearMap.comp
    ((ExpSchwartzMap.postcompCLM (kerIsotypicProjCLM M χ₁)).comp
      (splittingCLE M).toContinuousLinearMap)

private theorem isotypicProjectorCLM_eq_char_mul [MeasurableSpace M.kerSubgroup]
    [BorelSpace M.kerSubgroup] (χ₁ : PontryaginDual M.kerSubgroup)
    (f : ModulatedExpSchwartz M) (g : G) :
    isotypicProjectorCLM M χ₁ f g =
      (χ₁ (M.kerPart g) : ℂ) * haarProjFunctionalCLM M χ₁ (f.slice (M.logNorm g)) := by
  rw [isotypicProjectorCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    splittingCLE_symm_apply, ExpSchwartzMap.postcompCLM_apply, splittingCLE_apply]
  change haarProjFunctionalCLM M χ₁ (f.slice (M.logNorm g)) * (χ₁ (M.kerPart g) : ℂ) = _
  exact mul_comm _ _

/-- Integral formula for the Haar isotypic projector `isotypicProjectorCLM`. -/
theorem isotypicProjectorCLM_apply [MeasurableSpace M.kerSubgroup] [BorelSpace M.kerSubgroup]
    (χ₁ : PontryaginDual M.kerSubgroup) (f : ModulatedExpSchwartz M) (g : G) :
    isotypicProjectorCLM M χ₁ f g =
      ∫ h : M.kerSubgroup, star (χ₁ h : ℂ) * f ((h : G) * g) ∂(TauCeti.haarProb M.kerSubgroup) := by
  let ψ : C(M.kerSubgroup, ℂ) := f.slice (M.logNorm g)
  let k : M.kerSubgroup := M.kerPart g
  rw [isotypicProjectorCLM_eq_char_mul]
  have hrhs : (fun h : M.kerSubgroup ↦ star (χ₁ h : ℂ) * f ((h : G) * g)) =
      fun h ↦ (χ₁ k : ℂ) * (star (χ₁ (h * k) : ℂ) * ψ (h * k)) := by
    ext h
    have hmul : (h : G) * g = ((h * k : M.kerSubgroup) : G) * M.expSec (M.logNorm g) := by
      simp only [Subgroup.coe_mul, mul_assoc, k, M.kerPart_mul_expSec]
    rw [hmul, ← f.slice_apply (M.logNorm g) (h * k)]
    rw [map_mul χ₁ h k, Circle.coe_mul, star_mul']
    have hunit : (χ₁ k : ℂ) * star (χ₁ k : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    calc
      star (χ₁ h : ℂ) * ψ (h * k)
          = ((χ₁ k : ℂ) * star (χ₁ k : ℂ)) * (star (χ₁ h : ℂ) * ψ (h * k)) := by rw [hunit, one_mul]
      _ = (χ₁ k : ℂ) * (star (χ₁ h : ℂ) * star (χ₁ k : ℂ) * ψ (h * k)) := by ring
  rw [hrhs, integral_const_mul,
    MeasureTheory.integral_mul_right_eq_self (fun h ↦ star (χ₁ h : ℂ) * ψ h) k]
  rfl

/-- Every output of `isotypicProjectorCLM M χ₁` lies in `isotypicSubmodule M χ₁`. -/
theorem isotypicProjectorCLM_mem [MeasurableSpace M.kerSubgroup] [BorelSpace M.kerSubgroup]
    (χ₁ : PontryaginDual M.kerSubgroup) (f : ModulatedExpSchwartz M) :
    isotypicProjectorCLM M χ₁ f ∈ isotypicSubmodule M χ₁ := by
  intro h g
  rw [isotypicProjectorCLM_eq_char_mul, isotypicProjectorCLM_eq_char_mul]
  simp only [ModulatedGroup.kerPart_mul, ModulatedGroup.kerPart_coe,
    ModulatedGroup.logNorm_mul, ModulatedGroup.logNorm_coe_ker, zero_add,
    map_mul, Circle.coe_mul, mul_assoc]

/-- `isotypicProjectorCLM M χ₁` fixes every function in `isotypicSubmodule M χ₁`. -/
theorem isotypicProjectorCLM_apply_of_mem [MeasurableSpace M.kerSubgroup]
    [BorelSpace M.kerSubgroup] {χ₁ : PontryaginDual M.kerSubgroup}
    {f : ModulatedExpSchwartz M} (hf : f ∈ isotypicSubmodule M χ₁) :
    isotypicProjectorCLM M χ₁ f = f := by
  ext g
  rw [isotypicProjectorCLM_apply]
  have hint : (fun h : M.kerSubgroup ↦ star (χ₁ h : ℂ) * f ((h : G) * g)) = fun _ ↦ f g := by
    ext h
    rw [hf h g]
    have hunit : star (χ₁ h : ℂ) * (χ₁ h : ℂ) = 1 := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    rw [← mul_assoc, hunit, one_mul]
  rw [hint, integral_const]
  simp

/-- The Haar projector `isotypicProjectorCLM M χ₁` is idempotent. -/
theorem isIdempotentElem_isotypicProjectorCLM [MeasurableSpace M.kerSubgroup]
    [BorelSpace M.kerSubgroup] (χ₁ : PontryaginDual M.kerSubgroup) :
    IsIdempotentElem (isotypicProjectorCLM M χ₁) := by
  rw [IsIdempotentElem]
  ext f g
  change isotypicProjectorCLM M χ₁ (isotypicProjectorCLM M χ₁ f) g = isotypicProjectorCLM M χ₁ f g
  rw [isotypicProjectorCLM_apply_of_mem M (isotypicProjectorCLM_mem M χ₁ f)]

/-- The range of `isotypicProjectorCLM M χ₁` equals `isotypicSubmodule M χ₁`. -/
theorem range_isotypicProjectorCLM [MeasurableSpace M.kerSubgroup] [BorelSpace M.kerSubgroup]
    (χ₁ : PontryaginDual M.kerSubgroup) :
    LinearMap.range (isotypicProjectorCLM M χ₁).toLinearMap = isotypicSubmodule M χ₁ := by
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    exact isotypicProjectorCLM_mem M χ₁ u
  · intro hf
    exact ⟨f, isotypicProjectorCLM_apply_of_mem M hf⟩

/-- The Haar projector `isotypicProjectorCLM M χ₁` preserves `supportedInSubmodule M K` whenever
`K` is kernel-invariant. -/
theorem isotypicProjectorCLM_mem_supportedInSubmodule [MeasurableSpace M.kerSubgroup]
    [BorelSpace M.kerSubgroup] (χ₁ : PontryaginDual M.kerSubgroup)
    {K : TopologicalSpace.Compacts G} (hK : M.IsKerInvariant (K : Set G))
    {f : ModulatedExpSchwartz M} (hf : f ∈ supportedInSubmodule M K) :
    isotypicProjectorCLM M χ₁ f ∈ supportedInSubmodule M K := by
  intro g hg
  rw [isotypicProjectorCLM_apply]
  have hzero : ∀ h : M.kerSubgroup, star (χ₁ h : ℂ) * f ((h : G) * g) = 0 := by
    intro h
    have hnot : (h : G) * g ∉ (K : Set G) := by
      intro hmem
      have hinv := (M.isKerInvariant_iff (K : Set G)).mp hK h⁻¹ ((h : G) * g) hmem
      have hmul : ((h⁻¹ : M.kerSubgroup) : G) * ((h : G) * g) = g := by
        simp [← mul_assoc]
      rw [hmul] at hinv
      exact hg hinv
    rw [hf ((h : G) * g) hnot, mul_zero]
  simp_rw [hzero]
  simp

end HaarProjector

/-! ### Canonical equivalence `S_E(G)(χ₁) ≃L[ℂ] ExpSchwartzMap ℝ ℂ` -/

private noncomputable def evalOneCLM : C(M.kerSubgroup, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ψ 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun ψ ↦ by
      rw [one_mul]
      exact ψ.norm_coe_le_norm 1

/-- Canonical continuous `ℂ`-linear equivalence `isotypicSubmodule M χ₁ ≃L[ℂ] ExpSchwartzMap ℝ ℂ`
sending `f` to `x ↦ f (M.expSec x)` with inverse
`φ ↦ (g ↦ (χ₁ (M.kerPart g) : ℂ) * φ (M.logNorm g))`. -/
noncomputable def isotypicEquiv (χ₁ : PontryaginDual M.kerSubgroup) :
    isotypicSubmodule M χ₁ ≃L[ℂ] ExpSchwartzMap ℝ ℂ :=
  let fwd : isotypicSubmodule M χ₁ →L[ℂ] ExpSchwartzMap ℝ ℂ :=
    (ExpSchwartzMap.postcompCLM (evalOneCLM M)).comp
      ((splittingCLE M).toContinuousLinearMap.comp (isotypicSubmodule M χ₁).subtypeL)
  let bwdRaw : ExpSchwartzMap ℝ ℂ →L[ℂ] ModulatedExpSchwartz M :=
    (splittingCLE M).symm.toContinuousLinearMap.comp
      (ExpSchwartzMap.postcompCLM (charMulCLM M χ₁))
  let bwd : ExpSchwartzMap ℝ ℂ →L[ℂ] isotypicSubmodule M χ₁ :=
    bwdRaw.codRestrict (isotypicSubmodule M χ₁) fun φ h g ↦ by
      have hbwd (a : G) : bwdRaw φ a = φ (M.logNorm a) * (χ₁ (M.kerPart a) : ℂ) := by
        rw [show bwdRaw φ a =
            (splittingCLE M).symm (ExpSchwartzMap.postcompCLM (charMulCLM M χ₁) φ) a
          from rfl, splittingCLE_symm_apply, ExpSchwartzMap.postcompCLM_apply]
        rfl
      rw [hbwd, hbwd]
      simp only [ModulatedGroup.kerPart_mul, ModulatedGroup.kerPart_coe,
        ModulatedGroup.logNorm_mul, ModulatedGroup.logNorm_coe_ker, zero_add,
        map_mul, Circle.coe_mul]
      ring
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun f ↦ Subtype.ext <| by
      ext g
      change (bwd (fwd f) : ModulatedExpSchwartz M) g = (f : ModulatedExpSchwartz M) g
      have h1 : (fwd f) (M.logNorm g) = (f : ModulatedExpSchwartz M) (M.expSec (M.logNorm g)) := by
        rw [show fwd f (M.logNorm g) =
            evalOneCLM M ((splittingCLE M (f : ModulatedExpSchwartz M)) (M.logNorm g)) by
          simp [fwd], splittingCLE_apply]
        exact (f : ModulatedExpSchwartz M).slice_apply_one (M.logNorm g)
      have h2 : (bwd (fwd f) : ModulatedExpSchwartz M) g =
          (fwd f) (M.logNorm g) * (χ₁ (M.kerPart g) : ℂ) := by
        rw [show (bwd (fwd f) : ModulatedExpSchwartz M) g =
            (splittingCLE M).symm (ExpSchwartzMap.postcompCLM (charMulCLM M χ₁) (fwd f)) g from rfl,
          splittingCLE_symm_apply, ExpSchwartzMap.postcompCLM_apply]
        rfl
      rw [h2, h1, mul_comm, ← f.2 (M.kerPart g) (M.expSec (M.logNorm g)),
        M.kerPart_mul_expSec g]
    right_inv := fun φ ↦ by
      ext x
      change (fwd (bwd φ)) x = φ x
      have h1 : (fwd (bwd φ)) x = ((bwd φ : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M)
          (M.expSec x) := by
        rw [show fwd (bwd φ) x =
            evalOneCLM M ((splittingCLE M (bwd φ : ModulatedExpSchwartz M)) x) by
          simp [fwd], splittingCLE_apply]
        exact (bwd φ : ModulatedExpSchwartz M).slice_apply_one x
      have h2 : ((bwd φ : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M) (M.expSec x) =
          φ x * (χ₁ 1 : ℂ) := by
        rw [show (bwd φ : ModulatedExpSchwartz M) (M.expSec x) =
            (splittingCLE M).symm (ExpSchwartzMap.postcompCLM (charMulCLM M χ₁) φ) (M.expSec x)
          from rfl, splittingCLE_symm_apply, ExpSchwartzMap.postcompCLM_apply]
        change φ (M.logNorm (M.expSec x)) * (χ₁ (M.kerPart (M.expSec x)) : ℂ) = _
        simp
      rw [h1, h2]
      simp
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- Pointwise evaluation formula for `isotypicEquiv`. -/
@[simp]
theorem isotypicEquiv_apply (χ₁ : PontryaginDual M.kerSubgroup) (f : isotypicSubmodule M χ₁)
    (x : ℝ) : isotypicEquiv M χ₁ f x = (f : ModulatedExpSchwartz M) (M.expSec x) := by
  change (ExpSchwartzMap.postcompCLM (evalOneCLM M)
    (splittingCLE M (f : ModulatedExpSchwartz M))) x = _
  rw [ExpSchwartzMap.postcompCLM_apply, splittingCLE_apply]
  exact (f : ModulatedExpSchwartz M).slice_apply_one x

/-- Pointwise evaluation formula for the inverse of `isotypicEquiv`. -/
@[simp]
theorem isotypicEquiv_symm_apply (χ₁ : PontryaginDual M.kerSubgroup)
    (φ : ExpSchwartzMap ℝ ℂ) (g : G) :
    ((isotypicEquiv M χ₁).symm φ : ModulatedExpSchwartz M) g =
      (χ₁ (M.kerPart g) : ℂ) * φ (M.logNorm g) := by
  change (splittingCLE M).symm (ExpSchwartzMap.postcompCLM (charMulCLM M χ₁) φ) g = _
  rw [splittingCLE_symm_apply, ExpSchwartzMap.postcompCLM_apply]
  change φ (M.logNorm g) * (χ₁ (M.kerPart g) : ℂ) = _
  exact mul_comm _ _

/-- Every function in an isotypic subspace `isotypicSubmodule M χ₁` is automatically Bruhat-smooth
(it factors smoothly through the 1-dimensional compact Lie quotient `χ₁ : M.kerSubgroup → Circle`
and `M.logNorm`). -/
theorem exists_contDiff_factor_of_mem_isotypicSubmodule {χ₁ : PontryaginDual M.kerSubgroup}
    {f : ModulatedExpSchwartz M} (hf : f ∈ isotypicSubmodule M χ₁) :
    ∃ F : ℂ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ g : G, f g = F ((χ₁ (M.kerPart g) : ℂ), M.logNorm g) := by
  let φ : ExpSchwartzMap ℝ ℂ := isotypicEquiv M χ₁ ⟨f, hf⟩
  refine ⟨fun zx : ℂ × ℝ ↦ zx.1 * φ zx.2,
    contDiff_fst.mul ((φ.smooth ⊤).comp contDiff_snd), fun g ↦ ?_⟩
  have hback : (isotypicEquiv M χ₁).symm φ = ⟨f, hf⟩ :=
    (isotypicEquiv M χ₁).symm_apply_apply ⟨f, hf⟩
  have hval := congrArg (fun u : isotypicSubmodule M χ₁ ↦ (u : ModulatedExpSchwartz M) g) hback
  simpa only [isotypicEquiv_symm_apply] using hval.symm

/-- Left translation by `a : G` restricts to a continuous `ℂ`-linear automorphism of
`isotypicSubmodule M χ₁`. -/
noncomputable def isotypicTranslateEquiv (χ₁ : PontryaginDual M.kerSubgroup) (a : G) :
    isotypicSubmodule M χ₁ ≃L[ℂ] isotypicSubmodule M χ₁ :=
  let fwd : isotypicSubmodule M χ₁ →L[ℂ] isotypicSubmodule M χ₁ :=
    ((leftTranslateCLM M a).toContinuousLinearMap.comp
        (isotypicSubmodule M χ₁).subtypeL).codRestrict
      (isotypicSubmodule M χ₁) fun f h g ↦ by
        change leftTranslateCLM M a (f : ModulatedExpSchwartz M) ((h : G) * g) =
          (χ₁ h : ℂ) * leftTranslateCLM M a (f : ModulatedExpSchwartz M) g
        simp only [leftTranslateCLM_apply]
        rw [show a⁻¹ * ((h : G) * g) = (h : G) * (a⁻¹ * g) by rw [mul_left_comm]]
        exact f.2 h (a⁻¹ * g)
  let bwd : isotypicSubmodule M χ₁ →L[ℂ] isotypicSubmodule M χ₁ :=
    ((leftTranslateCLM M a).symm.toContinuousLinearMap.comp
      (isotypicSubmodule M χ₁).subtypeL).codRestrict
      (isotypicSubmodule M χ₁) fun f h g ↦ by
        change (leftTranslateCLM M a).symm (f : ModulatedExpSchwartz M) ((h : G) * g) =
          (χ₁ h : ℂ) * (leftTranslateCLM M a).symm (f : ModulatedExpSchwartz M) g
        simp only [leftTranslateCLM_symm_apply]
        rw [show a * ((h : G) * g) = (h : G) * (a * g) by rw [mul_left_comm]]
        exact f.2 h (a * g)
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun f ↦ Subtype.ext (by
      change (leftTranslateCLM M a).symm (leftTranslateCLM M a (f : ModulatedExpSchwartz M)) = f
      simp)
    right_inv := fun f ↦ Subtype.ext (by
      change leftTranslateCLM M a ((leftTranslateCLM M a).symm (f : ModulatedExpSchwartz M)) = f
      simp)
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem isotypicTranslateEquiv_apply (χ₁ : PontryaginDual M.kerSubgroup) (a : G)
    (f : isotypicSubmodule M χ₁) (g : G) :
    (isotypicTranslateEquiv M χ₁ a f : ModulatedExpSchwartz M) g =
      (f : ModulatedExpSchwartz M) (a⁻¹ * g) :=
  leftTranslateCLM_apply M a (f : ModulatedExpSchwartz M) g

@[simp]
theorem isotypicTranslateEquiv_symm_apply (χ₁ : PontryaginDual M.kerSubgroup) (a : G)
    (f : isotypicSubmodule M χ₁) (g : G) :
    ((isotypicTranslateEquiv M χ₁ a).symm f : ModulatedExpSchwartz M) g =
      (f : ModulatedExpSchwartz M) (a * g) :=
  leftTranslateCLM_symm_apply M a (f : ModulatedExpSchwartz M) g

end Isotypic

/-! ### Compactly supported isotypic subspaces $S_K(G)(\chi_1)$ -/

section SupportedInIsotypic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- The closed `ℂ`-subspace $S_K(G)(\chi_1) \le S_E(G)(\chi_1)$ of `χ₁`-isotypic functions
vanishing outside a compact subset `K : TopologicalSpace.Compacts G`. -/
@[expose]
def supportedInIsotypicSubmodule (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) : Submodule ℂ (isotypicSubmodule M χ₁) where
  carrier := { f : isotypicSubmodule M χ₁ |
    ∀ g : G, g ∉ (K : Set G) → (f : ModulatedExpSchwartz M) g = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg g hgK := by simp [hf g hgK, hg g hgK]
  smul_mem' c f hf g hgK := by simp [hf g hgK]

/-- Membership criterion for `supportedInIsotypicSubmodule M K χ₁`. -/
theorem mem_supportedInIsotypicSubmodule_iff {K : TopologicalSpace.Compacts G}
    {χ₁ : PontryaginDual M.kerSubgroup} {f : isotypicSubmodule M χ₁} :
    f ∈ supportedInIsotypicSubmodule M K χ₁ ↔
      ∀ g : G, g ∉ (K : Set G) → (f : ModulatedExpSchwartz M) g = 0 := by rfl

/-- `supportedInIsotypicSubmodule M K χ₁` is a closed subspace of `isotypicSubmodule M χ₁`. -/
theorem isClosed_supportedInIsotypicSubmodule (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) :
    IsClosed (supportedInIsotypicSubmodule M K χ₁ : Set (isotypicSubmodule M χ₁)) := by
  have heq : (supportedInIsotypicSubmodule M K χ₁ : Set (isotypicSubmodule M χ₁)) =
      (isotypicSubmodule M χ₁).subtype ⁻¹'
        (supportedInSubmodule M K : Set (ModulatedExpSchwartz M)) :=
    rfl
  rw [heq]
  exact (isClosed_supportedInSubmodule M K).preimage continuous_subtype_val

/-- `supportedInIsotypicSubmodule M K χ₁` is a Fréchet space. -/
instance isFrechetSpace_supportedInIsotypicSubmodule (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) :
    IsFrechetSpace ℂ (supportedInIsotypicSubmodule M K χ₁) :=
  IsFrechetSpace.submodule_of_isClosed (isClosed_supportedInIsotypicSubmodule M K χ₁)

/-- Canonical continuous linear inclusion `S_K(G)(χ₁) →L[ℂ] S_E(G)(χ₁)`. -/
noncomputable def supportedInIsotypicInclCLM (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) :
    supportedInIsotypicSubmodule M K χ₁ →L[ℂ] isotypicSubmodule M χ₁ :=
  (supportedInIsotypicSubmodule M K χ₁).subtypeL

@[simp]
theorem supportedInIsotypicInclCLM_apply (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) (f : supportedInIsotypicSubmodule M K χ₁) :
    supportedInIsotypicInclCLM M K χ₁ f = (f : isotypicSubmodule M χ₁) := by rfl

/-- `supportedInIsotypicInclCLM M K χ₁` is a closed topological embedding. -/
theorem isClosedEmbedding_supportedInIsotypicInclCLM (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) :
    IsClosedEmbedding (supportedInIsotypicInclCLM M K χ₁) :=
  (isClosed_supportedInIsotypicSubmodule M K χ₁).isClosedEmbedding_subtypeVal

/-- Continuous linear inclusion `S_{K₁}(G)(χ₁) →L[ℂ] S_{K₂}(G)(χ₁)` when `K₁ ≤ K₂`. -/
noncomputable def supportedInIsotypicMonoCLM {K₁ K₂ : TopologicalSpace.Compacts G} (hK : K₁ ≤ K₂)
    (χ₁ : PontryaginDual M.kerSubgroup) :
    supportedInIsotypicSubmodule M K₁ χ₁ →L[ℂ] supportedInIsotypicSubmodule M K₂ χ₁ :=
  (supportedInIsotypicInclCLM M K₁ χ₁).codRestrict (supportedInIsotypicSubmodule M K₂ χ₁)
    fun f g hg ↦ f.2 g fun hgK₁ ↦ hg (hK hgK₁)

@[simp]
theorem supportedInIsotypicMonoCLM_apply {K₁ K₂ : TopologicalSpace.Compacts G} (hK : K₁ ≤ K₂)
    (χ₁ : PontryaginDual M.kerSubgroup) (f : supportedInIsotypicSubmodule M K₁ χ₁) :
    (supportedInIsotypicMonoCLM M hK χ₁ f : isotypicSubmodule M χ₁) = f := by rfl

/-- Support enlargement commutes with the ambient inclusion `supportedInIsotypicInclCLM`. -/
theorem supportedInIsotypicInclCLM_comp_monoCLM {K₁ K₂ : TopologicalSpace.Compacts G}
    (hK : K₁ ≤ K₂) (χ₁ : PontryaginDual M.kerSubgroup) :
    (supportedInIsotypicInclCLM M K₂ χ₁).comp (supportedInIsotypicMonoCLM M hK χ₁) =
      supportedInIsotypicInclCLM M K₁ χ₁ := by
  ext f g
  rfl

/-- Left translation by `a : G` restricts to a continuous `ℂ`-linear equivalence
`S_K(G)(χ₁) ≃L[ℂ] S_{a * K}(G)(χ₁)`. -/
noncomputable def supportedInIsotypicTranslateEquiv (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) (a : G) :
    supportedInIsotypicSubmodule M K χ₁ ≃L[ℂ]
      supportedInIsotypicSubmodule M (M.leftTranslateCompact a K) χ₁ :=
  let fwd : supportedInIsotypicSubmodule M K χ₁ →L[ℂ]
      supportedInIsotypicSubmodule M (M.leftTranslateCompact a K) χ₁ :=
    ((isotypicTranslateEquiv M χ₁ a).toContinuousLinearMap.comp
      (supportedInIsotypicInclCLM M K χ₁)).codRestrict
      (supportedInIsotypicSubmodule M (M.leftTranslateCompact a K) χ₁) fun f g hg ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          supportedInIsotypicInclCLM_apply, isotypicTranslateEquiv_apply]
        exact f.2 (a⁻¹ * g) fun hmem ↦ hg ((M.mem_leftTranslateCompact_iff a K g).mpr hmem)
  let bwd : supportedInIsotypicSubmodule M (M.leftTranslateCompact a K) χ₁ →L[ℂ]
      supportedInIsotypicSubmodule M K χ₁ :=
    ((isotypicTranslateEquiv M χ₁ a).symm.toContinuousLinearMap.comp
      (supportedInIsotypicInclCLM M (M.leftTranslateCompact a K) χ₁)).codRestrict
      (supportedInIsotypicSubmodule M K χ₁) fun f g hg ↦ by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          supportedInIsotypicInclCLM_apply, isotypicTranslateEquiv_symm_apply]
        refine f.2 (a * g) fun hmem ↦ hg ?_
        rw [SetLike.mem_coe, M.mem_leftTranslateCompact_iff] at hmem
        simpa using hmem
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun f ↦ Subtype.ext (Subtype.ext (by
      change (leftTranslateCLM M a).symm
        (leftTranslateCLM M a ((f : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M)) =
        ((f : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M)
      simp))
    right_inv := fun f ↦ Subtype.ext (Subtype.ext (by
      change leftTranslateCLM M a
        ((leftTranslateCLM M a).symm ((f : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M)) =
        ((f : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M)
      simp))
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

@[simp]
theorem supportedInIsotypicTranslateEquiv_apply (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) (a : G) (f : supportedInIsotypicSubmodule M K χ₁) :
    (supportedInIsotypicTranslateEquiv M K χ₁ a f : isotypicSubmodule M χ₁) =
      isotypicTranslateEquiv M χ₁ a (f : isotypicSubmodule M χ₁) := by rfl

/-- Ambient inclusion intertwines `supportedInIsotypicTranslateEquiv` with `isotypicTranslateEquiv`.
-/
theorem supportedInIsotypicInclCLM_comp_translateEquiv (K : TopologicalSpace.Compacts G)
    (χ₁ : PontryaginDual M.kerSubgroup) (a : G) :
    (supportedInIsotypicInclCLM M (M.leftTranslateCompact a K) χ₁).comp
        (supportedInIsotypicTranslateEquiv M K χ₁ a).toContinuousLinearMap =
      (isotypicTranslateEquiv M χ₁ a).toContinuousLinearMap.comp
        (supportedInIsotypicInclCLM M K χ₁) := by
  ext f g
  rfl

omit [IsTopologicalGroup G] [T2Space G] in
private theorem mem_band_of_mem_logNormBand {K : TopologicalSpace.Compacts G}
    (hK : M.IsKerInvariant (K : Set G)) {g : G} (hg : M.logNorm g ∈ (M.logNormBand K : Set ℝ)) :
    g ∈ (K : Set G) := by
  obtain ⟨k₀, hk₀, hlog⟩ := hg
  let h : M.kerSubgroup := M.kerPart g * (M.kerPart k₀)⁻¹
  have hmul : (h : G) * k₀ = g := by
    have hk₀eq := M.kerPart_mul_expSec k₀
    have hgeq := M.kerPart_mul_expSec g
    calc
      (h : G) * k₀ = (M.kerPart g : G) * (M.kerPart k₀ : G)⁻¹ *
          ((M.kerPart k₀ : G) * M.expSec (M.logNorm k₀)) := by
        rw [hk₀eq]
        simp only [h, Subgroup.coe_mul, Subgroup.coe_inv]
      _ = (M.kerPart g : G) * M.expSec (M.logNorm k₀) := by
        rw [mul_assoc, inv_mul_cancel_left]
      _ = (M.kerPart g : G) * M.expSec (M.logNorm g) := by rw [hlog]
      _ = g := hgeq
  rw [← hmul]
  exact (M.isKerInvariant_iff (K : Set G)).mp hK h k₀ hk₀

/-- For any compact kernel-invariant set `K`, `supportedInIsotypicEquiv M hK χ₁` gives a
continuous `ℂ`-linear equivalence `S_K(G)(χ₁) ≃L[ℂ] 𝓓^{⊤}_{M.logNormBand K}(ℝ, ℂ)`. -/
noncomputable def supportedInIsotypicEquiv {K : TopologicalSpace.Compacts G}
    (hK : M.IsKerInvariant (K : Set G)) (χ₁ : PontryaginDual M.kerSubgroup) :
    supportedInIsotypicSubmodule M K χ₁ ≃L[ℂ] 𝓓^{⊤}_{M.logNormBand K}(ℝ, ℂ) :=
  let C : TopologicalSpace.Compacts ℝ := M.logNormBand K
  let ι := ExpSchwartzMap.ofSupportedInCLM (E := ℝ) (F := ℂ) ℂ C
  let hι := ExpSchwartzMap.isClosedEmbedding_ofSupportedInCLM (E := ℝ) (F := ℂ) ℂ C
  let incl : supportedInIsotypicSubmodule M K χ₁ →L[ℂ] ExpSchwartzMap ℝ ℂ :=
    (isotypicEquiv M χ₁).toContinuousLinearMap.comp (supportedInIsotypicInclCLM M K χ₁)
  let toTest : supportedInIsotypicSubmodule M K χ₁ → 𝓓^{⊤}_{C}(ℝ, ℂ) := fun f ↦
    { toFun := (isotypicEquiv M χ₁ (f : isotypicSubmodule M χ₁))
      contDiff' := (isotypicEquiv M χ₁ (f : isotypicSubmodule M χ₁)).smooth ⊤
      zero_on_compl' := fun x hx ↦ by
        change isotypicEquiv M χ₁ (f : isotypicSubmodule M χ₁) x = 0
        rw [isotypicEquiv_apply]
        exact f.2 (M.expSec x) fun hmem ↦ hx ⟨M.expSec x, hmem, M.logNorm_expSec x⟩ }
  have hcomp_fwd : (fun f ↦ ι (toTest f)) = fun f ↦ incl f := by
    funext f
    ext x
    rw [ExpSchwartzMap.ofSupportedInCLM_apply]
    rfl
  let fwd : supportedInIsotypicSubmodule M K χ₁ →L[ℂ] 𝓓^{⊤}_{C}(ℝ, ℂ) :=
    { toFun := toTest
      map_add' := fun f g ↦ ContDiffMapSupportedIn.ext fun x ↦ by
        change isotypicEquiv M χ₁ ((f + g : supportedInIsotypicSubmodule M K χ₁) :
            isotypicSubmodule M χ₁) x =
          isotypicEquiv M χ₁ (f : isotypicSubmodule M χ₁) x +
            isotypicEquiv M χ₁ (g : isotypicSubmodule M χ₁) x
        simp
      map_smul' := fun c f ↦ ContDiffMapSupportedIn.ext fun x ↦ by
        change isotypicEquiv M χ₁ ((c • f : supportedInIsotypicSubmodule M K χ₁) :
            isotypicSubmodule M χ₁) x =
          c • isotypicEquiv M χ₁ (f : isotypicSubmodule M χ₁) x
        simp
      cont := by
        rw [hι.isInducing.continuous_iff]
        change Continuous (fun f ↦ ι (toTest f))
        rw [hcomp_fwd]
        exact incl.continuous }
  let bwdRaw : 𝓓^{⊤}_{C}(ℝ, ℂ) →L[ℂ] isotypicSubmodule M χ₁ :=
    (isotypicEquiv M χ₁).symm.toContinuousLinearMap.comp ι
  let bwd : 𝓓^{⊤}_{C}(ℝ, ℂ) →L[ℂ] supportedInIsotypicSubmodule M K χ₁ :=
    bwdRaw.codRestrict (supportedInIsotypicSubmodule M K χ₁) fun ψ g hg ↦ by
      change ((isotypicEquiv M χ₁).symm (ι ψ) : ModulatedExpSchwartz M) g = 0
      rw [isotypicEquiv_symm_apply, ExpSchwartzMap.ofSupportedInCLM_apply]
      have hlog : M.logNorm g ∉ (C : Set ℝ) := fun hmem ↦ hg (mem_band_of_mem_logNormBand M hK hmem)
      have hψ0 : ψ (M.logNorm g) = 0 := ψ.zero_on_compl hlog
      rw [hψ0, mul_zero]
  { toLinearMap := fwd.toLinearMap
    invFun := bwd
    left_inv := fun f ↦ Subtype.ext <| by
      apply (isotypicEquiv M χ₁).injective
      ext x
      change (isotypicEquiv M χ₁ ((isotypicEquiv M χ₁).symm (ι (toTest f)))) x =
        isotypicEquiv M χ₁ (f : isotypicSubmodule M χ₁) x
      rw [ContinuousLinearEquiv.apply_symm_apply, ExpSchwartzMap.ofSupportedInCLM_apply]
      rfl
    right_inv := fun ψ ↦ ContDiffMapSupportedIn.ext fun x ↦ by
      change ((isotypicEquiv M χ₁) (bwdRaw ψ)) x = ψ x
      change ((isotypicEquiv M χ₁) ((isotypicEquiv M χ₁).symm (ι ψ))) x = ψ x
      simp [ι]
    continuous_toFun := fwd.continuous
    continuous_invFun := bwd.continuous }

/-- Pointwise evaluation formula for `supportedInIsotypicEquiv`. -/
@[simp]
theorem supportedInIsotypicEquiv_apply {K : TopologicalSpace.Compacts G}
    (hK : M.IsKerInvariant (K : Set G)) (χ₁ : PontryaginDual M.kerSubgroup)
    (f : supportedInIsotypicSubmodule M K χ₁) (x : ℝ) :
    supportedInIsotypicEquiv M hK χ₁ f x =
      ((f : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M) (M.expSec x) := by
  change isotypicEquiv M χ₁ (f : isotypicSubmodule M χ₁) x = _
  exact isotypicEquiv_apply M χ₁ (f : isotypicSubmodule M χ₁) x

/-- Intertwining identity between `supportedInIsotypicEquiv` and `ExpSchwartzMap.ofSupportedInCLM`.
-/
theorem ofSupportedInCLM_comp_supportedInIsotypicEquiv {K : TopologicalSpace.Compacts G}
    (hK : M.IsKerInvariant (K : Set G)) (χ₁ : PontryaginDual M.kerSubgroup) :
    (ExpSchwartzMap.ofSupportedInCLM (E := ℝ) (F := ℂ) ℂ (M.logNormBand K)).comp
        (supportedInIsotypicEquiv M hK χ₁).toContinuousLinearMap =
      (isotypicEquiv M χ₁).toContinuousLinearMap.comp (supportedInIsotypicInclCLM M K χ₁) := by
  ext f x
  simp

end SupportedInIsotypic

/-! ### Nonvanishing Gaussian witnesses -/

section Witnesses

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable (M : ModulatedGroup G)

/-- A nonvanishing Gaussian witness in `isotypicSubmodule M χ₁`. -/
noncomputable def isotypicGaussian (χ₁ : PontryaginDual M.kerSubgroup) : isotypicSubmodule M χ₁ :=
  (isotypicEquiv M χ₁).symm ExpSchwartzMap.gaussian

/-- Pointwise evaluation formula for `isotypicGaussian`. -/
@[simp]
theorem isotypicGaussian_apply (χ₁ : PontryaginDual M.kerSubgroup) (g : G) :
    ((isotypicGaussian M χ₁ : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M) g =
      (χ₁ (M.kerPart g) : ℂ) * ((Real.exp (-(M.logNorm g) ^ 2) : ℝ) : ℂ) := by
  simp [isotypicGaussian]

/-- `isotypicGaussian M χ₁` evaluates to `1` at `1 : G`, hence is nonzero. -/
theorem isotypicGaussian_apply_one (χ₁ : PontryaginDual M.kerSubgroup) :
    ((isotypicGaussian M χ₁ : isotypicSubmodule M χ₁) : ModulatedExpSchwartz M) 1 = 1 := by
  simp [isotypicGaussian]

/-- `isotypicGaussian M χ₁` is nonzero, so `isotypicSubmodule M χ₁` and `ModulatedExpSchwartz M`
are nontrivial. -/
theorem isotypicGaussian_ne_zero (χ₁ : PontryaginDual M.kerSubgroup) :
    isotypicGaussian M χ₁ ≠ 0 := by
  intro h
  have h1 := congrArg (fun u : isotypicSubmodule M χ₁ ↦ (u : ModulatedExpSchwartz M) 1) h
  rw [isotypicGaussian_apply_one] at h1
  exact one_ne_zero h1

end Witnesses

end ModulatedExpSchwartz

end PaperLib.LocallyConvex
