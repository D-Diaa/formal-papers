module

public import PaperLib.Analysis.Distribution.Colombeau.Sheaf
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.Distribution.Leibniz
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Basic.Real.ConjExponents
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.UniformSpace.UniformEmbedding
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Sobolev-Type Colombeau Algebras and Boundary Extension

This module develops Colombeau algebras built from Sobolev spaces of bounded or square-integrable
iterated Fréchet derivatives on open domains `Ω ⊆ E`, establishes Lipschitz and unique continuous
boundary extension on open time-space strips `Ω_T = E × (0, T)`, and proves whole-space Sobolev
embeddings `H^∞(E; F) ↪ W^{∞,∞}(E; F)` and `G_2(E; F) ↪ G_∞(E; F)`.

All results are proved under standard Lean axioms.

## Main declarations

* `Colombeau.openStrip`, `Colombeau.convex_openStrip`, `Colombeau.closure_openStrip`:
  the convex time-space strip `Ω_T = E × (0, T)` and its closure `E × [0, T]`.
* `Colombeau.WInfty`, `Colombeau.wInftySeminorm`, `Colombeau.wInftySobolevSeminorm`,
  `Colombeau.wInftySeminormFamily`, `Colombeau.GInfty`,
  `Colombeau.WInfty.toSmoothMapLM`, `Colombeau.GInfty.toSpecialColombeau`,
  `Colombeau.GInfty.toSpecialColombeauRingHom`, `Colombeau.GInfty.toSpecialColombeauAlgHom`,
  `Colombeau.GInfty.ofBoundedSmoothNet`, `Colombeau.GInfty.ofBoundedSmoothNetReal`:
  the differential Fréchet space/algebra `W^{∞,∞}(Ω; F)` and `G_∞(Ω; F)`.
* `Colombeau.HInfty`, `Colombeau.hInftySeminorm`, `Colombeau.hInftySobolevSeminorm`,
  `Colombeau.hInftySeminormFamily`, `Colombeau.GTwo`, `Colombeau.HInfty.toWkp`,
  `Colombeau.HInfty.value_toWkp_ae_eq`, `Colombeau.HInfty.norm_toWkp_le`:
  the `L^2` Sobolev space `H^∞(Ω; F)` and `G_2(Ω; F)`.
* `Colombeau.WInfty.lipschitzOn_iteratedFDeriv_openStrip`,
  `Colombeau.WInfty.exists_continuousOn_closure_iteratedFDeriv_openStrip`: Lipschitz and unique
  continuous extension of every derivative of `h : WInfty μ (openStrip E T) F` to `E × [0, T]`.
* `Colombeau.HInfty.toWInftyTop`, `Colombeau.HInfty.toWInftyTop_isBounded`,
  `Colombeau.GTwo.toGInftyTop`, `Colombeau.GTwo.toSpecialColombeauTop`:
  Sobolev embeddings `H^∞(E; F) ↪ W^{∞,∞}(E; F)` and `G_2(E; F) ↪ G_∞(E; F)` on
  finite-dimensional spaces with any additive Haar measure.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal Topology ZeroAtInfty

namespace Colombeau

/-! ### Open Time-Space Strips -/

section OpenStrip

/-- The open time-space strip `Ω_T = E × (0, T)` inside `E × ℝ`. -/
def openStrip (E : Type*) [TopologicalSpace E] (T : ℝ) : Opens (E × ℝ) :=
  ⟨Set.univ ×ˢ Set.Ioo 0 T, isOpen_univ.prod isOpen_Ioo⟩

@[simp, grind =]
theorem openStrip_coe (E : Type*) [TopologicalSpace E] (T : ℝ) :
    (openStrip E T : Set (E × ℝ)) = Set.univ ×ˢ Set.Ioo 0 T := by
  unfold openStrip; rfl

@[simp, grind =]
theorem mem_openStrip_iff {E : Type*} [TopologicalSpace E] {T : ℝ} {p : E × ℝ} :
    p ∈ openStrip E T ↔ 0 < p.2 ∧ p.2 < T := by
  change p ∈ (openStrip E T : Set (E × ℝ)) ↔ 0 < p.2 ∧ p.2 < T
  rw [openStrip_coe]; simp

/-- The open strip `E × (0, T)` is convex. -/
theorem convex_openStrip (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) :
    Convex ℝ (openStrip E T : Set (E × ℝ)) := by
  rw [openStrip_coe]; exact convex_univ.prod (convex_Ioo 0 T)

/-- For `0 < T`, the closure of `openStrip E T` is `E × [0, T]`. -/
theorem closure_openStrip (E : Type*) [TopologicalSpace E] {T : ℝ} (hT : 0 < T) :
    closure (openStrip E T : Set (E × ℝ)) = Set.univ ×ˢ Set.Icc 0 T := by
  rw [openStrip_coe, closure_prod_eq, closure_univ, closure_Ioo hT.ne]

end OpenStrip

/-! ### Shared `L^p` Helpers for `SmoothMap` Derivatives -/

section SharedSeminormHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma eLpNorm_iteratedFDeriv_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (n : ℕ)
    (f g : SmoothMap Ω F) (hf : MemLp (iteratedFDeriv ℝ n f.extend) p (μ.restrict Ω))
    (hg : MemLp (iteratedFDeriv ℝ n g.extend) p (μ.restrict Ω)) :
    (eLpNorm (iteratedFDeriv ℝ n (f + g).extend) p (μ.restrict Ω)).toReal ≤
      (eLpNorm (iteratedFDeriv ℝ n f.extend) p (μ.restrict Ω)).toReal +
        (eLpNorm (iteratedFDeriv ℝ n g.extend) p (μ.restrict Ω)).toReal := by
  have hae : iteratedFDeriv ℝ n (f + g).extend =ᵐ[μ.restrict Ω]
      iteratedFDeriv ℝ n f.extend + iteratedFDeriv ℝ n g.extend :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
      rw [SmoothMap.extend_add]
      exact iteratedFDeriv_add_apply ((f.contDiffAt_extend hx).of_le (mod_cast le_top))
        ((g.contDiffAt_extend hx).of_le (mod_cast le_top))
  rw [eLpNorm_congr_ae hae]
  have hle := eLpNorm_add_le (f := iteratedFDeriv ℝ n f.extend)
    (g := iteratedFDeriv ℝ n g.extend) (μ := μ.restrict Ω) hp
  exact (ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) hle).trans_eq
    (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma eLpNorm_iteratedFDeriv_smul {𝕜 : Type*} [NormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] (p : ℝ≥0∞) (n : ℕ) (c : 𝕜) (f : SmoothMap Ω F) :
    (eLpNorm (iteratedFDeriv ℝ n (c • f).extend) p (μ.restrict Ω)).toReal =
      ‖c‖ * (eLpNorm (iteratedFDeriv ℝ n f.extend) p (μ.restrict Ω)).toReal := by
  have hae : iteratedFDeriv ℝ n (c • f).extend =ᵐ[μ.restrict Ω]
      c • iteratedFDeriv ℝ n f.extend :=
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
      rw [SmoothMap.extend_smul]
      exact iteratedFDeriv_const_smul_apply ((f.contDiffAt_extend hx).of_le (mod_cast le_top))
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm,
    ENNReal.coe_toReal, coe_nnNorm]

end SharedSeminormHelpers

/-! ### Bounded-Derivative Spaces `W^{∞,∞}(Ω; F)` and `G_∞(Ω; F)` -/

section WInfty

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  (μ : Measure E) (Ω : Opens E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The space `W^{∞,∞}(Ω; F)` of smooth maps on `Ω` whose iterated Fréchet derivatives of all
orders are essentially bounded on `Ω` with respect to `μ`. -/
structure WInfty where
  /-- The underlying smooth map on `Ω`. -/
  toSmoothMap : SmoothMap Ω F
  /-- Every iterated Fréchet derivative of the zero-extension lies in `L^∞(μ.restrict Ω)`. -/
  memLp_iteratedFDeriv :
    ∀ n : ℕ, MemLp (iteratedFDeriv ℝ n toSmoothMap.extend) ⊤ (μ.restrict Ω)

end Defs

namespace WInfty

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `FunLike` instance viewing `f : WInfty μ Ω F` as a function `Ω → F`. -/
instance instFunLike : FunLike (WInfty μ Ω F) Ω F where
  coe f := f.toSmoothMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : WInfty μ Ω F} (h : ∀ x : Ω, f x = g x) : f = g := DFunLike.ext f g h

theorem toSmoothMap_injective :
    Function.Injective (WInfty.toSmoothMap (μ := μ) (Ω := Ω) (F := F)) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun u : SmoothMap Ω F ↦ u x) h

@[simp] theorem toSmoothMap_apply (f : WInfty μ Ω F) (x : Ω) : f.toSmoothMap x = f x := rfl

/-- Canonical zero-extension of `f : WInfty μ Ω F` to `E`. -/
def extend (f : WInfty μ Ω F) : E → F := f.toSmoothMap.extend

theorem extend_def (f : WInfty μ Ω F) : f.extend = f.toSmoothMap.extend := by unfold extend; rfl

@[simp, grind =]
theorem extend_apply_of_mem (f : WInfty μ Ω F) {x : E} (hx : x ∈ Ω) :
    f.extend x = f ⟨x, hx⟩ := by rw [extend_def, f.toSmoothMap.extend_apply_of_mem hx]; rfl

theorem extend_coe (f : WInfty μ Ω F) (x : Ω) : f.extend x.1 = f x := by
  rw [extend_def, f.toSmoothMap.extend_coe x]; rfl

@[simp, grind =]
theorem extend_apply_of_notMem (f : WInfty μ Ω F) {x : E} (hx : x ∉ Ω) : f.extend x = 0 := by
  rw [extend_def, f.toSmoothMap.extend_apply_of_notMem hx]

theorem contDiffOn_extend (f : WInfty μ Ω F) : ContDiffOn ℝ ∞ f.extend Ω := by
  rw [extend_def]; exact f.toSmoothMap.contDiffOn_extend

theorem contDiffAt_extend (f : WInfty μ Ω F) {x : E} (hx : x ∈ Ω) :
    ContDiffAt ℝ ∞ f.extend x := by
  rw [extend_def]; exact f.toSmoothMap.contDiffAt_extend hx

instance instZero : Zero (WInfty μ Ω F) where
  zero := ⟨0, fun _ ↦ by rw [SmoothMap.extend_zero, iteratedFDeriv_zero]; exact MemLp.zero⟩

instance instInhabited : Inhabited (WInfty μ Ω F) := ⟨0⟩

instance instNeg : Neg (WInfty μ Ω F) where
  neg f := ⟨-f.toSmoothMap, fun n ↦ (f.memLp_iteratedFDeriv n).neg.ae_eq
    (ae_of_all _ fun _ ↦ by rw [SmoothMap.extend_neg]; exact iteratedFDeriv_neg_apply.symm)⟩

@[simp] theorem toSmoothMap_zero : (0 : WInfty μ Ω F).toSmoothMap = 0 := rfl

@[simp] theorem toSmoothMap_neg (f : WInfty μ Ω F) : (-f).toSmoothMap = -f.toSmoothMap := rfl

theorem extend_zero : (0 : WInfty μ Ω F).extend = 0 := by
  rw [extend_def, toSmoothMap_zero, SmoothMap.extend_zero]

theorem extend_neg (f : WInfty μ Ω F) : (-f).extend = -f.extend := by
  rw [extend_def, extend_def, toSmoothMap_neg, SmoothMap.extend_neg]

end Basic

section AddCommGroup

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instAdd : Add (WInfty μ Ω F) where
  add f g := ⟨f.toSmoothMap + g.toSmoothMap, fun n ↦
    ((f.memLp_iteratedFDeriv n).add (g.memLp_iteratedFDeriv n)).ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
        rw [SmoothMap.extend_add]
        exact (iteratedFDeriv_add_apply ((f.toSmoothMap.contDiffAt_extend hx).of_le
          (mod_cast le_top))
          ((g.toSmoothMap.contDiffAt_extend hx).of_le (mod_cast le_top))).symm)⟩

instance instSub : Sub (WInfty μ Ω F) where
  sub f g := ⟨f.toSmoothMap - g.toSmoothMap, fun n ↦
    ((f.memLp_iteratedFDeriv n).sub (g.memLp_iteratedFDeriv n)).ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
        rw [SmoothMap.extend_sub]
        exact (iteratedFDeriv_sub_apply ((f.toSmoothMap.contDiffAt_extend hx).of_le
          (mod_cast le_top))
          ((g.toSmoothMap.contDiffAt_extend hx).of_le (mod_cast le_top))).symm)⟩

instance instAddCommGroup : AddCommGroup (WInfty μ Ω F) where
  add := (· + ·)
  zero := 0
  neg := (-·)
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := toSmoothMap_injective (add_assoc f.toSmoothMap g.toSmoothMap h.toSmoothMap)
  zero_add f := toSmoothMap_injective (zero_add f.toSmoothMap)
  add_zero f := toSmoothMap_injective (add_zero f.toSmoothMap)
  neg_add_cancel f := toSmoothMap_injective (neg_add_cancel f.toSmoothMap)
  add_comm f g := toSmoothMap_injective (add_comm f.toSmoothMap g.toSmoothMap)
  sub_eq_add_neg f g := toSmoothMap_injective (sub_eq_add_neg f.toSmoothMap g.toSmoothMap)

@[simp] theorem toSmoothMap_add (f g : WInfty μ Ω F) :
    (f + g).toSmoothMap = f.toSmoothMap + g.toSmoothMap := rfl

@[simp] theorem toSmoothMap_sub (f g : WInfty μ Ω F) :
    (f - g).toSmoothMap = f.toSmoothMap - g.toSmoothMap := rfl

theorem extend_add (f g : WInfty μ Ω F) : (f + g).extend = f.extend + g.extend := by
  rw [extend_def, extend_def, extend_def, toSmoothMap_add, SmoothMap.extend_add]

theorem extend_sub (f g : WInfty μ Ω F) : (f - g).extend = f.extend - g.extend := by
  rw [extend_def, extend_def, extend_def, toSmoothMap_sub, SmoothMap.extend_sub]

end AddCommGroup

section Module

variable {E F 𝕜 𝕜' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

instance instSMul : SMul 𝕜 (WInfty μ Ω F) where
  smul c f := ⟨c • f.toSmoothMap, fun n ↦
    ((f.memLp_iteratedFDeriv n).const_smul c).ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
        rw [SmoothMap.extend_smul]
        exact (iteratedFDeriv_const_smul_apply
          ((f.toSmoothMap.contDiffAt_extend hx).of_le (mod_cast le_top))).symm)⟩

instance instModule : Module 𝕜 (WInfty μ Ω F) where
  smul := (· • ·)
  one_smul f := toSmoothMap_injective (one_smul 𝕜 f.toSmoothMap)
  mul_smul c d f := toSmoothMap_injective (mul_smul c d f.toSmoothMap)
  smul_zero c := toSmoothMap_injective (smul_zero c)
  smul_add c f g := toSmoothMap_injective (smul_add c f.toSmoothMap g.toSmoothMap)
  add_smul c d f := toSmoothMap_injective (add_smul c d f.toSmoothMap)
  zero_smul f := toSmoothMap_injective (zero_smul 𝕜 f.toSmoothMap)

@[simp] theorem toSmoothMap_smul (c : 𝕜) (f : WInfty μ Ω F) :
    (c • f).toSmoothMap = c • f.toSmoothMap := rfl

theorem extend_smul (c : 𝕜) (f : WInfty μ Ω F) : (c • f).extend = c • f.extend := by
  rw [extend_def, extend_def, toSmoothMap_smul, SmoothMap.extend_smul]

instance instIsScalarTower [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] : IsScalarTower 𝕜 𝕜' (WInfty μ Ω F) where
  smul_assoc c d f := toSmoothMap_injective (smul_assoc c d f.toSmoothMap)

instance instSMulCommClass [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    [SMulCommClass 𝕜 𝕜' F] : SMulCommClass 𝕜 𝕜' (WInfty μ Ω F) where
  smul_comm c d f := toSmoothMap_injective (smul_comm c d f.toSmoothMap)

end Module

end WInfty

section WInftySeminorms

variable (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) (Ω : Opens E)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- The `n`-th `L^∞` derivative seminorm `‖D^n f‖_{L^∞(Ω)}` on `WInfty μ Ω F`. -/
def wInftySeminorm (n : ℕ) : Seminorm 𝕜 (WInfty μ Ω F) :=
  Seminorm.ofSMulLE
    (fun f ↦ (eLpNorm (iteratedFDeriv ℝ n f.extend) ⊤ (μ.restrict Ω)).toReal)
    (by rw [WInfty.extend_zero, iteratedFDeriv_zero]; simp)
    (fun f g ↦ eLpNorm_iteratedFDeriv_add_le le_top n f.toSmoothMap g.toSmoothMap
      (f.memLp_iteratedFDeriv n) (g.memLp_iteratedFDeriv n))
    (fun c f ↦ (eLpNorm_iteratedFDeriv_smul ⊤ n c f.toSmoothMap).le)

@[simp, grind =]
theorem wInftySeminorm_apply (n : ℕ) (f : WInfty μ Ω F) :
    wInftySeminorm 𝕜 μ Ω F n f =
      (eLpNorm (iteratedFDeriv ℝ n f.extend) ⊤ (μ.restrict Ω)).toReal := by
  unfold wInftySeminorm; rfl

/-- The Sobolev `W^{k,∞}(Ω)` seminorm `sup_{n ≤ k} ‖D^n f‖_{L^∞(Ω)}` on `WInfty μ Ω F`. -/
def wInftySobolevSeminorm (k : ℕ) : Seminorm 𝕜 (WInfty μ Ω F) :=
  (Finset.range (k + 1)).sup (wInftySeminorm 𝕜 μ Ω F)

theorem wInftySobolevSeminorm_def (k : ℕ) :
    wInftySobolevSeminorm 𝕜 μ Ω F k =
      (Finset.range (k + 1)).sup (wInftySeminorm 𝕜 μ Ω F) := by
  unfold wInftySobolevSeminorm; rfl

theorem wInftySeminorm_le_wInftySobolevSeminorm {n k : ℕ} (hnk : n ≤ k) (f : WInfty μ Ω F) :
    wInftySeminorm 𝕜 μ Ω F n f ≤ wInftySobolevSeminorm 𝕜 μ Ω F k f :=
  Seminorm.le_def.mp
    (Finset.le_sup (f := wInftySeminorm 𝕜 μ Ω F) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))) f

/-- The defining family of `L^∞` derivative seminorms on `WInfty μ Ω F`. -/
def wInftySeminormFamily : SeminormFamily 𝕜 (WInfty μ Ω F) ℕ := wInftySeminorm 𝕜 μ Ω F

@[simp, grind =]
theorem wInftySeminormFamily_apply (n : ℕ) :
    wInftySeminormFamily 𝕜 μ Ω F n = wInftySeminorm 𝕜 μ Ω F n := by
  unfold wInftySeminormFamily; rfl

end WInftySeminorms

section WInftyAlgebra

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E}

private lemma ae_norm_iteratedFDeriv_le_wInftySeminorm {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : WInfty μ Ω F) (n : ℕ) :
    ∀ᵐ x ∂(μ.restrict Ω), ‖iteratedFDeriv ℝ n f.extend x‖ ≤ wInftySeminorm ℝ μ Ω F n f := by
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ n f.extend) (μ.restrict Ω) := by
    rw [WInfty.extend_def]; exact (f.memLp_iteratedFDeriv n).aestronglyMeasurable
  have heq := eLpNorm_exponent_top hmeas
  filter_upwards [ae_le_eLpNormEssSup (f := iteratedFDeriv ℝ n f.extend)
    (μ := μ.restrict Ω)] with x hx
  rw [← heq] at hx; rw [wInftySeminorm_apply]
  have hne : eLpNorm (iteratedFDeriv ℝ n f.extend) ⊤ (μ.restrict Ω) ≠ ⊤ := by
    rw [WInfty.extend_def]; exact (f.memLp_iteratedFDeriv n).eLpNorm_ne_top
  exact (toReal_eNorm _).symm.trans_le (ENNReal.toReal_mono hne hx)

/-- Membership in `L^∞(μ.restrict Ω)` for all iterated derivatives of constant smooth maps. -/
theorem WInfty.memLp_top_iteratedFDeriv_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (n : ℕ) :
    MemLp (iteratedFDeriv ℝ n (SmoothMap.const (Ω := Ω) c).extend) ⊤ (μ.restrict Ω) := by
  cases n with
  | zero =>
    let C : E [×0]→L[ℝ] F := (continuousMultilinearCurryFin0 ℝ E F).symm c
    refine (memLp_top_const C).ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun x hx ↦ ?_)
    ext m; simp [C, (SmoothMap.const c).extend_apply_of_mem hx]
  | succ n =>
    refine MemLp.zero.ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun x hx ↦ ?_)
    have heq : (SmoothMap.const (Ω := Ω) c).extend =ᶠ[𝓝 x] (fun _ ↦ c) :=
      eventually_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ by
        simp [(SmoothMap.const c).extend_apply_of_mem hy]
    rw [(heq.iteratedFDeriv ℝ (n + 1)).eq_of_nhds,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]

variable [NormedCommRing A] [NormedAlgebra ℝ A]

instance WInfty.instOne : One (WInfty μ Ω A) where
  one := ⟨1, WInfty.memLp_top_iteratedFDeriv_const 1⟩

@[simp] theorem WInfty.toSmoothMap_one : (1 : WInfty μ Ω A).toSmoothMap = 1 := rfl

/-- Pointwise a.e. Leibniz bound for `iteratedFDeriv ℝ n (f.toSmoothMap * g.toSmoothMap).extend`.
-/
theorem WInfty.ae_norm_iteratedFDeriv_mul_le (f g : WInfty μ Ω A) (n : ℕ) :
    ∀ᵐ x ∂(μ.restrict Ω), ‖iteratedFDeriv ℝ n (f.toSmoothMap * g.toSmoothMap).extend x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        wInftySeminorm ℝ μ Ω A i f * wInftySeminorm ℝ μ Ω A (n - i) g := by
  have hf_ae : ∀ᵐ x ∂(μ.restrict Ω), ∀ i ∈ Finset.range (n + 1),
      ‖iteratedFDeriv ℝ i f.extend x‖ ≤ wInftySeminorm ℝ μ Ω A i f :=
    (Filter.eventually_all_finset _).mpr fun i _ ↦ ae_norm_iteratedFDeriv_le_wInftySeminorm f i
  have hg_ae : ∀ᵐ x ∂(μ.restrict Ω), ∀ i ∈ Finset.range (n + 1),
      ‖iteratedFDeriv ℝ (n - i) g.extend x‖ ≤ wInftySeminorm ℝ μ Ω A (n - i) g :=
    (Filter.eventually_all_finset _).mpr fun i _ ↦
      ae_norm_iteratedFDeriv_le_wInftySeminorm g (n - i)
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hf_ae, hg_ae] with x hx hfx hgx
  have hcongr : iteratedFDeriv ℝ n (f.toSmoothMap * g.toSmoothMap).extend x =
      iteratedFDerivWithin ℝ n (fun y ↦ f.extend y * g.extend y) Ω x := by
    rw [← iteratedFDerivWithin_of_isOpen n Ω.isOpen hx]
    exact SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn _
      (fun y ↦ by rw [f.extend_coe y, g.extend_coe y]; rfl) n hx
  rw [hcongr]
  have hle := norm_iteratedFDerivWithin_mul_le f.contDiffOn_extend g.contDiffOn_extend
    Ω.isOpen.uniqueDiffOn hx (mod_cast le_top : (n : ℕ∞ω) ≤ ↑(⊤ : ℕ∞))
  refine hle.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [iteratedFDerivWithin_of_isOpen i Ω.isOpen hx,
    iteratedFDerivWithin_of_isOpen (n - i) Ω.isOpen hx]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hfx i hi) (Nat.cast_nonneg _)) (hgx i hi)
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))

variable [SecondCountableTopology E]

instance WInfty.instMul : Mul (WInfty μ Ω A) where
  mul f g := ⟨f.toSmoothMap * g.toSmoothMap, fun n ↦
    memLp_top_of_bound ((ContinuousOn.continuousOn_iteratedFDeriv (k := n)
      (f.toSmoothMap * g.toSmoothMap).contDiffOn_extend Ω.isOpen
      (mod_cast le_top)).aestronglyMeasurable Ω.isOpen.measurableSet) _
      (WInfty.ae_norm_iteratedFDeriv_mul_le f g n)⟩

@[simp] theorem WInfty.toSmoothMap_mul (f g : WInfty μ Ω A) :
    (f * g).toSmoothMap = f.toSmoothMap * g.toSmoothMap := rfl

instance WInfty.instCommRing : CommRing (WInfty μ Ω A) where
  __ := WInfty.instAddCommGroup
  one := 1
  mul := (· * ·)
  npow := npowRec
  natCast k := ⟨(k : SmoothMap Ω A), WInfty.memLp_top_iteratedFDeriv_const (k : A)⟩
  intCast k := ⟨(k : SmoothMap Ω A), WInfty.memLp_top_iteratedFDeriv_const (k : A)⟩
  natCast_zero := WInfty.toSmoothMap_injective Nat.cast_zero
  natCast_succ k := WInfty.toSmoothMap_injective (Nat.cast_succ k)
  intCast_ofNat k := WInfty.toSmoothMap_injective (Int.cast_natCast k)
  intCast_negSucc k := WInfty.toSmoothMap_injective (Int.cast_negSucc k)
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_assoc _ _ _ := WInfty.toSmoothMap_injective (mul_assoc _ _ _)
  one_mul _ := WInfty.toSmoothMap_injective (one_mul _)
  mul_one _ := WInfty.toSmoothMap_injective (mul_one _)
  left_distrib _ _ _ := WInfty.toSmoothMap_injective (mul_add _ _ _)
  right_distrib _ _ _ := WInfty.toSmoothMap_injective (add_mul _ _ _)
  zero_mul _ := WInfty.toSmoothMap_injective (zero_mul _)
  mul_zero _ := WInfty.toSmoothMap_injective (mul_zero _)
  mul_comm _ _ := WInfty.toSmoothMap_injective (mul_comm _ _)

instance WInfty.instAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    Algebra 𝕜 (WInfty μ Ω A) :=
  Algebra.ofModule (fun c f g ↦ WInfty.toSmoothMap_injective (by
      ext x; exact smul_mul_assoc c (f x) (g x)))
    (fun c f g ↦ WInfty.toSmoothMap_injective (by
      ext x; exact mul_smul_comm c (f x) (g x)))

example : (WInfty.instCommRing (μ := μ) (Ω := Ω) (A := A)).toAddCommGroup =
    WInfty.instAddCommGroup := rfl

example {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 A]
    [SMulCommClass ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    @Algebra.toModule 𝕜 (WInfty μ Ω A) _ _ WInfty.instAlgebra = WInfty.instModule := rfl

/-- Bounded multiplication for `wInftySeminormFamily 𝕜 μ Ω A` via the Leibniz rule on `Ω`. -/
instance instHasBoundedMulWInftySeminormFamily (𝕜 : Type*) [NormedField 𝕜]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] :
    HasBoundedMul (wInftySeminormFamily 𝕜 μ Ω A) where
  mul_bound n := by
    let s : Finset ℕ := Finset.range (n + 1)
    let C : ℝ := ∑ i ∈ s, (n.choose i : ℝ)
    refine ⟨s, C, Finset.sum_nonneg (fun _ _ ↦ Nat.cast_nonneg _), fun f g ↦ ?_⟩
    rw [wInftySeminormFamily_apply, wInftySeminorm_apply]
    have hcont : ContinuousOn (iteratedFDeriv ℝ n (f * g).extend) Ω :=
      ContinuousOn.continuousOn_iteratedFDeriv (k := n) (f * g).contDiffOn_extend Ω.isOpen
        (mod_cast le_top)
    have hae : ∀ᵐ x ∂(μ.restrict Ω), ‖iteratedFDeriv ℝ n (f * g).extend x‖ ≤
        C * (s.sup (wInftySeminormFamily 𝕜 μ Ω A) f) *
          (s.sup (wInftySeminormFamily 𝕜 μ Ω A) g) := by
      filter_upwards [WInfty.ae_norm_iteratedFDeriv_mul_le f g n] with x hx
      refine hx.trans ?_
      calc ∑ i ∈ s, (n.choose i : ℝ) * wInftySeminorm ℝ μ Ω A i f *
              wInftySeminorm ℝ μ Ω A (n - i) g
          ≤ ∑ i ∈ s, (n.choose i : ℝ) * (s.sup (wInftySeminormFamily 𝕜 μ Ω A) f) *
              (s.sup (wInftySeminormFamily 𝕜 μ Ω A) g) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hni : n - i ∈ s := Finset.mem_range.mpr (by
              have := Finset.mem_range.mp hi; omega)
            have hf_le : wInftySeminorm ℝ μ Ω A i f ≤ s.sup (wInftySeminormFamily 𝕜 μ Ω A) f :=
              Seminorm.le_def.mp (Finset.le_sup (f := wInftySeminormFamily 𝕜 μ Ω A) hi) f
            have hg_le : wInftySeminorm ℝ μ Ω A (n - i) g ≤
                s.sup (wInftySeminormFamily 𝕜 μ Ω A) g :=
              Seminorm.le_def.mp (Finset.le_sup (f := wInftySeminormFamily 𝕜 μ Ω A) hni) g
            exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le (Nat.cast_nonneg _))
              hg_le (apply_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
        _ = C * (s.sup (wInftySeminormFamily 𝕜 μ Ω A) f) *
              (s.sup (wInftySeminormFamily 𝕜 μ Ω A) g) := by simp_rw [← Finset.sum_mul, C]
    have hbd := eLpNorm_le_of_ae_bound (p := ⊤)
      (hcont.aestronglyMeasurable Ω.isOpen.measurableSet) hae
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hbd
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbd

end WInftyAlgebra

section GInftyDef

/-- The `L^∞`-based Colombeau generalized space `G_∞(Ω; F) = Generalized (wInftySeminormFamily)`.
-/
abbrev GInfty (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) (Ω : Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : Type _ :=
  Generalized (wInftySeminormFamily 𝕜 μ Ω F)

/-- Commutative ring structure on `Colombeau.GInfty 𝕜 μ Ω A`. -/
instance instCommRingGInfty (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) (Ω : Opens E) (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] :
    CommRing (GInfty 𝕜 μ Ω A) :=
  instCommRingGeneralized (wInftySeminormFamily 𝕜 μ Ω A)

/-- `𝕜`-algebra structure on `Colombeau.GInfty 𝕜 μ Ω A`. -/
instance instAlgebraGInfty (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (μ : Measure E) (Ω : Opens E) (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] :
    Algebra 𝕜 (GInfty 𝕜 μ Ω A) :=
  instAlgebraGeneralized (wInftySeminormFamily 𝕜 μ Ω A)

end GInftyDef

section GInftySpecial

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- The forgetful `𝕜`-linear map `W^{∞,∞}(Ω; F) →ₗ[𝕜] C^∞(Ω; F)`. -/
def WInfty.toSmoothMapLM (𝕜 : Type*) [NormedField 𝕜] (μ : Measure E) (Ω : Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] :
    WInfty μ Ω F →ₗ[𝕜] SmoothMap Ω F where
  toFun := WInfty.toSmoothMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

@[simp]
theorem WInfty.toSmoothMapLM_apply (f : WInfty μ Ω F) :
    WInfty.toSmoothMapLM 𝕜 μ Ω F f = f.toSmoothMap := by
  unfold WInfty.toSmoothMapLM; rfl

/-- On an open set `Ω` with `[IsOpenPosMeasure μ]`, the pointwise norm of every derivative of
`f : WInfty μ Ω F` is bounded everywhere on `Ω` by its `L^∞` seminorm. -/
theorem WInfty.norm_iteratedFDeriv_le_seminorm [μ.IsOpenPosMeasure] (f : WInfty μ Ω F)
    (n : ℕ) {x : E} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ n f.extend x‖ ≤ wInftySeminorm ℝ μ Ω F n f := by
  by_contra! hlt
  have hcont : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ n f.extend y‖) Ω :=
    (ContinuousOn.continuousOn_iteratedFDeriv (k := n) f.contDiffOn_extend Ω.isOpen
      (mod_cast le_top)).norm
  let U : Set E :=
    Ω ∩ (fun y ↦ ‖iteratedFDeriv ℝ n f.extend y‖) ⁻¹' Ioi (wInftySeminorm ℝ μ Ω F n f)
  have hU_pos : 0 < μ U := (hcont.isOpen_inter_preimage Ω.isOpen isOpen_Ioi).measure_pos μ
    ⟨x, hx, hlt⟩
  have hU_zero : (μ.restrict Ω) U = 0 :=
    measure_mono_null (fun _ hy ↦ not_le.mpr hy.2)
      (ae_iff.mp (ae_norm_iteratedFDeriv_le_wInftySeminorm f n))
  exact hU_pos.ne' (by rwa [Measure.restrict_apply
    (hcont.isOpen_inter_preimage Ω.isOpen isOpen_Ioi).measurableSet,
    inter_eq_self_of_subset_left inter_subset_left] at hU_zero)

/-- `WInfty.toSmoothMapLM` is seminorm-bounded from `wInftySeminormFamily` to
`SmoothMap.seminormFamily` whenever `μ` is open-positive. -/
theorem WInfty.toSmoothMap_isBounded [μ.IsOpenPosMeasure] :
    Seminorm.IsBounded (wInftySeminormFamily 𝕜 μ Ω F) (SmoothMap.seminormFamily 𝕜 Ω F)
      (WInfty.toSmoothMapLM 𝕜 μ Ω F) := by
  rintro ⟨K, n⟩
  refine ⟨{n}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
  rw [Seminorm.comp_apply, SmoothMap.seminormFamily_apply, Finset.sup_singleton, one_smul,
    WInfty.toSmoothMapLM_apply]
  exact SmoothMap.seminorm_le_bound 𝕜 K n f.toSmoothMap (apply_nonneg _ _) fun x _ ↦ by
    rw [SmoothMap.iteratedFDerivWithin_extend_eq_iteratedFDeriv f.toSmoothMap n x.2,
      ← f.extend_def]
    exact f.norm_iteratedFDeriv_le_seminorm n x.2

/-- Moderateness transfers from `wInftySeminormFamily` to `SmoothMap.seminormFamily`. -/
theorem WInfty.isModerate_toSmoothMap [μ.IsOpenPosMeasure] {u : ℝ → WInfty μ Ω F}
    (hu : IsModerate (wInftySeminormFamily 𝕜 μ Ω F) u) :
    IsModerate (SmoothMap.seminormFamily 𝕜 Ω F) (fun ε ↦ (u ε).toSmoothMap) := by
  simpa only [WInfty.toSmoothMapLM_apply] using
    hu.comp_linearMap (WInfty.toSmoothMapLM 𝕜 μ Ω F) (WInfty.toSmoothMap_isBounded 𝕜)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

private lemma eLpNorm_ofContDiffOn_le [SecondCountableTopology E] (μ : Measure E) (Ω : Opens E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : E → F) (hv : ContDiffOn ℝ ∞ v Ω)
    {n : ℕ} {M : ℝ} (hbd : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ n v x‖ ≤ M) :
    eLpNorm (iteratedFDeriv ℝ n (SmoothMap.ofContDiffOn v hv).extend) ⊤ (μ.restrict Ω) ≤
      ENNReal.ofReal M := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ n (SmoothMap.ofContDiffOn v hv).extend) Ω :=
    ContinuousOn.continuousOn_iteratedFDeriv (k := n)
      (SmoothMap.ofContDiffOn v hv).contDiffOn_extend Ω.isOpen (mod_cast le_top)
  have hae : ∀ᵐ x ∂(μ.restrict Ω),
      ‖iteratedFDeriv ℝ n (SmoothMap.ofContDiffOn v hv).extend x‖ ≤ M := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have heq : iteratedFDeriv ℝ n (SmoothMap.ofContDiffOn v hv).extend x =
        iteratedFDeriv ℝ n v x := by
      rw [← iteratedFDerivWithin_of_isOpen n Ω.isOpen hx,
        SmoothMap.iteratedFDerivWithin_extend_eq_of_eqOn _ (fun _ ↦ rfl) n hx,
        iteratedFDerivWithin_of_isOpen n Ω.isOpen hx]
    rw [heq]; exact hbd x hx
  simpa using eLpNorm_le_of_ae_bound (p := ⊤)
    (hcont.aestronglyMeasurable Ω.isOpen.measurableSet) hae

variable (𝕜 : Type*) [NormedField 𝕜]

/-- Canonical `𝕜`-linear forgetful map `G_∞(Ω; F) →ₗ[𝕜] SpecialColombeau 𝕜 Ω F`. -/
def GInfty.toSpecialColombeau (μ : Measure E) [μ.IsOpenPosMeasure] (Ω : Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] :
    GInfty 𝕜 μ Ω F →ₗ[𝕜] SpecialColombeau 𝕜 Ω F :=
  liftLinear (WInfty.toSmoothMapLM 𝕜 μ Ω F) (WInfty.toSmoothMap_isBounded 𝕜)

@[simp]
theorem GInfty.toSpecialColombeau_mk {μ : Measure E} [μ.IsOpenPosMeasure] {Ω : Opens E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] {u : ℝ → WInfty μ Ω F}
    (hu : IsModerate (wInftySeminormFamily 𝕜 μ Ω F) u) :
    GInfty.toSpecialColombeau 𝕜 μ Ω F (mk u hu) =
      mk (fun ε ↦ (u ε).toSmoothMap) (WInfty.isModerate_toSmoothMap 𝕜 hu) := by
  dsimp only [GInfty.toSpecialColombeau]; rw [liftLinear_mk]; congr 1

@[simp]
theorem GInfty.toSpecialColombeau_const {μ : Measure E} [μ.IsOpenPosMeasure] {Ω : Opens E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (f : WInfty μ Ω F) :
    GInfty.toSpecialColombeau 𝕜 μ Ω F (const _ f) = const _ f.toSmoothMap :=
  liftLinear_const (WInfty.toSmoothMapLM 𝕜 μ Ω F) (WInfty.toSmoothMap_isBounded 𝕜) f

/-- Ring homomorphism `G_∞(Ω; A) →+* SpecialColombeau 𝕜 Ω A` for any normed commutative
`ℝ`-algebra `A`. -/
def GInfty.toSpecialColombeauRingHom [SecondCountableTopology E] (μ : Measure E)
    [μ.IsOpenPosMeasure] (Ω : Opens E) (A : Type*) [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedSpace 𝕜 A] [SMulCommClass ℝ 𝕜 A] :
    GInfty 𝕜 μ Ω A →+* SpecialColombeau 𝕜 Ω A where
  toFun := GInfty.toSpecialColombeau 𝕜 μ Ω A
  map_one' := by
    rw [← const_one (p := wInftySeminormFamily 𝕜 μ Ω A), GInfty.toSpecialColombeau_const,
      WInfty.toSmoothMap_one, const_one]
  map_mul' x y := by
    obtain ⟨u, hu, rfl⟩ := exists_rep x
    obtain ⟨v, hv, rfl⟩ := exists_rep y
    rw [← mk_mul, GInfty.toSpecialColombeau_mk, GInfty.toSpecialColombeau_mk,
      GInfty.toSpecialColombeau_mk, ← mk_mul]; congr 1
  map_zero' := (GInfty.toSpecialColombeau 𝕜 μ Ω A).map_zero
  map_add' := (GInfty.toSpecialColombeau 𝕜 μ Ω A).map_add

/-- `𝕜`-algebra homomorphism `G_∞(Ω; 𝕜) →ₐ[𝕜] SpecialColombeau 𝕜 Ω 𝕜`. -/
def GInfty.toSpecialColombeauAlgHom [NormedAlgebra ℝ 𝕜] [SecondCountableTopology E]
    (μ : Measure E) [μ.IsOpenPosMeasure] (Ω : Opens E) :
    GInfty 𝕜 μ Ω 𝕜 →ₐ[𝕜] SpecialColombeau 𝕜 Ω 𝕜 where
  toRingHom := GInfty.toSpecialColombeauRingHom 𝕜 μ Ω 𝕜
  commutes' c := by
    change GInfty.toSpecialColombeau 𝕜 μ Ω 𝕜 (algebraMap 𝕜 (GInfty 𝕜 μ Ω 𝕜) c) = _
    rw [algebraMap_eq_const, GInfty.toSpecialColombeau_const, algebraMap_specialColombeau_const]
    congr 1; ext x; simp

/-- Construct an element of `G_∞(Ω; F)` from any smooth spatial net `u : ℝ → E → F` whose
iterated derivatives satisfy uniform `O(ε^{-N})` bounds on `Ω` for `ε ∈ (0, 1]`. -/
def GInfty.ofBoundedSmoothNet [SecondCountableTopology E] (μ : Measure E) (Ω : Opens E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (u : ℝ → E → F)
    (hu_cd : ∀ ε ∈ Ioc (0 : ℝ) 1, ContDiffOn ℝ ∞ (u ε) Ω)
    (hu_bd : ∀ n : ℕ, ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ n (u ε) x‖ ≤ C * ε ^ (-(N : ℤ))) :
    GInfty 𝕜 μ Ω F :=
  let net : ℝ → WInfty μ Ω F := fun ε ↦
    if hε : ε ∈ Ioc (0 : ℝ) 1 then
      ⟨SmoothMap.ofContDiffOn (u ε) (hu_cd ε hε), fun n ↦ by
        obtain ⟨N, C, _, hbd⟩ := hu_bd n
        exact (eLpNorm_ofContDiffOn_le μ Ω (u ε) (hu_cd ε hε) (hbd ε hε)).trans_lt
          ENNReal.ofReal_lt_top⟩
    else 0
  have hmod : IsModerate (wInftySeminormFamily 𝕜 μ Ω F) net := by
    rw [isModerate_iff]; intro n
    obtain ⟨N, C, hC, hbd⟩ := hu_bd n
    refine ⟨N, C, hC, 1, ⟨zero_lt_one, le_rfl⟩, fun ε hε ↦ ?_⟩
    rw [wInftySeminormFamily_apply, wInftySeminorm_apply, WInfty.extend_def]
    have hnet : (net ε).toSmoothMap = SmoothMap.ofContDiffOn (u ε) (hu_cd ε hε) := by
      dsimp only [net]; rw [dite_eq_left hε]
    rw [hnet]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (zpow_nonneg hε.1.le _))
      (eLpNorm_ofContDiffOn_le μ Ω (u ε) (hu_cd ε hε) (hbd ε hε))
  mk net hmod

/-- Representative evaluation of `GInfty.ofBoundedSmoothNet` inside `Ω` for `ε ∈ (0, 1]`. -/
theorem GInfty.ofBoundedSmoothNet_spec [SecondCountableTopology E] (μ : Measure E) (Ω : Opens E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (u : ℝ → E → F)
    (hu_cd : ∀ ε ∈ Ioc (0 : ℝ) 1, ContDiffOn ℝ ∞ (u ε) Ω)
    (hu_bd : ∀ n : ℕ, ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ n (u ε) x‖ ≤ C * ε ^ (-(N : ℤ))) :
    ∃ (u₀ : ℝ → WInfty μ Ω F) (hu₀ : IsModerate (wInftySeminormFamily 𝕜 μ Ω F) u₀),
      GInfty.ofBoundedSmoothNet 𝕜 μ Ω u hu_cd hu_bd = mk u₀ hu₀ ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : Ω, u₀ ε x = u ε x.1 := by
  refine ⟨_, _, rfl, fun ε hε x ↦ ?_⟩
  change (if h : ε ∈ Ioc (0 : ℝ) 1 then _ else (0 : WInfty μ Ω F)) x = u ε x.1
  rw [dite_eq_left hε]; rfl

end

section

variable (𝕜 : Type*) [NormedField 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- Specialization of `GInfty.ofBoundedSmoothNet` to `Ω = (⊤ : Opens ℝ)` using `iteratedDeriv`.
-/
def GInfty.ofBoundedSmoothNetReal (μ : Measure ℝ) (u : ℝ → ℝ → F)
    (hu_cd : ∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (u ε))
    (hu_bd : ∀ n : ℕ, ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ‖iteratedDeriv n (u ε) r‖ ≤ C * ε ^ (-(N : ℤ))) :
    GInfty 𝕜 μ (⊤ : Opens ℝ) F :=
  GInfty.ofBoundedSmoothNet 𝕜 μ (⊤ : Opens ℝ) u
    (fun ε hε ↦ (hu_cd ε hε).contDiffOn)
    (fun n ↦ by
      obtain ⟨N, C, hC, hbd⟩ := hu_bd n
      exact ⟨N, C, hC, fun ε hε x _ ↦ by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hbd ε hε x⟩)

/-- Representative evaluation of `GInfty.ofBoundedSmoothNetReal` on `ℝ` for `ε ∈ (0, 1]`. -/
theorem GInfty.ofBoundedSmoothNetReal_spec (μ : Measure ℝ) (u : ℝ → ℝ → F)
    (hu_cd : ∀ ε ∈ Ioc (0 : ℝ) 1, ContDiff ℝ ∞ (u ε))
    (hu_bd : ∀ n : ℕ, ∃ (N : ℕ) (C : ℝ), 0 < C ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ r : ℝ,
      ‖iteratedDeriv n (u ε) r‖ ≤ C * ε ^ (-(N : ℤ))) :
    ∃ (u₀ : ℝ → WInfty μ (⊤ : Opens ℝ) F)
      (hu₀ : IsModerate (wInftySeminormFamily 𝕜 μ (⊤ : Opens ℝ) F) u₀),
      GInfty.ofBoundedSmoothNetReal 𝕜 μ u hu_cd hu_bd = mk u₀ hu₀ ∧
        ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ x : (⊤ : Opens ℝ), u₀ ε x = u ε x.1 :=
  GInfty.ofBoundedSmoothNet_spec 𝕜 μ (⊤ : Opens ℝ) u _ _

end

end GInftySpecial

end WInfty

/-! ### Hilbert Sobolev Spaces `H^∞(Ω; F)` and `G_2(Ω; F)` -/

section HInfty

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  (μ : Measure E) (Ω : Opens E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The space `H^∞(Ω; F)` of smooth maps on `Ω` whose iterated Fréchet derivatives of all orders
are square-integrable on `Ω` with respect to `μ`. -/
structure HInfty where
  /-- The underlying smooth map on `Ω`. -/
  toSmoothMap : SmoothMap Ω F
  /-- Every iterated Fréchet derivative of the zero-extension lies in `L^2(μ.restrict Ω)`. -/
  memLp_iteratedFDeriv :
    ∀ n : ℕ, MemLp (iteratedFDeriv ℝ n toSmoothMap.extend) 2 (μ.restrict Ω)

end Defs

namespace HInfty

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `FunLike` instance viewing `f : HInfty μ Ω F` as a function `Ω → F`. -/
instance instFunLike : FunLike (HInfty μ Ω F) Ω F where
  coe f := f.toSmoothMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : HInfty μ Ω F} (h : ∀ x : Ω, f x = g x) : f = g := DFunLike.ext f g h

theorem toSmoothMap_injective :
    Function.Injective (HInfty.toSmoothMap (μ := μ) (Ω := Ω) (F := F)) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun u : SmoothMap Ω F ↦ u x) h

@[simp] theorem toSmoothMap_apply (f : HInfty μ Ω F) (x : Ω) : f.toSmoothMap x = f x := rfl

/-- Canonical zero-extension of `f : HInfty μ Ω F` to `E`. -/
def extend (f : HInfty μ Ω F) : E → F := f.toSmoothMap.extend

theorem extend_def (f : HInfty μ Ω F) : f.extend = f.toSmoothMap.extend := by unfold extend; rfl

@[simp, grind =]
theorem extend_apply_of_mem (f : HInfty μ Ω F) {x : E} (hx : x ∈ Ω) :
    f.extend x = f ⟨x, hx⟩ := by rw [extend_def, f.toSmoothMap.extend_apply_of_mem hx]; rfl

theorem extend_coe (f : HInfty μ Ω F) (x : Ω) : f.extend x.1 = f x := by
  rw [extend_def, f.toSmoothMap.extend_coe x]; rfl

@[simp, grind =]
theorem extend_apply_of_notMem (f : HInfty μ Ω F) {x : E} (hx : x ∉ Ω) : f.extend x = 0 := by
  rw [extend_def, f.toSmoothMap.extend_apply_of_notMem hx]

theorem contDiffOn_extend (f : HInfty μ Ω F) : ContDiffOn ℝ ∞ f.extend Ω := by
  rw [extend_def]; exact f.toSmoothMap.contDiffOn_extend

theorem contDiffAt_extend (f : HInfty μ Ω F) {x : E} (hx : x ∈ Ω) :
    ContDiffAt ℝ ∞ f.extend x := by
  rw [extend_def]; exact f.toSmoothMap.contDiffAt_extend hx

instance instZero : Zero (HInfty μ Ω F) where
  zero := ⟨0, fun _ ↦ by rw [SmoothMap.extend_zero, iteratedFDeriv_zero]; exact MemLp.zero⟩

instance instInhabited : Inhabited (HInfty μ Ω F) := ⟨0⟩

instance instNeg : Neg (HInfty μ Ω F) where
  neg f := ⟨-f.toSmoothMap, fun n ↦ (f.memLp_iteratedFDeriv n).neg.ae_eq
    (ae_of_all _ fun _ ↦ by rw [SmoothMap.extend_neg]; exact iteratedFDeriv_neg_apply.symm)⟩

@[simp] theorem toSmoothMap_zero : (0 : HInfty μ Ω F).toSmoothMap = 0 := rfl

@[simp] theorem toSmoothMap_neg (f : HInfty μ Ω F) : (-f).toSmoothMap = -f.toSmoothMap := rfl

theorem extend_zero : (0 : HInfty μ Ω F).extend = 0 := by
  rw [extend_def, toSmoothMap_zero, SmoothMap.extend_zero]

theorem extend_neg (f : HInfty μ Ω F) : (-f).extend = -f.extend := by
  rw [extend_def, extend_def, toSmoothMap_neg, SmoothMap.extend_neg]

end Basic

section AddCommGroup

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]

instance instAdd : Add (HInfty μ Ω F) where
  add f g := ⟨f.toSmoothMap + g.toSmoothMap, fun n ↦
    ((f.memLp_iteratedFDeriv n).add (g.memLp_iteratedFDeriv n)).ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
        rw [SmoothMap.extend_add]
        exact (iteratedFDeriv_add_apply ((f.toSmoothMap.contDiffAt_extend hx).of_le
          (mod_cast le_top))
          ((g.toSmoothMap.contDiffAt_extend hx).of_le (mod_cast le_top))).symm)⟩

instance instSub : Sub (HInfty μ Ω F) where
  sub f g := ⟨f.toSmoothMap - g.toSmoothMap, fun n ↦
    ((f.memLp_iteratedFDeriv n).sub (g.memLp_iteratedFDeriv n)).ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
        rw [SmoothMap.extend_sub]
        exact (iteratedFDeriv_sub_apply ((f.toSmoothMap.contDiffAt_extend hx).of_le
          (mod_cast le_top))
          ((g.toSmoothMap.contDiffAt_extend hx).of_le (mod_cast le_top))).symm)⟩

instance instAddCommGroup : AddCommGroup (HInfty μ Ω F) where
  add := (· + ·)
  zero := 0
  neg := (-·)
  sub := (· - ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc f g h := toSmoothMap_injective (add_assoc f.toSmoothMap g.toSmoothMap h.toSmoothMap)
  zero_add f := toSmoothMap_injective (zero_add f.toSmoothMap)
  add_zero f := toSmoothMap_injective (add_zero f.toSmoothMap)
  neg_add_cancel f := toSmoothMap_injective (neg_add_cancel f.toSmoothMap)
  add_comm f g := toSmoothMap_injective (add_comm f.toSmoothMap g.toSmoothMap)
  sub_eq_add_neg f g := toSmoothMap_injective (sub_eq_add_neg f.toSmoothMap g.toSmoothMap)

@[simp] theorem toSmoothMap_add (f g : HInfty μ Ω F) :
    (f + g).toSmoothMap = f.toSmoothMap + g.toSmoothMap := rfl

@[simp] theorem toSmoothMap_sub (f g : HInfty μ Ω F) :
    (f - g).toSmoothMap = f.toSmoothMap - g.toSmoothMap := rfl

theorem extend_add (f g : HInfty μ Ω F) : (f + g).extend = f.extend + g.extend := by
  rw [extend_def, extend_def, extend_def, toSmoothMap_add, SmoothMap.extend_add]

theorem extend_sub (f g : HInfty μ Ω F) : (f - g).extend = f.extend - g.extend := by
  rw [extend_def, extend_def, extend_def, toSmoothMap_sub, SmoothMap.extend_sub]

end AddCommGroup

section Module

variable {E F 𝕜 𝕜' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

instance instSMul : SMul 𝕜 (HInfty μ Ω F) where
  smul c f := ⟨c • f.toSmoothMap, fun n ↦
    ((f.memLp_iteratedFDeriv n).const_smul c).ae_eq
      ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr <| ae_of_all _ fun _ hx ↦ by
        rw [SmoothMap.extend_smul]
        exact (iteratedFDeriv_const_smul_apply
          ((f.toSmoothMap.contDiffAt_extend hx).of_le (mod_cast le_top))).symm)⟩

instance instModule : Module 𝕜 (HInfty μ Ω F) where
  smul := (· • ·)
  one_smul f := toSmoothMap_injective (one_smul 𝕜 f.toSmoothMap)
  mul_smul c d f := toSmoothMap_injective (mul_smul c d f.toSmoothMap)
  smul_zero c := toSmoothMap_injective (smul_zero c)
  smul_add c f g := toSmoothMap_injective (smul_add c f.toSmoothMap g.toSmoothMap)
  add_smul c d f := toSmoothMap_injective (add_smul c d f.toSmoothMap)
  zero_smul f := toSmoothMap_injective (zero_smul 𝕜 f.toSmoothMap)

@[simp] theorem toSmoothMap_smul (c : 𝕜) (f : HInfty μ Ω F) :
    (c • f).toSmoothMap = c • f.toSmoothMap := rfl

theorem extend_smul (c : 𝕜) (f : HInfty μ Ω F) : (c • f).extend = c • f.extend := by
  rw [extend_def, extend_def, toSmoothMap_smul, SmoothMap.extend_smul]

instance instIsScalarTower [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] : IsScalarTower 𝕜 𝕜' (HInfty μ Ω F) where
  smul_assoc c d f := toSmoothMap_injective (smul_assoc c d f.toSmoothMap)

instance instSMulCommClass [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    [SMulCommClass 𝕜 𝕜' F] : SMulCommClass 𝕜 𝕜' (HInfty μ Ω F) where
  smul_comm c d f := toSmoothMap_injective (smul_comm c d f.toSmoothMap)

end Module

end HInfty

section HInftySeminorms

variable (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) (Ω : Opens E)
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- The `n`-th `L^2` derivative seminorm `‖D^n f‖_{L^2(Ω)}` on `HInfty μ Ω F`. -/
def hInftySeminorm (n : ℕ) : Seminorm 𝕜 (HInfty μ Ω F) :=
  Seminorm.ofSMulLE
    (fun f ↦ (eLpNorm (iteratedFDeriv ℝ n f.extend) 2 (μ.restrict Ω)).toReal)
    (by rw [HInfty.extend_zero, iteratedFDeriv_zero]; simp)
    (fun f g ↦ eLpNorm_iteratedFDeriv_add_le (by norm_num) n f.toSmoothMap g.toSmoothMap
      (f.memLp_iteratedFDeriv n) (g.memLp_iteratedFDeriv n))
    (fun c f ↦ (eLpNorm_iteratedFDeriv_smul 2 n c f.toSmoothMap).le)

@[simp, grind =]
theorem hInftySeminorm_apply (n : ℕ) (f : HInfty μ Ω F) :
    hInftySeminorm 𝕜 μ Ω F n f =
      (eLpNorm (iteratedFDeriv ℝ n f.extend) 2 (μ.restrict Ω)).toReal := by
  unfold hInftySeminorm; rfl

/-- The Sobolev `H^k(Ω)` seminorm `sup_{n ≤ k} ‖D^n f‖_{L^2(Ω)}` on `HInfty μ Ω F`. -/
def hInftySobolevSeminorm (k : ℕ) : Seminorm 𝕜 (HInfty μ Ω F) :=
  (Finset.range (k + 1)).sup (hInftySeminorm 𝕜 μ Ω F)

theorem hInftySobolevSeminorm_def (k : ℕ) :
    hInftySobolevSeminorm 𝕜 μ Ω F k =
      (Finset.range (k + 1)).sup (hInftySeminorm 𝕜 μ Ω F) := by
  unfold hInftySobolevSeminorm; rfl

theorem hInftySeminorm_le_hInftySobolevSeminorm {n k : ℕ} (hnk : n ≤ k) (f : HInfty μ Ω F) :
    hInftySeminorm 𝕜 μ Ω F n f ≤ hInftySobolevSeminorm 𝕜 μ Ω F k f :=
  Seminorm.le_def.mp
    (Finset.le_sup (f := hInftySeminorm 𝕜 μ Ω F) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))) f

/-- The defining family of `L^2` derivative seminorms on `HInfty μ Ω F`. -/
def hInftySeminormFamily : SeminormFamily 𝕜 (HInfty μ Ω F) ℕ := hInftySeminorm 𝕜 μ Ω F

@[simp, grind =]
theorem hInftySeminormFamily_apply (n : ℕ) :
    hInftySeminormFamily 𝕜 μ Ω F n = hInftySeminorm 𝕜 μ Ω F n := by
  unfold hInftySeminormFamily; rfl

end HInftySeminorms

section GTwoDef

/-- The `L^2`-based Colombeau space `G_2(Ω; F) = Generalized (hInftySeminormFamily)`. -/
abbrev GTwo (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) (Ω : Opens E)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] : Type _ :=
  Generalized (hInftySeminormFamily 𝕜 μ Ω F)

end GTwoDef

section WkpBridge

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)

private lemma exists_wkp_of_hInfty (k : ℕ) (f : HInfty μ Ω ℝ) :
    ∃ u : TauCeti.Wkp μ Ω 2 k, (TauCeti.Wkp.value k u : E → ℝ) =ᵐ[μ.restrict Ω] f.extend := by
  rw [HInfty.extend_def]
  exact TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn k
    (f.toSmoothMap.contDiffOn_extend.of_le (mod_cast le_top)) fun i _ ↦ f.memLp_iteratedFDeriv i

/-- Canonical `ℝ`-linear embedding `H^∞(Ω; ℝ) →ₗ[ℝ] TauCeti.Wkp μ Ω 2 k` into any finite-order
Sobolev space `W^{k,2}(Ω)`. -/
def HInfty.toWkp (k : ℕ) : HInfty μ Ω ℝ →ₗ[ℝ] TauCeti.Wkp μ Ω 2 k where
  toFun f := (exists_wkp_of_hInfty μ Ω k f).choose
  map_add' f g := by
    apply TauCeti.Wkp.ext k; apply Lp.ext; rw [TauCeti.Wkp.value_add]
    filter_upwards [(exists_wkp_of_hInfty μ Ω k (f + g)).choose_spec,
      (exists_wkp_of_hInfty μ Ω k f).choose_spec, (exists_wkp_of_hInfty μ Ω k g).choose_spec,
      Lp.coeFn_add (TauCeti.Wkp.value k (exists_wkp_of_hInfty μ Ω k f).choose)
        (TauCeti.Wkp.value k (exists_wkp_of_hInfty μ Ω k g).choose)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, HInfty.extend_add, Pi.add_apply]
  map_smul' c f := by
    apply TauCeti.Wkp.ext k; apply Lp.ext; rw [TauCeti.Wkp.value_smul, RingHom.id_apply]
    filter_upwards [(exists_wkp_of_hInfty μ Ω k (c • f)).choose_spec,
      (exists_wkp_of_hInfty μ Ω k f).choose_spec,
      Lp.coeFn_smul c (TauCeti.Wkp.value k (exists_wkp_of_hInfty μ Ω k f).choose)] with x h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2, HInfty.extend_smul, Pi.smul_apply]

/-- The Sobolev representative `HInfty.toWkp μ Ω k f` agrees a.e. on `Ω` with `f.extend`. -/
theorem HInfty.value_toWkp_ae_eq {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (k : ℕ) (f : HInfty μ Ω ℝ) :
    (TauCeti.Wkp.value k (HInfty.toWkp μ Ω k f) : E → ℝ) =ᵐ[μ.restrict Ω] f.extend :=
  (exists_wkp_of_hInfty μ Ω k f).choose_spec

/-- The `W^{k,2}(Ω)` norm of `HInfty.toWkp μ Ω k f` is bounded by the sum of the first `k + 1`
`H^∞` derivative seminorms of `f`. -/
theorem HInfty.norm_toWkp_le {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
    (k : ℕ) (f : HInfty μ Ω ℝ) :
    ‖HInfty.toWkp μ Ω k f‖ ≤ ∑ i ∈ Finset.range (k + 1), hInftySeminorm ℝ μ Ω ℝ i f :=
  TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k (HInfty.toWkp μ Ω k f)
    (f.contDiffOn_extend.of_le (mod_cast le_top)) (HInfty.value_toWkp_ae_eq k f)

end WkpBridge

end HInfty

/-! ### Boundary `C^∞(\overline{Ω_T})` Extensions and Sobolev Embeddings -/

section BoundaryAndSobolevEmbedding

section StripBoundary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every derivative `iteratedFDeriv ℝ n h.extend` of `h : WInfty μ (openStrip E T) F` is
Lipschitz on the open strip `E × (0, T)` with constant `‖D^{n+1} h‖_{L^∞(Ω_T)}`. -/
theorem WInfty.lipschitzOn_iteratedFDeriv_openStrip {T : ℝ} {μ : Measure (E × ℝ)}
    [μ.IsOpenPosMeasure] (h : WInfty μ (openStrip E T) F) (n : ℕ) :
    LipschitzOnWith ⟨wInftySeminorm ℝ μ (openStrip E T) F (n + 1) h, apply_nonneg _ _⟩
      (iteratedFDeriv ℝ n h.extend) (openStrip E T : Set (E × ℝ)) := by
  refine (convex_openStrip E T).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun p hp ↦ ((h.contDiffAt_extend hp).iteratedFDeriv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero)
    (fun p hp ↦ ?_)
  refine NNReal.coe_le_coe.mp ?_
  change ‖fderiv ℝ (iteratedFDeriv ℝ n h.extend) p‖ ≤
    wInftySeminorm ℝ μ (openStrip E T) F (n + 1) h
  rw [norm_fderiv_iteratedFDeriv]
  exact h.norm_iteratedFDeriv_le_seminorm (n + 1) hp

/-- Every derivative `iteratedFDeriv ℝ n h.extend` of `h : WInfty μ (openStrip E T) F` extends
uniquely to a continuous (in fact Lipschitz) map on the closed strip `E × [0, T]` agreeing with
`iteratedFDeriv ℝ n h.extend` on `E × (0, T)`. -/
theorem WInfty.exists_continuousOn_closure_iteratedFDeriv_openStrip [CompleteSpace F]
    {T : ℝ} (hT : 0 < T) {μ : Measure (E × ℝ)} [μ.IsOpenPosMeasure]
    (h : WInfty μ (openStrip E T) F) (n : ℕ) :
    ∃ g : E × ℝ → ((E × ℝ) [×n]→L[ℝ] F),
      ContinuousOn g (Set.univ ×ˢ Set.Icc 0 T) ∧
      LipschitzOnWith ⟨wInftySeminorm ℝ μ (openStrip E T) F (n + 1) h, apply_nonneg _ _⟩
        g (Set.univ ×ˢ Set.Icc 0 T) ∧
      EqOn g (iteratedFDeriv ℝ n h.extend) (openStrip E T : Set (E × ℝ)) ∧
      ∀ g' : E × ℝ → ((E × ℝ) [×n]→L[ℝ] F),
        ContinuousOn g' (Set.univ ×ˢ Set.Icc 0 T) →
        EqOn g' (iteratedFDeriv ℝ n h.extend) (openStrip E T : Set (E × ℝ)) →
        EqOn g' g (Set.univ ×ˢ Set.Icc 0 T) := by
  classical
  let s : Set (E × ℝ) := (openStrip E T : Set (E × ℝ))
  let cl : Set (E × ℝ) := closure s
  have hcl : cl = Set.univ ×ˢ Set.Icc 0 T := closure_openStrip E hT
  have hlip := h.lipschitzOn_iteratedFDeriv_openStrip n
  let e : s → cl := fun p ↦ ⟨p.1, subset_closure p.2⟩
  have he : IsUniformInducing e :=
    (isUniformInducing_val cl).of_comp_iff.mp (isUniformInducing_val s)
  have hdense : DenseRange e := by
    rw [denseRange_iff_closure_range]; ext ⟨x, hx⟩
    simp only [mem_univ, iff_true, mem_closure_iff_nhds, nhds_subtype_eq_comap, mem_comap]
    rintro t ⟨V, hVx, hVt⟩
    obtain ⟨y, hyV, hys⟩ := mem_closure_iff_nhds.mp hx V hVx
    exact ⟨⟨y, subset_closure hys⟩, hVt hyV, ⟨y, hys⟩, rfl⟩
  let fsub : s → ((E × ℝ) [×n]→L[ℝ] F) := fun p ↦ iteratedFDeriv ℝ n h.extend p.1
  have huc : UniformContinuous fsub := (lipschitzOnWith_iff_restrict.mp hlip).uniformContinuous
  let ψ : cl → ((E × ℝ) [×n]→L[ℝ] F) := (he.isDenseInducing hdense).extend fsub
  let g : E × ℝ → ((E × ℝ) [×n]→L[ℝ] F) := fun p ↦ if hp : p ∈ cl then ψ ⟨p, hp⟩ else 0
  have hg_cont : ContinuousOn g cl := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : cl.domRestrict g = ψ := funext fun p ↦ dite_eq_left p.2
    rw [hdom]; exact (uniformContinuous_uniformly_extend he hdense huc).continuous
  have hg_eq : EqOn g (iteratedFDeriv ℝ n h.extend) s := fun p hp ↦ by
    change (if hp' : p ∈ cl then ψ ⟨p, hp'⟩ else 0) = fsub ⟨p, hp⟩
    rw [dite_eq_left (subset_closure hp)]
    exact uniformly_extend_of_ind he hdense huc ⟨p, hp⟩
  have hg_lip : LipschitzOnWith ⟨wInftySeminorm ℝ μ (openStrip E T) F (n + 1) h, apply_nonneg _ _⟩
      g cl :=
    LipschitzOnWith.closure hg_cont fun x hx y hy ↦ by rw [hg_eq hx, hg_eq hy]; exact hlip hx hy
  refine ⟨g, hcl ▸ hg_cont, hcl ▸ hg_lip, hg_eq, fun g' hg'c hg'eq p hp ↦ ?_⟩
  have hp_cl : p ∈ cl := hcl ▸ hp
  have huniq := uniformly_extend_unique he hdense
    (fun b ↦ hg'eq b.2) (continuousOn_iff_continuous_domRestrict.mp (hcl ▸ hg'c))
  rw [show g p = ψ ⟨p, hp_cl⟩ from dite_eq_left hp_cl]
  exact (congrArg (fun φ : cl → _ ↦ φ ⟨p, hp_cl⟩) huniq).symm

end StripBoundary

section SobolevEmbedding

private lemma sobolev_linfty_le_hkp {H : Type*} [MeasurableSpace H] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [BorelSpace H] {k : ℕ}
    (hk : Module.finrank ℝ H < 2 * k) {g : H → ℝ} (hg : ContDiff ℝ k g)
    (hmem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2 (volume : Measure H)) (x : H) :
    |g x| ≤ ‖TauCeti.Wkp.toZeroAtInfty (E := H) hk‖ *
      ∑ i ∈ Finset.range (k + 1),
        (eLpNorm (iteratedFDeriv ℝ i g) 2 (volume : Measure H)).toReal := by
  have hg_on : ContDiffOn ℝ k g (⊤ : Opens H) := hg.contDiffOn
  obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn k hg_on
    (fun i hi ↦ by simpa using hmem i hi)
  have heq : (TauCeti.Wkp.toZeroAtInfty hk u : H → ℝ) = g :=
    (Continuous.ae_eq_iff_eq volume (TauCeti.Wkp.toZeroAtInfty hk u).continuous hg.continuous).mp
      ((TauCeti.Wkp.value_ae_eq_toZeroAtInfty hk u).symm.trans (by simpa using hu))
  have hpt : |g x| ≤ ‖TauCeti.Wkp.toZeroAtInfty hk u‖ := by
    rw [← heq]; exact (TauCeti.Wkp.toZeroAtInfty hk u).toBCF.norm_coe_le_norm x
  have hu_le : ‖u‖ ≤ ∑ i ∈ Finset.range (k + 1),
      (eLpNorm (iteratedFDeriv ℝ i g) 2 (volume : Measure H)).toReal := by
    simpa [MeasureTheory.lpNorm] using
      TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k u hg_on hu
  exact hpt.trans ((ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_left hu_le (norm_nonneg _)))

private lemma opNorm_le_of_dual_unit {E F : Type*} {n : ℕ} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E [×n]→L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (m : Fin n → E) (w : StrongDual ℝ F),
      (∀ i, ‖m i‖ = 1) → ‖w‖ ≤ 1 → |w (T m)| ≤ B) :
    ‖T‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun m ↦ ?_
  by_cases hm0 : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := hm0; rw [T.map_coord_zero i hi, norm_zero]
    exact mul_nonneg hB (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  push Not at hm0
  let m' : Fin n → E := fun i ↦ ‖m i‖⁻¹ • m i
  have hm' : ∀ i, ‖m' i‖ = 1 := fun i ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hm0 i))]
  have hm_eq : m = fun i ↦ ‖m i‖ • m' i := funext fun i ↦ by
    simp [m', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hm0 i))]
  have hsc : T m = (∏ i, ‖m i‖) • T m' := by conv_lhs => rw [hm_eq]; exact T.map_smul_univ _ _
  obtain ⟨w, hw, hweq⟩ := exists_dual_vector'' ℝ (T m')
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hweq
  rw [hsc, norm_smul, Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _),
    mul_comm, ← abs_of_nonneg (norm_nonneg (T m')), ← hweq]
  exact mul_le_mul_of_nonneg_right (h m' w hm' hw) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma eLpNorm_comp_symm_le_of_isAddHaarMeasure {E : Type*} {d : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    {c₀ : ℝ≥0} (hc₀ : 0 < (c₀ : ℝ))
    (hν : Measure.map e μ = c₀ • (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (i : ℕ) {ψ : E → G} (hψ : ContDiff ℝ ∞ ψ) :
    eLpNorm (iteratedFDeriv ℝ i (ψ ∘ e.symm)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal ((c₀ : ℝ) ^ (-(2 : ℝ)⁻¹) *
          ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ^ i) *
        eLpNorm (iteratedFDeriv ℝ i ψ) 2 μ := by
  have hnorm_g : ∀ z : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ i (ψ ∘ e.symm) z‖ ≤
      ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ^ i *
        ‖iteratedFDeriv ℝ i ψ (e.symm z)‖ := fun z ↦
    (ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le
      (e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E) hψ z (by simp)).trans_eq (mul_comm _ _)
  have hcont_g : Continuous (iteratedFDeriv ℝ i (ψ ∘ e.symm)) :=
    (hψ.comp e.symm.contDiff).continuous_iteratedFDeriv (n := ∞) (by simp)
  have hmeas_comp : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      iteratedFDeriv ℝ i ψ (e.symm z)) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((hψ.continuous_iteratedFDeriv (n := ∞) (by simp)).comp
      e.symm.continuous).aestronglyMeasurable
  have h1 : eLpNorm (iteratedFDeriv ℝ i (ψ ∘ e.symm)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal (‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ^ i) *
        eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ i ψ (e.symm z)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine (eLpNorm_mono_real hcont_g.aestronglyMeasurable hnorm_g).trans_eq ?_
    have hsmul : (fun z : EuclideanSpace ℝ (Fin d) ↦
          ‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ^ i *
            ‖iteratedFDeriv ℝ i ψ (e.symm z)‖) =
        (‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ^ i) •
          (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖iteratedFDeriv ℝ i ψ (e.symm z)‖) := rfl
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      eLpNorm_norm _ hmeas_comp]
  have hmap : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ i ψ (e.symm z)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal ((c₀ : ℝ) ^ (-(2 : ℝ)⁻¹)) * eLpNorm (iteratedFDeriv ℝ i ψ) 2 μ := by
    have hsm : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ i ψ (e.symm z)) 2
        (Measure.map e μ) =
        (c₀ : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ i ψ (e.symm z)) 2
            (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      rw [hν, ENNReal.smul_def,
        eLpNorm_smul_measure_of_ne_zero (by exact_mod_cast hc₀.ne')]
      simp
    have hmap_e : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ i ψ (e.symm z)) 2
        (Measure.map e μ) = eLpNorm (iteratedFDeriv ℝ i ψ) 2 μ := by
      change eLpNorm (iteratedFDeriv ℝ i ψ ∘ e.symm) 2 (Measure.map e μ) =
        eLpNorm (iteratedFDeriv ℝ i ψ) 2 μ
      rw [eLpNorm_map_measure
        ((hψ.continuous_iteratedFDeriv (n := ∞) (by simp)).comp
          e.symm.continuous).aestronglyMeasurable e.continuous.aemeasurable]
      congr 1; funext y; simp [e.symm_apply_apply]
    rw [hmap_e] at hsm
    have hpow_ne : (c₀ : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ 0 :=
      (ENNReal.rpow_pos (by exact_mod_cast hc₀) (by simp)).ne'
    have hpow_top : (c₀ : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ := by simp
    calc eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ i ψ (e.symm z)) 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))
        = ((c₀ : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal)⁻¹ *
            ((c₀ : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal *
              eLpNorm (fun z : EuclideanSpace ℝ (Fin d) ↦ iteratedFDeriv ℝ i ψ (e.symm z)) 2
                (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hpow_ne hpow_top, one_mul]
      _ = ENNReal.ofReal ((c₀ : ℝ) ^ (-(2 : ℝ)⁻¹)) * eLpNorm (iteratedFDeriv ℝ i ψ) 2 μ := by
          rw [← hsm]; congr 1
          rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← ENNReal.rpow_neg]
          conv_rhs => rw [← ENNReal.ofReal_rpow_of_pos hc₀, ENNReal.ofReal_coe_nnreal]
  refine h1.trans ?_
  rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_comm (‖(e.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ ^ i)]

private lemma exists_haar_scalar_factor_euclidean {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (c₀ : ℝ≥0),
      0 < (c₀ : ℝ) ∧ Measure.map e μ = c₀ • (volume : Measure (EuclideanSpace ℝ (Fin _))) := by
  let d := Module.finrank ℝ E
  let H := EuclideanSpace ℝ (Fin d)
  let e : E ≃L[ℝ] H :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let ν : Measure H := Measure.map e μ
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c₀ : ℝ≥0 := ν.addHaarScalarFactor (volume : Measure H)
  have hν_eq : ν = c₀ • (volume : Measure H) := Measure.isAddLeftInvariant_eq_smul ν volume
  refine ⟨e, c₀, ?_, hν_eq⟩
  by_contra! hle
  have hc₀0 : c₀ = 0 := NNReal.coe_eq_zero.mp (le_antisymm hle c₀.coe_nonneg)
  have hzero : ν = 0 := by rw [hν_eq, hc₀0, zero_smul]
  exact (isOpen_univ.measure_pos ν Set.univ_nonempty).ne' (by simp [hzero])

private lemma exists_hInftyTop_bound {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : HInfty μ (⊤ : Opens E) F) (x : E),
      ‖iteratedFDeriv ℝ n f.extend x‖ ≤
        C * hInftySobolevSeminorm ℝ μ (⊤ : Opens E) F (n + (Module.finrank ℝ E + 1)) f := by
  classical
  obtain ⟨e, c₀, hc₀_pos, hν_eq⟩ := exists_haar_scalar_factor_euclidean μ
  let d := Module.finrank ℝ E
  let H := EuclideanSpace ℝ (Fin d)
  let k : ℕ := d + 1
  have hk : Module.finrank ℝ H < 2 * k := by rw [finrank_euclideanSpace_fin]; dsimp [k]; omega
  let S : ℝ := ∑ i ∈ Finset.range (k + 1),
    (c₀ : ℝ) ^ (-(2 : ℝ)⁻¹) * ‖(e.symm : H →L[ℝ] E)‖ ^ i
  let C : ℝ := ‖TauCeti.Wkp.toZeroAtInfty (E := H) hk‖ * S
  refine ⟨C, by positivity, fun f x ↦ opNorm_le_of_dual_unit _ (by positivity) fun m w hm hw ↦ ?_⟩
  let L : (E [×n]→L[ℝ] F) →L[ℝ] ℝ :=
    w.comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F m)
  have hL_le : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
    simpa [L, hm] using (w.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (by simpa [hm] using T.le_opNorm m))
  have hf_cd : ContDiff ℝ ∞ f.extend := contDiffOn_univ.mp (by simpa using f.contDiffOn_extend)
  let ψ : E → ℝ := fun y ↦ L (iteratedFDeriv ℝ n f.extend y)
  have hψ_cd : ContDiff ℝ ∞ ψ := L.contDiff.comp (hf_cd.iteratedFDeriv_right (m := ∞) (by simp))
  have hψ_bd : ∀ (i : ℕ) (y : E),
      ‖iteratedFDeriv ℝ i ψ y‖ ≤ ‖iteratedFDeriv ℝ (i + n) f.extend y‖ := fun i y ↦ by
    rw [← TauCeti.norm_iteratedFDeriv_iteratedFDeriv]
    exact (L.norm_iteratedFDeriv_comp_left
      ((hf_cd.iteratedFDeriv_right (m := ∞) (by simp)).contDiffAt) (mod_cast le_top)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL_le)
  let g : H → ℝ := ψ ∘ e.symm
  have hg_cd : ContDiff ℝ k g := (hψ_cd.of_le (mod_cast le_top)).comp e.symm.contDiff
  have hg_eLp : ∀ i ≤ k,
      eLpNorm (iteratedFDeriv ℝ i g) 2 (volume : Measure H) ≤
        ENNReal.ofReal ((c₀ : ℝ) ^ (-(2 : ℝ)⁻¹) * ‖(e.symm : H →L[ℝ] E)‖ ^ i *
          hInftySobolevSeminorm ℝ μ (⊤ : Opens E) F (n + k) f) := fun i hik ↦ by
    have h1 := eLpNorm_comp_symm_le_of_isAddHaarMeasure μ e hc₀_pos hν_eq i hψ_cd
    have hmem : MemLp (iteratedFDeriv ℝ (i + n) f.extend) 2 μ := by
      rw [HInfty.extend_def]; simpa using f.memLp_iteratedFDeriv (i + n)
    have h2 : eLpNorm (iteratedFDeriv ℝ i ψ) 2 μ ≤
        ENNReal.ofReal (hInftySobolevSeminorm ℝ μ (⊤ : Opens E) F (n + k) f) := by
      refine (eLpNorm_mono_real (hψ_cd.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (hψ_bd i)).trans ?_
      rw [eLpNorm_norm _ hmem.aestronglyMeasurable, ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (by
        simpa [HInfty.extend_def] using
          hInftySeminorm_le_hInftySobolevSeminorm ℝ μ (⊤ : Opens E) F
            (by omega : i + n ≤ n + k) f)
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hg_mem : ∀ i ≤ k, MemLp (iteratedFDeriv ℝ i g) 2 (volume : Measure H) := fun i hik ↦
    (hg_eLp i hik).trans_lt ENNReal.ofReal_lt_top
  have hsum : ∑ i ∈ Finset.range (k + 1),
      (eLpNorm (iteratedFDeriv ℝ i g) 2 (volume : Measure H)).toReal ≤
      S * hInftySobolevSeminorm ℝ μ (⊤ : Opens E) F (n + k) f := by
    calc ∑ i ∈ Finset.range (k + 1),
          (eLpNorm (iteratedFDeriv ℝ i g) 2 (volume : Measure H)).toReal
        ≤ ∑ i ∈ Finset.range (k + 1),
            ((c₀ : ℝ) ^ (-(2 : ℝ)⁻¹) * ‖(e.symm : H →L[ℝ] E)‖ ^ i *
              hInftySobolevSeminorm ℝ μ (⊤ : Opens E) F (n + k) f) :=
          Finset.sum_le_sum fun i hi ↦ ENNReal.toReal_le_of_le_ofReal (by positivity)
            (hg_eLp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      _ = S * hInftySobolevSeminorm ℝ μ (⊤ : Opens E) F (n + k) f := by
          rw [← Finset.sum_mul]
  rw [show w (iteratedFDeriv ℝ n f.extend x m) = g (e x) by simp [g, ψ, L, e.symm_apply_apply]]
  exact (sobolev_linfty_le_hkp hk hg_cd hg_mem (e x)).trans
    ((mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (by ring))

/-- Canonical Sobolev embedding `H^∞(E; F) →ₗ[ℝ] W^{∞,∞}(E; F)` on finite-dimensional spaces with
any additive Haar measure `μ`. -/
def HInfty.toWInftyTop {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HInfty μ (⊤ : Opens E) F →ₗ[ℝ] WInfty μ (⊤ : Opens E) F where
  toFun f := ⟨f.toSmoothMap, fun n ↦ by
    obtain ⟨C, _, hbd⟩ := exists_hInftyTop_bound (E := E) (F := F) μ n
    have hf_cd : ContDiff ℝ ∞ f.toSmoothMap.extend :=
      contDiffOn_univ.mp (by simpa using f.toSmoothMap.contDiffOn_extend)
    exact memLp_top_of_bound (hf_cd.continuous_iteratedFDeriv (n := ∞)
      (by simp)).aestronglyMeasurable _ (ae_of_all _ fun x ↦ by
        rw [← f.extend_def]; exact hbd f x)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem HInfty.toWInftyTop_apply {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : HInfty μ (⊤ : Opens E) F) (x : (⊤ : Opens E)) :
    HInfty.toWInftyTop μ F f x = f x := by
  unfold HInfty.toWInftyTop; rfl

@[simp]
theorem HInfty.toSmoothMap_toWInftyTop {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : HInfty μ (⊤ : Opens E) F) :
    (HInfty.toWInftyTop μ F f).toSmoothMap = f.toSmoothMap := by
  unfold HInfty.toWInftyTop; rfl

/-- `HInfty.toWInftyTop` is seminorm-bounded from `hInftySeminormFamily` to
`wInftySeminormFamily`. -/
theorem HInfty.toWInftyTop_isBounded {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Seminorm.IsBounded
      (hInftySeminormFamily ℝ μ (⊤ : Opens E) F)
      (wInftySeminormFamily ℝ μ (⊤ : Opens E) F)
      (HInfty.toWInftyTop μ F) := by
  intro n
  obtain ⟨C, hC0, hbd⟩ := exists_hInftyTop_bound (E := E) (F := F) μ n
  let k := Module.finrank ℝ E + 1
  let c : ℝ≥0 := ⟨C, hC0⟩
  refine ⟨Finset.range (n + k + 1), c, Seminorm.le_def.mpr fun f ↦ ?_⟩
  rw [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
    wInftySeminormFamily_apply, wInftySeminorm_apply]
  have hext : (HInfty.toWInftyTop μ F f).extend = f.extend := by
    rw [WInfty.extend_def, HInfty.extend_def, HInfty.toSmoothMap_toWInftyTop]
  rw [hext]
  have hf_cd : ContDiff ℝ ∞ f.extend := contDiffOn_univ.mp (by simpa using f.contDiffOn_extend)
  have hle := eLpNorm_le_of_ae_bound (μ := μ.restrict (⊤ : Opens E)) (p := ⊤)
    (hf_cd.continuous_iteratedFDeriv (n := ∞) (by simp)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ hbd f x)
  simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at hle
  refine (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC0 (apply_nonneg _ _)) hle).trans_eq ?_
  rw [hInftySobolevSeminorm_def]; rfl

/-- Canonical `ℝ`-linear Sobolev embedding `G_2(E; F) →ₗ[ℝ] G_∞(E; F)` on finite-dimensional
spaces with any additive Haar measure `μ`. -/
def GTwo.toGInftyTop {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    GTwo ℝ μ (⊤ : Opens E) F →ₗ[ℝ] GInfty ℝ μ (⊤ : Opens E) F :=
  liftLinear (HInfty.toWInftyTop μ F) (HInfty.toWInftyTop_isBounded μ F)

/-- Canonical `ℝ`-linear map `G_2(E; F) →ₗ[ℝ] SpecialColombeau ℝ (⊤ : Opens E) F` factoring
through `G_∞(E; F)`. -/
def GTwo.toSpecialColombeauTop {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    GTwo ℝ μ (⊤ : Opens E) F →ₗ[ℝ] SpecialColombeau ℝ (⊤ : Opens E) F :=
  (GInfty.toSpecialColombeau ℝ μ (⊤ : Opens E) F).comp (GTwo.toGInftyTop μ F)

@[simp]
theorem GTwo.toSpecialColombeauTop_mk {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℝ → HInfty μ (⊤ : Opens E) F}
    (hu : IsModerate (hInftySeminormFamily ℝ μ (⊤ : Opens E) F) u) :
    GTwo.toSpecialColombeauTop μ F (mk u hu) =
      mk (fun ε ↦ (u ε).toSmoothMap)
        (by
          simpa only [HInfty.toSmoothMap_toWInftyTop] using
            WInfty.isModerate_toSmoothMap ℝ
              (hu.comp_linearMap _ (HInfty.toWInftyTop_isBounded μ F))) := by
  dsimp only [GTwo.toSpecialColombeauTop, GTwo.toGInftyTop]
  rw [LinearMap.comp_apply, liftLinear_mk, GInfty.toSpecialColombeau_mk]
  simp only [HInfty.toSmoothMap_toWInftyTop]

end SobolevEmbedding

end BoundaryAndSobolevEmbedding

end Colombeau

end
