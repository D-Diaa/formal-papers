/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Delta2
public import PaperLib.Analysis.Normed.BanachLattice.DisjointOperators
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Valued Orlicz Banach Function Lattices

This module develops the Banach function lattice `PaperLib.MeasureTheory.OrliczFunLp` associated
with a finite-valued continuous convex Orlicz function
`Φ : PaperLib.MusielakOrliczSeq.OrliczFun` over an arbitrary measure space `(α, μ)`. All results
are proved under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.orliczLpSubmodule`: `ℝ`-submodule of `α →ₘ[μ] ℝ` consisting of
  `μ`-almost everywhere equivalence classes with finite Luxemburg norm for `Φ`.
* `PaperLib.MeasureTheory.OrliczFunLp`: bundled Orlicz Banach function lattice `L^Φ(μ)`.
* `PaperLib.MeasureTheory.OrliczFunLp.ofMemOrlicz`: constructor from a `MemOrlicz` witness.
* `PaperLib.MeasureTheory.OrliczFunLp.setRestrict`: contractive continuous linear set-restriction
  operator `f ↦ 1_s · f` on `OrliczFunLp Φ μ`.
* `PaperLib.MeasureTheory.OrliczFunLp.indicator`: indicator class `1_s` of a finite-measure
  measurable set `s`.
* `PaperLib.MeasureTheory.OrliczFunLp.inclusionOfLeCLM`: contractive continuous linear inclusion
  `OrliczFunLp Φ μ →L[ℝ] OrliczFunLp Ψ μ` induced by pointwise domination `∀ t ≥ 0, Ψ t ≤ Φ t`.

## Main results

* `PaperLib.MeasureTheory.OrliczFunLp.instNormedAddCommGroup`,
  `PaperLib.MeasureTheory.OrliczFunLp.instNormedSpace`,
  `PaperLib.MeasureTheory.OrliczFunLp.instLattice`,
  `PaperLib.MeasureTheory.OrliczFunLp.instIsOrderedAddMonoid`,
  `PaperLib.MeasureTheory.OrliczFunLp.instPosSMulMono`,
  `PaperLib.MeasureTheory.OrliczFunLp.instHasSolidNorm`: normed Riesz space and solid-norm
  structure on `OrliczFunLp Φ μ`.
* `PaperLib.MeasureTheory.OrliczFunLp.norm_le_iff`,
  `PaperLib.MeasureTheory.OrliczFunLp.norm_le_one_iff`,
  `PaperLib.MeasureTheory.OrliczFunLp.modular_eq_one_of_norm_eq_one`: Luxemburg norm threshold
  equivalence and unit-norm modular attainment under `Φ.GlobalDelta2`.
* `PaperLib.MeasureTheory.OrliczFunLp.instCompleteSpace`: Riesz–Fischer completeness.
* `PaperLib.MeasureTheory.OrliczFunLp.instFunctionLattice`: full `FunctionLattice` instance on
  `OrliczFunLp Φ μ`.
* `PaperLib.MeasureTheory.OrliczFunLp.norm_indicator`: exact indicator norm formula
  `‖OrliczFunLp.indicator Φ μ s hs hμs‖ = (Φ.inv (1 / μ.real s))⁻¹` for `0 < μ s < ∞`.
* `PaperLib.MeasureTheory.OrliczFunLp.norm_inclusionOfLeCLM_le`: contractivity of
  `inclusionOfLeCLM`.

## References

* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics, vol. 1034,
  Springer, 1983, doi:10.1007/bfb0072210.
* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics, vol. 2236, Springer, 2019, doi:10.1007/978-3-030-15100-3.
* P. Meyer-Nieberg, *Banach Lattices*, Springer-Verlag, 1991, doi:10.1007/978-3-642-76724-1.
-/

public section
noncomputable section

open _root_.MeasureTheory Filter Set Topology Function
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section OrliczBanachLattice

variable {α : Type*} [MeasurableSpace α]

/-- The `ℝ`-submodule of `α →ₘ[μ] ℝ` consisting of equivalence classes of measurable real-valued
functions with finite Luxemburg norm for `Φ`. -/
def orliczLpSubmodule (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α) :
    Submodule ℝ (α →ₘ[μ] ℝ) where
  carrier := {f : α →ₘ[μ] ℝ | eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, eLuxemburgNorm_congr_ae _root_.MeasureTheory.AEEqFun.coeFn_zero,
      eLuxemburgNorm_zero_of_map_zero Φ.isYoungFunction.map_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, eLuxemburgNorm_congr_ae (_root_.MeasureTheory.AEEqFun.coeFn_add f g)]
    exact (eLuxemburgNorm_add_le Φ.isYoungFunction f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  smul_mem' c {f} hf := by
    rw [Set.mem_ofPred_eq, eLuxemburgNorm_congr_ae (_root_.MeasureTheory.AEEqFun.coeFn_smul c f),
      eLuxemburgNorm_const_smul Φ.isYoungFunction c f μ]
    exact ENNReal.mul_lt_top eNorm_lt_top hf

/-- Membership equivalence for `PaperLib.MeasureTheory.orliczLpSubmodule`. -/
@[simp, grind =]
theorem mem_orliczLpSubmodule_iff {Φ : PaperLib.MusielakOrliczSeq.OrliczFun}
    {μ : Measure α} {f : α →ₘ[μ] ℝ} :
    f ∈ orliczLpSubmodule Φ μ ↔ eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ < ∞ :=
  Iff.rfl

/-- The Banach function lattice `L^Φ(μ)` of `μ`-equivalence classes of measurable real-valued
functions with finite Luxemburg norm for `Φ : PaperLib.MusielakOrliczSeq.OrliczFun`. -/
structure OrliczFunLp (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α) where
  /-- Underlying `μ`-almost-everywhere equivalence class in `α →ₘ[μ] ℝ`. -/
  toAEEqFun : α →ₘ[μ] ℝ
  /-- Membership in `orliczLpSubmodule Φ μ`. -/
  mem' : toAEEqFun ∈ orliczLpSubmodule Φ μ

namespace OrliczFunLp

variable {Φ Ψ : PaperLib.MusielakOrliczSeq.OrliczFun} {μ : Measure α}

/-- Function coercion from `OrliczFunLp Φ μ` to `α → ℝ` via `AEEqFun`. -/
instance instCoeFun : CoeFun (OrliczFunLp Φ μ) (fun _ ↦ α → ℝ) := ⟨fun f ↦ (f.toAEEqFun : α → ℝ)⟩

/-- Injectivity of `OrliczFunLp.toAEEqFun`. -/
theorem toAEEqFun_injective :
    Function.Injective (OrliczFunLp.toAEEqFun (α := α) (Φ := Φ) (μ := μ)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

/-- Two elements of `OrliczFunLp Φ μ` are equal if they agree `μ`-almost everywhere. -/
@[ext]
theorem ext {f g : OrliczFunLp Φ μ} (h : (f : α → ℝ) =ᵐ[μ] g) : f = g :=
  toAEEqFun_injective (_root_.MeasureTheory.AEEqFun.ext h)

/-- Every element of `OrliczFunLp Φ μ` is `μ`-almost everywhere strongly measurable. -/
@[fun_prop]
protected theorem aestronglyMeasurable (f : OrliczFunLp Φ μ) :
    AEStronglyMeasurable f μ := f.toAEEqFun.aestronglyMeasurable

/-- Every element of `OrliczFunLp Φ μ` has a measurable representative function. -/
@[fun_prop]
protected theorem measurable (f : OrliczFunLp Φ μ) : Measurable f :=
  f.toAEEqFun.measurable

/-- Every element of `OrliczFunLp Φ μ` has finite extended Luxemburg norm. -/
theorem eLuxemburgNorm_lt_top (f : OrliczFunLp Φ μ) :
    eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ < ∞ := f.mem'

/-- Every element of `OrliczFunLp Φ μ` has extended Luxemburg norm unequal to `∞`. -/
theorem eLuxemburgNorm_ne_top (f : OrliczFunLp Φ μ) :
    eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ ≠ ∞ := f.mem'.ne

/-- Construct an element of `OrliczFunLp Φ μ` from a `MemOrlicz` witness. -/
def ofMemOrlicz (f : α → ℝ)
    (hf : MemOrlicz (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ) : OrliczFunLp Φ μ :=
  ⟨_root_.MeasureTheory.AEEqFun.mk f hf.aestronglyMeasurable, by
    rw [mem_orliczLpSubmodule_iff,
      eLuxemburgNorm_congr_ae (_root_.MeasureTheory.AEEqFun.coeFn_mk f _)]
    exact hf.eLuxemburgNorm_lt_top⟩

/-- Pointwise `μ`-a.e. agreement of `ofMemOrlicz f hf` with `f`. -/
theorem coeFn_ofMemOrlicz (f : α → ℝ)
    (hf : MemOrlicz (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ) :
    ⇑(ofMemOrlicz f hf) =ᵐ[μ] f := _root_.MeasureTheory.AEEqFun.coeFn_mk f hf.aestronglyMeasurable

/-- Zero element of `OrliczFunLp Φ μ`. -/
instance instZero : Zero (OrliczFunLp Φ μ) := ⟨⟨0, (orliczLpSubmodule Φ μ).zero_mem⟩⟩

/-- Default `Inhabited` instance on `OrliczFunLp Φ μ` given by `0`. -/
instance instInhabited : Inhabited (OrliczFunLp Φ μ) := ⟨0⟩

/-- Addition on `OrliczFunLp Φ μ`. -/
instance instAdd : Add (OrliczFunLp Φ μ) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun + g.toAEEqFun, (orliczLpSubmodule Φ μ).add_mem f.mem' g.mem'⟩⟩

/-- Negation on `OrliczFunLp Φ μ`. -/
instance instNeg : Neg (OrliczFunLp Φ μ) :=
  ⟨fun f ↦ ⟨-f.toAEEqFun, (orliczLpSubmodule Φ μ).neg_mem f.mem'⟩⟩

/-- Subtraction on `OrliczFunLp Φ μ`. -/
instance instSub : Sub (OrliczFunLp Φ μ) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun - g.toAEEqFun, (orliczLpSubmodule Φ μ).sub_mem f.mem' g.mem'⟩⟩

/-- Real scalar multiplication on `OrliczFunLp Φ μ`. -/
instance instSMul : SMul ℝ (OrliczFunLp Φ μ) :=
  ⟨fun c f ↦ ⟨c • f.toAEEqFun, (orliczLpSubmodule Φ μ).smul_mem c f.mem'⟩⟩

/-- Natural scalar multiplication on `OrliczFunLp Φ μ`. -/
instance instSMulNat : SMul ℕ (OrliczFunLp Φ μ) := ⟨fun n f ↦ ⟨n • f.toAEEqFun, by
  rw [← Nat.cast_smul_eq_nsmul ℝ]; exact (orliczLpSubmodule Φ μ).smul_mem (n : ℝ) f.mem'⟩⟩

/-- Integer scalar multiplication on `OrliczFunLp Φ μ`. -/
instance instSMulInt : SMul ℤ (OrliczFunLp Φ μ) := ⟨fun n f ↦ ⟨n • f.toAEEqFun, by
  rw [← Int.cast_smul_eq_zsmul ℝ]; exact (orliczLpSubmodule Φ μ).smul_mem (n : ℝ) f.mem'⟩⟩

/-- Almost-everywhere representative of `0 : OrliczFunLp Φ μ`. -/
theorem coeFn_zero : ⇑(0 : OrliczFunLp Φ μ) =ᵐ[μ] (0 : α → ℝ) :=
  _root_.MeasureTheory.AEEqFun.coeFn_zero

/-- Almost-everywhere representative of `f + g` in `OrliczFunLp Φ μ`. -/
theorem coeFn_add (f g : OrliczFunLp Φ μ) : ⇑(f + g) =ᵐ[μ] ⇑f + ⇑g :=
  _root_.MeasureTheory.AEEqFun.coeFn_add _ _

/-- Almost-everywhere representative of `-f` in `OrliczFunLp Φ μ`. -/
theorem coeFn_neg (f : OrliczFunLp Φ μ) : ⇑(-f) =ᵐ[μ] -⇑f :=
  _root_.MeasureTheory.AEEqFun.coeFn_neg _

/-- Almost-everywhere representative of `f - g` in `OrliczFunLp Φ μ`. -/
theorem coeFn_sub (f g : OrliczFunLp Φ μ) : ⇑(f - g) =ᵐ[μ] ⇑f - ⇑g :=
  _root_.MeasureTheory.AEEqFun.coeFn_sub _ _

/-- Almost-everywhere representative of `c • f` in `OrliczFunLp Φ μ`. -/
theorem coeFn_smul (c : ℝ) (f : OrliczFunLp Φ μ) : ⇑(c • f) =ᵐ[μ] c • ⇑f :=
  _root_.MeasureTheory.AEEqFun.coeFn_smul _ _

/-- `AddCommGroup` structure on `OrliczFunLp Φ μ` inherited from `α →ₘ[μ] ℝ`. -/
instance instAddCommGroup : AddCommGroup (OrliczFunLp Φ μ) :=
  toAEEqFun_injective.addCommGroup OrliczFunLp.toAEEqFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module ℝ` structure on `OrliczFunLp Φ μ` inherited from `orliczLpSubmodule Φ μ`. -/
instance instModule : Module ℝ (OrliczFunLp Φ μ) :=
  toAEEqFun_injective.module ℝ
    { toFun := OrliczFunLp.toAEEqFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- `NormedAddCommGroup` structure on `OrliczFunLp Φ μ` defined by the Luxemburg norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (OrliczFunLp Φ μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ (eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ).toReal
      map_zero' := by
        rw [eLuxemburgNorm_congr_ae coeFn_zero,
          eLuxemburgNorm_zero_of_map_zero Φ.isYoungFunction.map_zero, ENNReal.toReal_zero]
      add_le' := fun f g ↦ by
        rw [eLuxemburgNorm_congr_ae (coeFn_add f g),
          ← ENNReal.toReal_add f.eLuxemburgNorm_ne_top g.eLuxemburgNorm_ne_top]
        exact ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨f.eLuxemburgNorm_ne_top, g.eLuxemburgNorm_ne_top⟩)
          (eLuxemburgNorm_add_le Φ.isYoungFunction f.aestronglyMeasurable g.aestronglyMeasurable)
      neg' := fun f ↦ by rw [eLuxemburgNorm_congr_ae (coeFn_neg f), eLuxemburgNorm_neg]
      eq_zero_of_map_eq_zero' := fun f hf ↦ ext <| ((eLuxemburgNorm_eq_zero_iff_ae_eq_zero
        Φ.isYoungFunction f.aestronglyMeasurable).mp
          ((ENNReal.toReal_eq_zero_iff _).mp hf |>.resolve_right
            f.eLuxemburgNorm_ne_top)).trans coeFn_zero.symm }

/-- Real Luxemburg norm formula on `OrliczFunLp Φ μ`. -/
theorem norm_def (f : OrliczFunLp Φ μ) :
    ‖f‖ = (eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ).toReal := rfl

/-- Extended Luxemburg norm of `f : OrliczFunLp Φ μ` equals `ENNReal.ofReal ‖f‖`. -/
theorem ofReal_norm (f : OrliczFunLp Φ μ) :
    ENNReal.ofReal ‖f‖ = eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ :=
  ENNReal.ofReal_toReal f.eLuxemburgNorm_ne_top

/-- `NormedSpace ℝ` structure on `OrliczFunLp Φ μ`. -/
instance instNormedSpace : NormedSpace ℝ (OrliczFunLp Φ μ) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, eLuxemburgNorm_congr_ae (coeFn_smul c f),
      eLuxemburgNorm_const_smul Φ.isYoungFunction c f μ, ENNReal.toReal_mul, toReal_eNorm]

/-- Dominance criterion for membership in `orliczLpSubmodule Φ μ`. -/
theorem mem_orliczLpSubmodule_of_ae_norm_le_add {h : α →ₘ[μ] ℝ} (f g : OrliczFunLp Φ μ)
    (hle : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) : h ∈ orliczLpSubmodule Φ μ := by
  let ΦY : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Φ t)
  have hnf : eLuxemburgNorm ΦY (fun x ↦ ‖f x‖) μ = eLuxemburgNorm ΦY f μ :=
    eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun _ ↦ by simp)
  have hng : eLuxemburgNorm ΦY (fun x ↦ ‖g x‖) μ = eLuxemburgNorm ΦY g μ :=
    eLuxemburgNorm_congr_nnnorm_ae (Eventually.of_forall fun _ ↦ by simp)
  refine (eLuxemburgNorm_mono_ae Φ.isYoungFunction.monotone
      (g := fun x ↦ ‖f x‖ + ‖g x‖) ?_).trans_lt
    ((eLuxemburgNorm_add_le Φ.isYoungFunction f.aestronglyMeasurable.norm
      g.aestronglyMeasurable.norm).trans_lt (ENNReal.add_lt_top.2
        ⟨hnf.trans_lt f.eLuxemburgNorm_lt_top, hng.trans_lt g.eLuxemburgNorm_lt_top⟩))
  filter_upwards [hle] with x hx
  change ‖h x‖ ≤ ‖‖f x‖ + ‖g x‖‖
  rwa [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- Closure of `orliczLpSubmodule Φ μ` under binary supremum `⊔`. -/
theorem sup_mem_orliczLpSubmodule (f g : OrliczFunLp Φ μ) :
    f.toAEEqFun ⊔ g.toAEEqFun ∈ orliczLpSubmodule Φ μ :=
  mem_orliczLpSubmodule_of_ae_norm_le_add f g <|
    (_root_.MeasureTheory.AEEqFun.coeFn_sup f.toAEEqFun g.toAEEqFun).mono fun x hx ↦
      hx.symm ▸ norm_sup_le_add (f x) (g x)

/-- Closure of `orliczLpSubmodule Φ μ` under binary infimum `⊓`. -/
theorem inf_mem_orliczLpSubmodule (f g : OrliczFunLp Φ μ) :
    f.toAEEqFun ⊓ g.toAEEqFun ∈ orliczLpSubmodule Φ μ :=
  mem_orliczLpSubmodule_of_ae_norm_le_add f g <|
    (_root_.MeasureTheory.AEEqFun.coeFn_inf f.toAEEqFun g.toAEEqFun).mono fun x hx ↦
      hx.symm ▸ norm_inf_le_add (f x) (g x)

/-- Pointwise almost-everywhere supremum on `OrliczFunLp Φ μ`. -/
instance instSup : Max (OrliczFunLp Φ μ) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun ⊔ g.toAEEqFun, sup_mem_orliczLpSubmodule f g⟩⟩

/-- Pointwise almost-everywhere infimum on `OrliczFunLp Φ μ`. -/
instance instInf : Min (OrliczFunLp Φ μ) :=
  ⟨fun f g ↦ ⟨f.toAEEqFun ⊓ g.toAEEqFun, inf_mem_orliczLpSubmodule f g⟩⟩

/-- Pointwise almost-everywhere partial order `≤` on `OrliczFunLp Φ μ`. -/
instance instLE : LE (OrliczFunLp Φ μ) := ⟨fun f g ↦ f.toAEEqFun ≤ g.toAEEqFun⟩

/-- Pointwise almost-everywhere strict order `<` on `OrliczFunLp Φ μ`. -/
instance instLT : LT (OrliczFunLp Φ μ) := ⟨fun f g ↦ f.toAEEqFun < g.toAEEqFun⟩

/-- Pointwise almost-everywhere lattice structure on `OrliczFunLp Φ μ`. -/
instance instLattice : Lattice (OrliczFunLp Φ μ) :=
  toAEEqFun_injective.lattice OrliczFunLp.toAEEqFun .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Pointwise `μ`-a.e. characterization of `≤` on `OrliczFunLp Φ μ`. -/
theorem coeFn_le (f g : OrliczFunLp Φ μ) : (f : α → ℝ) ≤ᵐ[μ] g ↔ f ≤ g :=
  _root_.MeasureTheory.AEEqFun.coeFn_le

/-- Almost-everywhere representative of `f ⊔ g` in `OrliczFunLp Φ μ`. -/
theorem coeFn_sup (f g : OrliczFunLp Φ μ) : ⇑(f ⊔ g) =ᵐ[μ] ⇑f ⊔ ⇑g :=
  _root_.MeasureTheory.AEEqFun.coeFn_sup _ _

/-- Almost-everywhere representative of `f ⊓ g` in `OrliczFunLp Φ μ`. -/
theorem coeFn_inf (f g : OrliczFunLp Φ μ) : ⇑(f ⊓ g) =ᵐ[μ] ⇑f ⊓ ⇑g :=
  _root_.MeasureTheory.AEEqFun.coeFn_inf _ _

/-- Almost-everywhere representative of `|f|` in `OrliczFunLp Φ μ`. -/
theorem coeFn_abs (f : OrliczFunLp Φ μ) : ⇑|f| =ᵐ[μ] fun x ↦ |f x| :=
  _root_.MeasureTheory.AEEqFun.coeFn_abs _

/-- `IsOrderedAddMonoid` structure on `OrliczFunLp Φ μ`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (OrliczFunLp Φ μ) where
  add_le_add_left f g hfg h := by
    rw [← coeFn_le] at hfg ⊢
    filter_upwards [coeFn_add f h, coeFn_add g h, hfg] with x h1 h2 h3
    rw [h1, h2, Pi.add_apply, Pi.add_apply]; gcongr

/-- Nonnegative scalar monotonicity on `OrliczFunLp Φ μ`. -/
instance instPosSMulMono : PosSMulMono ℝ (OrliczFunLp Φ μ) where
  smul_le_smul_of_nonneg_left c hc f g hfg := by
    rw [← coeFn_le] at hfg ⊢
    filter_upwards [coeFn_smul c f, coeFn_smul c g, hfg] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left h3 hc

/-- Solid norm property `|f| ≤ |g| → ‖f‖ ≤ ‖g‖` on `OrliczFunLp Φ μ`. -/
instance instHasSolidNorm : HasSolidNorm (OrliczFunLp Φ μ) where
  solid f g hfg := by
    rw [← coeFn_le] at hfg; rw [norm_def, norm_def]
    refine ENNReal.toReal_mono g.eLuxemburgNorm_ne_top
      (eLuxemburgNorm_mono_ae Φ.isYoungFunction.monotone ?_)
    filter_upwards [hfg, coeFn_abs f, coeFn_abs g] with x hx hxf hxg
    rw [hxf, hxg] at hx; exact hx

/-- Luxemburg norm threshold equivalence on `OrliczFunLp Φ μ`: for `c > 0`, `‖f‖ ≤ c` if and only
if `orliczModular (fun t ↦ ENNReal.ofReal (Φ t)) (fun x ↦ f x / c) μ ≤ 1`. -/
theorem norm_le_iff {f : OrliczFunLp Φ μ} {c : ℝ} (hc : 0 < c) :
    ‖f‖ ≤ c ↔ orliczModular (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) (fun x ↦ f x / c) μ ≤ 1 := by
  let c₀ : ℝ≥0 := ⟨c, hc.le⟩
  have hc₀ : 0 < c₀ := hc
  have htoReal : ‖f‖ ≤ c ↔
      eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ ≤ (c₀ : ℝ≥0∞) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← ofReal_norm f, show (c₀ : ℝ≥0∞) = ENNReal.ofReal (c₀ : ℝ) from
        ENNReal.ofReal_coe_nnreal.symm]
      exact ENNReal.ofReal_le_ofReal h
    · rw [norm_def]
      have h' : eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ ≤ ENNReal.ofReal c := by
        have hcoe : ENNReal.ofReal c = (c₀ : ℝ≥0∞) :=
          show ENNReal.ofReal (c₀ : ℝ) = (c₀ : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal
        rwa [hcoe]
      exact ENNReal.toReal_le_of_le_ofReal hc.le h'
  rw [htoReal, eLuxemburgNorm_le_coe_iff Φ.isYoungFunction f.aestronglyMeasurable hc₀,
    orliczModular_def]
  have hdiv : ∀ x, ‖f x / c‖₊ = ‖f x‖₊ / c₀ := fun x ↦ NNReal.eq <| by
    push_cast
    rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs, abs_of_pos hc]
    rfl
  simp_rw [hdiv]

/-- Luxemburg closed unit-ball equivalence on `OrliczFunLp Φ μ`: `‖f‖ ≤ 1` if and only if
`orliczModular (fun t ↦ ENNReal.ofReal (Φ t)) f μ ≤ 1`. -/
theorem norm_le_one_iff {f : OrliczFunLp Φ μ} :
    ‖f‖ ≤ 1 ↔ orliczModular (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) f μ ≤ 1 := by
  simpa using norm_le_iff (f := f) zero_lt_one

/-- Under the global `Δ₂` condition `Φ.GlobalDelta2`, every unit vector `‖f‖ = 1` in
`OrliczFunLp Φ μ` attains unit Orlicz modular `∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ = 1`. -/
theorem modular_eq_one_of_norm_eq_one (hΔ : Φ.GlobalDelta2) {f : OrliczFunLp Φ μ} (hf : ‖f‖ = 1) :
    ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ = 1 := by
  have hle : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1 := by
    simpa [orliczModular_def, Real.norm_eq_abs] using norm_le_one_iff.mp hf.le
  refine le_antisymm hle ?_
  by_contra hlt; push Not at hlt
  obtain ⟨η, hη, hη_bound⟩ := Φ.globalDelta2_iff.mp hΔ
  let r : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 2)
  have hr_gt : ∀ n, 1 < r n := fun n ↦ lt_add_of_pos_right 1 (by positivity)
  have hr_le : ∀ n, r n ≤ 2 := fun n ↦ by
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp [r]; linarith [one_div_le_one_div_of_le zero_lt_one h2]
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        dsimp; push_cast; ring
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  let rNN : ℕ → ℝ≥0 := fun n ↦ ⟨r n, (zero_lt_one.trans (hr_gt n)).le⟩
  let ΦY : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Φ t)
  let F : ℕ → α → ℝ≥0∞ := fun n x ↦ ΦY (rNN n * ‖f x‖₊)
  let bound : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal η * ENNReal.ofReal (Φ |f x|)
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    Φ.isYoungFunction.measurable.comp (measurable_const.mul f.measurable.nnNorm)
  have hF_bound : ∀ n, F n ≤ᵐ[μ] bound := fun n ↦ Eventually.of_forall fun x ↦ by
    change ENNReal.ofReal (Φ ((rNN n : ℝ) * ‖f x‖)) ≤ ENNReal.ofReal η * ENNReal.ofReal (Φ |f x|)
    rw [Real.norm_eq_abs]
    have hmono : Φ (r n * |f x|) ≤ η * Φ |f x| :=
      (Φ.monotoneOn (mul_nonneg (zero_lt_one.trans (hr_gt n)).le (abs_nonneg _))
        (mul_nonneg zero_le_two (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (hr_le n) (abs_nonneg _))).trans
        (hη_bound |f x| (abs_nonneg _))
    exact (ENNReal.ofReal_le_ofReal hmono).trans_eq (ENNReal.ofReal_mul hη.le)
  have hbound_fin : ∫⁻ x, bound x ∂μ ≠ ∞ := by
    have hmeas_abs : Measurable (fun x ↦ ENNReal.ofReal (Φ |f x|)) := by
      have heq : (fun x ↦ ENNReal.ofReal (Φ |f x|)) = fun x ↦ ΦY ‖f x‖₊ := by
        ext x; simp [ΦY, Real.norm_eq_abs]
      rw [heq]; exact Φ.isYoungFunction.measurable.comp f.measurable.nnNorm
    rw [lintegral_const_mul _ hmeas_abs]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hlt.trans ENNReal.one_lt_top)).ne
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (ENNReal.ofReal (Φ |f x|))) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hmul : Tendsto (fun n ↦ r n * |f x|) atTop (𝓝 |f x|) := by
      simpa using hr_lim.mul (tendsto_const_nhds (x := |f x|))
    have hmem : ∀ᶠ n in atTop, r n * |f x| ∈ Ici (0 : ℝ) :=
      Eventually.of_forall fun n ↦ mul_nonneg (zero_lt_one.trans (hr_gt n)).le (abs_nonneg _)
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ ENNReal.ofReal (Φ t)) (Ici 0) |f x| :=
      ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
        (Φ.continuousOn |f x| (abs_nonneg _))
    refine (hcont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmul hmem)).congr fun n ↦ ?_
    change ENNReal.ofReal (Φ (r n * |f x|)) = ENNReal.ofReal (Φ ((rNN n * ‖f x‖₊ : ℝ≥0) : ℝ))
    congr 2
  have hdom := tendsto_lintegral_of_dominated_convergence bound hF_meas hF_bound hbound_fin hF_lim
  obtain ⟨n, hn⟩ := (hdom.eventually (Iio_mem_nhds hlt)).exists
  let c : ℝ := (r n)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (zero_lt_one.trans (hr_gt n))
  have hc_lt_one : c < 1 := inv_lt_one_of_one_lt₀ (hr_gt n)
  have heq : orliczModular ΦY (fun x ↦ f x / c) μ = ∫⁻ x, F n x ∂μ := by
    rw [orliczModular_def]
    refine lintegral_congr fun x ↦ congrArg ΦY (NNReal.eq ?_)
    push_cast; rw [Real.norm_eq_abs, abs_div, Real.norm_eq_abs]; dsimp only [c, rNN]
    rw [abs_inv, abs_of_pos (zero_lt_one.trans (hr_gt n)), div_inv_eq_mul, mul_comm]; rfl
  have hle_c : ‖f‖ ≤ c := (norm_le_iff hc_pos).mpr (heq.trans_le hn.le)
  linarith

private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (g : ι → OrliczFunLp Φ μ) :
    ⇑(∑ i ∈ s, g i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards [coeFn_zero (Φ := Φ) (μ := μ)] with x hx; simpa using hx
  | insert a t ha ih =>
    filter_upwards [coeFn_add (g a) (∑ i ∈ t, g i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

/-- Riesz–Fischer completeness of the Orlicz Banach lattice `OrliczFunLp Φ μ`. -/
instance instCompleteSpace (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α) :
    CompleteSpace (OrliczFunLp Φ μ) := by
  let ΦY : ℝ≥0 → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Φ t)
  let B : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hB_pos : ∀ n, 0 < B n := fun n ↦ by dsimp [B]; positivity
  refine Metric.complete_of_convergent_controlled_sequences B hB_pos fun f hf ↦ ?_
  let d : ℕ → OrliczFunLp Φ μ := fun k ↦ f (k + 1) - f k
  have hd_norm : ∀ k, ‖d k‖ ≤ B k := fun k ↦ by
    simpa [d, dist_eq_norm] using (hf k (k + 1) k (Nat.le_succ k) le_rfl).le
  have hsum_B : ∀ N, ∑ k ∈ Finset.range N, B k ≤ 1 := fun N ↦ by
    have hgeom : ∀ M, ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ M := by
      intro M; induction M with
      | zero => norm_num
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    dsimp [B]; rw [hgeom N]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
  let S : ℕ → α → ℝ := fun N x ↦ ∑ k ∈ Finset.range N, |d k x|
  have hS_mod : ∀ N, ∫⁻ x, ENNReal.ofReal (Φ (S N x)) ∂μ ≤ 1 := fun N ↦ by
    let G : OrliczFunLp Φ μ := ∑ k ∈ Finset.range N, |d k|
    have hG_norm : ‖G‖ ≤ 1 := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun k _ ↦ (norm_abs_eq_norm (d k)).trans_le (hd_norm k)).trans (hsum_B N)
    have hG_ae : (G : α → ℝ) =ᵐ[μ] S N := by
      filter_upwards [coeFn_finset_sum (Finset.range N) (fun k ↦ |d k|),
        ae_all_iff.mpr fun k : ℕ ↦ coeFn_abs (d k)] with x hsum habs
      rw [hsum]; exact Finset.sum_congr rfl fun k _ ↦ habs k
    have hcongr : ∫⁻ x, ENNReal.ofReal (Φ (S N x)) ∂μ = orliczModular ΦY G μ := by
      rw [orliczModular_def]; refine lintegral_congr_ae (hG_ae.mono fun x hx ↦ ?_)
      change ENNReal.ofReal (Φ (S N x)) = ENNReal.ofReal (Φ ‖G x‖)
      rw [hx, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact hcongr.trans_le (norm_le_one_iff.mp hG_norm)
  have hS_meas : ∀ N, Measurable (fun x ↦ ENNReal.ofReal (Φ (S N x))) := fun N ↦ by
    have hSm : Measurable (S N) :=
      Finset.measurable_sum (Finset.range N) fun k _ ↦ (d k).measurable.norm
    have heq : (fun x ↦ ENNReal.ofReal (Φ (S N x))) = fun x ↦ ΦY ‖S N x‖₊ := by
      ext x; change ENNReal.ofReal (Φ (S N x)) = ENNReal.ofReal (Φ ‖S N x‖)
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    rw [heq]; exact Φ.isYoungFunction.measurable.comp hSm.nnNorm
  have hS_mono : Monotone fun N x ↦ ENNReal.ofReal (Φ (S N x)) := fun M N hMN x ↦
    ENNReal.ofReal_le_ofReal (Φ.monotoneOn (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ ↦ abs_nonneg _))
  have hiSup_le : ∫⁻ x, (⨆ N : ℕ, ENNReal.ofReal (Φ (S N x))) ∂μ ≤ 1 :=
    (lintegral_iSup hS_meas hS_mono).trans_le (iSup_le hS_mod)
  have hae_fin : ∀ᵐ x ∂μ, (⨆ N : ℕ, ENNReal.ofReal (Φ (S N x))) < ∞ :=
    ae_lt_top (Measurable.iSup hS_meas) (hiSup_le.trans_lt ENNReal.one_lt_top).ne
  have hae_conv : ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 l) := by
    filter_upwards [hae_fin, ae_all_iff.mpr fun k ↦ coeFn_sub (f (k + 1)) (f k)]
      with x hfin hd_eq
    lift (⨆ N : ℕ, ENNReal.ofReal (Φ (S N x))) to ℝ≥0 using hfin.ne with M hM
    have hS_bdd : ∀ N, S N x ≤ Φ.inv M := fun N ↦ by
      have hle_M : ENNReal.ofReal (Φ (S N x)) ≤ (M : ℝ≥0∞) :=
        hM ▸ le_iSup (fun n : ℕ ↦ ENNReal.ofReal (Φ (S n x))) N
      exact (Φ.le_inv_iff M.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
        ((ENNReal.ofReal_le_ofReal_iff M.coe_nonneg).mp
          (by simpa [ENNReal.ofReal_coe_nnreal] using hle_M))
    have hsumm : Summable (fun k : ℕ ↦ d k x) :=
      (summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hS_bdd).of_abs
    refine ⟨f 0 x + ∑' k : ℕ, d k x, ?_⟩
    have htel : ∀ n : ℕ, f n x = f 0 x + ∑ k ∈ Finset.range n, d k x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, hd_eq n, Pi.sub_apply]; ring
    rw [funext htel]; exact tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat
  obtain ⟨g, hg_smeas, hg_lim⟩ :=
    exists_stronglyMeasurable_limit_of_tendsto_ae (fun n ↦ (f n).aestronglyMeasurable) hae_conv
  have hg_aemeas : AEStronglyMeasurable g μ := hg_smeas.aestronglyMeasurable
  have htail : ∀ N n, N ≤ n → eLuxemburgNorm ΦY (⇑(f n) - g) μ ≤ ENNReal.ofReal (B N) := by
    intro N n hn
    let cN : ℝ≥0 := ⟨B N, (hB_pos N).le⟩
    have hcoe : ENNReal.ofReal (B N) = (cN : ℝ≥0∞) :=
      show ENNReal.ofReal (cN : ℝ) = (cN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal
    rw [hcoe, eLuxemburgNorm_le_coe_iff Φ.isYoungFunction ((f n).aestronglyMeasurable.sub hg_aemeas)
      (hB_pos N)]
    have hm_le : ∀ m ≥ N, ∫⁻ x, ΦY (‖f n x - f m x‖₊ / cN) ∂μ ≤ 1 := fun m hm ↦ by
      have hmod := (norm_le_iff (hB_pos N)).mp (by simpa [dist_eq_norm] using (hf N n m hn hm).le)
      rw [orliczModular_def] at hmod
      refine (lintegral_congr_ae ((coeFn_sub (f n) (f m)).mono fun x hx ↦ ?_)).trans_le hmod
      refine congrArg ΦY (NNReal.eq ?_)
      rw [hx, Pi.sub_apply]
      push_cast
      simp [cN, Real.norm_eq_abs, abs_of_pos (hB_pos N)]; rfl
    have hcont_ΦY : Continuous ΦY := ENNReal.continuous_ofReal.comp
      (Φ.continuousOn.comp_continuous NNReal.continuous_coe fun t ↦ t.coe_nonneg)
    have hae_liminf : ∀ᵐ x ∂μ,
        ΦY (‖(⇑(f n) - g) x‖₊ / cN) = atTop.liminf (fun m ↦ ΦY (‖f n x - f m x‖₊ / cN)) :=
      hg_lim.mono fun x hx ↦ (hcont_ΦY.continuousAt.tendsto.comp
        (((tendsto_const_nhds.sub hx).nnNorm).div_const cN)).liminf_eq.symm
    rw [lintegral_congr_ae hae_liminf]
    exact (lintegral_liminf_le' fun m ↦ (Φ.isYoungFunction.measurable.comp_aemeasurable
      (((f n).aestronglyMeasurable.sub (f m).aestronglyMeasurable).nnNorm.aemeasurable.div_const
        cN))).trans (liminf_le_of_frequently_le' (frequently_atTop.mpr fun M ↦
      ⟨max N M, le_max_right N M, hm_le (max N M) (le_max_left N M)⟩))
  have hg_mem : MemOrlicz ΦY g μ := by
    have heq : g = ⇑(f 0) - (⇑(f 0) - g) := by ext x; simp
    rw [heq]; exact MemOrlicz.sub Φ.isYoungFunction
      (memOrlicz_iff.mpr ⟨(f 0).aestronglyMeasurable, (f 0).eLuxemburgNorm_lt_top⟩)
      (memOrlicz_iff.mpr ⟨(f 0).aestronglyMeasurable.sub hg_aemeas,
        (htail 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩)
  let f_lim : OrliczFunLp Φ μ := ofMemOrlicz g hg_mem
  refine ⟨f_lim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B, pow_succ] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul
        tendsto_const_nhds
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hB_lim) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hBN_lt : B N < ε := by simpa [Real.dist_eq, abs_of_pos (hB_pos N)] using hN N le_rfl
  rw [dist_eq_norm, norm_def]
  have hcongr : eLuxemburgNorm ΦY (f n - f_lim) μ = eLuxemburgNorm ΦY (⇑(f n) - g) μ :=
    eLuxemburgNorm_congr_ae <| by
      filter_upwards [coeFn_sub (f n) f_lim, coeFn_ofMemOrlicz g hg_mem] with x hsub hlim
      rw [hsub, Pi.sub_apply, hlim, Pi.sub_apply]
  rw [hcongr]
  exact (ENNReal.toReal_le_of_le_ofReal (hB_pos N).le (htail N n hn)).trans_lt hBN_lt

/-- Membership of `s.indicator f` in `MemOrlicz` for `f : OrliczFunLp Φ μ`. -/
theorem memOrlicz_indicator_coeFn {s : Set α} (hs : MeasurableSet s) (f : OrliczFunLp Φ μ) :
    MemOrlicz (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) (s.indicator f) μ :=
  memOrlicz_iff.mpr ⟨f.aestronglyMeasurable.indicator hs,
    (eLuxemburgNorm_mono_ae Φ.isYoungFunction.monotone
      (Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)).trans_lt
      f.eLuxemburgNorm_lt_top⟩

/-- Underlying linear map `f ↦ 1_s · f` on `OrliczFunLp Φ μ`. -/
def setRestrictLinearMap (s : Set α) (hs : MeasurableSet s) :
    OrliczFunLp Φ μ →ₗ[ℝ] OrliczFunLp Φ μ where
  toFun f := ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f)
  map_add' f g := by
    ext1
    filter_upwards [coeFn_ofMemOrlicz (s.indicator ⇑(f + g)) (memOrlicz_indicator_coeFn hs (f + g)),
      coeFn_add (ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f))
        (ofMemOrlicz (s.indicator g) (memOrlicz_indicator_coeFn hs g)),
      coeFn_ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f),
      coeFn_ofMemOrlicz (s.indicator g) (memOrlicz_indicator_coeFn hs g),
      coeFn_add f g] with x hfg hadd hf hg hsum
    rw [hfg, hadd, Pi.add_apply, hf, hg]; by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, indicator_of_mem hxs, indicator_of_mem hxs, hsum, Pi.add_apply]
    · simp [hxs]
  map_smul' c f := by
    ext1
    filter_upwards [coeFn_ofMemOrlicz (s.indicator ⇑(c • f)) (memOrlicz_indicator_coeFn hs (c • f)),
      coeFn_smul c (ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f)),
      coeFn_ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f),
      coeFn_smul c f] with x hcf hsmul hf hcs
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]; by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, indicator_of_mem hxs, hcs, Pi.smul_apply]
    · simp [hxs]

/-- Measurable-set restriction operator `f ↦ 1_s · f` on `OrliczFunLp Φ μ`. -/
def setRestrict (s : Set α) (hs : MeasurableSet s) : OrliczFunLp Φ μ →L[ℝ] OrliczFunLp Φ μ :=
  (setRestrictLinearMap s hs).mkContinuous 1 fun f ↦ by
    rw [one_mul, norm_def, norm_def]
    refine ENNReal.toReal_mono f.eLuxemburgNorm_ne_top
      (eLuxemburgNorm_mono_ae Φ.isYoungFunction.monotone ?_)
    filter_upwards [coeFn_ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f)] with x hx
    change ‖(ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f)) x‖ ≤ ‖f x‖
    rw [hx]; exact norm_indicator_le_norm_self f x

/-- Almost-everywhere representative of `setRestrict s hs f`. -/
theorem coeFn_setRestrict (s : Set α) (hs : MeasurableSet s) (f : OrliczFunLp Φ μ) :
    ⇑(setRestrict s hs f) =ᵐ[μ] s.indicator f :=
  coeFn_ofMemOrlicz (s.indicator f) (memOrlicz_indicator_coeFn hs f)

/-- `OrliczFunLp Φ μ` is a `PaperLib.MeasureTheory.FunctionLattice`. -/
instance instFunctionLattice (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α) :
    FunctionLattice α μ (OrliczFunLp Φ μ) where
  setRestrict := OrliczFunLp.setRestrict
  norm_setRestrict_le s hs f := by
    rw [norm_def, norm_def]
    refine ENNReal.toReal_mono f.eLuxemburgNorm_ne_top
      (eLuxemburgNorm_mono_ae Φ.isYoungFunction.monotone ?_)
    filter_upwards [coeFn_setRestrict s hs f] with x hx
    rw [hx]; exact norm_indicator_le_norm_self f x
  setRestrict_empty := by
    ext1 f; refine ext ?_
    filter_upwards [coeFn_setRestrict ∅ MeasurableSet.empty f,
      coeFn_zero (Φ := Φ) (μ := μ)] with x h1 h0
    rw [_root_.zero_apply, h1, h0, Set.indicator_empty, Pi.zero_apply]
  setRestrict_of_measure_zero := fun {s} hs hμs ↦ by
    ext1 f; refine ext ?_
    have hnot : ∀ᵐ x ∂μ, x ∉ s := by simpa [ae_iff] using hμs
    filter_upwards [coeFn_setRestrict s hs f, coeFn_zero (Φ := Φ) (μ := μ), hnot]
      with x h1 h0 hxs
    rw [_root_.zero_apply, h1, h0, Set.indicator_of_notMem hxs, Pi.zero_apply]
  setRestrict_univ := by
    ext1 f; refine ext ?_
    filter_upwards [coeFn_setRestrict Set.univ MeasurableSet.univ f] with x h1
    rw [_root_.ContinuousLinearMap.coe_id', id_eq, h1, Set.indicator_univ]
  setRestrict_inter := fun {s t} hs ht ↦ by
    ext1 f; refine ext ?_
    filter_upwards [coeFn_setRestrict (s ∩ t) (hs.inter ht) f,
      coeFn_setRestrict s hs (setRestrict t ht f),
      coeFn_setRestrict t ht f] with x hst hsx htx
    rw [_root_.ContinuousLinearMap.comp_apply, hst, hsx]
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t <;> simp [hxs, hxt, htx]
  setRestrict_union_of_disjoint := fun {s t} hs ht hst ↦ by
    ext1 f; refine ext ?_
    filter_upwards [coeFn_setRestrict (s ∪ t) (hs.union ht) f,
      coeFn_add (setRestrict s hs f) (setRestrict t ht f),
      coeFn_setRestrict s hs f, coeFn_setRestrict t ht f] with x hu hadd hsx htx
    rw [hu, _root_.add_apply, hadd, Pi.add_apply, hsx, htx,
      Set.indicator_union_of_disjoint hst]
  setRestrict_nonneg := fun s hs {f} hf ↦ by
    rw [← coeFn_le] at hf ⊢
    filter_upwards [coeFn_zero (Φ := Φ) (μ := μ), coeFn_setRestrict s hs f, hf] with x h0 h1 hx
    rw [h0, Pi.zero_apply] at hx ⊢
    rw [h1]
    exact Set.indicator_nonneg (fun _ _ ↦ hx) x
  abs_setRestrict_inf_eq_zero_of_disjoint := fun {s t} hs ht hst u v ↦ by
    refine ext ?_
    filter_upwards [coeFn_inf |setRestrict s hs u| |setRestrict t ht v|,
      coeFn_abs (setRestrict s hs u), coeFn_abs (setRestrict t ht v),
      coeFn_setRestrict s hs u, coeFn_setRestrict t ht v,
      coeFn_zero (Φ := Φ) (μ := μ)] with x hinf hau hav hu hv h0
    rw [hinf, Pi.inf_apply, hau, hav, hu, hv, h0, Pi.zero_apply]
    by_cases hxs : x ∈ s
    · have hxt : x ∉ t := Set.disjoint_left.mp hst hxs
      simp [hxt]
    · simp [hxs]
  exists_disjoint_measurableSet_of_disjoint x hdisj := by
    have hdisj_ae : Pairwise (fun m n ↦ |(x m).toAEEqFun| ⊓ |(x n).toAEEqFun| = 0) :=
      fun m n hmn ↦ congrArg OrliczFunLp.toAEEqFun (hdisj hmn)
    obtain ⟨A, hA, hdisjA, hind⟩ :=
      AEEqFun.exists_disjoint_measurableSet_of_disjoint (fun n ↦ (x n).toAEEqFun) hdisj_ae
    exact ⟨A, hA, hdisjA, fun n ↦ ext ((coeFn_setRestrict (A n) (hA n) (x n)).trans (hind n))⟩

/-- Membership of `s.indicator 1` in `MemOrlicz` for a finite-measure measurable set `s`. -/
theorem memOrlicz_indicator_one (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s < ∞) :
    MemOrlicz (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) (s.indicator (1 : α → ℝ)) μ := by
  refine memOrlicz_iff.mpr ⟨aestronglyMeasurable_const.indicator hs,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top Φ.isYoungFunction ?_⟩
  rw [orliczModular_def]
  have heq : (fun x ↦ ENNReal.ofReal (Φ ‖s.indicator (1 : α → ℝ) x‖₊)) =
      s.indicator (fun _ ↦ ENNReal.ofReal (Φ 1)) := by
    ext x; by_cases hxs : x ∈ s <;> simp [hxs]
  rw [heq, lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμs

/-- Indicator function `1_s` of a finite-measure measurable set `s` in `OrliczFunLp Φ μ`. -/
def indicator (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α) (s : Set α)
    (hs : MeasurableSet s) (hμs : μ s < ∞) : OrliczFunLp Φ μ :=
  ofMemOrlicz (s.indicator (1 : α → ℝ)) (memOrlicz_indicator_one Φ μ hs hμs)

/-- Almost-everywhere representative of `OrliczFunLp.indicator Φ μ s hs hμs`. -/
theorem coeFn_indicator (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α) (s : Set α)
    (hs : MeasurableSet s) (hμs : μ s < ∞) :
    ⇑(indicator Φ μ s hs hμs) =ᵐ[μ] s.indicator (1 : α → ℝ) :=
  coeFn_ofMemOrlicz (s.indicator (1 : α → ℝ)) (memOrlicz_indicator_one Φ μ hs hμs)

/-- Exact Luxemburg norm of an indicator function in `OrliczFunLp Φ μ`: for `0 < μ s < ∞`,
`‖OrliczFunLp.indicator Φ μ s hs hμs‖ = (Φ.inv (1 / μ.real s))⁻¹`. -/
theorem norm_indicator (Φ : PaperLib.MusielakOrliczSeq.OrliczFun) (μ : Measure α)
    {s : Set α} (hs : MeasurableSet s) (hμ0 : 0 < μ s) (hμs : μ s < ∞) :
    ‖OrliczFunLp.indicator Φ μ s hs hμs‖ = (Φ.inv (1 / μ.real s))⁻¹ := by
  let m : ℝ := μ.real s
  have hm_pos : 0 < m := ENNReal.toReal_pos hμ0.ne' hμs.ne
  have hinv_pos : 0 < Φ.inv (1 / m) := Φ.inv_pos_of_pos (one_div_pos.mpr hm_pos)
  let c₀ : ℝ := (Φ.inv (1 / m))⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hinv_pos
  have hmod_formula : ∀ {c : ℝ}, 0 < c →
      orliczModular (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t))
        (fun x ↦ indicator Φ μ s hs hμs x / c) μ = ENNReal.ofReal (Φ c⁻¹ * m) := by
    intro c hc; rw [orliczModular_def]
    have hae : (fun x ↦ ENNReal.ofReal (Φ ‖indicator Φ μ s hs hμs x / c‖₊)) =ᵐ[μ]
        s.indicator (fun _ ↦ ENNReal.ofReal (Φ c⁻¹)) := by
      filter_upwards [coeFn_indicator Φ μ s hs hμs] with x hx
      change ENNReal.ofReal (Φ ‖indicator Φ μ s hs hμs x / c‖) =
        s.indicator (fun _ ↦ ENNReal.ofReal (Φ c⁻¹)) x
      rw [hx]; by_cases hxs : x ∈ s
      · simp [hxs, abs_of_pos hc]
      · simp [hxs]
    rw [lintegral_congr_ae hae, lintegral_indicator hs, lintegral_const,
      Measure.restrict_apply_univ, ENNReal.ofReal_mul (Φ.nonneg (inv_nonneg.mpr hc.le)),
      show ENNReal.ofReal m = μ s from ENNReal.ofReal_toReal hμs.ne]
  have hle : ‖indicator Φ μ s hs hμs‖ ≤ c₀ := by
    rw [norm_le_iff hc₀_pos, hmod_formula hc₀_pos]
    have hval : Φ c₀⁻¹ * m = 1 := by
      dsimp [c₀]; rw [inv_inv, Φ.apply_inv (one_div_nonneg.mpr hm_pos.le),
        one_div_mul_cancel hm_pos.ne']
    simp [hval]
  refine le_antisymm hle ?_
  have hr_pos : 0 < ‖indicator Φ μ s hs hμs‖ := norm_pos_iff.mpr fun hzero ↦ hμ0.ne' <| by
    have hae0 := (coeFn_indicator Φ μ s hs hμs).symm.trans (hzero ▸ coeFn_zero)
    rw [← nonpos_iff_eq_zero]
    exact (measure_mono (t := {x | s.indicator (1 : α → ℝ) x ≠ 0}) fun x hx ↦ by simp [hx]).trans_eq
      hae0
  have hmod_r := (norm_le_iff hr_pos).mp (le_refl ‖indicator Φ μ s hs hμs‖)
  rw [hmod_formula hr_pos, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hmod_r
  exact (inv_le_comm₀ hr_pos hinv_pos).mp <|
    (Φ.le_inv_iff (one_div_nonneg.mpr hm_pos.le) (inv_nonneg.mpr hr_pos.le)).mpr
      ((le_div_iff₀ hm_pos).mpr (by linarith))

/-- Pointwise dominance `∀ t ≥ 0, Ψ t ≤ Φ t` implies `eLuxemburgNorm` dominance. -/
theorem eLuxemburgNorm_le_of_le (μ : Measure α) {Φ Ψ : PaperLib.MusielakOrliczSeq.OrliczFun}
    (hle : ∀ t ≥ 0, Ψ t ≤ Φ t) (g : α → ℝ) :
    eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Ψ t)) g μ ≤
      eLuxemburgNorm (fun t : ℝ≥0 ↦ ENNReal.ofReal (Φ t)) g μ := by
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
  refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ iInf₂_le_of_le c hc (iInf_le _ ?_)
  exact (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (hle _ (NNReal.coe_nonneg _))).trans hint

/-- Continuous contractive linear inclusion `OrliczFunLp Φ μ →L[ℝ] OrliczFunLp Ψ μ` induced by
pointwise dominance `∀ t ≥ 0, Ψ t ≤ Φ t`. -/
@[expose] def inclusionOfLeCLM (μ : Measure α) {Φ Ψ : PaperLib.MusielakOrliczSeq.OrliczFun}
    (hle : ∀ t ≥ 0, Ψ t ≤ Φ t) : OrliczFunLp Φ μ →L[ℝ] OrliczFunLp Ψ μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨f.toAEEqFun, by
          rw [mem_orliczLpSubmodule_iff]
          exact (eLuxemburgNorm_le_of_le μ hle f).trans_lt f.eLuxemburgNorm_lt_top⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun f ↦ by
      rw [one_mul, norm_def, norm_def]
      exact ENNReal.toReal_mono f.eLuxemburgNorm_ne_top (eLuxemburgNorm_le_of_le μ hle f)

/-- `inclusionOfLeCLM` preserves the underlying `α →ₘ[μ] ℝ` equivalence class. -/
@[simp, grind =]
theorem toAEEqFun_inclusionOfLeCLM (μ : Measure α) {Φ Ψ : PaperLib.MusielakOrliczSeq.OrliczFun}
    (hle : ∀ t ≥ 0, Ψ t ≤ Φ t) (f : OrliczFunLp Φ μ) :
    (inclusionOfLeCLM μ hle f).toAEEqFun = f.toAEEqFun := rfl

/-- `inclusionOfLeCLM` is norm-contractive. -/
theorem norm_inclusionOfLeCLM_le (μ : Measure α) {Φ Ψ : PaperLib.MusielakOrliczSeq.OrliczFun}
    (hle : ∀ t ≥ 0, Ψ t ≤ Φ t) (f : OrliczFunLp Φ μ) : ‖inclusionOfLeCLM μ hle f‖ ≤ ‖f‖ :=
  ENNReal.toReal_mono f.eLuxemburgNorm_ne_top (eLuxemburgNorm_le_of_le μ hle f)

end OrliczFunLp
end OrliczBanachLattice

section Witnesses

/-- Concrete non-vacuity witness for `OrliczFunLp.norm_indicator` on `(ℝ, volume)`: the indicator
of `(0, 1)` in `L^{exp t - 1}(volume)` has Luxemburg norm `(Real.log 2)⁻¹`. -/
example :
    ‖OrliczFunLp.indicator PaperLib.MusielakOrliczSeq.OrliczFun.expSubOne volume
        (Set.Ioo (0 : ℝ) 1) measurableSet_Ioo (by simp [Real.volume_Ioo])‖ =
      (Real.log 2)⁻¹ := by
  rw [OrliczFunLp.norm_indicator _ _ measurableSet_Ioo (by simp [Real.volume_Ioo])
    (by simp [Real.volume_Ioo])]
  have hreal : (volume : Measure ℝ).real (Set.Ioo (0 : ℝ) 1) = 1 := by
    simp [measureReal_def, Real.volume_Ioo]
  rw [hreal, div_one, PaperLib.MusielakOrliczSeq.OrliczFun.inv_expSubOne zero_le_one,
    one_add_one_eq_two]

/-- Concrete non-vacuity witness for `OrliczFunLp.inclusionOfLeCLM`: `t ≤ exp t - 1` (`t ≥ 0`)
induces a nonzero contractive continuous linear inclusion
`L^{exp t - 1}(volume) →L[ℝ] L¹(volume)`. -/
example :
    ∃ T : OrliczFunLp PaperLib.MusielakOrliczSeq.OrliczFun.expSubOne (volume : Measure ℝ) →L[ℝ]
        OrliczFunLp (PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl) (volume : Measure ℝ),
      T ≠ 0 ∧ (∀ f, (T f).toAEEqFun = f.toAEEqFun) ∧ ∀ f, ‖T f‖ ≤ ‖f‖ := by
  let hle : ∀ t ≥ (0 : ℝ),
      PaperLib.MusielakOrliczSeq.OrliczFun.power 1 le_rfl t ≤
        PaperLib.MusielakOrliczSeq.OrliczFun.expSubOne t := fun t _ ↦ by
    simp only [PaperLib.MusielakOrliczSeq.OrliczFun.power_apply, Real.rpow_one,
      PaperLib.MusielakOrliczSeq.OrliczFun.expSubOne_apply]
    linarith [Real.add_one_le_exp t]
  let T := OrliczFunLp.inclusionOfLeCLM (volume : Measure ℝ) hle
  refine ⟨T, fun hT0 ↦ ?_, fun _ ↦ rfl, fun f ↦ OrliczFunLp.norm_inclusionOfLeCLM_le _ hle f⟩
  let g := OrliczFunLp.indicator PaperLib.MusielakOrliczSeq.OrliczFun.expSubOne
    (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) measurableSet_Ioo (by simp [Real.volume_Ioo])
  have hg_pos : 0 < ‖g‖ := by
    rw [OrliczFunLp.norm_indicator _ _ measurableSet_Ioo (by simp [Real.volume_Ioo])
      (by simp [Real.volume_Ioo])]
    have hreal : (volume : Measure ℝ).real (Set.Ioo (0 : ℝ) 1) = 1 := by
      simp [measureReal_def, Real.volume_Ioo]
    rw [hreal, div_one, PaperLib.MusielakOrliczSeq.OrliczFun.inv_expSubOne zero_le_one,
      one_add_one_eq_two]
    exact inv_pos.mpr (Real.log_pos one_lt_two)
  have hg0 : g = 0 := OrliczFunLp.toAEEqFun_injective <| by
    have hTg : (T g).toAEEqFun = 0 := congrArg OrliczFunLp.toAEEqFun (show T g = 0 by simp [hT0])
    change g.toAEEqFun = 0
    simpa [T] using hTg
  simp [hg0] at hg_pos

end Witnesses

end PaperLib.MeasureTheory
end
