/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.SpinHeatSym
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hilbert Space of Chiral Spinors and the Compact Spin Heat Operator

Given a finite spin frame cover `C : SpinFrameCover hdim o P S` of a closed oriented Riemannian
manifold `(M, g, o)` of dimension `4(k + 1)`, this module constructs the real `L²` Hilbert space
of smooth spinor sections by embedding `Π x : M, SpinSpace P x` isometrically into the
patch-indexed `L²` space `MeasureTheory.Lp (SpinPatchSpace C) 2 (riemannianVolume 𝓘(ℝ, E) M)`
using the `L²`-normalized partition-of-unity weights `spinL2Weight C r`.

## Main definitions and results

* `TauCeti.SmoothSpinor`, `TauCeti.SpinPatchSpace`, `TauCeti.SpinL2Ambient`,
  `TauCeti.SpinL2Subspace`: smooth spinor sections, patch fiber, ambient `L²` space, and closed
  subspace spanned by smooth spinors.
* `TauCeti.spinEmbed`, `TauCeti.spinToL2`, `TauCeti.smoothSpinorToSubspace`: isometric `L²`
  embedding whose range is dense in `SpinL2Subspace C`.
* `TauCeti.spinGradingH`: the bounded self-adjoint involutive `ℤ/2`-grading on `SpinL2Subspace C`.
* `TauCeti.spinHeatLift`, `TauCeti.spinHeatLift_inner`: integral lift of an ambient `L²` element
  to a `C^∞` spinor section, satisfying the reproducing-kernel identity
  `⟪spinHeatLift C t u x, v⟫_ℝ = ⟪u, spinToL2Linear C (kernelSpinor C ht x v)⟫_ℝ`.
* `TauCeti.spinHeatOpH`: the bounded, symmetric, `spinGradingH`-commuting, injective,
  Hilbert–Schmidt (hence compact) spin heat semigroup on `SpinL2Subspace C`.
* `TauCeti.hasSum_inner_spinHeatLift_mul`, `TauCeti.hasSum_spinNorm_spinHeatLift_sq`: exact
  Parseval / Mercer kernel sums for any Hilbert basis of `SpinL2Subspace C`.
-/

@[expose] public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace BigOperators

open TauCeti

namespace IndexTheory

open PaperLib.Geometry.IndexTheory (spinToFrame_eq_toLp frameToSpin_spinToFrame
  spinToFrame_frameToSpin SpinSpace spinGrading spinGrading_comp_self spinGrading_adjoint)

section SpinHilbertSpace

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ, E) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * (k + 1)}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * (k + 1)))}
  {Fpos : Type*} [NormedAddCommGroup Fpos] [InnerProductSpace ℂ Fpos] [FiniteDimensional ℂ Fpos]
  {Spos : M → Type*} [TopologicalSpace (TotalSpace Fpos Spos)]
  [∀ x, NormedAddCommGroup (Spos x)] [∀ x, InnerProductSpace ℂ (Spos x)]
  [FiberBundle Fpos Spos] [VectorBundle ℝ Fpos Spos] [VectorBundle ℂ Fpos Spos]
  [ContMDiffVectorBundle ∞ Fpos Spos 𝓘(ℝ, E)]
  {Fneg : Type*} [NormedAddCommGroup Fneg] [InnerProductSpace ℂ Fneg] [FiniteDimensional ℂ Fneg]
  {Sneg : M → Type*} [TopologicalSpace (TotalSpace Fneg Sneg)]
  [∀ x, NormedAddCommGroup (Sneg x)] [∀ x, InnerProductSpace ℂ (Sneg x)]
  [FiberBundle Fneg Sneg] [VectorBundle ℝ Fneg Sneg] [VectorBundle ℂ Fneg Sneg]
  [ContMDiffVectorBundle ∞ Fneg Sneg 𝓘(ℝ, E)]
  {Dpos : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ 1}
  {Dneg : differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯ Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯ 1}
  {hD : IsChiralSpinDiracPair o Dpos Dneg}

/-! ### 1. Smooth spinor sections `SmoothSpinor` -/

/-- Space of `C^∞` sections of `SpinSpace P = Spos ×ᵇ Sneg` over `M`. -/
abbrev SmoothSpinor (P : SpinHermitianPair hD) : Type _ :=
  { σ : Π x : M, SpinSpace P x // IsSmoothSpinor P ∞ σ }

theorem isSmoothSpinor_zero (P : SpinHermitianPair hD) :
    IsSmoothSpinor P ∞ (0 : Π x : M, SpinSpace P x) := by
  rw [isSmoothSpinor_iff_prod]
  exact ⟨(0 : Cₛ^∞⟮𝓘(ℝ, E); Fpos, Spos⟯).contMDiff,
    (0 : Cₛ^∞⟮𝓘(ℝ, E); Fneg, Sneg⟯).contMDiff⟩

theorem isSmoothSpinor_add (P : SpinHermitianPair hD)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P ∞ σ₁) (h₂ : IsSmoothSpinor P ∞ σ₂) :
    IsSmoothSpinor P ∞ (σ₁ + σ₂) := by
  rw [isSmoothSpinor_iff_prod] at h₁ h₂ ⊢
  exact ⟨fun x ↦ (h₁.1 x).add_section (h₂.1 x), fun x ↦ (h₁.2 x).add_section (h₂.2 x)⟩

theorem isSmoothSpinor_neg (P : SpinHermitianPair hD)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P ∞ σ) :
    IsSmoothSpinor P ∞ (-σ) := by
  rw [isSmoothSpinor_iff_prod] at hσ ⊢
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := (-1 : ℝ))).smul_section
      (hσ.1 x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        congrArg (TotalSpace.mk' Fpos y) (neg_one_smul ℝ (σ y).1).symm)
  · exact ((contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := (-1 : ℝ))).smul_section
      (hσ.2 x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        congrArg (TotalSpace.mk' Fneg y) (neg_one_smul ℝ (σ y).2).symm)

theorem isSmoothSpinor_sub_infty (P : SpinHermitianPair hD)
    {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P ∞ σ₁) (h₂ : IsSmoothSpinor P ∞ σ₂) :
    IsSmoothSpinor P ∞ (σ₁ - σ₂) := by
  rw [sub_eq_add_neg]
  exact isSmoothSpinor_add P h₁ (isSmoothSpinor_neg P h₂)

theorem isSmoothSpinor_smul_infty (P : SpinHermitianPair hD) (c : ℝ)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P ∞ σ) :
    IsSmoothSpinor P ∞ (c • σ) := by
  rw [isSmoothSpinor_iff_prod] at hσ ⊢
  exact ⟨fun x ↦ (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := c)).smul_section (hσ.1 x),
    fun x ↦ (contMDiffAt_const (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) (c := c)).smul_section (hσ.2 x)⟩

instance instAddCommGroupSmoothSpinor (P : SpinHermitianPair hD) :
    AddCommGroup (SmoothSpinor P) where
  zero := ⟨0, isSmoothSpinor_zero P⟩
  add σ₁ σ₂ := ⟨σ₁.1 + σ₂.1, isSmoothSpinor_add P σ₁.2 σ₂.2⟩
  neg σ := ⟨-σ.1, isSmoothSpinor_neg P σ.2⟩
  sub σ₁ σ₂ := ⟨σ₁.1 - σ₂.1, isSmoothSpinor_sub_infty P σ₁.2 σ₂.2⟩
  nsmul := @nsmulRec (SmoothSpinor P) ⟨⟨0, isSmoothSpinor_zero P⟩⟩
    ⟨fun σ₁ σ₂ ↦ ⟨σ₁.1 + σ₂.1, isSmoothSpinor_add P σ₁.2 σ₂.2⟩⟩
  zsmul := @zsmulRec (SmoothSpinor P) ⟨⟨0, isSmoothSpinor_zero P⟩⟩
    ⟨fun σ₁ σ₂ ↦ ⟨σ₁.1 + σ₂.1, isSmoothSpinor_add P σ₁.2 σ₂.2⟩⟩
    ⟨fun σ ↦ ⟨-σ.1, isSmoothSpinor_neg P σ.2⟩⟩
    (@nsmulRec (SmoothSpinor P) ⟨⟨0, isSmoothSpinor_zero P⟩⟩
      ⟨fun σ₁ σ₂ ↦ ⟨σ₁.1 + σ₂.1, isSmoothSpinor_add P σ₁.2 σ₂.2⟩⟩)
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)

instance instModuleRealSmoothSpinor (P : SpinHermitianPair hD) :
    Module ℝ (SmoothSpinor P) where
  smul c σ := ⟨c • σ.1, isSmoothSpinor_smul_infty P c σ.2⟩
  one_smul σ := Subtype.ext (one_smul ℝ σ.1)
  mul_smul a b σ := Subtype.ext (mul_smul a b σ.1)
  smul_zero c := Subtype.ext (smul_zero c)
  smul_add c σ₁ σ₂ := Subtype.ext (smul_add c σ₁.1 σ₂.1)
  add_smul a b σ := Subtype.ext (add_smul a b σ.1)
  zero_smul σ := Subtype.ext (zero_smul ℝ σ.1)

@[simp]
theorem SmoothSpinor.coe_zero (P : SpinHermitianPair hD) :
    ((0 : SmoothSpinor P) : Π x : M, SpinSpace P x) = 0 := rfl

@[simp]
theorem SmoothSpinor.coe_add (P : SpinHermitianPair hD) (σ₁ σ₂ : SmoothSpinor P) :
    ((σ₁ + σ₂ : SmoothSpinor P) : Π x : M, SpinSpace P x) = σ₁.1 + σ₂.1 := rfl

@[simp]
theorem SmoothSpinor.coe_sub (P : SpinHermitianPair hD) (σ₁ σ₂ : SmoothSpinor P) :
    ((σ₁ - σ₂ : SmoothSpinor P) : Π x : M, SpinSpace P x) = σ₁.1 - σ₂.1 := rfl

@[simp]
theorem SmoothSpinor.coe_neg (P : SpinHermitianPair hD) (σ : SmoothSpinor P) :
    ((-σ : SmoothSpinor P) : Π x : M, SpinSpace P x) = -σ.1 := rfl

@[simp]
theorem SmoothSpinor.coe_smul (P : SpinHermitianPair hD) (c : ℝ) (σ : SmoothSpinor P) :
    ((c • σ : SmoothSpinor P) : Π x : M, SpinSpace P x) = c • σ.1 := rfl

/-- Pointwise chirality grading `spinGrading` on `SmoothSpinor P`. -/
def SmoothSpinor.grading (P : SpinHermitianPair hD) : SmoothSpinor P →ₗ[ℝ] SmoothSpinor P where
  toFun σ := ⟨fun x ↦ spinGrading P x (σ.1 x), isSmoothSpinor_spinGrading P σ.2⟩
  map_add' σ₁ σ₂ := Subtype.ext (funext fun x ↦ by
    change spinGrading P x (σ₁.1 x + σ₂.1 x) =
      spinGrading P x (σ₁.1 x) + spinGrading P x (σ₂.1 x)
    rw [map_add])
  map_smul' c σ := Subtype.ext (funext fun x ↦ by
    change spinGrading P x (c • σ.1 x) = c • spinGrading P x (σ.1 x)
    rw [ContinuousLinearMap.map_smul_of_tower])

theorem SmoothSpinor.grading_grading (P : SpinHermitianPair hD) (σ : SmoothSpinor P) :
    SmoothSpinor.grading P (SmoothSpinor.grading P σ) = σ := by
  apply Subtype.ext; funext x
  change spinGrading P x (spinGrading P x (σ.1 x)) = σ.1 x
  rw [← ContinuousLinearMap.comp_apply, spinGrading_comp_self, ContinuousLinearMap.id_apply]

/-! ### 2. Weighted `L²` embedding and the Hilbert space `SpinL2Subspace` -/

/-- Fiber space of patch-indexed real spinor coordinate vectors, with `ℓ²` inner product. -/
abbrev SpinPatchSpace {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) : Type :=
  PiLp 2 (fun _ : Fin C.numPatches ↦ SpinCoordSpace Fpos Fneg)

/-- `L²`-normalized partition-of-unity weight `w_r(x) = ρ_r(x) / √(∑_j ρ_j(x)²)`. -/
def spinL2Weight {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (r : Fin C.numPatches) (x : M) : ℝ :=
  C.pou r x / Real.sqrt (∑ j : Fin C.numPatches, (C.pou j x) ^ 2)

theorem sum_spinPou_sq_pos {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (x : M) :
    0 < ∑ j : Fin C.numPatches, (C.pou j x) ^ 2 := by
  obtain ⟨i, hi⟩ := C.normCover.exists_mem_support x
  have hne : C.pou i x ≠ 0 := by
    change C.normCover.pou i x ≠ 0
    exact Function.mem_support.mp hi
  have hpos : 0 < (C.pou i x) ^ 2 := sq_pos_of_ne_zero hne
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ sq_nonneg (C.pou j x))
    (Finset.mem_univ i))

theorem spinL2Weight_nonneg {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (r : Fin C.numPatches) (x : M) :
    0 ≤ spinL2Weight C r x :=
  div_nonneg (C.pou.nonneg r x) (Real.sqrt_nonneg _)

@[simp]
theorem sum_spinL2Weight_sq {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (x : M) :
    ∑ r : Fin C.numPatches, (spinL2Weight C r x) ^ 2 = 1 := by
  have hpos := sum_spinPou_sq_pos C x
  have hterm : ∀ r : Fin C.numPatches,
      (spinL2Weight C r x) ^ 2 = (C.pou r x) ^ 2 / ∑ j : Fin C.numPatches, (C.pou j x) ^ 2 := by
    intro r
    rw [spinL2Weight, div_pow, Real.sq_sqrt hpos.le]
  simp_rw [hterm]
  rw [← Finset.sum_div, div_self hpos.ne']

theorem spinL2Weight_le_one {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (r : Fin C.numPatches) (x : M) :
    spinL2Weight C r x ≤ 1 := by
  have hsq : (spinL2Weight C r x) ^ 2 ≤ 1 := by
    rw [← sum_spinL2Weight_sq C x]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (spinL2Weight C j x)) (Finset.mem_univ r)
  have hnn := spinL2Weight_nonneg C r x
  nlinarith

theorem continuous_spinL2Weight {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (r : Fin C.numPatches) :
    Continuous (spinL2Weight C r) := by
  refine Continuous.div (C.pou r).2.continuous ?_
    fun x ↦ (Real.sqrt_pos.mpr (sum_spinPou_sq_pos C x)).ne'
  exact (continuous_finsetSum Finset.univ fun j _ ↦ (C.pou j).2.continuous.pow 2).sqrt

theorem spinL2Weight_eq_zero_of_notMem_tsupport {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (r : Fin C.numPatches) {x : M} (hx : x ∉ tsupport (C.pou r)) :
    spinL2Weight C r x = 0 := by
  rw [spinL2Weight, image_eq_zero_of_notMem_tsupport hx, zero_div]

theorem spinL2Weight_eq_zero_of_notMem_frameSet {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (r : Fin C.numPatches) {x : M} (hx : x ∉ (C.patch r).norm.frameSet) :
    spinL2Weight C r x = 0 :=
  spinL2Weight_eq_zero_of_notMem_tsupport C r fun hmem ↦
    hx ((C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hmem))

/-- Isometric pointwise embedding of a spinor section into `SpinPatchSpace C`. -/
def spinEmbed {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ : Π x : M, SpinSpace P x) (x : M) :
    SpinPatchSpace C :=
  WithLp.toLp 2 fun r : Fin C.numPatches ↦
    @dite _ (x ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _)
      (fun hx ↦ spinL2Weight C r x • spinToFrame (C.patch r) hx (σ x))
      (fun _ ↦ 0)

theorem spinEmbed_apply_of_mem {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ : Π x : M, SpinSpace P x)
    (r : Fin C.numPatches) {x : M} (hx : x ∈ (C.patch r).norm.frameSet) :
    spinEmbed C σ x r = spinL2Weight C r x • spinToFrame (C.patch r) hx (σ x) := by
  change (@dite _ (x ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _) _ _) = _
  simp only [hx, ↓reduceDIte]

theorem spinEmbed_apply_of_notMem {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ : Π x : M, SpinSpace P x)
    (r : Fin C.numPatches) {x : M} (hx : x ∉ (C.patch r).norm.frameSet) :
    spinEmbed C σ x r = 0 := by
  change (@dite _ (x ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _) _ _) = 0
  simp only [hx, ↓reduceDIte]

@[simp]
theorem spinEmbed_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (x : M) :
    spinEmbed C (0 : Π x : M, SpinSpace P x) x = 0 := by
  ext r a
  by_cases hx : x ∈ (C.patch r).norm.frameSet
  · rw [spinEmbed_apply_of_mem C _ r hx]; simp
  · rw [spinEmbed_apply_of_notMem C _ r hx]; simp

theorem spinEmbed_add {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ₁ σ₂ : Π x : M, SpinSpace P x) (x : M) :
    spinEmbed C (σ₁ + σ₂) x = spinEmbed C σ₁ x + spinEmbed C σ₂ x := by
  ext r a
  by_cases hx : x ∈ (C.patch r).norm.frameSet
  · simp only [PiLp.add_apply, spinEmbed_apply_of_mem C _ r hx, Pi.add_apply, map_add, smul_add]
  · simp only [PiLp.add_apply, spinEmbed_apply_of_notMem C _ r hx, add_zero]

theorem spinEmbed_sub {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ₁ σ₂ : Π x : M, SpinSpace P x) (x : M) :
    spinEmbed C (σ₁ - σ₂) x = spinEmbed C σ₁ x - spinEmbed C σ₂ x := by
  ext r a
  by_cases hx : x ∈ (C.patch r).norm.frameSet
  · simp only [PiLp.sub_apply, spinEmbed_apply_of_mem C _ r hx, Pi.sub_apply, map_sub, smul_sub]
  · simp only [PiLp.sub_apply, spinEmbed_apply_of_notMem C _ r hx, sub_zero]

theorem spinEmbed_smul {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (c : ℝ) (σ : Π x : M, SpinSpace P x) (x : M) :
    spinEmbed C (c • σ) x = c • spinEmbed C σ x := by
  ext r a
  by_cases hx : x ∈ (C.patch r).norm.frameSet
  · simp only [PiLp.smul_apply, spinEmbed_apply_of_mem C _ r hx, Pi.smul_apply, map_smul,
      smul_comm (spinL2Weight C r x) c]
  · simp only [PiLp.smul_apply, spinEmbed_apply_of_notMem C _ r hx, smul_zero]

private theorem inner_spinToFrame {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (Q : SpinFramePatch hdim o P S) {x : M} (hx : x ∈ Q.norm.frameSet)
    (u v : SpinSpace P x) :
    ⟪spinToFrame Q hx u, spinToFrame Q hx v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (Q.spinBasisAt hx).repr.inner_map_map u v

theorem inner_spinEmbed {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ₁ σ₂ : Π x : M, SpinSpace P x) (x : M) :
    ⟪spinEmbed C σ₁ x, spinEmbed C σ₂ x⟫_ℝ = ⟪σ₁ x, σ₂ x⟫_ℝ := by
  rw [PiLp.inner_apply]
  have hterm : ∀ r : Fin C.numPatches,
      ⟪spinEmbed C σ₁ x r, spinEmbed C σ₂ x r⟫_ℝ =
        (spinL2Weight C r x) ^ 2 * ⟪σ₁ x, σ₂ x⟫_ℝ := fun r ↦ by
    by_cases hx : x ∈ (C.patch r).norm.frameSet
    · rw [spinEmbed_apply_of_mem C σ₁ r hx, spinEmbed_apply_of_mem C σ₂ r hx,
        real_inner_smul_left, real_inner_smul_right, inner_spinToFrame (C.patch r) hx]
      ring
    · rw [spinEmbed_apply_of_notMem C σ₁ r hx, inner_zero_left,
        spinL2Weight_eq_zero_of_notMem_frameSet C r hx]
      ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, sum_spinL2Weight_sq, one_mul]

theorem norm_spinEmbed {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ : Π x : M, SpinSpace P x) (x : M) :
    ‖spinEmbed C σ x‖ = spinNorm P x (σ x) := by
  have hsq : ‖spinEmbed C σ x‖ ^ 2 = (spinNorm P x (σ x)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_spinEmbed, spinNorm_sq]
  have h1 := norm_nonneg (spinEmbed C σ x)
  have h2 := spinNorm_nonneg P x (σ x)
  nlinarith

theorem continuous_spinEmbed {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    Continuous (spinEmbed C σ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin C.numPatches ↦ SpinCoordSpace Fpos Fneg)).comp
    (continuous_pi fun r ↦ continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  by_cases hx₀ : x₀ ∈ (C.patch r).norm.frameSet
  · let Q := C.patch r
    have hcd := contDiffOn_spinToFrame_of_isSmoothSpinor Q hσ
    have hmd : ContinuousOn
        (fun x ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
          ⟪Q.spinFrame b (Q.norm.chartFromV (Q.norm.chartToV x)),
            σ (Q.norm.chartFromV (Q.norm.chartToV x))⟫_ℝ))
        Q.norm.frameSet :=
      (hcd.contMDiffOn.comp (Q.norm.contMDiffOn_chartToV.of_le (by simp))
        fun _ hx ↦ Q.norm.chartToV_mem_frameCoord hx).continuousOn
    have hframe : ContinuousAt
        (fun x ↦ WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
          ⟪Q.spinFrame b x, σ x⟫_ℝ)) x₀ := by
      refine (hmd.continuousAt (Q.norm.isOpen_frameSet.mem_nhds hx₀)).congr ?_
      filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
      rw [Q.norm.chartFromV_chartToV hx]
    have hmul : ContinuousAt (fun x ↦ spinL2Weight C r x •
        WithLp.toLp 2 (fun b : Fin (Module.finrank ℝ (Fpos × Fneg)) ↦
          ⟪Q.spinFrame b x, σ x⟫_ℝ)) x₀ :=
      (continuous_spinL2Weight C r).continuousAt.smul hframe
    refine hmul.congr ?_
    filter_upwards [Q.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
    change spinL2Weight C r x • WithLp.toLp 2 (fun b ↦ ⟪Q.spinFrame b x, σ x⟫_ℝ) =
      spinEmbed C σ x r
    rw [spinEmbed_apply_of_mem C σ r hx, spinToFrame_eq_toLp Q hx]
  · have hnot : x₀ ∉ tsupport (C.pou r) := fun hmem ↦
      hx₀ ((C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hmem))
    have hopen : IsOpen (tsupport (C.pou r))ᶜ := (isClosed_tsupport _).isOpen_compl
    refine (continuousAt_const (y := (0 : SpinCoordSpace Fpos Fneg))).congr ?_
    filter_upwards [hopen.mem_nhds hnot] with x hx
    change (0 : SpinCoordSpace Fpos Fneg) = spinEmbed C σ x r
    by_cases hxr : x ∈ (C.patch r).norm.frameSet
    · rw [spinEmbed_apply_of_mem C σ r hxr, spinL2Weight_eq_zero_of_notMem_tsupport C r hx,
        zero_smul]
    · rw [spinEmbed_apply_of_notMem C σ r hxr]

/-- Ambient `L²` Hilbert space of patch-indexed spinor-coordinate functions on `M`. -/
abbrev SpinL2Ambient {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :=
  MeasureTheory.Lp (SpinPatchSpace C) 2 (riemannianVolume 𝓘(ℝ, E) M)

theorem memLp_spinEmbed {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    MemLp (spinEmbed C σ) 2 (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_spinEmbed C hσ).continuousOn
  exact MemLp.of_bound (continuous_spinEmbed C hσ).aestronglyMeasurable B
    (ae_of_all _ fun x ↦ hB x (Set.mem_univ x))

/-- Embed a continuous spinor section into `SpinL2Ambient C`. -/
def spinToL2 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    SpinL2Ambient C :=
  (memLp_spinEmbed C hσ).toLp (spinEmbed C σ)

theorem spinToL2_ae_eq {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    (spinToL2 C hσ : M → SpinPatchSpace C) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] spinEmbed C σ :=
  MemLp.coeFn_toLp (memLp_spinEmbed C hσ)

theorem inner_spinToL2 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂) :
    ⟪spinToL2 C h₁, spinToL2 C h₂⟫_ℝ =
      ∫ x, ⟪σ₁ x, σ₂ x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [spinToL2_ae_eq C h₁, spinToL2_ae_eq C h₂] with x ha hb
  rw [ha, hb, inner_spinEmbed]

theorem norm_sq_spinToL2 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    ‖spinToL2 C hσ‖ ^ 2 =
      ∫ x, (spinNorm P x (σ x)) ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M := by
  rw [← real_inner_self_eq_norm_sq, inner_spinToL2]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (spinNorm_sq P x (σ x)).symm)

theorem spinToL2_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    spinToL2 C ((0 : SmoothSpinor P).2.of_le (by simp)) = 0 := by
  let h0 : IsSmoothSpinor P 0 (0 : SmoothSpinor P).1 := (0 : SmoothSpinor P).2.of_le (by simp)
  change spinToL2 C h0 = 0
  apply Lp.ext
  filter_upwards [spinToL2_ae_eq C h0, Lp.coeFn_zero (SpinPatchSpace C) 2
    (riemannianVolume 𝓘(ℝ, E) M)] with x ha hb
  rw [ha, hb]
  exact spinEmbed_zero C x

theorem spinToL2_add {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂)
    (h₁₂ : IsSmoothSpinor P 0 (σ₁ + σ₂)) :
    spinToL2 C h₁₂ = spinToL2 C h₁ + spinToL2 C h₂ := by
  apply Lp.ext
  filter_upwards [spinToL2_ae_eq C h₁₂, spinToL2_ae_eq C h₁, spinToL2_ae_eq C h₂,
    Lp.coeFn_add (spinToL2 C h₁) (spinToL2 C h₂)] with x ha hb hc hd
  rw [ha, hd, Pi.add_apply, hb, hc, spinEmbed_add]

theorem spinToL2_sub {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂)
    (h₁₂ : IsSmoothSpinor P 0 (σ₁ - σ₂)) :
    spinToL2 C h₁₂ = spinToL2 C h₁ - spinToL2 C h₂ := by
  apply Lp.ext
  filter_upwards [spinToL2_ae_eq C h₁₂, spinToL2_ae_eq C h₁, spinToL2_ae_eq C h₂,
    Lp.coeFn_sub (spinToL2 C h₁) (spinToL2 C h₂)] with x ha hb hc hd
  rw [ha, hd, Pi.sub_apply, hb, hc, spinEmbed_sub]

theorem spinToL2_smul {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (c : ℝ) {σ : Π x : M, SpinSpace P x}
    (hσ : IsSmoothSpinor P 0 σ) (hcσ : IsSmoothSpinor P 0 (c • σ)) :
    spinToL2 C hcσ = c • spinToL2 C hσ := by
  apply Lp.ext
  filter_upwards [spinToL2_ae_eq C hcσ, spinToL2_ae_eq C hσ,
    Lp.coeFn_smul c (spinToL2 C hσ)] with x ha hb hc
  rw [ha, hc, Pi.smul_apply, hb, spinEmbed_smul]

theorem eq_of_spinToL2_eq {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {σ₁ σ₂ : Π x : M, SpinSpace P x}
    (h₁ : IsSmoothSpinor P 0 σ₁) (h₂ : IsSmoothSpinor P 0 σ₂)
    (heq : spinToL2 C h₁ = spinToL2 C h₂) : σ₁ = σ₂ := by
  have hsub : IsSmoothSpinor P 0 (σ₁ - σ₂) := isSmoothSpinor_sub h₁ h₂
  have hzero : spinToL2 C hsub = 0 := by
    rw [spinToL2_sub C h₁ h₂ hsub, heq, sub_self]
  have hint : ∫ x, ⟪(σ₁ - σ₂) x, (σ₁ - σ₂) x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    rw [← inner_spinToL2 C hsub hsub, hzero, inner_zero_left]
  exact sub_eq_zero.mp (eq_zero_of_integral_spinInner_self_eq_zero P hsub hint)

/-- Linear embedding of `SmoothSpinor P` into `SpinL2Ambient C`. -/
def spinToL2Linear {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) : SmoothSpinor P →ₗ[ℝ] SpinL2Ambient C where
  toFun σ := spinToL2 C (σ.2.of_le (by simp))
  map_add' σ₁ σ₂ := spinToL2_add C (σ₁.2.of_le (by simp))
    (σ₂.2.of_le (by simp)) ((σ₁ + σ₂).2.of_le (by simp))
  map_smul' c σ := spinToL2_smul C c (σ.2.of_le (by simp))
    ((c • σ).2.of_le (by simp))

/-- The closed `L²` Hilbert subspace generated by smooth spinor sections. -/
abbrev SpinL2Subspace {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) : Submodule ℝ (SpinL2Ambient C) :=
  (LinearMap.range (spinToL2Linear C)).topologicalClosure

/-- Embed a `SmoothSpinor P` into `SpinL2Subspace C`. -/
def smoothSpinorToSubspace {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ : SmoothSpinor P) : SpinL2Subspace C :=
  ⟨spinToL2Linear C σ, Submodule.le_topologicalClosure _ ⟨σ, rfl⟩⟩

theorem smoothSpinorToSubspace_val {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ : SmoothSpinor P) :
    (smoothSpinorToSubspace C σ : SpinL2Ambient C) = spinToL2 C (σ.2.of_le (by simp)) :=
  rfl

@[simp]
theorem smoothSpinorToSubspace_zero {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    smoothSpinorToSubspace C 0 = 0 := by
  ext1; exact (spinToL2Linear C).map_zero

theorem smoothSpinorToSubspace_add {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ₁ σ₂ : SmoothSpinor P) :
    smoothSpinorToSubspace C (σ₁ + σ₂) =
      smoothSpinorToSubspace C σ₁ + smoothSpinorToSubspace C σ₂ := by
  ext1; exact (spinToL2Linear C).map_add σ₁ σ₂

theorem smoothSpinorToSubspace_sub {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ₁ σ₂ : SmoothSpinor P) :
    smoothSpinorToSubspace C (σ₁ - σ₂) =
      smoothSpinorToSubspace C σ₁ - smoothSpinorToSubspace C σ₂ := by
  ext1; exact (spinToL2Linear C).map_sub σ₁ σ₂

theorem smoothSpinorToSubspace_smul {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (c : ℝ) (σ : SmoothSpinor P) :
    smoothSpinorToSubspace C (c • σ) = c • smoothSpinorToSubspace C σ := by
  ext1; exact (spinToL2Linear C).map_smul c σ

theorem inner_smoothSpinorToSubspace {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (σ₁ σ₂ : SmoothSpinor P) :
    ⟪smoothSpinorToSubspace C σ₁, smoothSpinorToSubspace C σ₂⟫_ℝ =
      ∫ x, ⟪σ₁.1 x, σ₂.1 x⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M :=
  inner_spinToL2 C (σ₁.2.of_le (by simp)) (σ₂.2.of_le (by simp))

theorem norm_sq_smoothSpinorToSubspace {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (σ : SmoothSpinor P) :
    ‖smoothSpinorToSubspace C σ‖ ^ 2 =
      ∫ x, (spinNorm P x (σ.1 x)) ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M :=
  norm_sq_spinToL2 C (σ.2.of_le (by simp))

theorem smoothSpinorToSubspace_injective {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) :
    Function.Injective (smoothSpinorToSubspace C) := fun σ₁ σ₂ h ↦ by
  apply Subtype.ext
  exact eq_of_spinToL2_eq C (σ₁.2.of_le (by simp)) (σ₂.2.of_le (by simp))
    (congrArg Subtype.val h)

theorem dense_range_smoothSpinorToSubspace {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) :
    Dense (Set.range (smoothSpinorToSubspace C)) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hu : (u : SpinL2Ambient C) ∈ closure (LinearMap.range (spinToL2Linear C) :
      Set (SpinL2Ambient C)) := u.2
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨σ, rfl⟩ := hy
  exact ⟨smoothSpinorToSubspace C σ, ⟨σ, rfl⟩, hdist⟩

theorem eq_of_smoothSpinorToSubspace_eq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} {W : Type*} [TopologicalSpace W] [T2Space W]
    (C : SpinFrameCover hdim o P S) {f g : SpinL2Subspace C → W}
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ σ : SmoothSpinor P,
      f (smoothSpinorToSubspace C σ) = g (smoothSpinorToSubspace C σ)) : f = g :=
  hf.ext_on (dense_range_smoothSpinorToSubspace C) hg (by rintro _ ⟨σ, rfl⟩; exact heq σ)

theorem eq_zero_of_inner_smoothSpinorToSubspace_eq_zero {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {u : SpinL2Subspace C}
    (h : ∀ σ : SmoothSpinor P, ⟪u, smoothSpinorToSubspace C σ⟫_ℝ = 0) :
    u = 0 := by
  have heq : (fun v : SpinL2Subspace C ↦ ⟪u, v⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    eq_of_smoothSpinorToSubspace_eq C (continuous_const.inner continuous_id) continuous_const h
  exact inner_self_eq_zero.mp (congrFun heq u)

theorem isSymmetric_of_smoothSpinorToSubspace {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (T : SpinL2Subspace C →L[ℝ] SpinL2Subspace C)
    (h : ∀ σ₁ σ₂ : SmoothSpinor P,
      ⟪T (smoothSpinorToSubspace C σ₁), smoothSpinorToSubspace C σ₂⟫_ℝ =
        ⟪smoothSpinorToSubspace C σ₁, T (smoothSpinorToSubspace C σ₂)⟫_ℝ) :
    T.toLinearMap.IsSymmetric := by
  intro u v
  have h1 : ∀ σ₁ : SmoothSpinor P,
      ⟪T (smoothSpinorToSubspace C σ₁), v⟫_ℝ = ⟪smoothSpinorToSubspace C σ₁, T v⟫_ℝ := fun σ₁ ↦ by
    have heq : (fun w : SpinL2Subspace C ↦ ⟪T (smoothSpinorToSubspace C σ₁), w⟫_ℝ) =
        fun w ↦ ⟪smoothSpinorToSubspace C σ₁, T w⟫_ℝ :=
      eq_of_smoothSpinorToSubspace_eq C (continuous_const.inner continuous_id)
        (continuous_const.inner T.continuous) (fun σ₂ ↦ h σ₁ σ₂)
    exact congrFun heq v
  have h2 : (fun w : SpinL2Subspace C ↦ ⟪T w, v⟫_ℝ) = fun w ↦ ⟪w, T v⟫_ℝ :=
    eq_of_smoothSpinorToSubspace_eq C (T.continuous.inner continuous_const)
      (continuous_id.inner continuous_const) h1
  exact congrFun h2 u

/-! ### 3. The chirality grading involution `spinGradingH` on `SpinL2Subspace` -/

/-- Dense subspace of `SpinL2Subspace C` consisting of `L^2` classes of smooth spinors. -/
def spinSmoothDenseSub {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) : Submodule ℝ (SpinL2Subspace C) :=
  (LinearMap.range (spinToL2Linear C)).comap (SpinL2Subspace C).subtype

private theorem dense_spinSmoothDenseSub {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) :
    Dense (spinSmoothDenseSub C : Set (SpinL2Subspace C)) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨σ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
    (dense_range_smoothSpinorToSubspace C u) ε hε
  exact ⟨smoothSpinorToSubspace C σ, ⟨σ, rfl⟩, hdist⟩

private theorem norm_spinGradingSection_eq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (σ : SmoothSpinor P) :
    ‖smoothSpinorToSubspace C (SmoothSpinor.grading P σ)‖ =
      ‖smoothSpinorToSubspace C σ‖ := by
  have hsq : ‖smoothSpinorToSubspace C (SmoothSpinor.grading P σ)‖ ^ 2 =
      ‖smoothSpinorToSubspace C σ‖ ^ 2 := by
    rw [norm_sq_smoothSpinorToSubspace, norm_sq_smoothSpinorToSubspace]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [spinNorm_sq, spinNorm_sq]
    change ⟪spinGrading P x (σ.1 x), spinGrading P x (σ.1 x)⟫_ℝ = ⟪σ.1 x, σ.1 x⟫_ℝ
    rw [spinGrading_adjoint, ← ContinuousLinearMap.comp_apply, spinGrading_comp_self,
      ContinuousLinearMap.id_apply]
  have h1 := norm_nonneg (smoothSpinorToSubspace C (SmoothSpinor.grading P σ))
  have h2 := norm_nonneg (smoothSpinorToSubspace C σ)
  nlinarith

private theorem choose_spinSmoothDenseSub_add {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (u v : spinSmoothDenseSub C) :
    Classical.choose (u + v).2 = Classical.choose u.2 + Classical.choose v.2 := by
  apply smoothSpinorToSubspace_injective C
  apply Subtype.ext
  exact (Classical.choose_spec (u + v).2).trans
    ((congrArg₂ (· + ·) (Classical.choose_spec u.2).symm
      (Classical.choose_spec v.2).symm).trans
      ((spinToL2Linear C).map_add (Classical.choose u.2) (Classical.choose v.2)).symm)

private theorem choose_spinSmoothDenseSub_smul {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (c : ℝ) (u : spinSmoothDenseSub C) :
    Classical.choose (c • u).2 = c • Classical.choose u.2 := by
  apply smoothSpinorToSubspace_injective C
  apply Subtype.ext
  exact (Classical.choose_spec (c • u).2).trans
    ((congrArg (c • ·) (Classical.choose_spec u.2).symm).trans
      ((spinToL2Linear C).map_smul c (Classical.choose u.2)).symm)

/-- Chirality grading as an `ℝ`-linear map on the dense smooth subspace `spinSmoothDenseSub C`. -/
def spinGradingDenseLM {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    spinSmoothDenseSub C →ₗ[ℝ] SpinL2Subspace C where
  toFun u := smoothSpinorToSubspace C (SmoothSpinor.grading P (Classical.choose u.2))
  map_add' u v := by
    rw [choose_spinSmoothDenseSub_add C u v, map_add, smoothSpinorToSubspace_add]
  map_smul' c u := by
    have h1 : SmoothSpinor.grading P (Classical.choose (c • u).2) =
        c • SmoothSpinor.grading P (Classical.choose u.2) :=
      (congrArg (SmoothSpinor.grading P) (choose_spinSmoothDenseSub_smul C c u)).trans
        ((SmoothSpinor.grading P).map_smul c (Classical.choose u.2))
    exact (congrArg (smoothSpinorToSubspace C) h1).trans
      (smoothSpinorToSubspace_smul C c _)

theorem norm_spinGradingDenseLM_le {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (u : spinSmoothDenseSub C) :
    ‖spinGradingDenseLM C u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  have heq : smoothSpinorToSubspace C (Classical.choose u.2) = u.1 := by
    apply Subtype.ext
    exact Classical.choose_spec u.2
  change ‖smoothSpinorToSubspace C (SmoothSpinor.grading P (Classical.choose u.2))‖ ≤ ‖u.1‖
  exact le_of_eq ((norm_spinGradingSection_eq C (Classical.choose u.2)).trans (congrArg norm heq))

/-- Bounded chirality grading operator on the dense smooth subspace `spinSmoothDenseSub C`. -/
def spinGradingDenseCLM {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    spinSmoothDenseSub C →L[ℝ] SpinL2Subspace C :=
  LinearMap.mkContinuous (spinGradingDenseLM C) 1 (norm_spinGradingDenseLM_le C)

/-- The bounded self-adjoint involutive `ℤ/2`-grading operator on `SpinL2Subspace C`. -/
def spinGradingH {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) : SpinL2Subspace C →L[ℝ] SpinL2Subspace C :=
  (spinGradingDenseCLM C).extend (spinSmoothDenseSub C).subtypeL

theorem spinGradingH_smoothSpinorToSubspace {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (σ : SmoothSpinor P) :
    spinGradingH C (smoothSpinorToSubspace C σ) =
      smoothSpinorToSubspace C (SmoothSpinor.grading P σ) := by
  let u : spinSmoothDenseSub C := ⟨smoothSpinorToSubspace C σ, ⟨σ, rfl⟩⟩
  change spinGradingH C ((spinSmoothDenseSub C).subtypeL u) = _
  rw [spinGradingH, ContinuousLinearMap.extend_eq (spinGradingDenseCLM C)
    (dense_spinSmoothDenseSub C).denseRange_val
    isUniformEmbedding_subtype_val.isUniformInducing u]
  change smoothSpinorToSubspace C (SmoothSpinor.grading P (Classical.choose u.2)) =
    smoothSpinorToSubspace C (SmoothSpinor.grading P σ)
  congr 2
  apply smoothSpinorToSubspace_injective C
  apply Subtype.ext
  exact Classical.choose_spec u.2

@[simp]
theorem spinGradingH_comp_self {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    (spinGradingH C).comp (spinGradingH C) = ContinuousLinearMap.id ℝ (SpinL2Subspace C) := by
  apply ContinuousLinearMap.ext; intro u
  refine congrFun (eq_of_smoothSpinorToSubspace_eq C
    ((spinGradingH C).comp (spinGradingH C)).continuous continuous_id fun σ ↦ ?_) u
  simp only [ContinuousLinearMap.comp_apply, id_eq, spinGradingH_smoothSpinorToSubspace,
    SmoothSpinor.grading_grading]

theorem spinGradingH_apply_spinGradingH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) (u : SpinL2Subspace C) :
    spinGradingH C (spinGradingH C u) = u :=
  congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u) (spinGradingH_comp_self C)

theorem isSymmetric_spinGradingH {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) :
    (spinGradingH C).toLinearMap.IsSymmetric := by
  refine isSymmetric_of_smoothSpinorToSubspace C (spinGradingH C) fun σ₁ σ₂ ↦ ?_
  rw [spinGradingH_smoothSpinorToSubspace, spinGradingH_smoothSpinorToSubspace,
    inner_smoothSpinorToSubspace, inner_smoothSpinorToSubspace]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact spinGrading_adjoint P x (σ₁.1 x) (σ₂.1 x)

theorem norm_spinGradingH {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (u : SpinL2Subspace C) :
    ‖spinGradingH C u‖ = ‖u‖ := by
  have hsq : ‖spinGradingH C u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have hsym : ⟪spinGradingH C u, spinGradingH C u⟫_ℝ =
        ⟪u, spinGradingH C (spinGradingH C u)⟫_ℝ :=
      isSymmetric_spinGradingH C u (spinGradingH C u)
    rw [hsym, spinGradingH_apply_spinGradingH]
  have h1 := norm_nonneg (spinGradingH C u)
  have h2 := norm_nonneg u
  nlinarith

/-! ### 4. The integral lift `spinHeatLift` and reproducing-kernel identity -/

private theorem eq_of_forall_spinInner_eq {P : SpinHermitianPair hD} {x : M}
    {u w : SpinSpace P x} (h : ∀ v : SpinSpace P x, ⟪u, v⟫_ℝ = ⟪w, v⟫_ℝ) : u = w := by
  have h0 : ⟪u - w, u - w⟫_ℝ = 0 := by
    rw [inner_sub_left, h (u - w), sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Smooth kernel slice `y ↦ spinHeatKernel C t y x v` viewed as a `SmoothSpinor P`. -/
def kernelSpinor {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) (x : M) (v : SpinSpace P x) :
    SmoothSpinor P :=
  ⟨fun y ↦ spinHeatKernel C t y x v, isSmoothSpinor_spinHeatKernel_x C ht x v⟩

/-- Lift a patch-valued function `f : M → SpinPatchSpace C` to a spinor section by integrating
against `spinHeatKernel C t` with the `L²`-normalized partition weights `spinL2Weight C r`. -/
def spinHeatLift {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) (t : ℝ) (f : M → SpinPatchSpace C) :
    Π x : M, SpinSpace P x :=
  fun x ↦ ∑ r : Fin C.numPatches,
    ∫ y, spinL2Weight C r y •
      (@dite _ (y ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _)
        (fun hy ↦ spinHeatKernel C t x y (frameToSpin (C.patch r) hy (f y r)))
        (fun _ ↦ 0)) ∂riemannianVolume 𝓘(ℝ, E) M

private theorem integrable_spinL2Weight_smul_coord {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (r : Fin C.numPatches) (u : SpinL2Ambient C) :
    Integrable (fun y ↦ spinL2Weight C r y • ((u : M → SpinPatchSpace C) y r))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hu_int : Integrable (u : M → SpinPatchSpace C) (riemannianVolume 𝓘(ℝ, E) M) :=
    (Lp.memLp u).integrable one_le_two
  let pr : SpinPatchSpace C →L[ℝ] SpinCoordSpace Fpos Fneg :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ v r
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hur : Integrable (fun y ↦ (u : M → SpinPatchSpace C) y r) (riemannianVolume 𝓘(ℝ, E) M) :=
    pr.integrable_comp hu_int
  refine hur.norm.mono'
    ((continuous_spinL2Weight C r).aestronglyMeasurable.smul hur.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (spinL2Weight_nonneg C r y)]
  exact mul_le_of_le_one_left (norm_nonneg _) (spinL2Weight_le_one C r y)

private theorem integrable_spinKernelInFrame_heatKernel_apply {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t)
    {u₀ : EuclideanSpace ℝ (Fin (4 * (k + 1)))} (hu₀ : u₀ ∈ Qx.norm.frameCoord)
    {g : M → SpinCoordSpace Fpos Fneg}
    (hg_int : Integrable g (riemannianVolume 𝓘(ℝ, E) M))
    (hg_supp : ∀ y : M, y ∉ tsupport (C.pou r) → g y = 0) :
    Integrable (fun y ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t) u₀ y (g y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let N₀ : ℕ := 2 * (k + 1) + 3
  have hk_eq : spinHeatKernel C t = spinHeatKernelApprox C N₀ t :=
    funext fun x ↦ funext fun y ↦ spinHeatKernel_def C t x y
  have hmeas : AEStronglyMeasurable
      (fun y ↦ spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t) u₀ y (g y))
      (riemannianVolume 𝓘(ℝ, E) M) := by
    rw [hk_eq]
    exact aestronglyMeasurable_spinKernelInFrame_spinHeatKernelApprox_apply C (by omega) (by omega)
      Qx r ht hu₀ hg_int.aestronglyMeasurable hg_supp
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_iteratedFDeriv_spinHeatKernelApprox_on_Icc C
    (N := N₀) (m := 0) (by omega) (by omega) ht le_rfl Qx (C.patch r)
    (isCompact_singleton (x := u₀)) (Set.singleton_subset_iff.mpr hu₀)
    (isCompact_tsupport_chartToV_spin C r) (tsupport_chartToV_subset_frameCoord_spin C r)
  refine (hg_int.norm.const_mul B).mono' hmeas (ae_of_all _ fun y ↦ ?_)
  by_cases hy : y ∈ tsupport (C.pou r)
  · have hy_fr : y ∈ (C.patch r).norm.frameSet :=
      (C.patch r).norm.baseSet_subset_frameSet (C.normCover.tsupport_subset_baseSet r hy)
    have h0 := hB t ⟨le_rfl, le_rfl⟩ u₀ rfl ((C.patch r).norm.chartToV y) ⟨y, hy, rfl⟩ 0 le_rfl
    rw [norm_iteratedFDeriv_zero, (C.patch r).norm.chartFromV_chartToV hy_fr] at h0
    rw [hk_eq]
    exact (ContinuousLinearMap.le_opNorm _ (g y)).trans
      (mul_le_mul_of_nonneg_right h0 (norm_nonneg _))
  · rw [hg_supp y hy, map_zero, norm_zero, mul_zero]

private theorem spinHeatLift_term_eq_frameToSpin {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (Qx : SpinFramePatch hdim o P S) (r : Fin C.numPatches) (t : ℝ)
    (f : M → SpinPatchSpace C) {x : M} (hx : x ∈ Qx.norm.frameSet) (y : M) :
    spinL2Weight C r y •
      (@dite _ (y ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _)
        (fun hy ↦ spinHeatKernel C t x y (frameToSpin (C.patch r) hy (f y r)))
        (fun _ ↦ 0)) =
    frameToSpin Qx hx
      (spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t) (Qx.norm.chartToV x) y
        (spinL2Weight C r y • f y r)) := by
  have hu : Qx.norm.chartToV x ∈ Qx.norm.frameCoord := Qx.norm.chartToV_mem_frameCoord hx
  by_cases hy : y ∈ (C.patch r).norm.frameSet
  · rw [spinKernelInFrame_of_mem Qx (C.patch r) _ hu hy, map_smul, map_smul]
    have h1 := spinToFrame_kernel_apply_eq Qx (C.patch r) (spinHeatKernel C t) hu hy
      (frameToSpin (C.patch r) hy (f y r))
    have hcongr : ∀ {x' : M} (hx' : x' ∈ Qx.norm.frameSet), x' = x →
        spinToFrame Qx hx' (spinHeatKernel C t x' y (frameToSpin (C.patch r) hy (f y r))) =
          spinToFrame Qx hx (spinHeatKernel C t x y (frameToSpin (C.patch r) hy (f y r))) := by
      rintro _ _ rfl; rfl
    rw [hcongr _ (Qx.norm.chartFromV_chartToV hx), spinToFrame_frameToSpin] at h1
    have h2 : frameToSpin Qx hx (spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t)
          (Qx.norm.chartToV x) y (f y r)) =
        spinHeatKernel C t x y (frameToSpin (C.patch r) hy (f y r)) := by
      rw [← h1, frameToSpin_spinToFrame]
    simp only [hy, ↓reduceDIte]
    rw [← spinKernelInFrame_of_mem Qx (C.patch r) _ hu hy, h2]
  · rw [spinKernelInFrame_of_not_mem Qx (C.patch r) _ (fun h ↦ hy h.2), zero_apply, map_zero]
    simp only [hy, ↓reduceDIte, smul_zero]

private theorem integrable_spinHeatLift_term {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    (r : Fin C.numPatches) {t : ℝ} (ht : 0 < t) (u : SpinL2Ambient C) (x : M) :
    Integrable (fun y ↦ spinL2Weight C r y •
      (@dite _ (y ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _)
        (fun hy ↦ spinHeatKernel C t x y
          (frameToSpin (C.patch r) hy ((u : M → SpinPatchSpace C) y r)))
        (fun _ ↦ 0)))
      (riemannianVolume 𝓘(ℝ, E) M) := by
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  have heq : (fun y ↦ spinL2Weight C r y •
      (@dite _ (y ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _)
        (fun hy ↦ spinHeatKernel C t x y
          (frameToSpin (C.patch r) hy ((u : M → SpinPatchSpace C) y r)))
        (fun _ ↦ 0))) =
      fun y ↦ frameToSpin Qx hx
        (spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t) (Qx.norm.chartToV x) y
          (spinL2Weight C r y • ((u : M → SpinPatchSpace C) y r))) :=
    funext fun y ↦ spinHeatLift_term_eq_frameToSpin C Qx r t (u : M → SpinPatchSpace C) hx y
  rw [heq]
  exact (frameToSpin Qx hx).integrable_comp
    (integrable_spinKernelInFrame_heatKernel_apply C Qx r ht (Qx.norm.chartToV_mem_frameCoord hx)
      (integrable_spinL2Weight_smul_coord C r u)
      (fun y hy ↦ by rw [spinL2Weight_eq_zero_of_notMem_tsupport C r hy, zero_smul]))

/-- **Master reproducing-kernel identity**: for every `u : SpinL2Ambient C`, `t > 0`, `x : M`,
and `v : SpinSpace P x`,
`⟪spinHeatLift C t u x, v⟫_ℝ = ⟪u, spinToL2Linear C (kernelSpinor C ht x v)⟫_ℝ`. -/
theorem spinHeatLift_inner {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t)
    (u : SpinL2Ambient C) (x : M) (v : SpinSpace P x) :
    ⟪spinHeatLift C t (u : M → SpinPatchSpace C) x, v⟫_ℝ =
      ⟪u, spinToL2Linear C (kernelSpinor C ht x v)⟫_ℝ := by
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  let L : SpinSpace P x →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.id ℝ _)
  have hL : ∀ w : SpinSpace P x, L w = ⟪w, v⟫_ℝ := fun w ↦ by
    change ⟪v, w⟫_ℝ = ⟪w, v⟫_ℝ
    exact (real_inner_comm v w).symm
  rw [← hL, spinHeatLift, map_sum]
  have hpt : ∀ (r : Fin C.numPatches) (y : M),
      L (spinL2Weight C r y •
          (@dite _ (y ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _)
            (fun hy ↦ spinHeatKernel C t x y (frameToSpin (C.patch r) hy
              ((u : M → SpinPatchSpace C) y r)))
            (fun _ ↦ 0))) =
        ⟪(u : M → SpinPatchSpace C) y r,
          spinEmbed C (kernelSpinor C ht x v).1 y r⟫_ℝ := fun r y ↦ by
    rw [hL]
    by_cases hy : y ∈ (C.patch r).norm.frameSet
    · simp only [hy, ↓reduceDIte]
      rw [real_inner_smul_left, spinInner_apply_left, spinKernelAdjoint_spinHeatKernel C ht x y,
        ← inner_spinToFrame (C.patch r) hy, spinToFrame_frameToSpin,
        spinEmbed_apply_of_mem C _ r hy, real_inner_smul_right]
      rfl
    · simp only [hy, ↓reduceDIte, smul_zero, inner_zero_left,
        spinEmbed_apply_of_notMem C _ r hy, inner_zero_right]
  have hterm : ∀ r : Fin C.numPatches,
      L (∫ y, spinL2Weight C r y •
          (@dite _ (y ∈ (C.patch r).norm.frameSet) (Classical.propDecidable _)
            (fun hy ↦ spinHeatKernel C t x y (frameToSpin (C.patch r) hy
              ((u : M → SpinPatchSpace C) y r)))
            (fun _ ↦ 0)) ∂riemannianVolume 𝓘(ℝ, E) M) =
        ∫ y, ⟪(u : M → SpinPatchSpace C) y r,
          spinEmbed C (kernelSpinor C ht x v).1 y r⟫_ℝ ∂riemannianVolume 𝓘(ℝ, E) M := fun r ↦ by
    rw [← L.integral_comp_comm (integrable_spinHeatLift_term C r ht u x)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ hpt r y)
  have hint_r : ∀ r : Fin C.numPatches,
      Integrable (fun y ↦ ⟪(u : M → SpinPatchSpace C) y r,
        spinEmbed C (kernelSpinor C ht x v).1 y r⟫_ℝ) (riemannianVolume 𝓘(ℝ, E) M) := fun r ↦
    (L.integrable_comp (integrable_spinHeatLift_term C r ht u x)).congr
      (ae_of_all _ fun y ↦ hpt r y)
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r,
    ← integral_finsetSum Finset.univ (fun r _ ↦ hint_r r), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [spinToL2_ae_eq C ((kernelSpinor C ht x v).2.of_le zero_le)] with y hy
  change ∑ r, ⟪(u : M → SpinPatchSpace C) y r,
      spinEmbed C (kernelSpinor C ht x v).1 y r⟫_ℝ =
    ⟪(u : M → SpinPatchSpace C) y,
      (spinToL2 C ((kernelSpinor C ht x v).2.of_le zero_le) : M → SpinPatchSpace C) y⟫_ℝ
  rw [PiLp.inner_apply, hy]

/-- Every `L²` element lifts under `spinHeatLift C t` (`t > 0`) to a `C^∞` spinor section. -/
theorem isSmoothSpinor_spinHeatLift {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) (u : SpinL2Ambient C) :
    IsSmoothSpinor P ∞ (spinHeatLift C t (u : M → SpinPatchSpace C)) := by
  refine isSmoothSpinor_of_forall_frame (hdim := hdim) (o := o) (S := S) le_rfl fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  let F : EuclideanSpace ℝ (Fin (4 * (k + 1))) → SpinCoordSpace Fpos Fneg := fun w ↦
    ∑ r : Fin C.numPatches,
      ∫ y, spinKernelInFrame Qx (C.patch r) (spinHeatKernel C t) w y
        (spinL2Weight C r y • ((u : M → SpinPatchSpace C) y r)) ∂riemannianVolume 𝓘(ℝ, E) M
  have hF_cd : ContDiffOn ℝ ∞ F Qx.norm.frameCoord := by
    refine ContDiffOn.sum fun r _ ↦
      contDiffOn_integral_spinKernelInFrame_spinHeatKernel_infty C Qx r ht
        (integrable_spinL2Weight_smul_coord C r u)
        (fun y hy ↦ by rw [spinL2Weight_eq_zero_of_notMem_tsupport C r hy, zero_smul])
  have hF_md : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, SpinCoordSpace Fpos Fneg) ∞
      (fun x ↦ F (Qx.norm.chartToV x)) Qx.norm.frameSet :=
    hF_cd.contMDiffOn.comp Qx.norm.contMDiffOn_chartToV
      fun _ hx ↦ Qx.norm.chartToV_mem_frameCoord hx
  refine (hF_md.contMDiffAt (Qx.norm.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.norm.isOpen_frameSet.mem_nhds hx₀] with x hx
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  rw [← spinToFrame_eq_toLp Qx hx, spinHeatLift, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change spinToFrame Qx hx (∫ y, _ ∂riemannianVolume 𝓘(ℝ, E) M) =
    ∫ y, _ ∂riemannianVolume 𝓘(ℝ, E) M
  rw [← (spinToFrame Qx hx).integral_comp_comm (integrable_spinHeatLift_term C r ht u x)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [spinHeatLift_term_eq_frameToSpin C Qx r t (u : M → SpinPatchSpace C) hx y,
    spinToFrame_frameToSpin]

theorem spinHeatLift_add {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) (u v : SpinL2Ambient C) :
    spinHeatLift C t ((u + v : SpinL2Ambient C) : M → SpinPatchSpace C) =
      spinHeatLift C t (u : M → SpinPatchSpace C) +
        spinHeatLift C t (v : M → SpinPatchSpace C) := by
  funext x
  refine eq_of_forall_spinInner_eq fun w ↦ ?_
  rw [Pi.add_apply, inner_add_left, spinHeatLift_inner C ht (u + v) x w,
    spinHeatLift_inner C ht u x w, spinHeatLift_inner C ht v x w, inner_add_left]

theorem spinHeatLift_smul {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) (c : ℝ) (u : SpinL2Ambient C) :
    spinHeatLift C t ((c • u : SpinL2Ambient C) : M → SpinPatchSpace C) =
      c • spinHeatLift C t (u : M → SpinPatchSpace C) := by
  funext x
  refine eq_of_forall_spinInner_eq fun w ↦ ?_
  rw [Pi.smul_apply, real_inner_smul_left, spinHeatLift_inner C ht (c • u) x w,
    spinHeatLift_inner C ht u x w, real_inner_smul_left]

theorem spinHeatLift_spinToL2 {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t)
    {σ : Π x : M, SpinSpace P x} (hσ : IsSmoothSpinor P 0 σ) :
    spinHeatLift C t (spinToL2 C hσ : M → SpinPatchSpace C) = spinHeatOp C t σ := by
  funext x
  refine eq_of_forall_spinInner_eq fun v ↦ ?_
  let _ : FiniteDimensional ℝ (SpinSpace P x) := spinSpace_finiteReal P x
  let _ : CompleteSpace (SpinSpace P x) := FiniteDimensional.completeSpace ℝ (SpinSpace P x)
  rw [spinHeatLift_inner C ht (spinToL2 C hσ) x v]
  have hk : IsSmoothSpinor P 0 (kernelSpinor C ht x v).1 :=
    (kernelSpinor C ht x v).2.of_le (by simp)
  change ⟪spinToL2 C hσ, spinToL2 C hk⟫_ℝ = _
  rw [inner_spinToL2]
  let L : SpinSpace P x →L[ℝ] ℝ := (innerSL ℝ v).comp (ContinuousLinearMap.id ℝ _)
  have hL : ∀ w : SpinSpace P x, L w = ⟪w, v⟫_ℝ := fun w ↦ by
    change ⟪v, w⟫_ℝ = ⟪w, v⟫_ℝ
    exact (real_inner_comm v w).symm
  have h1 : ∀ y : M, ⟪σ y, (kernelSpinor C ht x v).1 y⟫_ℝ =
      L (spinHeatKernelApprox C (2 * (k + 1) + 3) t x y (σ y)) := fun y ↦ by
    rw [hL]
    change ⟪σ y, spinHeatKernel C t y x v⟫_ℝ =
      ⟪spinHeatKernelApprox C (2 * (k + 1) + 3) t x y (σ y), v⟫_ℝ
    rw [← spinHeatKernel_def C t, ← spinKernelAdjoint_spinHeatKernel C ht x y,
      spinInner_apply_left]
  simp_rw [h1]
  rw [L.integral_comp_comm (integrable_spinHeatKernelApprox_apply C (by omega) (by omega) ht hσ x),
    spinHeatOp_def, spinHeatOpApprox_def, hL]

theorem exists_bound_hsNorm_spinHeatKernel {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y : M, spinKernelHSNorm P (spinHeatKernel C t x y) ≤ B := by
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spinHeatKernelApprox_on_Icc C
    (N := 2 * (k + 1) + 3) (by omega) (by omega) ht le_rfl
  refine ⟨B, hB_nn, fun x y ↦ ?_⟩
  rw [spinHeatKernel_def]
  exact hB t ⟨le_rfl, le_rfl⟩ x y

theorem spinNorm_spinHeatLift_le {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hB : ∀ x y : M, spinKernelHSNorm P (spinHeatKernel C t x y) ≤ B)
    (u : SpinL2Ambient C) (x : M) :
    spinNorm P x (spinHeatLift C t (u : M → SpinPatchSpace C) x) ≤
      Real.sqrt ((riemannianVolume 𝓘(ℝ, E) M).real Set.univ) * B * ‖u‖ := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  let w := spinHeatLift C t (u : M → SpinPatchSpace C) x
  have hsq : (spinNorm P x w) ^ 2 ≤ ‖u‖ * ‖spinToL2Linear C (kernelSpinor C ht x w)‖ := by
    rw [spinNorm_sq, spinHeatLift_inner C ht u x w]
    exact real_inner_le_norm _ _
  have hker_sq : ‖spinToL2Linear C (kernelSpinor C ht x w)‖ ^ 2 ≤
      μ.real Set.univ * (B * spinNorm P x w) ^ 2 := by
    have hns := norm_sq_spinToL2 C ((kernelSpinor C ht x w).2.of_le (by simp))
    change ‖spinToL2 C ((kernelSpinor C ht x w).2.of_le (by simp))‖ ^ 2 ≤ _
    rw [hns]
    change (∫ y, (spinNorm P y (spinHeatKernel C t y x w)) ^ 2 ∂μ) ≤ _
    have hint : Integrable (fun y ↦ (spinNorm P y (spinHeatKernel C t y x w)) ^ 2) μ :=
      (((continuous_spinNorm P
        ((isSmoothSpinor_spinHeatKernel_x C ht x w).of_le (by simp))).pow 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hle : ∫ y, (spinNorm P y (spinHeatKernel C t y x w)) ^ 2 ∂μ ≤
        ∫ _ : M, (B * spinNorm P x w) ^ 2 ∂μ := by
      refine integral_mono hint (integrable_const _) fun y ↦ ?_
      have h1 : spinNorm P y (spinHeatKernel C t y x w) ≤ B * spinNorm P x w :=
        (spinNorm_apply_le P (spinHeatKernel C t y x) w).trans
          (mul_le_mul_of_nonneg_right (hB y x) (spinNorm_nonneg P x _))
      exact pow_le_pow_left₀ (spinNorm_nonneg P y _) h1 2
    exact hle.trans_eq (by rw [integral_const, smul_eq_mul])
  have hker : ‖spinToL2Linear C (kernelSpinor C ht x w)‖ ≤
      Real.sqrt (μ.real Set.univ) * B * spinNorm P x w := by
    have hV : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
    have hrhs_nn : 0 ≤ Real.sqrt (μ.real Set.univ) * B * spinNorm P x w :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB_nn) (spinNorm_nonneg P x _)
    have hrhs_sq : (Real.sqrt (μ.real Set.univ) * B * spinNorm P x w) ^ 2 =
        μ.real Set.univ * (B * spinNorm P x w) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hV]; ring
    nlinarith [norm_nonneg (spinToL2Linear C (kernelSpinor C ht x w))]
  have hcomb : (spinNorm P x w) ^ 2 ≤
      (Real.sqrt (μ.real Set.univ) * B * ‖u‖) * spinNorm P x w := by
    calc (spinNorm P x w) ^ 2
        ≤ ‖u‖ * ‖spinToL2Linear C (kernelSpinor C ht x w)‖ := hsq
      _ ≤ ‖u‖ * (Real.sqrt (μ.real Set.univ) * B * spinNorm P x w) :=
          mul_le_mul_of_nonneg_left hker (norm_nonneg u)
      _ = (Real.sqrt (μ.real Set.univ) * B * ‖u‖) * spinNorm P x w := by ring
  by_cases hw : spinNorm P x w = 0
  · rw [hw]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB_nn) (norm_nonneg u)
  · have hw_pos : 0 < spinNorm P x w :=
      lt_of_le_of_ne (spinNorm_nonneg P x w) (Ne.symm hw)
    nlinarith

/-! ### 5. The compact self-adjoint spin heat semigroup `spinHeatOpH` -/

/-- The spin heat semigroup acting on `SpinL2Subspace C` as a bounded linear operator. -/
def spinHeatOpH {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) :
    SpinL2Subspace C →L[ℝ] SpinL2Subspace C :=
  let B := Classical.choose (exists_bound_hsNorm_spinHeatKernel C ht)
  have hBspec := Classical.choose_spec (exists_bound_hsNorm_spinHeatKernel C ht)
  LinearMap.mkContinuous
    { toFun := fun u ↦ smoothSpinorToSubspace C
        ⟨spinHeatLift C t (u : SpinL2Ambient C),
          isSmoothSpinor_spinHeatLift C ht (u : SpinL2Ambient C)⟩
      map_add' := fun u v ↦ by
        rw [← smoothSpinorToSubspace_add]
        congr 1; apply Subtype.ext
        exact spinHeatLift_add C ht (u : SpinL2Ambient C) (v : SpinL2Ambient C)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← smoothSpinorToSubspace_smul]
        congr 1; apply Subtype.ext
        exact spinHeatLift_smul C ht c (u : SpinL2Ambient C) }
    ((riemannianVolume 𝓘(ℝ, E) M).real Set.univ * B) fun u ↦ by
      let μ := riemannianVolume 𝓘(ℝ, E) M
      let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
      have hV : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
      have hB_nn : 0 ≤ B := hBspec.1
      have hsq : ‖smoothSpinorToSubspace C
          ⟨spinHeatLift C t (u : SpinL2Ambient C),
            isSmoothSpinor_spinHeatLift C ht (u : SpinL2Ambient C)⟩‖ ^ 2 ≤
          (μ.real Set.univ * B * ‖u‖) ^ 2 := by
        rw [norm_sq_smoothSpinorToSubspace]
        have hint : Integrable (fun x ↦ (spinNorm P x
            (spinHeatLift C t (u : SpinL2Ambient C) x)) ^ 2) μ :=
          ((continuous_spinNorm P
            ((isSmoothSpinor_spinHeatLift C ht (u : SpinL2Ambient C)).of_le (by simp))).pow 2
            ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hle : ∫ x, (spinNorm P x (spinHeatLift C t (u : SpinL2Ambient C) x)) ^ 2 ∂μ ≤
            ∫ _ : M, (Real.sqrt (μ.real Set.univ) * B * ‖(u : SpinL2Ambient C)‖) ^ 2 ∂μ := by
          refine integral_mono hint (integrable_const _) fun x ↦ ?_
          exact pow_le_pow_left₀ (spinNorm_nonneg P x _)
            (spinNorm_spinHeatLift_le C ht hB_nn hBspec.2 (u : SpinL2Ambient C) x) 2
        refine hle.trans_eq ?_
        rw [integral_const, smul_eq_mul]
        change μ.real Set.univ * (Real.sqrt (μ.real Set.univ) * B * ‖u‖) ^ 2 = _
        rw [mul_pow, mul_pow, Real.sq_sqrt hV]
        ring
      have h1 : 0 ≤ μ.real Set.univ * B * ‖u‖ :=
        mul_nonneg (mul_nonneg hV hB_nn) (norm_nonneg u)
      have h2 := norm_nonneg (smoothSpinorToSubspace C
        ⟨spinHeatLift C t (u : SpinL2Ambient C),
          isSmoothSpinor_spinHeatLift C ht (u : SpinL2Ambient C)⟩)
      change ‖smoothSpinorToSubspace C
        ⟨spinHeatLift C t (u : SpinL2Ambient C),
          isSmoothSpinor_spinHeatLift C ht (u : SpinL2Ambient C)⟩‖ ≤
        μ.real Set.univ * B * ‖u‖
      nlinarith

theorem spinHeatOpH_apply {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) (u : SpinL2Subspace C) :
    spinHeatOpH C ht u = smoothSpinorToSubspace C
      ⟨spinHeatLift C t (u : SpinL2Ambient C),
        isSmoothSpinor_spinHeatLift C ht (u : SpinL2Ambient C)⟩ :=
  rfl

theorem spinHeatOpH_congr {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t₁ t₂ : ℝ} (h₁ : 0 < t₁) (h₂ : 0 < t₂) (heq : t₁ = t₂) :
    spinHeatOpH C h₁ = spinHeatOpH C h₂ := by
  subst heq; rfl

theorem spinHeatOpH_smoothSpinorToSubspace {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (σ : SmoothSpinor P) :
    spinHeatOpH C ht (smoothSpinorToSubspace C σ) = smoothSpinorToSubspace C
      ⟨spinHeatOp C t σ.1, isSmoothSpinor_spinHeatOp C ht (σ.2.of_le (by simp))⟩ := by
  rw [spinHeatOpH_apply]
  congr 1; apply Subtype.ext
  exact spinHeatLift_spinToL2 C ht (σ.2.of_le (by simp))

theorem spinHeatOpH_comp_spinHeatOpH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (spinHeatOpH C ht).comp (spinHeatOpH C hs) = spinHeatOpH C (add_pos ht hs) := by
  apply ContinuousLinearMap.ext; intro u
  refine congrFun (eq_of_smoothSpinorToSubspace_eq C
    ((spinHeatOpH C ht).comp (spinHeatOpH C hs)).continuous
    (spinHeatOpH C (add_pos ht hs)).continuous
    fun σ ↦ ?_) u
  simp only [ContinuousLinearMap.comp_apply, spinHeatOpH_smoothSpinorToSubspace]
  congr 1; apply Subtype.ext
  exact (spinHeatOp_add_time C ht hs (σ.2.of_le (by simp))).symm

theorem isSymmetric_spinHeatOpH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) : (spinHeatOpH C ht).toLinearMap.IsSymmetric := by
  refine isSymmetric_of_smoothSpinorToSubspace C (spinHeatOpH C ht) fun σ₁ σ₂ ↦ ?_
  rw [spinHeatOpH_smoothSpinorToSubspace, spinHeatOpH_smoothSpinorToSubspace,
    inner_smoothSpinorToSubspace, inner_smoothSpinorToSubspace]
  exact integral_spinInner_spinHeatOp_comm C ht
    (σ₁.2.of_le (by simp)) (σ₂.2.of_le (by simp))

theorem inner_spinHeatOpH_self_eq_norm_sq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (u : SpinL2Subspace C) :
    ⟪spinHeatOpH C ht u, u⟫_ℝ = ‖spinHeatOpH C (half_pos ht) u‖ ^ 2 := by
  have hcomp : spinHeatOpH C ht u =
      spinHeatOpH C (half_pos ht) (spinHeatOpH C (half_pos ht) u) := by
    have hadd := spinHeatOpH_comp_spinHeatOpH C (half_pos ht) (half_pos ht)
    rw [spinHeatOpH_congr C _ ht (add_halves t)] at hadd
    exact (congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u) hadd).symm
  have hsym : ⟪spinHeatOpH C (half_pos ht) (spinHeatOpH C (half_pos ht) u), u⟫_ℝ =
      ⟪spinHeatOpH C (half_pos ht) u, spinHeatOpH C (half_pos ht) u⟫_ℝ :=
    isSymmetric_spinHeatOpH C (half_pos ht) _ u
  rw [hcomp, hsym, real_inner_self_eq_norm_sq]

theorem inner_spinHeatOpH_self_nonneg {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) (u : SpinL2Subspace C) :
    0 ≤ ⟪spinHeatOpH C ht u, u⟫_ℝ := by
  rw [inner_spinHeatOpH_self_eq_norm_sq]
  exact sq_nonneg _

theorem spinGradingH_comp_spinHeatOpH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) :
    (spinGradingH C).comp (spinHeatOpH C ht) = (spinHeatOpH C ht).comp (spinGradingH C) := by
  apply ContinuousLinearMap.ext; intro u
  refine congrFun (eq_of_smoothSpinorToSubspace_eq C
    ((spinGradingH C).comp (spinHeatOpH C ht)).continuous
    ((spinHeatOpH C ht).comp (spinGradingH C)).continuous fun σ ↦ ?_) u
  simp only [ContinuousLinearMap.comp_apply, spinHeatOpH_smoothSpinorToSubspace,
    spinGradingH_smoothSpinorToSubspace]
  congr 1; apply Subtype.ext
  exact spinGrading_spinHeatOp C ht (σ.2.of_le (by simp))

/-- `spinHeatOpH C ht` is injective (`ker = ⊥`) for every `t > 0`. -/
theorem ker_spinHeatOpH_eq_bot {P : SpinHermitianPair hD} {S : SpinCliffordConnection hD P}
    (C : SpinFrameCover hdim o P S) {t : ℝ} (ht : 0 < t) :
    LinearMap.ker (spinHeatOpH C ht).toLinearMap = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  change spinHeatOpH C ht u = 0 at hu
  have hhalve : ∀ n : ℕ, spinHeatOpH C (div_pos ht (pow_pos two_pos n)) u = 0 := by
    intro n
    induction n with
    | zero =>
      exact (congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u)
        (spinHeatOpH_congr C _ ht (by simp))).trans hu
    | succ n ih =>
      have hpos : 0 < t / 2 ^ n := div_pos ht (pow_pos two_pos n)
      have hhalf : spinHeatOpH C (half_pos hpos) u = 0 := by
        have hsq : ‖spinHeatOpH C (half_pos hpos) u‖ ^ 2 = 0 := by
          rw [← inner_spinHeatOpH_self_eq_norm_sq C hpos u, ih, inner_zero_left]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have heq : t / 2 ^ (n + 1) = (t / 2 ^ n) / 2 := by rw [pow_succ]; ring
      exact (congrArg (fun L : SpinL2Subspace C →L[ℝ] SpinL2Subspace C ↦ L u)
        (spinHeatOpH_congr C _ (half_pos hpos) heq)).trans hhalf
  refine eq_zero_of_inner_smoothSpinorToSubspace_eq_zero C fun σ ↦ ?_
  have habs : ∀ ε : ℝ, 0 < ε → |⟪u, smoothSpinorToSubspace C σ⟫_ℝ| < ε := fun ε hε ↦ by
    let μ := riemannianVolume 𝓘(ℝ, E) M
    let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
    let V : ℝ := μ.real Set.univ
    have hV : 0 ≤ V := ENNReal.toReal_nonneg
    let η : ℝ := ε / ((‖u‖ + 1) * (Real.sqrt V + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_approx_id_spinHeatOpApprox C (N := 2 * (k + 1) + 3)
      (by omega) (by omega) (σ.2.of_le (by simp)) hη
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ_pos ht) (by norm_num : (1 / 2 : ℝ) < 1)
    have hsn : t / 2 ^ n < δ := by
      have h1 : (1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by rw [one_div, inv_pow]
      rw [h1] at hn
      have h2 := mul_lt_mul_of_pos_left hn ht
      rw [mul_div_cancel₀ _ ht.ne', ← div_eq_mul_inv] at h2
      exact h2
    have hs_pos : 0 < t / 2 ^ n := div_pos ht (pow_pos two_pos n)
    set s := t / 2 ^ n
    let β : SmoothSpinor P :=
      ⟨spinHeatOp C s σ.1, isSmoothSpinor_spinHeatOp C hs_pos (σ.2.of_le (by simp))⟩
    have hzero : ⟪u, smoothSpinorToSubspace C β⟫_ℝ = 0 := by
      have hhn : spinHeatOpH C hs_pos u = 0 := hhalve n
      have hsym : ⟪spinHeatOpH C hs_pos u, smoothSpinorToSubspace C σ⟫_ℝ =
          ⟪u, spinHeatOpH C hs_pos (smoothSpinorToSubspace C σ)⟫_ℝ :=
        isSymmetric_spinHeatOpH C hs_pos u (smoothSpinorToSubspace C σ)
      rw [← spinHeatOpH_smoothSpinorToSubspace C hs_pos σ, ← hsym, hhn, inner_zero_left]
    have hdiff : ⟪u, smoothSpinorToSubspace C σ⟫_ℝ =
        ⟪u, smoothSpinorToSubspace C (σ - β)⟫_ℝ := by
      rw [smoothSpinorToSubspace_sub, inner_sub_right, hzero, sub_zero]
    have hnorm_sq : ‖smoothSpinorToSubspace C (σ - β)‖ ^ 2 ≤ V * η ^ 2 := by
      rw [norm_sq_smoothSpinorToSubspace]
      have hint : Integrable (fun x ↦ (spinNorm P x ((σ - β).1 x)) ^ 2) μ :=
        ((continuous_spinNorm P ((σ - β).2.of_le (by simp))).pow 2
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle : ∫ x, (spinNorm P x ((σ - β).1 x)) ^ 2 ∂μ ≤ ∫ _ : M, η ^ 2 ∂μ := by
        refine integral_mono hint (integrable_const _) fun x ↦ ?_
        have hx := hδ s ⟨hs_pos, hsn⟩ x
        rw [← spinHeatOp_def C s σ.1 x] at hx
        have hneg : (σ - β).1 x = -(spinHeatOp C s σ.1 x - σ.1 x) := by
          change σ.1 x - spinHeatOp C s σ.1 x = -(spinHeatOp C s σ.1 x - σ.1 x); abel
        rw [hneg, spinNorm_eq_norm, norm_neg, ← spinNorm_eq_norm]
        exact pow_le_pow_left₀ (spinNorm_nonneg P x _) hx.le 2
      exact hle.trans_eq (by rw [integral_const, smul_eq_mul])
    have hnorm : ‖smoothSpinorToSubspace C (σ - β)‖ ≤ Real.sqrt V * η := by
      have h1 : 0 ≤ Real.sqrt V * η := by positivity
      have h2 : (Real.sqrt V * η) ^ 2 = V * η ^ 2 := by rw [mul_pow, Real.sq_sqrt hV]
      nlinarith [norm_nonneg (smoothSpinorToSubspace C (σ - β))]
    calc |⟪u, smoothSpinorToSubspace C σ⟫_ℝ|
        = |⟪u, smoothSpinorToSubspace C (σ - β)⟫_ℝ| := by rw [hdiff]
      _ ≤ ‖u‖ * ‖smoothSpinorToSubspace C (σ - β)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (Real.sqrt V * η) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg u)
      _ < (‖u‖ + 1) * (Real.sqrt V + 1) * η := by
          have hlt1 : ‖u‖ * Real.sqrt V < (‖u‖ + 1) * (Real.sqrt V + 1) := by
            have h1 := norm_nonneg u
            have h2 := Real.sqrt_nonneg V
            nlinarith
          have := mul_lt_mul_of_pos_right hlt1 hη
          linarith
      _ = ε := by
          dsimp only [η]
          have hpos : (‖u‖ + 1) * (Real.sqrt V + 1) ≠ 0 := by positivity
          field_simp [hpos]
  by_contra hne
  have hpos : 0 < |⟪u, smoothSpinorToSubspace C σ⟫_ℝ| := abs_pos.mpr hne
  exact lt_irrefl _ (habs _ hpos)

/-! ### 6. Parseval / Mercer kernel sums and compactness of `spinHeatOpH` -/

/-- Polarized Parseval identity for `spinHeatLift C t` along any Hilbert basis of
`SpinL2Subspace C`. -/
theorem hasSum_inner_spinHeatLift_mul {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {t : ℝ} (ht : 0 < t) (x : M)
    (v w : SpinSpace P x) :
    HasSum (fun i : ι ↦
        ⟪spinHeatLift C t (b i : SpinL2Ambient C) x, v⟫_ℝ *
        ⟪spinHeatLift C t (b i : SpinL2Ambient C) x, w⟫_ℝ)
      (∫ y, ⟪spinHeatKernel C t y x v, spinHeatKernel C t y x w⟫_ℝ
        ∂riemannianVolume 𝓘(ℝ, E) M) := by
  let kv : SpinL2Subspace C := smoothSpinorToSubspace C (kernelSpinor C ht x v)
  let kw : SpinL2Subspace C := smoothSpinorToSubspace C (kernelSpinor C ht x w)
  have hsum := b.hasSum_inner_mul_inner kv kw
  have hfun : (fun i : ι ↦ ⟪kv, b i⟫_ℝ * ⟪b i, kw⟫_ℝ) =
      fun i : ι ↦
        ⟪spinHeatLift C t (b i : SpinL2Ambient C) x, v⟫_ℝ *
        ⟪spinHeatLift C t (b i : SpinL2Ambient C) x, w⟫_ℝ := by
    funext i
    rw [real_inner_comm (b i) kv]
    congr 1
    · exact (spinHeatLift_inner C ht (b i : SpinL2Ambient C) x v).symm
    · exact (spinHeatLift_inner C ht (b i : SpinL2Ambient C) x w).symm
  rw [hfun] at hsum
  have hval : ⟪kv, kw⟫_ℝ =
      ∫ y, ⟪spinHeatKernel C t y x v, spinHeatKernel C t y x w⟫_ℝ
        ∂riemannianVolume 𝓘(ℝ, E) M :=
    inner_smoothSpinorToSubspace C (kernelSpinor C ht x v) (kernelSpinor C ht x w)
  rwa [hval] at hsum

private theorem spinNorm_sq_eq_sum_orthonormalBasis {P : SpinHermitianPair hD} {x : M}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (SpinSpace P x))
    (s : SpinSpace P x) :
    (spinNorm P x s) ^ 2 = ∑ a : ι, ⟪s, e a⟫_ℝ ^ 2 := by
  rw [spinNorm_sq, ← e.repr.inner_map_map s s, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [e.repr_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
    real_inner_comm]

/-- Exact Hilbert–Schmidt Parseval sum of `spinNorm P x (spinHeatLift C t (b i) x) ^ 2` for any
Hilbert basis `b` of `SpinL2Subspace C`. -/
theorem hasSum_spinNorm_spinHeatLift_sq {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {t : ℝ} (ht : 0 < t) (x : M) :
    HasSum (fun i : ι ↦ (spinNorm P x (spinHeatLift C t (b i : SpinL2Ambient C) x)) ^ 2)
      (∫ y, (spinKernelHSNorm P (spinHeatKernel C t y x)) ^ 2
        ∂riemannianVolume 𝓘(ℝ, E) M) := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.norm.frameSet :=
    Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
  let e_x := Qx.spinBasisAt hx
  have hsum : HasSum (fun i : ι ↦ ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ⟪spinHeatLift C t (b i : SpinL2Ambient C) x, e_x a⟫_ℝ ^ 2)
      (∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ∫ y, ⟪spinHeatKernel C t y x (e_x a), spinHeatKernel C t y x (e_x a)⟫_ℝ ∂μ) := by
    refine hasSum_sum fun a _ ↦ ?_
    have h1 := hasSum_inner_spinHeatLift_mul C b ht x (e_x a) (e_x a)
    simpa only [sq] using h1
  have hfun : (fun i : ι ↦ ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ⟪spinHeatLift C t (b i : SpinL2Ambient C) x, e_x a⟫_ℝ ^ 2) =
      fun i : ι ↦ (spinNorm P x (spinHeatLift C t (b i : SpinL2Ambient C) x)) ^ 2 :=
    funext fun i ↦ (spinNorm_sq_eq_sum_orthonormalBasis e_x _).symm
  have hint : ∀ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
      Integrable (fun y ↦ ⟪spinHeatKernel C t y x (e_x a),
        spinHeatKernel C t y x (e_x a)⟫_ℝ) μ := fun a ↦
    (continuous_spinInner P
      ((isSmoothSpinor_spinHeatKernel_x C ht x (e_x a)).of_le (by simp))
      ((isSmoothSpinor_spinHeatKernel_x C ht x (e_x a)).of_le
        (by simp))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htarget : (∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
        ∫ y, ⟪spinHeatKernel C t y x (e_x a), spinHeatKernel C t y x (e_x a)⟫_ℝ ∂μ) =
      ∫ y, (spinKernelHSNorm P (spinHeatKernel C t y x)) ^ 2 ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun a _ ↦ hint a)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [spinKernelHSNorm_sq, spinKernelHSInner_eq_sum P e_x]
  rw [hfun, htarget] at hsum
  exact hsum

/-- Square-summability of column norms `‖spinHeatOpH C ht (b i)‖ ^ 2` for ANY Hilbert basis `b`
of `SpinL2Subspace C` (no countability hypothesis required). -/
theorem summable_norm_sq_spinHeatOpH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S) {ι : Type*}
    (b : HilbertBasis ι ℝ (SpinL2Subspace C)) {t : ℝ} (ht : 0 < t) :
    Summable fun i : ι ↦ ‖spinHeatOpH C ht (b i)‖ ^ 2 := by
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let _ : IsFiniteMeasure μ := isFiniteMeasure_riemannianVolume
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_hsNorm_spinHeatKernel C ht
  let V : ℝ := μ.real Set.univ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := V * (V * B ^ 2)) fun s ↦ ?_
  have hterm : ∀ i : ι, ‖spinHeatOpH C ht (b i)‖ ^ 2 =
      ∫ x, (spinNorm P x (spinHeatLift C t (b i : SpinL2Ambient C) x)) ^ 2 ∂μ := fun i ↦ by
    rw [spinHeatOpH_apply, norm_sq_smoothSpinorToSubspace]
  have hint_i : ∀ i : ι, Integrable (fun x ↦ (spinNorm P x
      (spinHeatLift C t (b i : SpinL2Ambient C) x)) ^ 2) μ := fun i ↦
    ((continuous_spinNorm P
      ((isSmoothSpinor_spinHeatLift C ht (b i : SpinL2Ambient C)).of_le (by simp))).pow 2
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [hterm]
  rw [← integral_finsetSum s (fun i _ ↦ hint_i i)]
  have hle : ∫ x, (∑ i ∈ s, (spinNorm P x
        (spinHeatLift C t (b i : SpinL2Ambient C) x)) ^ 2) ∂μ ≤
      ∫ _ : M, V * B ^ 2 ∂μ := by
    refine integral_mono (integrable_finsetSum s fun i _ ↦ hint_i i) (integrable_const _)
      fun x ↦ ?_
    have hhs := hasSum_spinNorm_spinHeatLift_sq C b ht x
    have hsum_le : ∑ i ∈ s, (spinNorm P x
          (spinHeatLift C t (b i : SpinL2Ambient C) x)) ^ 2 ≤
        ∫ y, (spinKernelHSNorm P (spinHeatKernel C t y x)) ^ 2 ∂μ :=
      hhs.summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _) |>.trans_eq hhs.tsum_eq
    refine hsum_le.trans ?_
    obtain ⟨ix, hix⟩ := C.normCover.exists_mem_support x
    let Qx := C.patch ix
    have hx : x ∈ Qx.norm.frameSet :=
      Qx.norm.baseSet_subset_frameSet (C.normCover.support_subset_baseSet ix hix)
    let e_x := Qx.spinBasisAt hx
    have hmeas_hs : Integrable (fun y ↦ (spinKernelHSNorm P (spinHeatKernel C t y x)) ^ 2) μ := by
      have heq : (fun y ↦ (spinKernelHSNorm P (spinHeatKernel C t y x)) ^ 2) =
          fun y ↦ ∑ a : Fin (Module.finrank ℝ (Fpos × Fneg)),
            ⟪spinHeatKernel C t y x (e_x a), spinHeatKernel C t y x (e_x a)⟫_ℝ := funext fun y ↦ by
        rw [spinKernelHSNorm_sq, spinKernelHSInner_eq_sum P e_x]
      rw [heq]
      refine integrable_finsetSum Finset.univ fun a _ ↦
        (continuous_spinInner P
          ((isSmoothSpinor_spinHeatKernel_x C ht x _).of_le (by simp))
          ((isSmoothSpinor_spinHeatKernel_x C ht x _).of_le (by simp))
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ y, (spinKernelHSNorm P (spinHeatKernel C t y x)) ^ 2 ∂μ ≤
        ∫ _ : M, B ^ 2 ∂μ :=
      integral_mono hmeas_hs (integrable_const _) fun y ↦
        pow_le_pow_left₀ (spinKernelHSNorm_nonneg P _) (hB y x) 2
    exact hint_le.trans_eq (by rw [integral_const, smul_eq_mul])
  exact hle.trans_eq (by rw [integral_const, smul_eq_mul])

/-- **Compactness of the spin heat operator**: `spinHeatOpH C ht` is Hilbert–Schmidt, hence
compact, for every `t > 0`. -/
theorem isCompactOperator_spinHeatOpH {P : SpinHermitianPair hD}
    {S : SpinCliffordConnection hD P} (C : SpinFrameCover hdim o P S)
    {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (spinHeatOpH C ht) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := SpinL2Subspace C)
  have hs : (spinHeatOpH C ht).hilbertSchmidtEnergy b ≠ ⊤ :=
    ((spinHeatOpH C ht).hilbertSchmidtEnergy_ne_top_iff_summable b).mpr
      (summable_norm_sq_spinHeatOpH C b ht)
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top hs

end SpinHilbertSpace

end IndexTheory

end
