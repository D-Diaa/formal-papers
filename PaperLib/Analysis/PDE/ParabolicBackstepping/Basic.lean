/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Parabolic.SpaceTime.Holder
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact

/-!
# Domains, Function Spaces, and PDE Carriers for 1D Parabolic Backstepping

Defines the canonical geometric domains, classical/Sobolev/Hölder function spaces, spatial `L^p`
and classical `W^{1,p}` norms, modular coefficient hypotheses, kernel PDE equations, feedback
boundary laws, and closed-loop classical solution predicates for 1D linear space-time-varying
parabolic PIDEs on `(0, 1) × (0, T)`.

## Main declarations

* `ParabolicBackstepping.triangleD`, `ParabolicBackstepping.openQ`,
  `ParabolicBackstepping.closedQ`, `ParabolicBackstepping.closedQInf`,
  `ParabolicBackstepping.parabolicClosedQ`, `ParabolicBackstepping.parabolicClosedQInf`.
* `ParabolicBackstepping.partialX`, `ParabolicBackstepping.partialXX`,
  `ParabolicBackstepping.partialT`, `ParabolicBackstepping.InC21`.
* `ParabolicBackstepping.partialKX`, `ParabolicBackstepping.partialKY`,
  `ParabolicBackstepping.partialKXX`, `ParabolicBackstepping.partialKYY`,
  `ParabolicBackstepping.InC1D`, `ParabolicBackstepping.InC2D`.
* `ParabolicBackstepping.InW212`, `ParabolicBackstepping.InParabolicHolderInf`,
  `ParabolicBackstepping.InParabolicHolderSlab`, `ParabolicBackstepping.InH2Theta`.
* `ParabolicBackstepping.lpNorm01`, `ParabolicBackstepping.w1pNorm`.
* `ParabolicBackstepping.muCoeff`, `ParabolicBackstepping.underlineLambda`,
  `ParabolicBackstepping.underlineLambda_pos_of_sSup_lt`,
  `ParabolicBackstepping.underlineLambda_le_of_bddAbove`,
  `ParabolicBackstepping.HasCoeffDecomposition`,
  `ParabolicBackstepping.HasDecayingSpatialOscillation`,
  `ParabolicBackstepping.HasReactionGap`, `ParabolicBackstepping.HasStandingCoeffAssumptions`,
  `ParabolicBackstepping.IsKernelPDE`, `ParabolicBackstepping.IsClassicalKernelSolution`,
  `ParabolicBackstepping.controlLaw`, `ParabolicBackstepping.InInitialSetW0`,
  `ParabolicBackstepping.IsPlantSolution`, `ParabolicBackstepping.IsClosedLoopSolution`.
-/

public section

noncomputable section

namespace ParabolicBackstepping

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Domains -/

section Domains

/-- The spatial kernel triangle `D = {(x, y) ∈ ℝ² | 0 ≤ y ≤ x ≤ 1}`. -/
def triangleD : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}

/-- The open space-time rectangle `Q_T = (0, 1) × (0, T)`. -/
def openQ (T : ℝ) : Opens (ℝ × ℝ) :=
  ⟨Ioo 0 1 ×ˢ Ioo 0 T, isOpen_Ioo.prod isOpen_Ioo⟩

/-- The closed space-time rectangle `\overline{Q}_T = [0, 1] × [0, T]`. -/
def closedQ (T : ℝ) : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 T

/-- The unbounded closed space-time strip `\overline{Q}_∞ = [0, 1] × [0, ∞)`. -/
def closedQInf : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ici 0

/-- The closed space-time rectangle in `TauCeti.ParabolicSpaceTime ℝ`. -/
def parabolicClosedQ (T : ℝ) : Set (TauCeti.ParabolicSpaceTime ℝ) :=
  {p | p.space ∈ Icc 0 1 ∧ p.time ∈ Icc 0 T}

/-- The unbounded space-time strip in `TauCeti.ParabolicSpaceTime ℝ`. -/
def parabolicClosedQInf : Set (TauCeti.ParabolicSpaceTime ℝ) :=
  {p | p.space ∈ Icc 0 1 ∧ 0 ≤ p.time}

theorem mem_triangleD_iff {p : ℝ × ℝ} : p ∈ triangleD ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 :=
  Iff.rfl

theorem mem_openQ_iff {T : ℝ} {p : ℝ × ℝ} : p ∈ openQ T ↔ p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 T :=
  Iff.rfl

theorem coe_openQ (T : ℝ) : (openQ T : Set (ℝ × ℝ)) = Ioo 0 1 ×ˢ Ioo 0 T := by rfl

theorem mem_closedQ_iff {T : ℝ} {p : ℝ × ℝ} :
    p ∈ closedQ T ↔ p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 T := Iff.rfl

theorem mem_closedQInf_iff {p : ℝ × ℝ} : p ∈ closedQInf ↔ p.1 ∈ Icc 0 1 ∧ 0 ≤ p.2 := Iff.rfl

theorem mem_parabolicClosedQ_iff {T : ℝ} {p : TauCeti.ParabolicSpaceTime ℝ} :
    p ∈ parabolicClosedQ T ↔ p.space ∈ Icc 0 1 ∧ p.time ∈ Icc 0 T := Iff.rfl

theorem mem_parabolicClosedQInf_iff {p : TauCeti.ParabolicSpaceTime ℝ} :
    p ∈ parabolicClosedQInf ↔ p.space ∈ Icc 0 1 ∧ 0 ≤ p.time := Iff.rfl

theorem convex_triangleD : Convex ℝ triangleD := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2, hp3⟩
  rcases hq with ⟨hq1, hq2, hq3⟩
  simp only [mem_triangleD_iff, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem isClosed_triangleD : IsClosed triangleD := by
  have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ 1} := isClosed_le continuous_fst continuous_const
  exact h1.inter (h2.inter h3)

theorem isCompact_triangleD : IsCompact triangleD := by
  refine IsCompact.of_isClosed_subset
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    isClosed_triangleD ?_
  rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
  exact ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩

theorem nonempty_triangleD : triangleD.Nonempty := ⟨(0, 0), by simp [mem_triangleD_iff]⟩

theorem interior_nonempty_triangleD : (interior triangleD).Nonempty := by
  refine ⟨(1 / 2, 1 / 4), mem_interior.2 ⟨Ioo (3 / 8) (5 / 8) ×ˢ Ioo (1 / 8) (5 / 16), ?_,
    isOpen_Ioo.prod isOpen_Ioo, by norm_num⟩⟩
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  exact ⟨by linarith, by linarith, by linarith⟩

theorem uniqueDiffOn_triangleD : UniqueDiffOn ℝ triangleD :=
  uniqueDiffOn_convex convex_triangleD interior_nonempty_triangleD

end Domains

/-! ### Classical, Sobolev, and Hölder Function Spaces -/

section Spaces

/-- First spatial partial derivative on `[0, 1] × [0, T]`, taken within `[0, 1]`. -/
def partialX (w : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y ↦ w (y, t)) (Icc 0 1) x

/-- Second spatial partial derivative on `[0, 1] × [0, T]`, taken within `[0, 1]`. -/
def partialXX (w : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y ↦ partialX w y t) (Icc 0 1) x

/-- Temporal partial derivative on `[0, 1] × [0, T]`, taken within `[0, T]`. -/
def partialT (T : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun s ↦ w (x, s)) (Icc 0 T) t

theorem partialX_def (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX w x t = derivWithin (fun y ↦ w (y, t)) (Icc 0 1) x := by rfl

theorem partialXX_def (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXX w x t = derivWithin (fun y ↦ partialX w y t) (Icc 0 1) x := by rfl

theorem partialT_def (T : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT T w x t = derivWithin (fun s ↦ w (x, s)) (Icc 0 T) t := by rfl

theorem partialX_congr {w₁ w₂ : ℝ × ℝ → ℝ} {t : ℝ}
    (h : ∀ y ∈ Icc 0 1, w₁ (y, t) = w₂ (y, t)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    partialX w₁ x t = partialX w₂ x t :=
  derivWithin_congr (fun _ hy ↦ h _ hy) (h x hx)

theorem partialXX_congr {w₁ w₂ : ℝ × ℝ → ℝ} {t : ℝ}
    (h : ∀ y ∈ Icc 0 1, w₁ (y, t) = w₂ (y, t)) {x : ℝ} (hx : x ∈ Icc 0 1) :
    partialXX w₁ x t = partialXX w₂ x t :=
  derivWithin_congr (fun _ hy ↦ partialX_congr h hy) (partialX_congr h hx)

theorem partialT_congr {T : ℝ} {w₁ w₂ : ℝ × ℝ → ℝ} {x : ℝ}
    (h : ∀ s ∈ Icc 0 T, w₁ (x, s) = w₂ (x, s)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    partialT T w₁ x t = partialT T w₂ x t :=
  derivWithin_congr (fun _ hs ↦ h _ hs) (h t ht)

@[simp]
theorem partialX_const_mul (a : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX (fun q ↦ a * w q) x t = a * partialX w x t := by
  rw [partialX_def, partialX_def]
  exact derivWithin_const_mul_field a

@[simp]
theorem partialXX_const_mul (a : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialXX (fun q ↦ a * w q) x t = a * partialXX w x t := by
  rw [partialXX_def, partialXX_def]
  simp_rw [partialX_const_mul]
  exact derivWithin_const_mul_field a

@[simp]
theorem partialT_const_mul (T : ℝ) (a : ℝ) (w : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT T (fun q ↦ a * w q) x t = a * partialT T w x t := by
  rw [partialT_def, partialT_def]
  exact derivWithin_const_mul_field a

/-- Classical parabolic space `C^{2,1}(\overline{Q}_T)`: `w`, `w_x`, `w_{xx}`, `w_t` exist
within `[0, 1] × [0, T]` and are jointly continuous on `\overline{Q}_T`. -/
def InC21 (T : ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧
    (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T,
      DifferentiableWithinAt ℝ (fun y ↦ w (y, t)) (Icc 0 1) x ∧
      DifferentiableWithinAt ℝ (fun y ↦ partialX w y t) (Icc 0 1) x ∧
      DifferentiableWithinAt ℝ (fun s ↦ w (x, s)) (Icc 0 T) t) ∧
    ContinuousOn w (closedQ T) ∧
    ContinuousOn (fun p ↦ partialX w p.1 p.2) (closedQ T) ∧
    ContinuousOn (fun p ↦ partialXX w p.1 p.2) (closedQ T) ∧
    ContinuousOn (fun p ↦ partialT T w p.1 p.2) (closedQ T)

theorem inC21_iff (T : ℝ) (w : ℝ × ℝ → ℝ) :
    InC21 T w ↔
      0 < T ∧
      (∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 T,
        DifferentiableWithinAt ℝ (fun y ↦ w (y, t)) (Icc 0 1) x ∧
        DifferentiableWithinAt ℝ (fun y ↦ partialX w y t) (Icc 0 1) x ∧
        DifferentiableWithinAt ℝ (fun s ↦ w (x, s)) (Icc 0 T) t) ∧
      ContinuousOn w (closedQ T) ∧
      ContinuousOn (fun p ↦ partialX w p.1 p.2) (closedQ T) ∧
      ContinuousOn (fun p ↦ partialXX w p.1 p.2) (closedQ T) ∧
      ContinuousOn (fun p ↦ partialT T w p.1 p.2) (closedQ T) := Iff.rfl

theorem InC21.pos {T : ℝ} {w : ℝ × ℝ → ℝ} (hw : InC21 T w) : 0 < T := hw.1

/-- First-order kernel partial derivative `k_x` within `D`. -/
def partialKX (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  fderivWithin ℝ k triangleD (x, y) (1, 0)

/-- First-order kernel partial derivative `k_y` within `D`. -/
def partialKY (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  fderivWithin ℝ k triangleD (x, y) (0, 1)

/-- Second-order kernel partial derivative `k_{xx}` within `D`. -/
def partialKXX (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedFDerivWithin ℝ 2 k triangleD (x, y) (fun _ ↦ (1, 0))

/-- Second-order kernel partial derivative `k_{yy}` within `D`. -/
def partialKYY (k : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedFDerivWithin ℝ 2 k triangleD (x, y) (fun _ ↦ (0, 1))

theorem partialKX_def (k : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialKX k x y = fderivWithin ℝ k triangleD (x, y) (1, 0) := by rfl

theorem partialKY_def (k : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialKY k x y = fderivWithin ℝ k triangleD (x, y) (0, 1) := by rfl

theorem partialKXX_def (k : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialKXX k x y = iteratedFDerivWithin ℝ 2 k triangleD (x, y) (fun _ ↦ (1, 0)) := by rfl

theorem partialKYY_def (k : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialKYY k x y = iteratedFDerivWithin ℝ 2 k triangleD (x, y) (fun _ ↦ (0, 1)) := by rfl

theorem partialKX_congr {k₁ k₂ : ℝ × ℝ → ℝ} (h : EqOn k₁ k₂ triangleD)
    {x y : ℝ} (hxy : (x, y) ∈ triangleD) : partialKX k₁ x y = partialKX k₂ x y := by
  rw [partialKX_def, partialKX_def, fderivWithin_congr h (h hxy)]

theorem partialKY_congr {k₁ k₂ : ℝ × ℝ → ℝ} (h : EqOn k₁ k₂ triangleD)
    {x y : ℝ} (hxy : (x, y) ∈ triangleD) : partialKY k₁ x y = partialKY k₂ x y := by
  rw [partialKY_def, partialKY_def, fderivWithin_congr h (h hxy)]

theorem partialKXX_congr {k₁ k₂ : ℝ × ℝ → ℝ} (h : EqOn k₁ k₂ triangleD)
    {x y : ℝ} (hxy : (x, y) ∈ triangleD) : partialKXX k₁ x y = partialKXX k₂ x y := by
  rw [partialKXX_def, partialKXX_def, iteratedFDerivWithin_congr h hxy]

theorem partialKYY_congr {k₁ k₂ : ℝ × ℝ → ℝ} (h : EqOn k₁ k₂ triangleD)
    {x y : ℝ} (hxy : (x, y) ∈ triangleD) : partialKYY k₁ x y = partialKYY k₂ x y := by
  rw [partialKYY_def, partialKYY_def, iteratedFDerivWithin_congr h hxy]

/-- Kernel regularity `k ∈ C^1(D)`. -/
def InC1D (k : ℝ × ℝ → ℝ) : Prop := ContDiffOn ℝ 1 k triangleD

theorem inC1D_def (k : ℝ × ℝ → ℝ) : InC1D k = ContDiffOn ℝ 1 k triangleD := by rfl

theorem inC1D_iff (k : ℝ × ℝ → ℝ) : InC1D k ↔ ContDiffOn ℝ 1 k triangleD := Iff.rfl

/-- Kernel regularity `k ∈ C^2(D)`. -/
def InC2D (k : ℝ × ℝ → ℝ) : Prop := ContDiffOn ℝ 2 k triangleD

theorem inC2D_def (k : ℝ × ℝ → ℝ) : InC2D k = ContDiffOn ℝ 2 k triangleD := by rfl

theorem inC2D_iff (k : ℝ × ℝ → ℝ) : InC2D k ↔ ContDiffOn ℝ 2 k triangleD := Iff.rfl

theorem InC2D.inC1D {k : ℝ × ℝ → ℝ} (hk : InC2D k) : InC1D k :=
  (inC1D_iff k).2 (((inC2D_iff k).1 hk).of_le one_le_two)

/-- Parabolic Sobolev space `W^{2,1}_2(Q_T)`: `v`, `v_x`, `v_{xx}`, `v_t` lie in `L^2(Q_T)`
in the weak distributional sense on `Q_T = (0, 1) × (0, T)`. Note that `openQ T` is empty for
`T ≤ 0`, so this predicate holds vacuously unless `0 < T`. -/
def InW212 (T : ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ∃ vx vxx vt : ℝ × ℝ → ℝ,
    TauCeti.HasWeakLineDerivOn volume (openQ T) v vx (1, 0) ∧
    TauCeti.HasWeakLineDerivOn volume (openQ T) vx vxx (1, 0) ∧
    TauCeti.HasWeakLineDerivOn volume (openQ T) v vt (0, 1) ∧
    MemLp v 2 (volume.restrict (openQ T)) ∧
    MemLp vx 2 (volume.restrict (openQ T)) ∧
    MemLp vxx 2 (volume.restrict (openQ T)) ∧
    MemLp vt 2 (volume.restrict (openQ T))

theorem inW212_iff (T : ℝ) (v : ℝ × ℝ → ℝ) :
    InW212 T v ↔
      ∃ vx vxx vt : ℝ × ℝ → ℝ,
        TauCeti.HasWeakLineDerivOn volume (openQ T) v vx (1, 0) ∧
        TauCeti.HasWeakLineDerivOn volume (openQ T) vx vxx (1, 0) ∧
        TauCeti.HasWeakLineDerivOn volume (openQ T) v vt (0, 1) ∧
        MemLp v 2 (volume.restrict (openQ T)) ∧
        MemLp vx 2 (volume.restrict (openQ T)) ∧
        MemLp vxx 2 (volume.restrict (openQ T)) ∧
        MemLp vt 2 (volume.restrict (openQ T)) := Iff.rfl

/-- Parabolic Hölder space `\mathcal{H}^{\theta, \theta/2}(\overline{Q}_\infty)`:
uniformly bounded and parabolically `\theta`-Hölder on `[0, 1] × [0, ∞)`. -/
def InParabolicHolderInf (θ : ℝ≥0) (c : ℝ × ℝ → ℝ) : Prop :=
  ∃ C M : ℝ≥0, (∀ p ∈ closedQInf, |c p| ≤ M) ∧
    HolderOnWith C θ (fun p : TauCeti.ParabolicSpaceTime ℝ ↦ c (p.space, p.time))
      parabolicClosedQInf

theorem inParabolicHolderInf_iff (θ : ℝ≥0) (c : ℝ × ℝ → ℝ) :
    InParabolicHolderInf θ c ↔
      ∃ C M : ℝ≥0, (∀ p ∈ closedQInf, |c p| ≤ M) ∧
        HolderOnWith C θ (fun p : TauCeti.ParabolicSpaceTime ℝ ↦ c (p.space, p.time))
          parabolicClosedQInf := Iff.rfl

/-- Any function in `InParabolicHolderInf θ c` is bounded above on `closedQInf`. -/
theorem InParabolicHolderInf.bddAbove {θ : ℝ≥0} {c : ℝ × ℝ → ℝ}
    (hc : InParabolicHolderInf θ c) : BddAbove ((fun q ↦ c q) '' closedQInf) := by
  rcases hc with ⟨_, M, hM, _⟩
  refine ⟨(M : ℝ), ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact (le_abs_self (c q)).trans (hM q hq)

/-- Parabolic Hölder space `\mathcal{H}^{\theta, \theta/2}(\overline{Q}_T)`:
uniformly bounded and parabolically `\theta`-Hölder on `[0, 1] × [0, T]`. -/
def InParabolicHolderSlab (θ : ℝ≥0) (T : ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ∃ C M : ℝ≥0, (∀ p ∈ closedQ T, |v p| ≤ M) ∧
    HolderOnWith C θ (fun p : TauCeti.ParabolicSpaceTime ℝ ↦ v (p.space, p.time))
      (parabolicClosedQ T)

theorem inParabolicHolderSlab_iff (θ : ℝ≥0) (T : ℝ) (v : ℝ × ℝ → ℝ) :
    InParabolicHolderSlab θ T v ↔
      ∃ C M : ℝ≥0, (∀ p ∈ closedQ T, |v p| ≤ M) ∧
        HolderOnWith C θ (fun p : TauCeti.ParabolicSpaceTime ℝ ↦ v (p.space, p.time))
          (parabolicClosedQ T) := Iff.rfl

/-- Spatial Hölder space `\mathcal{H}^{2 + \theta}([0, 1])`: `w ∈ C^2([0, 1])` with `w''`
`\theta`-Hölder on `[0, 1]`. -/
def InH2Theta (θ : ℝ≥0) (w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 w (Icc 0 1) ∧
    ∃ C : ℝ≥0, HolderOnWith C θ
      (fun x ↦ derivWithin (fun y ↦ derivWithin w (Icc 0 1) y) (Icc 0 1) x) (Icc 0 1)

theorem inH2Theta_iff (θ : ℝ≥0) (w : ℝ → ℝ) :
    InH2Theta θ w ↔
      ContDiffOn ℝ 2 w (Icc 0 1) ∧
        ∃ C : ℝ≥0, HolderOnWith C θ
          (fun x ↦ derivWithin (fun y ↦ derivWithin w (Icc 0 1) y) (Icc 0 1) x) (Icc 0 1) :=
  Iff.rfl

end Spaces

/-! ### Spatial `L^p(0, 1)` and `W^{1,p}(0, 1)` Norms -/

section Norms

/-- Spatial `L^p(0, 1)` norm for `p ∈ [1, ∞]`. -/
def lpNorm01 (p : ℝ≥0∞) (u : ℝ → ℝ) : ℝ :=
  (eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1))).toReal

/-- Classical spatial `W^{1,p}(0, 1)` norm for `p ∈ [1, ∞]`, defined using the classical
within-interval derivative `derivWithin u (Icc 0 1)` (agreeing with the Sobolev `W^{1,p}(0, 1)`
norm on `C^1([0, 1])`). -/
def w1pNorm (p : ℝ≥0∞) (u : ℝ → ℝ) : ℝ :=
  if p = ⊤ then max (lpNorm01 ⊤ u) (lpNorm01 ⊤ (derivWithin u (Icc 0 1)))
  else ((lpNorm01 p u) ^ p.toReal + (lpNorm01 p (derivWithin u (Icc 0 1))) ^ p.toReal) ^
    (1 / p.toReal)

theorem lpNorm01_def (p : ℝ≥0∞) (u : ℝ → ℝ) :
    lpNorm01 p u = (eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1))).toReal := by rfl

theorem w1pNorm_def (p : ℝ≥0∞) (u : ℝ → ℝ) :
    w1pNorm p u =
      if p = ⊤ then max (lpNorm01 ⊤ u) (lpNorm01 ⊤ (derivWithin u (Icc 0 1)))
      else ((lpNorm01 p u) ^ p.toReal + (lpNorm01 p (derivWithin u (Icc 0 1))) ^ p.toReal) ^
        (1 / p.toReal) := by rfl

theorem lpNorm01_nonneg (p : ℝ≥0∞) (u : ℝ → ℝ) : 0 ≤ lpNorm01 p u := ENNReal.toReal_nonneg

theorem w1pNorm_nonneg (p : ℝ≥0∞) (u : ℝ → ℝ) : 0 ≤ w1pNorm p u := by
  rw [w1pNorm_def]
  split_ifs
  · exact le_max_of_le_left (lpNorm01_nonneg _ _)
  · exact Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg (lpNorm01_nonneg _ _) _)
      (Real.rpow_nonneg (lpNorm01_nonneg _ _) _)) _

@[simp]
theorem lpNorm01_zero (p : ℝ≥0∞) : lpNorm01 p 0 = 0 := by
  simp [lpNorm01_def]

theorem w1pNorm_zero {p : ℝ≥0∞} (hp : 1 ≤ p) : w1pNorm p 0 = 0 := by
  rw [w1pNorm_def]
  have hd : derivWithin (0 : ℝ → ℝ) (Icc 0 1) = 0 :=
    derivWithin_const (Icc (0 : ℝ) 1) (0 : ℝ)
  rw [hd]
  simp only [lpNorm01_zero]
  split_ifs with htop
  · simp
  · have h1p : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).2 hp
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one h1p
    rw [Real.zero_rpow hp_pos.ne', add_zero, Real.zero_rpow (one_div_pos.2 hp_pos).ne']

theorem eLpNorm_Ioo_lt_top_of_continuousOn {p : ℝ≥0∞} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) :
    eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1)) < ⊤ := by
  obtain ⟨x, -, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 zero_le_one⟩ hu.norm
  have hmeas : AEStronglyMeasurable u (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), ‖u y‖ ≤ ‖u x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hmax (Ioo_subset_Icc_self hy)
  have hne : (volume.restrict (Ioo (0 : ℝ) 1)) Set.univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top.ne
  exact (eLpNorm_le_of_ae_bound hmeas hbound).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hne) ENNReal.ofReal_lt_top)

theorem lpNorm01_congr {p : ℝ≥0∞} {u v : ℝ → ℝ} (h : EqOn u v (Icc 0 1)) :
    lpNorm01 p u = lpNorm01 p v := by
  rw [lpNorm01_def, lpNorm01_def, eLpNorm_congr_ae]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact h (Ioo_subset_Icc_self hx)

theorem w1pNorm_congr {p : ℝ≥0∞} {u v : ℝ → ℝ} (h : EqOn u v (Icc 0 1)) :
    w1pNorm p u = w1pNorm p v := by
  have hd : EqOn (derivWithin u (Icc 0 1)) (derivWithin v (Icc 0 1)) (Icc 0 1) :=
    fun x hx ↦ derivWithin_congr h (h hx)
  simp only [w1pNorm_def, lpNorm01_congr h, lpNorm01_congr hd]

@[simp]
theorem lpNorm01_const_mul (p : ℝ≥0∞) (a : ℝ) (u : ℝ → ℝ) :
    lpNorm01 p (fun x ↦ a * u x) = |a| * lpNorm01 p u := by
  rw [lpNorm01_def, lpNorm01_def]
  have hsmul : eLpNorm (fun x ↦ a • u x) p (volume.restrict (Ioo (0 : ℝ) 1)) =
      ‖a‖ₑ * eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1)) :=
    eLpNorm_const_smul a u p (volume.restrict (Ioo (0 : ℝ) 1))
  change (eLpNorm (fun x ↦ a • u x) p (volume.restrict (Ioo (0 : ℝ) 1))).toReal =
    |a| * (eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1))).toReal
  rw [hsmul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg a)]

theorem w1pNorm_const_mul {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℝ) (u : ℝ → ℝ) :
    w1pNorm p (fun x ↦ a * u x) = |a| * w1pNorm p u := by
  have hd : derivWithin (fun x ↦ a * u x) (Icc 0 1) =
      fun x ↦ a * derivWithin u (Icc 0 1) x := by
    ext x; exact derivWithin_const_mul_field a
  rw [w1pNorm_def, w1pNorm_def]
  simp_rw [hd, lpNorm01_const_mul]
  split_ifs with htop
  · exact (mul_max_of_nonneg _ _ (abs_nonneg a)).symm
  · have h1p : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).2 hp
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one h1p
    have ha : 0 ≤ |a| := abs_nonneg a
    have hA : 0 ≤ lpNorm01 p u := lpNorm01_nonneg p u
    have hB : 0 ≤ lpNorm01 p (derivWithin u (Icc 0 1)) := lpNorm01_nonneg p _
    rw [Real.mul_rpow ha hA, Real.mul_rpow ha hB, ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg ha _) (add_nonneg (Real.rpow_nonneg hA _)
        (Real.rpow_nonneg hB _)),
      ← Real.rpow_mul ha, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

theorem lpNorm01_le_w1pNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (u : ℝ → ℝ) :
    lpNorm01 p u ≤ w1pNorm p u := by
  rw [w1pNorm_def]
  split_ifs with htop
  · subst htop; exact le_max_left _ _
  · have h1p : 1 ≤ p.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top htop).2 hp
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one h1p
    have hA : 0 ≤ lpNorm01 p u := lpNorm01_nonneg p u
    have hB : 0 ≤ lpNorm01 p (derivWithin u (Icc 0 1)) := lpNorm01_nonneg p _
    calc lpNorm01 p u = (lpNorm01 p u ^ p.toReal) ^ (1 / p.toReal) := by
          rw [← Real.rpow_mul hA, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (lpNorm01 p u ^ p.toReal +
            lpNorm01 p (derivWithin u (Icc 0 1)) ^ p.toReal) ^ (1 / p.toReal) := by
          refine Real.rpow_le_rpow (Real.rpow_nonneg hA _) ?_ (one_div_pos.2 hp_pos).le
          exact le_add_of_nonneg_right (Real.rpow_nonneg hB _)

theorem le_lpNorm01_of_le {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (hle : ∀ x ∈ Ioo 0 1, c ≤ |u x|) :
    c ≤ lpNorm01 p u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hlt : eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1)) < ⊤ :=
    eLpNorm_Ioo_lt_top_of_continuousOn hu
  have hμ : (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun m : Measure ℝ ↦ m Set.univ) h0
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h1
    simp at h1
  have hconst : eLpNorm (fun _ : ℝ ↦ c) p (volume.restrict (Ioo (0 : ℝ) 1)) = ENNReal.ofReal c := by
    rw [eLpNorm_const c hp0 hμ, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]
  have hmono : eLpNorm (fun _ : ℝ ↦ c) p (volume.restrict (Ioo (0 : ℝ) 1)) ≤
      eLpNorm u p (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hc] using hle x hx
  rw [hconst] at hmono
  have hr := ENNReal.toReal_mono hlt.ne hmono
  rwa [ENNReal.toReal_ofReal hc] at hr

end Norms

/-! ### Standing Assumptions, Kernel PDEs, Control Laws, and Closed-Loop Solutions -/

section ProblemDefinitions

/-- Transformed reaction difference `\mu(x, y) := λ₀ - c₁(x) + c₁(y)`. -/
def muCoeff (lam0 : ℝ) (c1 : ℝ → ℝ) (x y : ℝ) : ℝ := lam0 - c1 x + c1 y

theorem muCoeff_def (lam0 : ℝ) (c1 : ℝ → ℝ) (x y : ℝ) :
    muCoeff lam0 c1 x y = lam0 - c1 x + c1 y := by rfl

/-- Infimum decay parameter `\underline{λ} := \inf_{(x,t) ∈ \overline{Q}_∞} (λ₀ - c(x, t))`. -/
def underlineLambda (c : ℝ × ℝ → ℝ) (lam0 : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ lam0 - c p) '' closedQInf)

theorem underlineLambda_def (c : ℝ × ℝ → ℝ) (lam0 : ℝ) :
    underlineLambda c lam0 = sInf ((fun p : ℝ × ℝ ↦ lam0 - c p) '' closedQInf) := by rfl

/-- Positivity of `underlineLambda` under the minimal hypotheses that `c` is bounded above on
`closedQInf` and its supremum is strictly less than `lam0`. -/
theorem underlineLambda_pos_of_sSup_lt {c : ℝ × ℝ → ℝ} {lam0 : ℝ}
    (hbdd : BddAbove ((fun q ↦ c q) '' closedQInf))
    (hsup : sSup ((fun q ↦ c q) '' closedQInf) < lam0) :
    0 < underlineLambda c lam0 := by
  have hne : ((fun q ↦ lam0 - c q) '' closedQInf).Nonempty :=
    ⟨lam0 - c (0, 0), (0, 0), ⟨left_mem_Icc.2 zero_le_one, le_rfl⟩, rfl⟩
  have hle : lam0 - sSup ((fun q ↦ c q) '' closedQInf) ≤ underlineLambda c lam0 := by
    refine le_csInf hne ?_
    rintro _ ⟨q, hq, rfl⟩
    exact sub_le_sub_left (le_csSup hbdd ⟨q, hq, rfl⟩) lam0
  linarith

/-- Pointwise upper bound `underlineLambda c lam0 ≤ lam0 - c q` under the minimal hypothesis that
`c` is bounded above on `closedQInf`. -/
theorem underlineLambda_le_of_bddAbove {c : ℝ × ℝ → ℝ} {lam0 : ℝ}
    (hbdd : BddAbove ((fun r ↦ c r) '' closedQInf))
    {q : ℝ × ℝ} (hq : q ∈ closedQInf) :
    underlineLambda c lam0 ≤ lam0 - c q := by
  have hbb : BddBelow ((fun r ↦ lam0 - c r) '' closedQInf) := by
    refine ⟨lam0 - sSup ((fun r ↦ c r) '' closedQInf), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact sub_le_sub_left (le_csSup hbdd ⟨r, hr, rfl⟩) lam0
  exact csInf_le hbb ⟨q, hq, rfl⟩

/-- Decomposition of a space-time reaction coefficient `c(x, t) = c₁(x) + c₂(t) + c₃(x, t)` on
`closedQInf` with continuous `c₁`, `c₂` and `c₃ ∈ W^{2,1}_2(Q_T)` for every `T > 0`. -/
def HasCoeffDecomposition (c : ℝ × ℝ → ℝ) (c1 c2 : ℝ → ℝ) (c3 : ℝ × ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 1, ∀ t ≥ 0, c (x, t) = c1 x + c2 t + c3 (x, t)) ∧
    ContinuousOn c1 (Icc 0 1) ∧
    ContinuousOn c2 (Ici 0) ∧
    (∀ T > 0, InW212 T c3)

/-- Asymptotically decaying spatial modulus of continuity for `c₃` on `closedQInf`:
`|c₃(x, t) - c₃(y, t)| ≤ L(t) * ω(|x - y|)` with `ω` continuous in `[0, 1]` and `L ≥ 0`
continuous with `L(t) → 0` as `t → ∞`. -/
def HasDecayingSpatialOscillation (c3 : ℝ × ℝ → ℝ) (L omega : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, ∀ t ≥ 0, |c3 (x, t) - c3 (y, t)| ≤ L t * omega |x - y|) ∧
    ContinuousOn omega (Icc 0 1) ∧
    (∀ s ∈ Icc 0 1, 0 ≤ omega s ∧ omega s ≤ 1) ∧
    ContinuousOn L (Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ L t) ∧
    Tendsto L atTop (𝓝 0)

/-- Uniform spectral gap hypothesis `sSup c(closedQInf) < lam0` with `0 < lam0` and `c` bounded
above on `closedQInf`. -/
def HasReactionGap (c : ℝ × ℝ → ℝ) (lam0 : ℝ) : Prop :=
  0 < lam0 ∧
    BddAbove ((fun q ↦ c q) '' closedQInf) ∧
    sSup ((fun q ↦ c q) '' closedQInf) < lam0

theorem HasReactionGap.underlineLambda_pos {c : ℝ × ℝ → ℝ} {lam0 : ℝ}
    (h : HasReactionGap c lam0) : 0 < underlineLambda c lam0 :=
  underlineLambda_pos_of_sSup_lt h.2.1 h.2.2

theorem HasReactionGap.underlineLambda_le {c : ℝ × ℝ → ℝ} {lam0 : ℝ}
    (h : HasReactionGap c lam0) {q : ℝ × ℝ} (hq : q ∈ closedQInf) :
    underlineLambda c lam0 ≤ lam0 - c q :=
  underlineLambda_le_of_bddAbove h.2.1 hq

/-- Bundled standing coefficient and parameter assumptions for 1D linear space-time-varying
parabolic backstepping with a time-invariant kernel (combining `InParabolicHolderInf`,
`HasCoeffDecomposition`, `HasDecayingSpatialOscillation`, and `HasReactionGap` with
`theta ∈ (0, 1/2]`). -/
def HasStandingCoeffAssumptions (theta : ℝ≥0) (f c : ℝ × ℝ → ℝ)
    (c1 c2 : ℝ → ℝ) (c3 : ℝ × ℝ → ℝ) (L omega : ℝ → ℝ) (lam0 : ℝ) : Prop :=
  0 < theta ∧
    theta ≤ (1 / 2 : ℝ≥0) ∧
    ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1) ∧
    InParabolicHolderInf theta c ∧
    (∀ x ∈ Icc 0 1, ∀ t ≥ 0, c (x, t) = c1 x + c2 t + c3 (x, t)) ∧
    ContinuousOn c1 (Icc 0 1) ∧
    ContinuousOn c2 (Ici 0) ∧
    (∀ T > 0, InW212 T c3) ∧
    BddAbove ((fun q ↦ c q) '' closedQInf) ∧
    (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, ∀ t ≥ 0, |c3 (x, t) - c3 (y, t)| ≤ L t * omega |x - y|) ∧
    ContinuousOn omega (Icc 0 1) ∧
    (∀ s ∈ Icc 0 1, 0 ≤ omega s ∧ omega s ≤ 1) ∧
    ContinuousOn L (Ici 0) ∧
    (∀ t ≥ 0, 0 ≤ L t) ∧
    Tendsto L atTop (𝓝 0) ∧
    0 < lam0 ∧
    sSup ((fun q ↦ c q) '' closedQInf) < lam0

theorem hasStandingCoeffAssumptions_iff (theta : ℝ≥0) (f c : ℝ × ℝ → ℝ)
    (c1 c2 : ℝ → ℝ) (c3 : ℝ × ℝ → ℝ) (L omega : ℝ → ℝ) (lam0 : ℝ) :
    HasStandingCoeffAssumptions theta f c c1 c2 c3 L omega lam0 ↔
      0 < theta ∧ theta ≤ (1 / 2 : ℝ≥0) ∧
      ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1) ∧ InParabolicHolderInf theta c ∧
      (∀ x ∈ Icc 0 1, ∀ t ≥ 0, c (x, t) = c1 x + c2 t + c3 (x, t)) ∧
      ContinuousOn c1 (Icc 0 1) ∧ ContinuousOn c2 (Ici 0) ∧
      (∀ T > 0, InW212 T c3) ∧ BddAbove ((fun q ↦ c q) '' closedQInf) ∧
      (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, ∀ t ≥ 0, |c3 (x, t) - c3 (y, t)| ≤ L t * omega |x - y|) ∧
      ContinuousOn omega (Icc 0 1) ∧ (∀ s ∈ Icc 0 1, 0 ≤ omega s ∧ omega s ≤ 1) ∧
      ContinuousOn L (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ L t) ∧ Tendsto L atTop (𝓝 0) ∧
      0 < lam0 ∧ sSup ((fun q ↦ c q) '' closedQInf) < lam0 := Iff.rfl

theorem HasStandingCoeffAssumptions.hasCoeffDecomposition {theta : ℝ≥0} {f c : ℝ × ℝ → ℝ}
    {c1 c2 : ℝ → ℝ} {c3 : ℝ × ℝ → ℝ} {L omega : ℝ → ℝ} {lam0 : ℝ}
    (h : HasStandingCoeffAssumptions theta f c c1 c2 c3 L omega lam0) :
    HasCoeffDecomposition c c1 c2 c3 := by
  rcases h with ⟨-, -, -, -, h5, h6, h7, h8, -⟩
  exact ⟨h5, h6, h7, h8⟩

theorem HasStandingCoeffAssumptions.hasDecayingSpatialOscillation {theta : ℝ≥0} {f c : ℝ × ℝ → ℝ}
    {c1 c2 : ℝ → ℝ} {c3 : ℝ × ℝ → ℝ} {L omega : ℝ → ℝ} {lam0 : ℝ}
    (h : HasStandingCoeffAssumptions theta f c c1 c2 c3 L omega lam0) :
    HasDecayingSpatialOscillation c3 L omega := by
  rcases h with ⟨-, -, -, -, -, -, -, -, -, h10, h11, h12, h13, h14, h15, -⟩
  exact ⟨h10, h11, h12, h13, h14, h15⟩

theorem HasStandingCoeffAssumptions.hasReactionGap {theta : ℝ≥0} {f c : ℝ × ℝ → ℝ}
    {c1 c2 : ℝ → ℝ} {c3 : ℝ × ℝ → ℝ} {L omega : ℝ → ℝ} {lam0 : ℝ}
    (h : HasStandingCoeffAssumptions theta f c c1 c2 c3 L omega lam0) :
    HasReactionGap c lam0 := by
  rcases h with ⟨-, -, -, -, -, -, -, -, h9, -, -, -, -, -, -, h16, h17⟩
  exact ⟨h16, h9, h17⟩

/-- Assemble `HasStandingCoeffAssumptions` from its modular components, deriving `BddAbove`
automatically from `InParabolicHolderInf`. -/
theorem hasStandingCoeffAssumptions_of_components {theta : ℝ≥0} {f c : ℝ × ℝ → ℝ}
    {c1 c2 : ℝ → ℝ} {c3 : ℝ × ℝ → ℝ} {L omega : ℝ → ℝ} {lam0 : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta ≤ (1 / 2 : ℝ≥0))
    (hf : ContinuousOn f (Icc 0 1 ×ˢ Icc 0 1))
    (hc : InParabolicHolderInf theta c)
    (hdecomp : HasCoeffDecomposition c c1 c2 c3)
    (hosc : HasDecayingSpatialOscillation c3 L omega)
    (hlam0 : 0 < lam0) (hsup : sSup ((fun q ↦ c q) '' closedQInf) < lam0) :
    HasStandingCoeffAssumptions theta f c c1 c2 c3 L omega lam0 :=
  ⟨htheta0, htheta1, hf, hc, hdecomp.1, hdecomp.2.1, hdecomp.2.2.1, hdecomp.2.2.2,
    hc.bddAbove, hosc.1, hosc.2.1, hosc.2.2.1, hosc.2.2.2.1, hosc.2.2.2.2.1,
    hosc.2.2.2.2.2, hlam0, hsup⟩

theorem underlineLambda_pos {theta : ℝ≥0} {f c : ℝ × ℝ → ℝ}
    {c1 c2 : ℝ → ℝ} {c3 : ℝ × ℝ → ℝ} {L omega : ℝ → ℝ} {lam0 : ℝ}
    (h : HasStandingCoeffAssumptions theta f c c1 c2 c3 L omega lam0) :
    0 < underlineLambda c lam0 :=
  h.hasReactionGap.underlineLambda_pos

theorem underlineLambda_le {theta : ℝ≥0} {f c : ℝ × ℝ → ℝ}
    {c1 c2 : ℝ → ℝ} {c3 : ℝ × ℝ → ℝ} {L omega : ℝ → ℝ} {lam0 : ℝ}
    (h : HasStandingCoeffAssumptions theta f c c1 c2 c3 L omega lam0)
    {q : ℝ × ℝ} (hq : q ∈ closedQInf) : underlineLambda c lam0 ≤ lam0 - c q :=
  h.hasReactionGap.underlineLambda_le hq

/-- Pointwise backstepping kernel PDE and boundary conditions on the triangle `D` (without
bundling `C^2(D)` regularity; see `IsClassicalKernelSolution` for the `C^2(D)` conjunction). -/
def IsKernelPDE (lam0 : ℝ) (c1 : ℝ → ℝ) (f k : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ triangleD,
    partialKXX k p.1 p.2 - partialKYY k p.1 p.2 =
      muCoeff lam0 c1 p.1 p.2 * k p + f p + ∫ z in p.2..p.1, k (p.1, z) * f (z, p.2)) ∧
  (∀ x ∈ Icc 0 1, 2 * (partialKX k x x + partialKY k x x) = lam0) ∧
  (∀ x ∈ Icc 0 1, partialKY k x 0 = 0) ∧
  k (0, 0) = 0

theorem isKernelPDE_def (lam0 : ℝ) (c1 : ℝ → ℝ) (f k : ℝ × ℝ → ℝ) :
    IsKernelPDE lam0 c1 f k =
      ((∀ p ∈ triangleD,
        partialKXX k p.1 p.2 - partialKYY k p.1 p.2 =
          muCoeff lam0 c1 p.1 p.2 * k p + f p + ∫ z in p.2..p.1, k (p.1, z) * f (z, p.2)) ∧
      (∀ x ∈ Icc 0 1, 2 * (partialKX k x x + partialKY k x x) = lam0) ∧
      (∀ x ∈ Icc 0 1, partialKY k x 0 = 0) ∧
      k (0, 0) = 0) := by rfl

theorem isKernelPDE_iff (lam0 : ℝ) (c1 : ℝ → ℝ) (f k : ℝ × ℝ → ℝ) :
    IsKernelPDE lam0 c1 f k ↔
      (∀ p ∈ triangleD,
        partialKXX k p.1 p.2 - partialKYY k p.1 p.2 =
          muCoeff lam0 c1 p.1 p.2 * k p + f p + ∫ z in p.2..p.1, k (p.1, z) * f (z, p.2)) ∧
      (∀ x ∈ Icc 0 1, 2 * (partialKX k x x + partialKY k x x) = lam0) ∧
      (∀ x ∈ Icc 0 1, partialKY k x 0 = 0) ∧
      k (0, 0) = 0 := Iff.rfl

/-- Classical `C^2(D)` solution to the backstepping kernel PDE on `D`: combines `InC2D k` with
the pointwise kernel PDE and boundary conditions `IsKernelPDE`. -/
def IsClassicalKernelSolution (lam0 : ℝ) (c1 : ℝ → ℝ) (f k : ℝ × ℝ → ℝ) : Prop :=
  InC2D k ∧ IsKernelPDE lam0 c1 f k

theorem isClassicalKernelSolution_iff (lam0 : ℝ) (c1 : ℝ → ℝ) (f k : ℝ × ℝ → ℝ) :
    IsClassicalKernelSolution lam0 c1 f k ↔ InC2D k ∧ IsKernelPDE lam0 c1 f k := Iff.rfl

/-- Boundary feedback control law defined from a kernel `k`. -/
def controlLaw (k w : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  -k (1, 1) * w (1, t) - (∫ y in (0 : ℝ)..1, partialKX k 1 y * w (y, t))

theorem controlLaw_def (k w : ℝ × ℝ → ℝ) (t : ℝ) :
    controlLaw k w t = -k (1, 1) * w (1, t) - (∫ y in (0 : ℝ)..1, partialKX k 1 y * w (y, t)) := by
  rfl

theorem controlLaw_congr {k w₁ w₂ : ℝ × ℝ → ℝ} {t : ℝ}
    (h : ∀ y ∈ Icc 0 1, w₁ (y, t) = w₂ (y, t)) :
    controlLaw k w₁ t = controlLaw k w₂ t := by
  have hint :
      (∫ y in (0 : ℝ)..1, partialKX k 1 y * w₁ (y, t)) =
        ∫ y in (0 : ℝ)..1, partialKX k 1 y * w₂ (y, t) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    rw [h y hy]
  rw [controlLaw_def, controlLaw_def, h 1 (right_mem_Icc.2 zero_le_one), hint]

@[simp]
theorem controlLaw_const_mul (k w : ℝ × ℝ → ℝ) (a t : ℝ) :
    controlLaw k (fun q ↦ a * w q) t = a * controlLaw k w t := by
  rw [controlLaw_def, controlLaw_def]
  have h : (fun y : ℝ ↦ partialKX k 1 y * (a * w (y, t))) =
      fun y : ℝ ↦ a * (partialKX k 1 y * w (y, t)) := by ext y; ring
  rw [h, intervalIntegral.integral_const_mul]
  ring

/-- Admissible compatible initial datum set `W₀` for backstepping with kernel `k`. -/
def InInitialSetW0 (theta : ℝ≥0) (k : ℝ × ℝ → ℝ) (w0 : ℝ → ℝ) : Prop :=
  InH2Theta theta w0 ∧
    derivWithin w0 (Icc 0 1) 0 = 0 ∧
    derivWithin w0 (Icc 0 1) 1 = -k (1, 1) * w0 1 - ∫ y in (0 : ℝ)..1, partialKX k 1 y * w0 y

theorem inInitialSetW0_iff (theta : ℝ≥0) (k : ℝ × ℝ → ℝ) (w0 : ℝ → ℝ) :
    InInitialSetW0 theta k w0 ↔
      InH2Theta theta w0 ∧
        derivWithin w0 (Icc 0 1) 0 = 0 ∧
        derivWithin w0 (Icc 0 1) 1 =
          -k (1, 1) * w0 1 - ∫ y in (0 : ℝ)..1, partialKX k 1 y * w0 y :=
  Iff.rfl

/-- Classical solution to the open-loop parabolic PIDE on `(0, 1) × (0, T)` with input `U`. -/
def IsPlantSolution (T : ℝ) (c f : ℝ × ℝ → ℝ) (U w0 : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  InC21 T w ∧
    (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T,
      partialT T w x t = partialXX w x t + c (x, t) * w (x, t) +
        ∫ y in (0 : ℝ)..x, w (y, t) * f (x, y)) ∧
    (∀ t ∈ Ioo 0 T, partialX w 0 t = 0) ∧
    (∀ t ∈ Ioo 0 T, partialX w 1 t = U t) ∧
    (∀ x ∈ Ioo 0 1, w (x, 0) = w0 x)

theorem isPlantSolution_iff (T : ℝ) (c f : ℝ × ℝ → ℝ) (U w0 : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsPlantSolution T c f U w0 w ↔
      InC21 T w ∧
        (∀ x ∈ Ioo 0 1, ∀ t ∈ Ioo 0 T,
          partialT T w x t = partialXX w x t + c (x, t) * w (x, t) +
            ∫ y in (0 : ℝ)..x, w (y, t) * f (x, y)) ∧
        (∀ t ∈ Ioo 0 T, partialX w 0 t = 0) ∧
        (∀ t ∈ Ioo 0 T, partialX w 1 t = U t) ∧
        (∀ x ∈ Ioo 0 1, w (x, 0) = w0 x) := Iff.rfl

/-- Classical solution to the closed-loop parabolic PIDE under the feedback law `controlLaw k w`. -/
def IsClosedLoopSolution (T : ℝ) (c f k : ℝ × ℝ → ℝ) (w0 : ℝ → ℝ) (w : ℝ × ℝ → ℝ) : Prop :=
  IsPlantSolution T c f (controlLaw k w) w0 w

theorem isClosedLoopSolution_iff (T : ℝ) (c f k : ℝ × ℝ → ℝ) (w0 : ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    IsClosedLoopSolution T c f k w0 w ↔ IsPlantSolution T c f (controlLaw k w) w0 w := Iff.rfl

end ProblemDefinitions

end ParabolicBackstepping

end
