/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Viscosity.CrandallIshii

import PaperLib.Analysis.Viscosity.GeneralCrandallIshii
import TauCeti.Analysis.Calculus.Gradient

/-!
# Viscosity Solutions, Semijet Equivalences, and Crandall–Ishii–Lions Comparison

Reusable second-order viscosity PDE theory on real Hilbert spaces, verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Sec. 1 (Viscosity definitions & semijet bridges)**: `Optimization.IsDegenerateEllipticPDE`,
  `Optimization.IsViscositySubsolution`, `Optimization.IsViscositySupersolution`,
  `Optimization.IsViscositySolution`, congruence and negation-duality lemmas, 4-way semijet
  TFAE characterizations (`TauCeti.PDE` bridges), and $C^2$ classical equivalences.
* **Sec. 2 (Crandall–Ishii–Lions comparison principles)**: `Optimization.IsCILStructuralModulus`,
  sufficient Loewner and first-order criteria, bounded-domain comparison for semicontinuous and
  continuous sub/supersolutions (`Optimization.comparison_bounded_semicontinuous`,
  `Optimization.comparison_bounded`), and whole-space `Set.univ` comparison for bounded uniformly
  continuous solutions (`Optimization.comparison_univ`).
* **Sec. 3 (Bounded-domain witness & properness sharpness)**: non-degenerate bounded-domain
  comparison witness for $u - u'' = 0$ on $(-1, 1)$ via `Optimization.comparison_bounded`, and
  bounded-domain / whole-space sharpness counterexamples when strict properness (`γ > 0`) fails
  (`γ = 0`).

## Main declarations

* `Optimization.IsDegenerateEllipticPDE`, `Optimization.isDegenerateEllipticPDE_def`,
  `Optimization.isDegenerateEllipticPDE_iff_tauCeti`, `Optimization.isDegenerateEllipticPDE_iff`.
* `Optimization.IsViscositySubsolution`, `Optimization.isViscositySubsolution_def`,
  `Optimization.isViscositySubsolution_iff`, `Optimization.IsViscositySupersolution`,
  `Optimization.isViscositySupersolution_def`, `Optimization.isViscositySupersolution_iff`,
  `Optimization.IsViscositySolution`, `Optimization.isViscositySolution_def`,
  `Optimization.isViscositySolution_iff`, `Optimization.isViscositySubsolution_congr`,
  `Optimization.isViscositySupersolution_congr`, `Optimization.isViscositySolution_congr`,
  `Optimization.isViscositySubsolution_neg_iff`.
* `Optimization.tfae_isViscositySubsolution`, `Optimization.tfae_isViscositySupersolution`,
  `Optimization.isViscositySubsolution_iff_closedUpperSemijet`,
  `Optimization.isViscositySubsolution_iff_upperSemijet`,
  `Optimization.isViscositySupersolution_iff_closedLowerSemijet`,
  `Optimization.isViscositySupersolution_iff_lowerSemijet`,
  `Optimization.isViscositySubsolution_iff_classical`,
  `Optimization.isViscositySupersolution_iff_classical`,
  `Optimization.isViscositySolution_iff_classical`.
* `Optimization.IsCILStructuralModulus`, `Optimization.isCILStructuralModulus_def`,
  `Optimization.isCILStructuralModulus_iff`, `Optimization.isCILStructuralModulus_of_loewner`,
  `Optimization.isCILStructuralModulus_of_firstOrder`,
  `Optimization.comparison_bounded_semicontinuous`, `Optimization.comparison_bounded`,
  `Optimization.comparison_univ`.
* `Optimization.comparison_bounded_witness`,
  `Optimization.comparison_bounded_sharpness_zero_properness`,
  `Optimization.comparison_univ_sharpness_zero_properness`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Gradient NNReal

namespace Optimization

/-! ### Section 1: Viscosity Solutions and Semijet Equivalences -/

section ViscosityDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A second-order operator `F : H → ℝ → H → (H →L[ℝ] H) → ℝ` is **degenerate elliptic** if
it is antitone in the symmetric operator variable with respect to the Loewner order, matching
`TauCeti.PDE.IsDegenerateElliptic`. -/
def IsDegenerateEllipticPDE (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) : Prop :=
  TauCeti.PDE.IsDegenerateElliptic F

/-- Definitional unfolding of `IsDegenerateEllipticPDE`. -/
theorem isDegenerateEllipticPDE_def (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) :
    IsDegenerateEllipticPDE F = TauCeti.PDE.IsDegenerateElliptic F := by
  rw [IsDegenerateEllipticPDE]

/-- Equivalence between `Optimization.IsDegenerateEllipticPDE` and
`TauCeti.PDE.IsDegenerateElliptic`. -/
@[simp, grind =]
theorem isDegenerateEllipticPDE_iff_tauCeti {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} :
    IsDegenerateEllipticPDE F ↔ TauCeti.PDE.IsDegenerateElliptic F := by
  rw [isDegenerateEllipticPDE_def]

/-- Pointwise Loewner-order characterization of `IsDegenerateEllipticPDE`. -/
theorem isDegenerateEllipticPDE_iff {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} :
    IsDegenerateEllipticPDE F ↔
      ∀ x r p (X Y : H →L[ℝ] H), X.IsSymmetric → Y.IsSymmetric →
        (∀ v : H, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → F x r p Y ≤ F x r p X := by
  rw [isDegenerateEllipticPDE_iff_tauCeti, TauCeti.PDE.isDegenerateElliptic_iff]

variable [CompleteSpace H]

/-- `u : H → ℝ` is a **viscosity subsolution** of `F = 0` on `Ω` if whenever a $C^2$ test
function `φ` touches `u` from above at `x ∈ Ω` relative to `Ω`,
`F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0`. -/
def IsViscositySubsolution (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H) (u : H → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
    F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0

/-- Definitional unfolding of `IsViscositySubsolution`. -/
theorem isViscositySubsolution_def (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H) (u : H → ℝ) :
    IsViscositySubsolution F Ω u =
      (∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
        F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0) := by
  rw [IsViscositySubsolution]

/-- Pointwise characterization of `IsViscositySubsolution`. -/
@[simp, grind =]
theorem isViscositySubsolution_iff {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H} {u : H → ℝ} :
    IsViscositySubsolution F Ω u ↔
      ∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromAboveOn Ω u φ x →
        F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0 := by
  rw [isViscositySubsolution_def]

/-- `u : H → ℝ` is a **viscosity supersolution** of `F = 0` on `Ω` if whenever a $C^2$ test
function `φ` touches `u` from below at `x ∈ Ω` relative to `Ω`,
`0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x)`. -/
def IsViscositySupersolution (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H)
    (u : H → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
    0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x)

/-- Definitional unfolding of `IsViscositySupersolution`. -/
theorem isViscositySupersolution_def (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H) (u : H → ℝ) :
    IsViscositySupersolution F Ω u =
      (∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
        0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x)) := by
  rw [IsViscositySupersolution]

/-- Pointwise characterization of `IsViscositySupersolution`. -/
@[simp, grind =]
theorem isViscositySupersolution_iff {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H} {u : H → ℝ} :
    IsViscositySupersolution F Ω u ↔
      ∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiffAt ℝ 2 φ x → TauCeti.PDE.TouchesFromBelowOn Ω u φ x →
        0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) := by
  rw [isViscositySupersolution_def]

/-- `u : H → ℝ` is a **viscosity solution** of `F = 0` on `Ω` if it is simultaneously a
viscosity subsolution and a viscosity supersolution on `Ω`. -/
def IsViscositySolution (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H) (u : H → ℝ) : Prop :=
  IsViscositySubsolution F Ω u ∧ IsViscositySupersolution F Ω u

/-- Definitional unfolding of `IsViscositySolution`. -/
theorem isViscositySolution_def (F : H → ℝ → H → (H →L[ℝ] H) → ℝ) (Ω : Set H)
    (u : H → ℝ) :
    IsViscositySolution F Ω u =
      (IsViscositySubsolution F Ω u ∧ IsViscositySupersolution F Ω u) := by
  rw [IsViscositySolution]

/-- Characterization of `IsViscositySolution` as subsolution and supersolution. -/
@[simp, grind =]
theorem isViscositySolution_iff {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H} {u : H → ℝ} :
    IsViscositySolution F Ω u ↔
      IsViscositySubsolution F Ω u ∧ IsViscositySupersolution F Ω u := by
  rw [isViscositySolution_def]

/-- Congruence of `IsViscositySubsolution` under pointwise equality on `Ω`. -/
theorem isViscositySubsolution_congr {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H}
    {u v : H → ℝ} (huv : EqOn u v Ω) :
    IsViscositySubsolution F Ω u ↔ IsViscositySubsolution F Ω v := by
  have htouch : ∀ x ∈ Ω, ∀ φ : H → ℝ,
      TauCeti.PDE.TouchesFromAboveOn Ω u φ x ↔ TauCeti.PDE.TouchesFromAboveOn Ω v φ x := by
    intro x hx φ
    simp only [TauCeti.PDE.touchesFromAboveOn_iff, huv hx]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_congr ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [huv hy]
  simp only [isViscositySubsolution_iff]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun φ _ ↦ ?_
  rw [htouch x hx φ, huv hx]

/-- Congruence of `IsViscositySupersolution` under pointwise equality on `Ω`. -/
theorem isViscositySupersolution_congr {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H}
    {u v : H → ℝ} (huv : EqOn u v Ω) :
    IsViscositySupersolution F Ω u ↔ IsViscositySupersolution F Ω v := by
  have htouch : ∀ x ∈ Ω, ∀ φ : H → ℝ,
      TauCeti.PDE.TouchesFromBelowOn Ω u φ x ↔ TauCeti.PDE.TouchesFromBelowOn Ω v φ x := by
    intro x hx φ
    simp only [TauCeti.PDE.touchesFromBelowOn_iff, huv hx]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ eventually_congr ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [huv hy]
  simp only [isViscositySupersolution_iff]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun φ _ ↦ ?_
  rw [htouch x hx φ, huv hx]

/-- Congruence of `IsViscositySolution` under pointwise equality on `Ω`. -/
theorem isViscositySolution_congr {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H}
    {u v : H → ℝ} (huv : EqOn u v Ω) :
    IsViscositySolution F Ω u ↔ IsViscositySolution F Ω v :=
  and_congr (isViscositySubsolution_congr huv) (isViscositySupersolution_congr huv)

private lemma hessianOperator_neg_fun (φ : H → ℝ) (x : H) :
    TauCeti.hessianOperator (-φ) x = -TauCeti.hessianOperator φ x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-φ) = -∇ φ from funext fun _ ↦ TauCeti.gradient_neg, fderiv_neg]

/-- Negation duality: `u` is a viscosity subsolution of `F` iff `-u` is a viscosity supersolution
of `(x, r, p, X) ↦ -F x (-r) (-p) (-X)`. -/
theorem isViscositySubsolution_neg_iff {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} {Ω : Set H}
    {u : H → ℝ} :
    IsViscositySubsolution F Ω u ↔
      IsViscositySupersolution (fun x r p X ↦ -F x (-r) (-p) (-X)) Ω (-u) := by
  simp only [isViscositySubsolution_iff, isViscositySupersolution_iff, Pi.neg_apply, neg_neg,
    Left.nonneg_neg_iff]
  constructor
  · intro h x hx φ hφ ht
    have ht' := TauCeti.PDE.touchesFromBelowOn_iff_neg.mp ht
    rw [neg_neg] at ht'
    have hres := h x hx (-φ) hφ.neg ht'
    rwa [TauCeti.gradient_neg, hessianOperator_neg_fun] at hres
  · intro h x hx φ hφ ht
    have ht' : TauCeti.PDE.TouchesFromBelowOn Ω (-u) (-φ) x := by
      rwa [TauCeti.PDE.touchesFromBelowOn_iff_neg, neg_neg, neg_neg]
    have hres := h x hx (-φ) hφ.neg ht'
    rwa [TauCeti.gradient_neg, hessianOperator_neg_fun, neg_neg, neg_neg] at hres

/-- Four-way semijet equivalence for `IsViscositySubsolution` via
`TauCeti.PDE.tfae_viscositySubsolution`. -/
theorem tfae_isViscositySubsolution {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    List.TFAE
      [ IsViscositySubsolution F Ω u,
        ∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiff ℝ ⊤ φ → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x →
          F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x) ≤ 0,
        ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
          F x (u x) p X ≤ 0,
        ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x →
          F x (u x) p X ≤ 0 ] := by
  simpa only [← isViscositySubsolution_def] using
    TauCeti.PDE.tfae_viscositySubsolution (Ω := Ω) (u := u) hF

/-- Four-way semijet equivalence for `IsViscositySupersolution` via
`TauCeti.PDE.tfae_viscositySupersolution`. -/
theorem tfae_isViscositySupersolution {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    List.TFAE
      [ IsViscositySupersolution F Ω u,
        ∀ x ∈ Ω, ∀ φ : H → ℝ, ContDiff ℝ ⊤ φ → TauCeti.PDE.StrictTouchesFromBelowOn Ω u φ x →
          0 ≤ F x (u x) (∇ φ x) (TauCeti.hessianOperator φ x),
        ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
          0 ≤ F x (u x) p X,
        ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x →
          0 ≤ F x (u x) p X ] := by
  simpa only [← isViscositySupersolution_def] using
    TauCeti.PDE.tfae_viscositySupersolution (Ω := Ω) (u := u) hF

/-- Closed upper-semijet characterization of `IsViscositySubsolution`. -/
theorem isViscositySubsolution_iff_closedUpperSemijet {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    IsViscositySubsolution F Ω u ↔
      ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x →
        F x (u x) p X ≤ 0 :=
  (tfae_isViscositySubsolution hF).out 1 4

/-- Upper-semijet characterization of `IsViscositySubsolution`. -/
theorem isViscositySubsolution_iff_upperSemijet {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    IsViscositySubsolution F Ω u ↔
      ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x →
        F x (u x) p X ≤ 0 :=
  (tfae_isViscositySubsolution hF).out 1 3

/-- Closed lower-semijet characterization of `IsViscositySupersolution`. -/
theorem isViscositySupersolution_iff_closedLowerSemijet {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    IsViscositySupersolution F Ω u ↔
      ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x →
        0 ≤ F x (u x) p X :=
  (tfae_isViscositySupersolution hF).out 1 4

/-- Lower-semijet characterization of `IsViscositySupersolution`. -/
theorem isViscositySupersolution_iff_lowerSemijet {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)) :
    IsViscositySupersolution F Ω u ↔
      ∀ x ∈ Ω, ∀ (p : H) (X : H →L[ℝ] H), (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x →
        0 ≤ F x (u x) p X :=
  (tfae_isViscositySupersolution hF).out 1 3

/-- Classical $C^2$ equivalence for viscosity subsolutions of degenerate elliptic PDEs. -/
theorem isViscositySubsolution_iff_classical {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_ell : IsDegenerateEllipticPDE F) :
    IsViscositySubsolution F Ω u ↔
      ∀ x ∈ Ω, F x (u x) (∇ u x) (TauCeti.hessianOperator u x) ≤ 0 := by
  rw [isViscositySubsolution_iff_upperSemijet hF_cont]
  exact TauCeti.PDE.viscositySubsolution_iff_classical hΩ hu
    (isDegenerateEllipticPDE_iff_tauCeti.mp hF_ell)

/-- Classical $C^2$ equivalence for viscosity supersolutions of degenerate elliptic PDEs. -/
theorem isViscositySupersolution_iff_classical {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_ell : IsDegenerateEllipticPDE F) :
    IsViscositySupersolution F Ω u ↔
      ∀ x ∈ Ω, 0 ≤ F x (u x) (∇ u x) (TauCeti.hessianOperator u x) := by
  rw [isViscositySupersolution_iff_lowerSemijet hF_cont]
  exact TauCeti.PDE.viscositySupersolution_iff_classical hΩ hu
    (isDegenerateEllipticPDE_iff_tauCeti.mp hF_ell)

/-- Classical $C^2$ equivalence for viscosity solutions of degenerate elliptic PDEs. -/
theorem isViscositySolution_iff_classical {Ω : Set H} {u : H → ℝ}
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hF_ell : IsDegenerateEllipticPDE F) :
    IsViscositySolution F Ω u ↔
      ∀ x ∈ Ω, F x (u x) (∇ u x) (TauCeti.hessianOperator u x) = 0 := by
  rw [isViscositySolution_iff, isViscositySubsolution_iff_classical hΩ hu hF_cont hF_ell,
    isViscositySupersolution_iff_classical hΩ hu hF_cont hF_ell]
  exact ⟨fun ⟨h1, h2⟩ x hx ↦ le_antisymm (h1 x hx) (h2 x hx),
    fun h ↦ ⟨fun x hx ↦ (h x hx).le, fun x hx ↦ (h x hx).ge⟩⟩

end ViscosityDefs

/-! ### Section 2: Crandall–Ishii–Lions Comparison Principles -/

section ComparisonPrinciples

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Crandall–Ishii–Lions structural modulus condition for `F` on `Ω` with modulus `ω`:
whenever `α > 0`, `x, y ∈ Ω`, `‖p‖ ≤ α * ‖x - y‖`, and symmetric `X, Y` satisfy the
Crandall–Ishii coupled quadratic matrix inequality
`-(3 * α) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫ - ⟪Y η, η⟫ ≤ (3 * α) * ‖ξ - η‖ ^ 2`,
one has `F y r p Y - F x r p X ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)`. -/
def IsCILStructuralModulus (F : H → ℝ → H → (H →L[ℝ] H) → ℝ)
    (Ω : Set H) (ω : ℝ → ℝ) : Prop :=
  ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃x y : H⦄, x ∈ Ω → y ∈ Ω →
    ∀ (r : ℝ) (p : H) (X Y : H →L[ℝ] H),
      X.IsSymmetric → Y.IsSymmetric →
      ‖p‖ ≤ α * ‖x - y‖ →
      (∀ ξ η : H, -(3 * α) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
        ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ (3 * α) * ‖ξ - η‖ ^ 2) →
      F y r p Y - F x r p X ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)

/-- Definitional unfolding of `IsCILStructuralModulus`. -/
theorem isCILStructuralModulus_def (F : H → ℝ → H → (H →L[ℝ] H) → ℝ)
    (Ω : Set H) (ω : ℝ → ℝ) :
    IsCILStructuralModulus F Ω ω =
      (∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃x y : H⦄, x ∈ Ω → y ∈ Ω →
        ∀ (r : ℝ) (p : H) (X Y : H →L[ℝ] H),
          X.IsSymmetric → Y.IsSymmetric →
          ‖p‖ ≤ α * ‖x - y‖ →
          (∀ ξ η : H, -(3 * α) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
            ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ (3 * α) * ‖ξ - η‖ ^ 2) →
          F y r p Y - F x r p X ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) := by
  rw [IsCILStructuralModulus]

/-- Pointwise characterization of `IsCILStructuralModulus`. -/
@[simp, grind =]
theorem isCILStructuralModulus_iff {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    {Ω : Set H} {ω : ℝ → ℝ} :
    IsCILStructuralModulus F Ω ω ↔
      ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃x y : H⦄, x ∈ Ω → y ∈ Ω →
        ∀ (r : ℝ) (p : H) (X Y : H →L[ℝ] H),
          X.IsSymmetric → Y.IsSymmetric →
          ‖p‖ ≤ α * ‖x - y‖ →
          (∀ ξ η : H, -(3 * α) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ∧
            ⟪X ξ, ξ⟫_ℝ - ⟪Y η, η⟫_ℝ ≤ (3 * α) * ‖ξ - η‖ ^ 2) →
          F y r p Y - F x r p X ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖) := by
  rw [isCILStructuralModulus_def]

/-- Sufficient Loewner-order criterion for `IsCILStructuralModulus`: any structural modulus bound
valid for all Loewner-ordered symmetric pairs `X ≤ Y` implies `IsCILStructuralModulus`. -/
theorem isCILStructuralModulus_of_loewner {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    {Ω : Set H} {ω : ℝ → ℝ}
    (h : ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃x y : H⦄, x ∈ Ω → y ∈ Ω →
      ∀ (r : ℝ) (p : H) (X Y : H →L[ℝ] H),
        X.IsSymmetric → Y.IsSymmetric →
        ‖p‖ ≤ α * ‖x - y‖ →
        (∀ v : H, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) →
        F y r p Y - F x r p X ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    IsCILStructuralModulus F Ω ω := by
  rw [isCILStructuralModulus_iff]
  intro α hα x y hx hy r p X Y hX hY hp hquad
  refine h hα hx hy r p X Y hX hY hp fun v ↦ ?_
  have hv := (hquad v v).2
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hv
  linarith

/-- Degenerate ellipticity plus a first-order modulus in `x` yields `IsCILStructuralModulus`. -/
theorem isCILStructuralModulus_of_firstOrder {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    {Ω : Set H} {ω : ℝ → ℝ} (hF_ell : IsDegenerateEllipticPDE F)
    (h : ∀ ⦃α : ℝ⦄, 0 < α → ∀ ⦃x y : H⦄, x ∈ Ω → y ∈ Ω →
      ∀ (r : ℝ) (p : H) (X : H →L[ℝ] H),
        X.IsSymmetric → ‖p‖ ≤ α * ‖x - y‖ →
        F y r p X - F x r p X ≤ ω (α * ‖x - y‖ ^ 2 + ‖x - y‖)) :
    IsCILStructuralModulus F Ω ω := by
  refine isCILStructuralModulus_of_loewner fun α hα x y hx hy r p X Y hX hY hp hXY ↦ ?_
  have hell : F y r p Y ≤ F y r p X :=
    isDegenerateEllipticPDE_iff.mp hF_ell y r p X Y hX hY hXY
  linarith [h hα hx hy r p X hX hp]

private lemma upperSemijet_sub_quad {x₀ p : H} {u : H → ℝ} {δ : ℝ} {X : H →L[ℝ] H}
    (hq : (p, X) ∈ TauCeti.PDE.upperSemijet Set.univ (fun x ↦ u x - δ * ‖x‖ ^ 2) x₀) :
    (p + (2 * δ) • x₀, X + (2 * δ) • ContinuousLinearMap.id ℝ H) ∈
      TauCeti.PDE.upperSemijet Set.univ u x₀ := by
  rw [TauCeti.PDE.mem_upperSemijet_iff] at hq ⊢
  rcases hq with ⟨_, hX, hbound⟩
  have hsymm : (X + (2 * δ) • ContinuousLinearMap.id ℝ H).IsSymmetric := by
    simpa [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul] using
      hX.add ((LinearMap.IsSymmetric.id (𝕜 := ℝ) (E := H)).smul (c := 2 * δ) rfl)
  refine ⟨Set.mem_univ x₀, hsymm, fun ε hε ↦ (hbound ε hε).mono fun y hy ↦ ?_⟩
  have hnorm_sq : ‖y‖ ^ 2 = ‖x₀‖ ^ 2 + 2 * ⟪x₀, y - x₀⟫_ℝ + ‖y - x₀‖ ^ 2 := by
    have h := norm_add_sq_real x₀ (y - x₀)
    simpa only [add_sub_cancel] using h
  have heval : ⟪p + (2 * δ) • x₀, y - x₀⟫_ℝ +
      (1 / 2 : ℝ) * ⟪(X + (2 * δ) • ContinuousLinearMap.id ℝ H) (y - x₀), y - x₀⟫_ℝ =
      ⟪p, y - x₀⟫_ℝ + (1 / 2 : ℝ) * ⟪X (y - x₀), y - x₀⟫_ℝ +
        δ * (‖y‖ ^ 2 - ‖x₀‖ ^ 2) := by
    simp only [inner_add_left, real_inner_smul_left, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    rw [hnorm_sq]; ring
  linarith

private lemma closedUpperSemijet_sub_quad {x₀ p : H} {u : H → ℝ} (hu : ContinuousAt u x₀)
    {δ : ℝ} {X : H →L[ℝ] H}
    (hq : (p, X) ∈ TauCeti.PDE.closedUpperSemijet Set.univ (fun x ↦ u x - δ * ‖x‖ ^ 2) x₀) :
    (p + (2 * δ) • x₀, X + (2 * δ) • ContinuousLinearMap.id ℝ H) ∈
      TauCeti.PDE.closedUpperSemijet Set.univ u x₀ := by
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at hq ⊢
  rcases hq with ⟨_, hX, xs, ps, Xs, hmem, hxs, _, hps, hXs⟩
  have hsymm : (X + (2 * δ) • ContinuousLinearMap.id ℝ H).IsSymmetric := by
    simpa [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul] using
      hX.add ((LinearMap.IsSymmetric.id (𝕜 := ℝ) (E := H)).smul (c := 2 * δ) rfl)
  refine ⟨Set.mem_univ x₀, hsymm, xs, fun k ↦ ps k + (2 * δ) • xs k,
    fun k ↦ Xs k + (2 * δ) • ContinuousLinearMap.id ℝ H,
    fun k ↦ upperSemijet_sub_quad (hmem k), hxs, hu.tendsto.comp hxs,
    hps.add (tendsto_const_nhds.smul hxs), hXs.add tendsto_const_nhds⟩

private lemma closedLowerSemijet_add_quad {y₀ p : H} {v : H → ℝ}
    (hv : ContinuousAt v y₀) {δ : ℝ} {Y : H →L[ℝ] H}
    (hq : (p, Y) ∈ TauCeti.PDE.closedLowerSemijet Set.univ (fun y ↦ v y + δ * ‖y‖ ^ 2) y₀) :
    (p - (2 * δ) • y₀, Y - (2 * δ) • ContinuousLinearMap.id ℝ H) ∈
      TauCeti.PDE.closedLowerSemijet Set.univ v y₀ := by
  rw [TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at hq ⊢
  have hfun : -(fun y ↦ v y + δ * ‖y‖ ^ 2) = fun y ↦ (-v) y - δ * ‖y‖ ^ 2 := by
    ext y; simp only [Pi.neg_apply]; ring
  rw [hfun] at hq
  have hres := closedUpperSemijet_sub_quad hv.neg hq
  rwa [show -(p - (2 * δ) • y₀) = -p + (2 * δ) • y₀ by simp only [neg_sub]; abel,
    show -(Y - (2 * δ) • ContinuousLinearMap.id ℝ H) =
      -Y + (2 * δ) • ContinuousLinearMap.id ℝ H by simp only [neg_sub]; abel]

variable [FiniteDimensional ℝ H]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma exists_supConv_maximizer {K : Set H} (hK : IsCompact K) (hne : K.Nonempty)
    {u : H → ℝ} (hu : UpperSemicontinuousOn u K) {ε : ℝ} (_hε : 0 < ε) (x : H) :
    ∃ y ∈ K, TauCeti.PDE.supConvOn K u ε x = u y - ‖x - y‖ ^ 2 / (2 * ε) := by
  have hcont : ContinuousOn (fun y ↦ -(‖x - y‖ ^ 2 / (2 * ε))) K :=
    (((continuous_const.sub continuous_id).norm.pow 2).div_const (2 * ε)).neg.continuousOn
  have husc : UpperSemicontinuousOn (fun y ↦ u y - ‖x - y‖ ^ 2 / (2 * ε)) K := by
    intro z hz c hc
    dsimp only at hc
    have hd : 0 < (c - (u z - ‖x - z‖ ^ 2 / (2 * ε))) / 2 := by linarith only [hc]
    have h1 := hu z hz (u z + (c - (u z - ‖x - z‖ ^ 2 / (2 * ε))) / 2) (by linarith only [hd])
    have h2 := hcont z hz (Iio_mem_nhds (by linarith only [hd] :
      -(‖x - z‖ ^ 2 / (2 * ε)) <
        -(‖x - z‖ ^ 2 / (2 * ε)) + (c - (u z - ‖x - z‖ ^ 2 / (2 * ε))) / 2))
    filter_upwards [h1, h2] with y hy1 hy2
    change -(‖x - y‖ ^ 2 / (2 * ε)) <
      -(‖x - z‖ ^ 2 / (2 * ε)) + (c - (u z - ‖x - z‖ ^ 2 / (2 * ε))) / 2 at hy2
    linarith only [hy1, hy2, hc]
  obtain ⟨y, hyK, hy_max⟩ := husc.exists_isMaxOn hne hK
  refine ⟨y, hyK, ?_⟩
  rw [TauCeti.PDE.supConvOn_def]
  refine le_antisymm (csSup_le (hne.image _) fun r ⟨z, hz, hr⟩ ↦ hr ▸ hy_max hz)
    (le_csSup ⟨u y - ‖x - y‖ ^ 2 / (2 * ε), fun r ⟨z, hz, hr⟩ ↦ hr ▸ hy_max hz⟩ ⟨y, hyK, rfl⟩)

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
private lemma exists_infConv_minimizer {K : Set H} (hK : IsCompact K) (hne : K.Nonempty)
    {v : H → ℝ} (hv : LowerSemicontinuousOn v K) {ε : ℝ} (hε : 0 < ε) (x : H) :
    ∃ y ∈ K, TauCeti.PDE.infConvOn K v ε x = v y + ‖x - y‖ ^ 2 / (2 * ε) := by
  obtain ⟨y, hyK, hy⟩ :=
    exists_supConv_maximizer hK hne (upperSemicontinuousOn_neg_iff.mpr hv) hε x
  refine ⟨y, hyK, ?_⟩
  rw [TauCeti.PDE.infConvOn_def, hy]; simp only [Pi.neg_apply]; ring

private lemma closedUpperSemijet_of_supConv_limit {Ω : Set H} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : H → ℝ} (hu : UpperSemicontinuousOn u (closure Ω))
    {M_u m₀ η r₀ : ℝ} (hη : 0 < η) (hr₀ : 0 < r₀) (hMu : ∀ z ∈ closure Ω, u z ≤ M_u)
    {x₀ x_k p_k : H} {X_k : H →L[ℝ] H} (hx_ball : x_k ∈ ball x₀ r₀)
    (hball2 : ball x₀ (2 * r₀) ⊆ Ω) (hK_bdd : 2 * η * (M_u - m₀ + 1) < r₀ ^ 2)
    (hjet : (p_k, X_k) ∈ TauCeti.PDE.closedUpperSemijet Ω
      (TauCeti.PDE.supConvOn (closure Ω) u η) x_k)
    (huk_lb : m₀ ≤ TauCeti.PDE.supConvOn (closure Ω) u η x_k) :
    let w_k := x_k + η • p_k
    w_k ∈ Ω ∧
      TauCeti.PDE.supConvOn (closure Ω) u η x_k = u w_k - ‖x_k - w_k‖ ^ 2 / (2 * η) ∧
      (p_k, X_k) ∈ TauCeti.PDE.closedUpperSemijet Ω u w_k := by
  intro w_k
  have hK_cpct : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hK_ne : (closure Ω).Nonempty :=
    ⟨x₀, subset_closure (hball2 (mem_ball_self (by positivity)))⟩
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at hjet
  rcases hjet with ⟨_, hXsymm, xs, ps, Xs, hmem, hxs, hsu, hps, hXs⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hxs.eventually (isOpen_ball.mem_nhds hx_ball)).and
    (hsu.eventually (Ioi_mem_nhds (by linarith : m₀ - 1 <
      TauCeti.PDE.supConvOn (closure Ω) u η x_k))))
  have hstep : ∀ k : ℕ, ∃ w : H, w ∈ Ω ∧ w = xs (k + N) + η • ps (k + N) ∧
      (ps (k + N), Xs (k + N)) ∈ TauCeti.PDE.upperSemijet Ω u w ∧
      TauCeti.PDE.supConvOn (closure Ω) u η (xs (k + N)) =
        u w - ‖xs (k + N) - w‖ ^ 2 / (2 * η) ∧
      ‖xs (k + N) - w‖ ^ 2 ≤ 2 * η * (M_u - m₀ + 1) := by
    intro k
    have hk := hN (k + N) (Nat.le_add_left N k)
    obtain ⟨w, hw_cl, hw_eq⟩ := exists_supConv_maximizer hK_cpct hK_ne hu hη (xs (k + N))
    have hnorm_sq : ‖xs (k + N) - w‖ ^ 2 ≤ 2 * η * (M_u - m₀ + 1) := by
      have hdiv : ‖xs (k + N) - w‖ ^ 2 / (2 * η) ≤ M_u - m₀ + 1 := by
        have := hMu w hw_cl; linarith [hk.2]
      calc ‖xs (k + N) - w‖ ^ 2 = (‖xs (k + N) - w‖ ^ 2 / (2 * η)) * (2 * η) := by
            field_simp [hη.ne']
        _ ≤ 2 * η * (M_u - m₀ + 1) := by nlinarith
    have hdist_lt : ‖xs (k + N) - w‖ < r₀ := by
      have hsq : ‖xs (k + N) - w‖ ^ 2 < r₀ ^ 2 := hnorm_sq.trans_lt hK_bdd
      nlinarith [norm_nonneg (xs (k + N) - w)]
    have hwΩ : w ∈ Ω := hball2 (by
      rw [mem_ball]
      calc dist w x₀ ≤ dist w (xs (k + N)) + dist (xs (k + N)) x₀ :=
            dist_triangle w (xs (k + N)) x₀
        _ = ‖xs (k + N) - w‖ + dist (xs (k + N)) x₀ := by
            rw [dist_comm w (xs (k + N)), dist_eq_norm]
        _ < r₀ + r₀ := add_lt_add hdist_lt hk.1
        _ = 2 * r₀ := by ring)
    obtain ⟨hw_eq2, hjet_w, _⟩ := TauCeti.PDE.mem_upperSemijet_of_supConvOn hΩ subset_closure
      hη hMu hwΩ hw_eq (hmem (k + N))
    exact ⟨w, hwΩ, hw_eq2, hjet_w, hw_eq, hnorm_sq⟩
  choose ws hwsΩ hws_eq hws_jet hws_sup hws_norm using hstep
  have hxs_s := hxs.comp (tendsto_add_atTop_nat N)
  have hps_s := hps.comp (tendsto_add_atTop_nat N)
  have hws_lim : Tendsto ws atTop (𝓝 w_k) := by
    have h : (fun k ↦ xs (k + N) + η • ps (k + N)) = ws := funext fun k ↦ (hws_eq k).symm
    rw [← h]; exact hxs_s.add (tendsto_const_nhds.smul hps_s)
  have hdiff_lim : Tendsto (fun k ↦ ‖xs (k + N) - ws k‖ ^ 2) atTop (𝓝 (‖x_k - w_k‖ ^ 2)) :=
    (hxs_s.sub hws_lim).norm.pow 2
  have hnorm_wk : ‖x_k - w_k‖ ^ 2 ≤ 2 * η * (M_u - m₀ + 1) :=
    le_of_tendsto hdiff_lim (.of_forall hws_norm)
  have hdist_wk : ‖x_k - w_k‖ < r₀ := by
    have hsq : ‖x_k - w_k‖ ^ 2 < r₀ ^ 2 := hnorm_wk.trans_lt hK_bdd
    nlinarith [norm_nonneg (x_k - w_k)]
  have hw_kΩ : w_k ∈ Ω := hball2 (by
    rw [mem_ball] at hx_ball ⊢
    calc dist w_k x₀ ≤ ‖x_k - w_k‖ + dist x_k x₀ := by
          simpa only [dist_comm, dist_eq_norm] using dist_triangle w_k x_k x₀
      _ < r₀ + r₀ := add_lt_add hdist_wk hx_ball
      _ = 2 * r₀ := by ring)
  set L : ℝ := TauCeti.PDE.supConvOn (closure Ω) u η x_k + ‖x_k - w_k‖ ^ 2 / (2 * η)
  have hu_le_L : u w_k ≤ L := by
    have := TauCeti.PDE.sub_sq_le_supConvOn hη hMu (x := x_k) (subset_closure hw_kΩ)
    dsimp only [L]; linarith
  have hu_lim_L : Tendsto (fun k ↦ u (ws k)) atTop (𝓝 L) := by
    have heq : (fun k ↦ u (ws k)) = fun k ↦
        TauCeti.PDE.supConvOn (closure Ω) u η (xs (k + N)) +
          ‖xs (k + N) - ws k‖ ^ 2 / (2 * η) := funext fun k ↦ by linarith [hws_sup k]
    rw [heq]; exact (hsu.comp (tendsto_add_atTop_nat N)).add (hdiff_lim.div_const (2 * η))
  have hL_le_u : L ≤ u w_k := le_of_forall_pos_le_add fun ε hε ↦ by
    have hev : ∀ᶠ k in atTop, u (ws k) < u w_k + ε :=
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hws_lim
        (.of_forall fun k ↦ subset_closure (hwsΩ k))).eventually
        (hu w_k (subset_closure hw_kΩ) (u w_k + ε) (by linarith))
    exact le_of_tendsto hu_lim_L (hev.mono fun _ h ↦ h.le)
  have heq_wk : u w_k = L := le_antisymm hu_le_L hL_le_u
  refine ⟨hw_kΩ, by dsimp only [L] at heq_wk; linarith, ?_⟩
  rw [TauCeti.PDE.mem_closedUpperSemijet_iff]
  exact ⟨hw_kΩ, hXsymm, ws, fun k ↦ ps (k + N), fun k ↦ Xs (k + N), hws_jet, hws_lim,
    heq_wk ▸ hu_lim_L, hps_s, hXs.comp (tendsto_add_atTop_nat N)⟩

private lemma closedLowerSemijet_of_infConv_limit {Ω : Set H} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {v : H → ℝ} (hv : LowerSemicontinuousOn v (closure Ω))
    {m_v M₁ η r₀ : ℝ} (hη : 0 < η) (hr₀ : 0 < r₀) (hmv : ∀ z ∈ closure Ω, m_v ≤ v z)
    {x₀ y_k p_k : H} {Y_k : H →L[ℝ] H} (hy_ball : y_k ∈ ball x₀ r₀)
    (hball2 : ball x₀ (2 * r₀) ⊆ Ω) (hK_bdd : 2 * η * (M₁ - m_v + 1) < r₀ ^ 2)
    (hjet : (p_k, Y_k) ∈ TauCeti.PDE.closedLowerSemijet Ω
      (TauCeti.PDE.infConvOn (closure Ω) v η) y_k)
    (hvk_ub : TauCeti.PDE.infConvOn (closure Ω) v η y_k ≤ M₁) :
    let z_k := y_k - η • p_k
    z_k ∈ Ω ∧
      TauCeti.PDE.infConvOn (closure Ω) v η y_k = v z_k + ‖y_k - z_k‖ ^ 2 / (2 * η) ∧
      (p_k, Y_k) ∈ TauCeti.PDE.closedLowerSemijet Ω v z_k := by
  have hneg_inf : -(TauCeti.PDE.infConvOn (closure Ω) v η) =
      TauCeti.PDE.supConvOn (closure Ω) (-v) η := by
    ext z; simp only [Pi.neg_apply, TauCeti.PDE.infConvOn_def, neg_neg]
  have hjet' : (-p_k, -Y_k) ∈ TauCeti.PDE.closedUpperSemijet Ω
      (TauCeti.PDE.supConvOn (closure Ω) (-v) η) y_k := by
    rw [← hneg_inf]
    exact TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hjet
  have hres := closedUpperSemijet_of_supConv_limit hΩ hΩ_bdd
    (upperSemicontinuousOn_neg_iff.mpr hv) (M_u := -m_v) (m₀ := -M₁) hη hr₀
    (fun z hz ↦ neg_le_neg (hmv z hz)) hy_ball hball2
    (by convert hK_bdd using 2; ring) hjet'
    (by rw [TauCeti.PDE.infConvOn_def] at hvk_ub; linarith)
  rcases hres with ⟨hzΩ, heq, hjet_neg⟩
  have hzk : y_k + η • (-p_k) = y_k - η • p_k := by rw [smul_neg, sub_eq_add_neg]
  rw [hzk] at hzΩ heq hjet_neg
  refine ⟨hzΩ, ?_, TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mpr hjet_neg⟩
  rw [TauCeti.PDE.infConvOn_def, heq]; simp only [Pi.neg_apply]; ring

/-- **Crandall–Ishii–Lions comparison principle (bounded domain, semicontinuous)**:
on a bounded open subset `Ω` of a finite-dimensional real inner product space `H`, if `F` is
continuous, proper (`γ * (r - s) ≤ F x r p X - F x s p X` for `s ≤ r` with `γ > 0`), and
satisfies `IsCILStructuralModulus F Ω ω` with `ω t → 0` as `t → 0⁺`, then any upper
semicontinuous viscosity subsolution `u` and lower semicontinuous viscosity supersolution `v` on
`closure Ω` satisfying `u ≤ v` on `frontier Ω` must satisfy `u ≤ v` on all of `closure Ω`. -/
theorem comparison_bounded_semicontinuous {Ω : Set H} (hΩ : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    {γ : ℝ} (hγ : 0 < γ)
    (hF_prop : ∀ x ∈ Ω, ∀ (r s : ℝ) (p : H) (X : H →L[ℝ] H),
      s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (hF_cil : IsCILStructuralModulus F Ω ω)
    {u v : H → ℝ} (hu_usc : UpperSemicontinuousOn u (closure Ω))
    (hv_lsc : LowerSemicontinuousOn v (closure Ω))
    (hu_sub : IsViscositySubsolution F Ω u) (hv_sup : IsViscositySupersolution F Ω v)
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z₀, hz₀_cl, hz₀_lt⟩ := hnot
  have hK_cpct : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hK_ne : (closure Ω).Nonempty := ⟨z₀, hz₀_cl⟩
  have huv_usc : UpperSemicontinuousOn (fun x ↦ u x - v x) (closure Ω) := fun x hx c hc ↦ by
    have h1 := hu_usc x hx ((u x - v x + c) / 2 + v x) (by linarith)
    have h2 := hv_lsc x hx (v x - (c - (u x - v x)) / 2) (by linarith)
    filter_upwards [h1, h2] with y hy1 hy2; linarith
  obtain ⟨z_star, hz_star_cl, hz_star_max⟩ := huv_usc.exists_isMaxOn hK_ne hK_cpct
  set M₀ : ℝ := u z_star - v z_star
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (sub_pos.mpr hz₀_lt) (hz_star_max hz₀_cl)
  obtain ⟨z_u, _, hz_u_max⟩ := hu_usc.exists_isMaxOn hK_ne hK_cpct
  obtain ⟨z_v, _, hz_v_min⟩ := hv_lsc.exists_isMinOn hK_ne hK_cpct
  set M_u : ℝ := u z_u
  set m_v : ℝ := v z_v
  have hMu : ∀ z ∈ closure Ω, u z ≤ M_u := fun _ hz ↦ hz_u_max hz
  have hmv : ∀ z ∈ closure Ω, m_v ≤ v z := fun _ hz ↦ hz_v_min hz
  set K_bnd : ℝ := M_u - m_v - M₀ + 1
  have hK_pos : 0 < K_bnd := by
    have := sub_le_sub (hMu z_star hz_star_cl) (hmv z_star hz_star_cl)
    dsimp only [K_bnd]; linarith
  let α : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let η : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 2
  let u_n : ℕ → H → ℝ := fun n ↦ TauCeti.PDE.supConvOn (closure Ω) u (η n)
  let v_n : ℕ → H → ℝ := fun n ↦ TauCeti.PDE.infConvOn (closure Ω) v (η n)
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by positivity
  have hη_pos : ∀ n, 0 < η n := fun n ↦ by positivity
  have hu_cont : ∀ n, Continuous (u_n n) := fun n ↦
    TauCeti.PDE.continuous_supConvOn hK_ne hΩ_bdd.closure (hη_pos n) hMu
  have hv_cont : ∀ n, Continuous (v_n n) := fun n ↦
    TauCeti.PDE.continuous_infConvOn hK_ne hΩ_bdd.closure (hη_pos n) hmv
  let Φ : ℕ → H × H → ℝ := fun n z ↦
    u_n n z.1 - v_n n z.2 - (α n / 2) * ‖z.1 - z.2‖ ^ 2
  have hΦ_cont : ∀ n, Continuous (Φ n) := fun n ↦
    ((hu_cont n).comp continuous_fst).sub ((hv_cont n).comp continuous_snd) |>.sub
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2))
  choose p_n hp_n_cl hp_n_max using fun n ↦
    (hK_cpct.prod hK_cpct).exists_isMaxOn (hK_ne.prod hK_ne) (hΦ_cont n).continuousOn
  let x_n : ℕ → H := fun n ↦ (p_n n).1
  let y_n : ℕ → H := fun n ↦ (p_n n).2
  have hxy_lb : ∀ n, M₀ ≤ u_n n (x_n n) - v_n n (y_n n) - (α n / 2) * ‖x_n n - y_n n‖ ^ 2 :=
    fun n ↦ by
    have h1 := hp_n_max n (Set.mk_mem_prod hz_star_cl hz_star_cl)
    change Φ n (z_star, z_star) ≤ Φ n (p_n n) at h1
    dsimp only [Φ, x_n, y_n] at h1
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h1
    exact le_trans (sub_le_sub (TauCeti.PDE.le_supConvOn (hη_pos n) hMu hz_star_cl)
      (TauCeti.PDE.infConvOn_le (hη_pos n) hmv hz_star_cl)) h1
  choose xh_n hxh_cl hxh_eq using fun n ↦
    exists_supConv_maximizer hK_cpct hK_ne hu_usc (hη_pos n) (x_n n)
  choose yh_n hyh_cl hyh_eq using fun n ↦
    exists_infConv_minimizer hK_cpct hK_ne hv_lsc (hη_pos n) (y_n n)
  have hquad_bnd : ∀ n, (α n / 2) * ‖x_n n - y_n n‖ ^ 2 +
      ‖x_n n - xh_n n‖ ^ 2 / (2 * η n) + ‖y_n n - yh_n n‖ ^ 2 / (2 * η n) ≤ K_bnd := fun n ↦ by
    have h1 := hxy_lb n
    dsimp only [u_n, v_n] at h1
    rw [hxh_eq n, hyh_eq n] at h1
    linarith [hMu (xh_n n) (hxh_cl n), hmv (yh_n n) (hyh_cl n)]
  have hxy_norm_sq : ∀ n, ‖x_n n - y_n n‖ ^ 2 ≤ (2 * K_bnd) / α n := fun n ↦ by
    rw [le_div_iff₀ (hα_pos n)]
    have := hquad_bnd n
    have h1 : 0 ≤ ‖x_n n - xh_n n‖ ^ 2 / (2 * η n) := by positivity
    have h2 : 0 ≤ ‖y_n n - yh_n n‖ ^ 2 / (2 * η n) := by positivity
    linarith
  have hxxh_norm_sq : ∀ n, ‖x_n n - xh_n n‖ ^ 2 ≤ 2 * η n * K_bnd := fun n ↦ by
    have h1 : ‖x_n n - xh_n n‖ ^ 2 / (2 * η n) ≤ K_bnd := by
      have := hquad_bnd n
      have ha : 0 ≤ (α n / 2) * ‖x_n n - y_n n‖ ^ 2 := by positivity
      have hb : 0 ≤ ‖y_n n - yh_n n‖ ^ 2 / (2 * η n) := by positivity
      linarith
    exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (mul_comm _ _)
  have hyyh_norm_sq : ∀ n, ‖y_n n - yh_n n‖ ^ 2 ≤ 2 * η n * K_bnd := fun n ↦ by
    have h1 : ‖y_n n - yh_n n‖ ^ 2 / (2 * η n) ≤ K_bnd := by
      have := hquad_bnd n
      have ha : 0 ≤ (α n / 2) * ‖x_n n - y_n n‖ ^ 2 := by positivity
      have hb : 0 ≤ ‖x_n n - xh_n n‖ ^ 2 / (2 * η n) := by positivity
      linarith
    exact (div_le_iff₀ (by positivity)).mp h1 |>.trans_eq (mul_comm _ _)
  obtain ⟨x_star, hx_star_cl, φ, hφ_mono, hxφ⟩ := hK_cpct.tendsto_subseq fun n ↦ (hp_n_cl n).1
  change Tendsto (fun k ↦ x_n (φ k)) atTop (𝓝 x_star) at hxφ
  have hα_lim : Tendsto (fun k ↦ α (φ k)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ_mono.tendsto_atTop
  have hη_lim : Tendsto (fun k ↦ η (φ k)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ((φ k : ℝ) + 1) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hα_lim
    simp only [η, one_div]
    exact tendsto_inv_atTop_zero.comp hsq
  have hd_xy_lim : Tendsto (fun k ↦ ‖x_n (φ k) - y_n (φ k)‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ hxy_norm_sq (φ k)) (tendsto_const_nhds.div_atTop hα_lim)).sqrt
  have hd_xxh_lim : Tendsto (fun k ↦ ‖x_n (φ k) - xh_n (φ k)‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ hxxh_norm_sq (φ k))
      (by simpa using (tendsto_const_nhds.mul hη_lim).mul_const K_bnd)).sqrt
  have hd_yyh_lim : Tendsto (fun k ↦ ‖y_n (φ k) - yh_n (φ k)‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using (squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun k ↦ hyyh_norm_sq (φ k))
      (by simpa using (tendsto_const_nhds.mul hη_lim).mul_const K_bnd)).sqrt
  have hyφ : Tendsto (fun k ↦ y_n (φ k)) atTop (𝓝 x_star) := by
    simpa only [sub_sub_cancel, sub_zero] using
      hxφ.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hd_xy_lim)
  have hxhφ : Tendsto (fun k ↦ xh_n (φ k)) atTop (𝓝 x_star) := by
    simpa only [sub_sub_cancel, sub_zero] using
      hxφ.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hd_xxh_lim)
  have hyhφ : Tendsto (fun k ↦ yh_n (φ k)) atTop (𝓝 x_star) := by
    simpa only [sub_sub_cancel, sub_zero] using
      hyφ.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hd_yyh_lim)
  have hgap_bound : ∀ ε > 0, ∀ᶠ k in atTop,
      M₀ + (α (φ k) / 2) * ‖x_n (φ k) - y_n (φ k)‖ ^ 2 < u x_star - v x_star + ε := fun ε hε ↦ by
    have hu_ev := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxhφ
      (.of_forall fun k ↦ hxh_cl (φ k))).eventually
      (hu_usc x_star hx_star_cl (u x_star + ε / 2) (by linarith))
    have hv_ev := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyhφ
      (.of_forall fun k ↦ hyh_cl (φ k))).eventually
      (hv_lsc x_star hx_star_cl (v x_star - ε / 2) (by linarith))
    filter_upwards [hu_ev, hv_ev] with k huk hvk
    have h1 := hxy_lb (φ k)
    dsimp only [u_n, v_n] at h1
    rw [hxh_eq (φ k), hyh_eq (φ k)] at h1
    have ha : 0 ≤ ‖x_n (φ k) - xh_n (φ k)‖ ^ 2 / (2 * η (φ k)) := by positivity
    have hb : 0 ≤ ‖y_n (φ k) - yh_n (φ k)‖ ^ 2 / (2 * η (φ k)) := by positivity
    linarith
  have hmax_at_xstar : u x_star - v x_star = M₀ := le_antisymm (hz_star_max hx_star_cl)
    (le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨k, hk⟩ := (hgap_bound ε hε).exists
      have hnn : 0 ≤ (α (φ k) / 2) * ‖x_n (φ k) - y_n (φ k)‖ ^ 2 := by positivity
      linarith)
  have hx_star_Ω : x_star ∈ Ω := by
    by_contra hnotΩ
    have hle := hbd x_star (hΩ.frontier_eq ▸ ⟨hx_star_cl, hnotΩ⟩)
    linarith
  have hαd_lim : Tendsto (fun k ↦ α (φ k) * ‖x_n (φ k) - y_n (φ k)‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hgap_bound (ε / 2) (by positivity))
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [hmax_at_xstar] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx_star_Ω)
  set r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hball2 : ball x_star (2 * r₀) ⊆ Ω := by
    simpa only [r₀, mul_div_cancel₀ r₁ (by norm_num : (2 : ℝ) ≠ 0)] using hr₁_sub
  obtain ⟨t₀, ht₀_mem, ht₀_sub⟩ :=
    mem_nhdsGE_iff_exists_Ico_subset.mp (hω (Iio_mem_nhds (mul_pos hγ hM₀_pos)))
  have ht₀_pos : 0 < t₀ := ht₀_mem
  have hω_ev : ∀ᶠ k in atTop,
      α (φ k) * ((3 : ℝ) * ‖x_n (φ k) - y_n (φ k)‖) ^ 2 +
        (3 : ℝ) * ‖x_n (φ k) - y_n (φ k)‖ < t₀ := by
    have harg_lim : Tendsto (fun k ↦ α (φ k) * ((3 : ℝ) * ‖x_n (φ k) - y_n (φ k)‖) ^ 2 +
        (3 : ℝ) * ‖x_n (φ k) - y_n (φ k)‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ 9 * (α (φ k) * ‖x_n (φ k) - y_n (φ k)‖ ^ 2) +
          3 * ‖x_n (φ k) - y_n (φ k)‖) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using
          ((tendsto_const_nhds (x := (9 : ℝ))).mul hαd_lim).add
            ((tendsto_const_nhds (x := (3 : ℝ))).mul hd_xy_lim)
      exact h0.congr (fun k ↦ by ring)
    exact harg_lim.eventually (Iio_mem_nhds ht₀_pos)
  have hK_ev : ∀ᶠ k in atTop, 2 * η (φ k) * K_bnd < r₀ ^ 2 :=
    (tendsto_const_nhds.mul hη_lim |>.mul_const K_bnd).eventually
      (Iio_mem_nhds (by simpa using sq_pos_of_pos hr₀_pos))
  obtain ⟨k, hxk_ball, hyk_ball, hK_lt, hω_lt⟩ :=
    ((hxφ.eventually (ball_mem_nhds x_star hr₀_pos)).and
      ((hyφ.eventually (ball_mem_nhds x_star hr₀_pos)).and (hK_ev.and hω_ev))).exists
  set n : ℕ := φ k
  change x_n n ∈ ball x_star r₀ at hxk_ball
  change y_n n ∈ ball x_star r₀ at hyk_ball
  have hloc : IsLocalMaxOn (fun z : H × H ↦
      u_n n z.1 - v_n n z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * (1 / α n))) (Ω ×ˢ Ω) (x_n n, y_n n) :=
    eventually_nhdsWithin_of_forall fun z hz ↦ by
      have hd : ∀ a b : H, ‖a - b‖ ^ 2 / (2 * (1 / α n)) = (α n / 2) * ‖a - b‖ ^ 2 := fun a b ↦ by
        field_simp [(hα_pos n).ne']
      simp_rw [hd]
      exact hp_n_max n (Set.mk_mem_prod (subset_closure hz.1) (subset_closure hz.2))
  obtain ⟨X, Y, hXjet, hYjet, hquad⟩ := TauCeti.PDE.crandall_ishii_quadratic_of_isLocalMaxOn hΩ
    (hu_cont n).continuousOn (hv_cont n).continuousOn (one_div_pos.mpr (hα_pos n))
    (hball2 (ball_subset_ball (by linarith) hxk_ball))
    (hball2 (ball_subset_ball (by linarith) hyk_ball)) hloc
  rw [one_div_one_div] at hXjet hYjet
  set p : H := α n • (x_n n - y_n n)
  have huk_lb : M₀ + m_v ≤ u_n n (x_n n) := by
    have h1 := hxy_lb n
    have h2 := TauCeti.PDE.le_infConvOn_of_bdd hK_ne (hη_pos n) hmv (y_n n)
    have hnn : 0 ≤ (α n / 2) * ‖x_n n - y_n n‖ ^ 2 := by positivity
    linarith
  have hvk_ub : v_n n (y_n n) ≤ M_u - M₀ := by
    have h1 := hxy_lb n
    have h2 := TauCeti.PDE.supConvOn_le_of_bdd hK_ne (hη_pos n) hMu (x_n n)
    have hnn : 0 ≤ (α n / 2) * ‖x_n n - y_n n‖ ^ 2 := by positivity
    linarith
  obtain ⟨hwΩ, hu_w, hjet_w⟩ := closedUpperSemijet_of_supConv_limit hΩ hΩ_bdd hu_usc
    (M_u := M_u) (m₀ := M₀ + m_v) (hη_pos n) hr₀_pos hMu hxk_ball hball2
    (by convert hK_lt using 2; dsimp only [K_bnd]; ring) hXjet huk_lb
  obtain ⟨hzΩ, hv_z, hjet_z⟩ := closedLowerSemijet_of_infConv_limit hΩ hΩ_bdd hv_lsc
    (m_v := m_v) (M₁ := M_u - M₀) (hη_pos n) hr₀_pos hmv hyk_ball hball2
    (by convert hK_lt using 2; dsimp only [K_bnd]; ring) hYjet hvk_ub
  set w : H := x_n n + η n • p
  set z : H := y_n n - η n • p
  have hw_sub_z : w - z = (1 + 2 * α n * η n) • (x_n n - y_n n) := by
    dsimp only [w, z, p]; rw [smul_smul]; module
  have hscale_le : 1 + 2 * α n * η n ≤ 3 := by
    have hprod : α n * η n ≤ 1 := by
      dsimp only [α, η]
      rw [mul_one_div, div_le_one (sq_pos_of_pos (hα_pos n))]
      nlinarith [hα_pos n]
    linarith
  have hnorm_wz_ge : ‖x_n n - y_n n‖ ≤ ‖w - z‖ := by
    rw [hw_sub_z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (by linarith [mul_nonneg (hα_pos n).le (hη_pos n).le])
  have hnorm_wz_le : ‖w - z‖ ≤ 3 * ‖x_n n - y_n n‖ := by
    rw [hw_sub_z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hscale_le (norm_nonneg _)
  have hp_norm : ‖p‖ ≤ α n * ‖w - z‖ := by
    rw [show p = α n • (x_n n - y_n n) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hα_pos n)]
    exact mul_le_mul_of_nonneg_left hnorm_wz_ge (hα_pos n).le
  have hsub_val :=
    (isViscositySubsolution_iff_closedUpperSemijet hF_cont).mp hu_sub w hwΩ p X hjet_w
  have hsup_val :=
    (isViscositySupersolution_iff_closedLowerSemijet hF_cont).mp hv_sup z hzΩ p Y hjet_z
  have huv_wz : M₀ ≤ u w - v z := by
    have h1 := hxy_lb n
    dsimp only [u_n, v_n] at h1
    rw [hu_w, hv_z] at h1
    have ha : 0 ≤ ‖x_n n - w‖ ^ 2 / (2 * η n) := by positivity
    have hb : 0 ≤ ‖y_n n - z‖ ^ 2 / (2 * η n) := by positivity
    have hc : 0 ≤ (α n / 2) * ‖x_n n - y_n n‖ ^ 2 := by positivity
    linarith
  have hprop := hF_prop z hzΩ (u w) (v z) p Y (by linarith)
  have hcil := hF_cil (hα_pos n) hwΩ hzΩ (u w) p X Y
    (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hjet_w).2.1
    (TauCeti.PDE.mem_closedLowerSemijet_iff.mp hjet_z).2.1 hp_norm
    fun ξ η' ↦ by simpa only [one_div, div_inv_eq_mul, neg_mul, mul_assoc] using hquad ξ η'
  have harg_le : α n * ‖w - z‖ ^ 2 + ‖w - z‖ ≤
      α n * ((3 : ℝ) * ‖x_n n - y_n n‖) ^ 2 + (3 : ℝ) * ‖x_n n - y_n n‖ := by
    have hsq : ‖w - z‖ ^ 2 ≤ ((3 : ℝ) * ‖x_n n - y_n n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_wz_le 2
    nlinarith [(hα_pos n).le]
  have hω_lt' : ω (α n * ‖w - z‖ ^ 2 + ‖w - z‖) < γ * M₀ :=
    ht₀_sub ⟨by positivity, harg_le.trans_lt hω_lt⟩
  have hγ_lb : γ * M₀ ≤ γ * (u w - v z) := mul_le_mul_of_nonneg_left huv_wz hγ.le
  linarith

/-- **Crandall–Ishii–Lions comparison principle (bounded domain, continuous)**:
on a bounded open subset `Ω` of a finite-dimensional real inner product space `H`, if `F` is
continuous, proper (`γ > 0`), and satisfies `IsCILStructuralModulus F Ω ω` with `ω t → 0` as
`t → 0⁺`, then any continuous viscosity subsolution `u` and continuous viscosity supersolution `v`
on `closure Ω` with `u ≤ v` on `frontier Ω` satisfy `u ≤ v` on `closure Ω`. -/
theorem comparison_bounded {Ω : Set H} (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    {γ : ℝ} (hγ : 0 < γ)
    (hF_prop : ∀ x ∈ Ω, ∀ (r s : ℝ) (p : H) (X : H →L[ℝ] H),
      s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (hF_cil : IsCILStructuralModulus F Ω ω)
    {u v : H → ℝ} (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_sub : IsViscositySubsolution F Ω u) (hv_sup : IsViscositySupersolution F Ω v)
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) :
    ∀ x ∈ closure Ω, u x ≤ v x :=
  comparison_bounded_semicontinuous hΩ hΩ_bdd hF_cont hγ hF_prop hω hF_cil
    hu_cont.upperSemicontinuousOn hv_cont.lowerSemicontinuousOn hu_sub hv_sup hbd

/-- **Crandall–Ishii–Lions comparison principle (whole space `Set.univ`)**:
for bounded uniformly continuous viscosity sub/supersolutions `u, v` on a finite-dimensional real
inner product space `H`, assuming continuity, properness (`γ > 0`), `IsCILStructuralModulus`, and
uniform continuity of `F` in `(p, X)` on bounded `(r, p, X)` uniformly in `x : H`, one has
`u x ≤ v x` everywhere on `H` (proved via quadratic penalty `δ * (‖x‖ ^ 2 + ‖y‖ ^ 2)`). -/
theorem comparison_univ {F : H → ℝ → H → (H →L[ℝ] H) → ℝ}
    (hF_cont : Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2))
    {γ : ℝ} (hγ : 0 < γ)
    (hF_prop : ∀ (x : H) (r s : ℝ) (p : H) (X : H →L[ℝ] H),
      s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[≥] 0) (𝓝 0))
    (hF_cil : IsCILStructuralModulus F Set.univ ω)
    (hF_unif : ∀ R > 0, ∀ ε > 0, ∃ η > 0,
      ∀ (x : H) (r : ℝ) (p₁ p₂ : H) (X₁ X₂ : H →L[ℝ] H),
        |r| ≤ R → ‖p₁‖ ≤ R → ‖X₁‖ ≤ R → ‖p₁ - p₂‖ ≤ η → ‖X₁ - X₂‖ ≤ η →
        |F x r p₁ X₁ - F x r p₂ X₂| ≤ ε)
    {u v : H → ℝ} (hu_unif : UniformContinuous u) (hv_unif : UniformContinuous v)
    (hu_bdd : ∃ M : ℝ, ∀ x : H, |u x| ≤ M) (hv_bdd : ∃ M : ℝ, ∀ x : H, |v x| ≤ M)
    (hu_sub : IsViscositySubsolution F Set.univ u)
    (hv_sup : IsViscositySupersolution F Set.univ v) :
    ∀ x : H, u x ≤ v x := by
  by_contra hnot; push Not at hnot
  obtain ⟨z₀, hz₀⟩ := hnot
  obtain ⟨M₁, hM₁⟩ := hu_bdd; obtain ⟨M₂, hM₂⟩ := hv_bdd
  obtain ⟨M, hM_pos, huM, hvM⟩ :
      ∃ M : ℝ, 1 ≤ M ∧ (∀ x : H, |u x| ≤ M) ∧ (∀ x : H, |v x| ≤ M) :=
    ⟨max (max M₁ M₂) 1, le_max_right _ _,
      fun x ↦ (hM₁ x).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun x ↦ (hM₂ x).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hbdd_uv : BddAbove (Set.range (fun x ↦ u x - v x)) := ⟨2 * M, fun _ ⟨x, hr⟩ ↦ hr ▸ by
    linarith [(abs_le.mp (huM x)).2, (abs_le.mp (hvM x)).1]⟩
  set M₀ : ℝ := sSup (Set.range (fun x ↦ u x - v x))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (sub_pos.mpr hz₀) (le_csSup hbdd_uv ⟨z₀, rfl⟩)
  set η₀ : ℝ := γ * M₀ / 8
  obtain ⟨t₀, ht₀_mem, ht₀_sub⟩ :=
    mem_nhdsGE_iff_exists_Ico_subset.mp (hω (Iio_mem_nhds (by positivity : 0 < η₀)))
  have ht₀_pos : 0 < t₀ := ht₀_mem
  set ε_v : ℝ := min (t₀ / 16) 1
  obtain ⟨r_v, hr_v_pos, hrv_unif⟩ := Metric.uniformContinuous_iff.mp hv_unif ε_v (by positivity)
  obtain ⟨α, hα_pos, hα_rv, hα_t₀⟩ : ∃ α : ℝ,
      0 < α ∧ Real.sqrt (8 * M / α) < r_v ∧ Real.sqrt (8 * M / α) < t₀ / 4 := by
    refine ⟨max (16 * M / r_v ^ 2) (max (256 * M / t₀ ^ 2) 1), by positivity, ?_, ?_⟩
    · refine (Real.sqrt_lt' hr_v_pos).mpr ?_
      have h1 : 16 * M ≤ max (16 * M / r_v ^ 2) (max (256 * M / t₀ ^ 2) 1) * r_v ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hr_v_pos)).mp (le_max_left _ _)
      have h2 : 8 * M / max (16 * M / r_v ^ 2) (max (256 * M / t₀ ^ 2) 1) ≤ r_v ^ 2 / 2 :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      linarith [sq_pos_of_pos hr_v_pos]
    · refine (Real.sqrt_lt' (by positivity)).mpr ?_
      have h1 : 256 * M ≤ max (16 * M / r_v ^ 2) (max (256 * M / t₀ ^ 2) 1) * t₀ ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos ht₀_pos)).mp ((le_max_left _ _).trans (le_max_right _ _))
      have h2 : 8 * M / max (16 * M / r_v ^ 2) (max (256 * M / t₀ ^ 2) 1) ≤ t₀ ^ 2 / 32 :=
        (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
      nlinarith [sq_pos_of_pos ht₀_pos]
  obtain ⟨R, hR_u, hR_p, hR_X⟩ :
      ∃ R : ℝ, M ≤ R ∧ Real.sqrt (8 * M * α) ≤ R ∧ 3 * α ≤ R :=
    ⟨max (2 * M + 1) (max (Real.sqrt (8 * M * α) + 1) (3 * α + 1)),
      le_trans (by linarith) (le_max_left _ _),
      le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _)),
      le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) hR_u
  obtain ⟨η_F, hηF_pos, hηF_unif⟩ := hF_unif R hR_pos η₀ (by positivity)
  set gap : ℝ := min (M₀ / 4) (t₀ / 16)
  have hgap_pos : 0 < gap := by positivity
  obtain ⟨_, ⟨x_star, rfl⟩, hx_star_gt⟩ :=
    exists_lt_of_lt_csSup (Set.range_nonempty _) (sub_lt_self M₀ hgap_pos)
  obtain ⟨δ, hδ_pos, hδ_xstar, hδ_2, hδ_sqrt⟩ : ∃ δ : ℝ, 0 < δ ∧
      2 * δ * ‖x_star‖ ^ 2 < gap ∧ 2 * δ ≤ η_F ∧ 2 * Real.sqrt (δ * (4 * M)) ≤ η_F := by
    set C_δ : ℝ := min 1 (min (gap / (2 * (‖x_star‖ ^ 2 + 1)))
      (min (η_F / 2) (η_F ^ 2 / (64 * M + 1))))
    have hCδ_pos : 0 < C_δ := by positivity
    refine ⟨C_δ / 2, half_pos hCδ_pos, ?_, ?_, ?_⟩
    · have h1 : C_δ * (2 * (‖x_star‖ ^ 2 + 1)) ≤ gap :=
        (le_div_iff₀ (by positivity : 0 < 2 * (‖x_star‖ ^ 2 + 1))).mp
          ((min_le_right _ _).trans (min_le_left _ _))
      nlinarith [sq_nonneg ‖x_star‖]
    · have h1 : C_δ ≤ η_F / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    · have h2 : C_δ * (64 * M + 1) ≤ η_F ^ 2 :=
        (le_div_iff₀ (by positivity : 0 < 64 * M + 1)).mp
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h4 : Real.sqrt (4 * ((C_δ / 2) * (4 * M))) ≤ Real.sqrt (η_F ^ 2) :=
        Real.sqrt_le_sqrt (by
          have hM_nn : 0 ≤ M := by positivity
          have hC_nn : 0 ≤ C_δ := hCδ_pos.le
          nlinarith only [h2, hM_nn, hC_nn])
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_mul (by norm_num), hsq4, Real.sqrt_sq hηF_pos.le] at h4
      exact h4
  let Ψ : H × H → ℝ := fun z ↦
    u z.1 - v z.2 - (α / 2) * ‖z.1 - z.2‖ ^ 2 - δ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
  have hΨ_cont : Continuous Ψ :=
    ((hu_unif.continuous.comp continuous_fst).sub (hv_unif.continuous.comp continuous_snd)).sub
      (continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)) |>.sub
      (continuous_const.mul ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)))
  obtain ⟨R_dom, hRdom_nn, hxstar_ball, hr_sq⟩ : ∃ R_dom : ℝ,
      0 ≤ R_dom ∧ x_star ∈ closedBall (0 : H) R_dom ∧ (2 * M + 1) / δ < R_dom ^ 2 := by
    set R_d : ℝ := max ‖x_star‖ (Real.sqrt ((2 * M + 1) / δ)) + 1
    refine ⟨R_d, by positivity, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      linarith [le_max_left ‖x_star‖ (Real.sqrt ((2 * M + 1) / δ))]
    · have h1 : Real.sqrt ((2 * M + 1) / δ) < R_d := by
        dsimp only [R_d]; linarith [le_max_right ‖x_star‖ (Real.sqrt ((2 * M + 1) / δ))]
      have hsq1 : Real.sqrt ((2 * M + 1) / δ) ^ 2 < R_d ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity : 0 ≤ (2 * M + 1) / δ)] at hsq1
  obtain ⟨⟨x₀, y₀⟩, _, hx₀y₀_max⟩ :=
    ((isCompact_closedBall (0 : H) R_dom).prod
      (isCompact_closedBall (0 : H) R_dom)).exists_isMaxOn
      ⟨(x_star, x_star), ⟨hxstar_ball, hxstar_ball⟩⟩ hΨ_cont.continuousOn
  have hΨ_xstar_pos : M₀ / 2 < Ψ (x_star, x_star) := by
    dsimp only [Ψ]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    linarith [min_le_left (M₀ / 4) (t₀ / 16)]
  have hΨ₀_gt : M₀ / 2 < Ψ (x₀, y₀) :=
    hΨ_xstar_pos.trans_le (hx₀y₀_max (Set.mk_mem_prod hxstar_ball hxstar_ball))
  have hΨ_global : ∀ x y : H, Ψ (x, y) ≤ Ψ (x₀, y₀) := fun x y ↦ by
    by_cases hmem : (x, y) ∈ closedBall (0 : H) R_dom ×ˢ closedBall (0 : H) R_dom
    · exact hx₀y₀_max hmem
    · have hgt : R_dom < ‖x‖ ∨ R_dom < ‖y‖ := by
        by_contra hle; push Not at hle
        exact hmem ⟨by simpa [mem_closedBall, dist_zero_right] using hle.1,
          by simpa [mem_closedBall, dist_zero_right] using hle.2⟩
      have hsq_gt : (2 * M + 1) / δ < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rcases hgt with h | h
        · linarith only [hr_sq, pow_lt_pow_left₀ h hRdom_nn two_ne_zero, sq_nonneg ‖y‖]
        · linarith only [hr_sq, pow_lt_pow_left₀ h hRdom_nn two_ne_zero, sq_nonneg ‖x‖]
      have hneg : Ψ (x, y) < -1 := by
        dsimp only [Ψ]
        have h2 := (div_lt_iff₀ hδ_pos).mp hsq_gt |>.trans_eq (mul_comm _ _)
        have hnn : 0 ≤ (α / 2) * ‖x - y‖ ^ 2 := by positivity
        linarith only [h2, hnn, (abs_le.mp (huM x)).2, (abs_le.mp (hvM y)).1]
      linarith only [hneg, hΨ₀_gt, hM₀_pos]
  have hrough_diff : ‖x₀ - y₀‖ ≤ Real.sqrt (8 * M / α) := by
    have h1 : α * ‖x₀ - y₀‖ ^ 2 ≤ 8 * M := by
      have hnn : 0 ≤ δ * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by positivity
      dsimp only [Ψ] at hΨ₀_gt
      linarith only [hΨ₀_gt, hM₀_pos, hM_pos, hnn, (abs_le.mp (huM x₀)).2, (abs_le.mp (hvM y₀)).1]
    have h2 : ‖x₀ - y₀‖ ^ 2 ≤ 8 * M / α :=
      (le_div_iff₀ hα_pos).mpr (by linarith only [h1, mul_comm α (‖x₀ - y₀‖ ^ 2)])
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h2
  have hv_diff : |v x₀ - v y₀| < ε_v :=
    hrv_unif (by rw [dist_eq_norm]; exact hrough_diff.trans_lt hα_rv)
  have hδ_sum : δ * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) < 3 * t₀ / 16 := by
    have hux : u x₀ - v x₀ ≤ M₀ := le_csSup hbdd_uv ⟨x₀, rfl⟩
    have h1 := hΨ_global x_star x_star
    dsimp only [Ψ] at h1
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h1
    have hnn : 0 ≤ (α / 2) * ‖x₀ - y₀‖ ^ 2 := by positivity
    linarith only [hux, h1, hnn, (abs_lt.mp hv_diff).2, hx_star_gt, hδ_xstar,
      min_le_right (M₀ / 4) (t₀ / 16), min_le_left (t₀ / 16) 1]
  have hdiag : (α / 2) * ‖x₀ - y₀‖ ^ 2 ≤ v x₀ - v y₀ + δ * (‖x₀‖ ^ 2 - ‖y₀‖ ^ 2) := by
    have h1 := hΨ_global x₀ x₀
    dsimp only [Ψ] at h1; simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      sub_zero] at h1; linarith only [h1]
  have harg_small : α * ‖x₀ - y₀‖ ^ 2 + ‖x₀ - y₀‖ < t₀ := by
    have h2 : δ * (‖x₀‖ ^ 2 - ‖y₀‖ ^ 2) ≤ δ * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
      have hy : 0 ≤ δ * ‖y₀‖ ^ 2 := by positivity
      linarith only [hy]
    have h4 := hrough_diff.trans_lt hα_t₀
    linarith only [hdiag, h2, hδ_sum, h4, ht₀_pos, (abs_lt.mp hv_diff).2, min_le_left (t₀ / 16) 1]
  have hu_sub_v_lb : M₀ / 2 < u x₀ - v y₀ := by
    have ha : 0 ≤ (α / 2) * ‖x₀ - y₀‖ ^ 2 := by positivity
    have hb : 0 ≤ δ * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by positivity
    dsimp only [Ψ] at hΨ₀_gt; linarith only [hΨ₀_gt, ha, hb]
  let u_δ : H → ℝ := fun x ↦ u x - δ * ‖x‖ ^ 2
  let v_δ : H → ℝ := fun y ↦ v y + δ * ‖y‖ ^ 2
  have huδ_cont : ContinuousOn u_δ Set.univ :=
    (hu_unif.continuous.sub (continuous_const.mul (continuous_norm.pow 2))).continuousOn
  have hvδ_cont : ContinuousOn v_δ Set.univ :=
    (hv_unif.continuous.add (continuous_const.mul (continuous_norm.pow 2))).continuousOn
  obtain ⟨X, Y, hXjet, hYjet, hquad⟩ := TauCeti.PDE.crandall_ishii_quadratic isOpen_univ
    huδ_cont hvδ_cont (one_div_pos.mpr hα_pos) one_pos (x₀ := x₀) (y₀ := y₀)
    (subset_univ _) (subset_univ _) fun x _ y _ ↦ by
      have hd : ∀ a b : H, ‖a - b‖ ^ 2 / (2 * (1 / α)) = (α / 2) * ‖a - b‖ ^ 2 := fun a b ↦ by
        field_simp [hα_pos.ne']
      rw [hd, hd]
      have hψ := hΨ_global x y
      dsimp only [u_δ, v_δ, Ψ] at hψ ⊢
      linarith only [hψ]
  rw [one_div_one_div] at hXjet hYjet
  set p : H := α • (x₀ - y₀)
  have hXsymm : X.IsSymmetric := (TauCeti.PDE.mem_closedUpperSemijet_iff.mp hXjet).2.1
  have hYsymm : Y.IsSymmetric := (TauCeti.PDE.mem_closedLowerSemijet_iff.mp hYjet).2.1
  have hXnorm : ‖X‖ ≤ 3 * α := TauCeti.PDE.opNorm_le_of_isSymmetric_quad hXsymm (by positivity)
    fun v ↦ by
      have h := hquad v 0
      simp only [map_zero, inner_zero_left, sub_zero, norm_zero, zero_pow two_ne_zero, add_zero,
        one_div, div_inv_eq_mul, neg_mul, mul_assoc] at h
      exact abs_le.mpr ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hYnorm : ‖Y‖ ≤ 3 * α := TauCeti.PDE.opNorm_le_of_isSymmetric_quad hYsymm (by positivity)
    fun w ↦ by
      have h := hquad 0 w
      simp only [map_zero, inner_zero_left, zero_sub, norm_zero, zero_pow two_ne_zero, zero_add,
        norm_neg, one_div, div_inv_eq_mul, neg_mul, mul_assoc] at h
      exact abs_le.mpr ⟨by linarith only [h.2], by linarith only [h.1]⟩
  have hp_norm_R : ‖p‖ ≤ R := by
    rw [show p = α • (x₀ - y₀) from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    have h1 := mul_le_mul_of_nonneg_left hrough_diff hα_pos.le
    have hsq : α * Real.sqrt (8 * M / α) = Real.sqrt (8 * M * α) := by
      calc α * Real.sqrt (8 * M / α)
          = Real.sqrt (α ^ 2) * Real.sqrt (8 * M / α) := by rw [Real.sqrt_sq hα_pos.le]
        _ = Real.sqrt (8 * M * α) := by
            rw [← Real.sqrt_mul (sq_nonneg α)]; congr 1; field_simp [hα_pos.ne']
    linarith only [h1, hsq, hR_p]
  have hXnorm_R : ‖X‖ ≤ R := hXnorm.trans hR_X
  have hYnorm_R : ‖Y‖ ≤ R := hYnorm.trans hR_X
  have hux₀_R : |u x₀| ≤ R := (huM x₀).trans hR_u
  have hvy₀_R : |v y₀| ≤ R := (hvM y₀).trans hR_u
  have hsub_val := (isViscositySubsolution_iff_closedUpperSemijet hF_cont).mp hu_sub x₀
    (Set.mem_univ x₀) (p + (2 * δ) • x₀) (X + (2 * δ) • ContinuousLinearMap.id ℝ H)
    (closedUpperSemijet_sub_quad hu_unif.continuous.continuousAt hXjet)
  have hsup_val := (isViscositySupersolution_iff_closedLowerSemijet hF_cont).mp hv_sup y₀
    (Set.mem_univ y₀) (p - (2 * δ) • y₀) (Y - (2 * δ) • ContinuousLinearMap.id ℝ H)
    (closedLowerSemijet_add_quad hv_unif.continuous.continuousAt hYjet)
  have hδ_pt : ∀ z : H, δ * ‖z‖ ^ 2 ≤ 4 * M → ‖(2 * δ) • z‖ ≤ η_F := fun z hz ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : (2 * δ * ‖z‖) ^ 2 ≤ (2 * Real.sqrt (δ * (4 * M))) ^ 2 := by
      calc (2 * δ * ‖z‖) ^ 2 = 4 * δ * (δ * ‖z‖ ^ 2) := by ring
        _ ≤ 4 * δ * (4 * M) := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (2 * Real.sqrt (δ * (4 * M))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h3 : 2 * δ * ‖z‖ ≤ 2 * Real.sqrt (δ * (4 * M)) := by
      have hsq := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsq
    exact h3.trans hδ_sqrt
  have hsum_bd : δ * ‖x₀‖ ^ 2 + δ * ‖y₀‖ ^ 2 ≤ 4 * M := by
    have hnn : 0 ≤ (α / 2) * ‖x₀ - y₀‖ ^ 2 := by positivity
    dsimp only [Ψ] at hΨ₀_gt
    linarith only [hΨ₀_gt, hM₀_pos, hM_pos, hnn, (abs_le.mp (huM x₀)).2, (abs_le.mp (hvM y₀)).1]
  have hδid_norm : ‖(2 * δ) • ContinuousLinearMap.id ℝ H‖ ≤ η_F := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans hδ_2
  have hx₀_nn : 0 ≤ δ * ‖x₀‖ ^ 2 := by positivity
  have hy₀_nn : 0 ≤ δ * ‖y₀‖ ^ 2 := by positivity
  have hshift_u := hηF_unif x₀ (u x₀) p (p + (2 * δ) • x₀) X
    (X + (2 * δ) • ContinuousLinearMap.id ℝ H) hux₀_R hp_norm_R hXnorm_R
    (by simpa [sub_add_cancel_left, norm_neg] using hδ_pt x₀ (by linarith only [hsum_bd, hy₀_nn]))
    (by simpa [sub_add_cancel_left, norm_neg] using hδid_norm)
  have hshift_v := hηF_unif y₀ (v y₀) p (p - (2 * δ) • y₀) Y
    (Y - (2 * δ) • ContinuousLinearMap.id ℝ H) hvy₀_R hp_norm_R hYnorm_R
    (by simpa [sub_sub_cancel] using hδ_pt y₀ (by linarith only [hsum_bd, hx₀_nn]))
    (by simpa [sub_sub_cancel] using hδid_norm)
  have hp_norm : ‖p‖ ≤ α * ‖x₀ - y₀‖ := by
    rw [show p = α • (x₀ - y₀) from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
  have hcil := hF_cil hα_pos (Set.mem_univ x₀) (Set.mem_univ y₀) (u x₀) p X Y
    hXsymm hYsymm hp_norm fun ξ η' ↦ by
      simpa only [one_div, div_inv_eq_mul, neg_mul, mul_assoc] using hquad ξ η'
  have hω_lt : ω (α * ‖x₀ - y₀‖ ^ 2 + ‖x₀ - y₀‖) < η₀ := ht₀_sub ⟨by positivity, harg_small⟩
  have hprop := hF_prop y₀ (u x₀) (v y₀) p Y (by linarith only [hu_sub_v_lb, hM₀_pos])
  have hγ_lb : γ * M₀ / 2 ≤ γ * (u x₀ - v y₀) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hu_sub_v_lb.le hγ.le
  dsimp only [η₀] at hω_lt hshift_u hshift_v
  linarith only [hsub_val, hsup_val, (abs_le.mp hshift_u).2, (abs_le.mp hshift_v).1,
    hcil, hω_lt, hprop, hγ_lb, mul_pos hγ hM₀_pos]

end ComparisonPrinciples

/-! ### Section 3: Bounded-Domain Witness and Properness Sharpness -/

section Witnesses

private lemma hessianOperator_real_apply_one (φ : ℝ → ℝ) (x : ℝ) :
    TauCeti.hessianOperator φ x 1 = iteratedDeriv 2 φ x := by
  have h := TauCeti.inner_hessianOperator_left φ x 1 1
  rw [TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv] at h
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul, smul_eq_mul] using h

private lemma real_clm_le_of_inner {X Y : ℝ →L[ℝ] ℝ} (hXY : ∀ v : ℝ, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    X 1 ≤ Y 1 := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul] using hXY 1

/-- **Bounded-domain comparison witness on `(-1, 1)`**: for the linear elliptic PDE
`F(x, r, p, X) = r - X(1)` (representing $u - u'' = 0$) on `Ω = ball (0 : ℝ) 1`, `F` is
continuous, degenerate elliptic, proper (`γ = 1`), and satisfies `IsCILStructuralModulus` with
zero modulus; the smooth subsolution `u(x) = x ^ 2 - 1` and supersolution `v(x) = 1 - x ^ 2`
vanish on `frontier Ω` and satisfy `u ≤ v` on `closure Ω` via `comparison_bounded`, with strict
separation `u 0 < v 0` at the origin. -/
theorem comparison_bounded_witness :
    let Ω : Set ℝ := Metric.ball (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun _ r _ X ↦ r - X 1
    let u : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    let v : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    IsDegenerateEllipticPDE F ∧
      IsCILStructuralModulus F Ω (fun _ ↦ 0) ∧
      IsViscositySubsolution F Ω u ∧
      IsViscositySupersolution F Ω v ∧
      (∀ x ∈ closure Ω, u x ≤ v x) ∧
      u 0 < v 0 := by
  intro Ω F u v
  have hF_cont :
      Continuous (fun q : ℝ × ℝ × ℝ × (ℝ →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    continuous_snd.fst.sub
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp continuous_snd.snd.snd)
  have hF_ell : IsDegenerateEllipticPDE F := isDegenerateEllipticPDE_iff.mpr
    fun _ r _ X Y _ _ hXY ↦ by dsimp only [F]; linarith [real_clm_le_of_inner hXY]
  have hF_cil : IsCILStructuralModulus F Ω (fun _ ↦ 0) := isCILStructuralModulus_of_loewner
    fun _ _ _ _ _ _ r _ X Y _ _ _ hXY ↦ by dsimp only [F]; linarith [real_clm_le_of_inner hXY]
  have hu_c2 : ContDiff ℝ 2 u := (contDiff_id.pow 2).sub contDiff_const
  have hv_c2 : ContDiff ℝ 2 v := contDiff_const.sub (contDiff_id.pow 2)
  have hu_d2 : ∀ x : ℝ, iteratedDeriv 2 u x = 2 := fun x ↦ by
    have hd1 : deriv u = fun y : ℝ ↦ 2 * y := funext fun y ↦ by
      have h := (((hasDerivAt_id y).mul (hasDerivAt_id y)).sub_const (1 : ℝ)).deriv
      simp [u, sq, two_mul] at h ⊢
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
  have hv_d2 : ∀ x : ℝ, iteratedDeriv 2 v x = -2 := fun x ↦ by
    have hd1 : deriv v = fun y : ℝ ↦ -(2 * y) := funext fun y ↦ by
      have h := (((hasDerivAt_id y).mul (hasDerivAt_id y)).const_sub (1 : ℝ)).deriv
      simp [v, sq, two_mul] at h ⊢
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
  have hball_sq : ∀ x ∈ Ω, x ^ 2 ≤ 1 := fun x hx ↦ by
    have hball : |x| < 1 := by simpa [Ω, Metric.mem_ball, Real.dist_eq] using hx
    nlinarith [abs_lt.mp hball]
  have hu_sub : IsViscositySubsolution F Ω u :=
    (isViscositySubsolution_iff_classical isOpen_ball hu_c2.contDiffOn hF_cont hF_ell).mpr
      fun x hx ↦ by
        dsimp only [F, u]; rw [hessianOperator_real_apply_one, hu_d2 x]
        linarith [hball_sq x hx]
  have hv_sup : IsViscositySupersolution F Ω v :=
    (isViscositySupersolution_iff_classical isOpen_ball hv_c2.contDiffOn hF_cont hF_ell).mpr
      fun x hx ↦ by
        dsimp only [F, v]; rw [hessianOperator_real_apply_one, hv_d2 x]
        linarith [hball_sq x hx]
  have hbd : ∀ x ∈ frontier Ω, u x ≤ v x := fun x hx ↦ by
    have hs : x ∈ sphere (0 : ℝ) 1 := by
      simpa [Ω, frontier_ball (0 : ℝ) one_ne_zero] using hx
    have habs : |x| = 1 := by simpa [Metric.mem_sphere, Real.dist_eq] using hs
    have hsq : x ^ 2 = 1 := by nlinarith [sq_abs x]
    dsimp only [u, v]; linarith
  have hcmp := comparison_bounded isOpen_ball isBounded_ball hF_cont one_pos
    (fun _ _ r s _ _ _ ↦ by dsimp only [F]; linarith) tendsto_const_nhds hF_cil
    hu_c2.continuous.continuousOn hv_c2.continuous.continuousOn hu_sub hv_sup hbd
  exact ⟨hF_ell, hF_cil, hu_sub, hv_sup, hcmp, by dsimp only [u, v]; norm_num⟩

/-- **Properness failure sharpness (bounded domain, `γ = 0`)**: for `F(x, r, p, X) = -|p|` on
`Ω = ball (0 : ℝ) 1`, every comparison hypothesis holds except strict properness (`γ = 0` only),
yet the smooth subsolution `u(x) = 1 - x ^ 2` and supersolution `v(x) = 0` agree on `frontier Ω`
while violating comparison at the origin (`v 0 < u 0`). -/
theorem comparison_bounded_sharpness_zero_properness :
    let Ω : Set ℝ := Metric.ball (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun _ _ p _ ↦ -|p|
    let u : ℝ → ℝ := fun x ↦ 1 - x ^ 2
    let v : ℝ → ℝ := fun _ ↦ 0
    IsDegenerateEllipticPDE F ∧
      IsCILStructuralModulus F Ω (fun _ ↦ 0) ∧
      (∀ x ∈ Ω, ∀ r s p X, s ≤ r → 0 * (r - s) ≤ F x r p X - F x s p X) ∧
      IsViscositySubsolution F Ω u ∧
      IsViscositySupersolution F Ω v ∧
      (∀ x ∈ frontier Ω, u x ≤ v x) ∧
      v 0 < u 0 := by
  intro Ω F u v
  have hF_cont :
      Continuous (fun q : ℝ × ℝ × ℝ × (ℝ →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    continuous_abs.comp continuous_snd.snd.fst |>.neg
  have hF_ell : IsDegenerateEllipticPDE F :=
    isDegenerateEllipticPDE_iff.mpr fun _ _ _ _ _ _ _ _ ↦ le_rfl
  have hF_cil : IsCILStructuralModulus F Ω (fun _ ↦ 0) := isCILStructuralModulus_of_loewner
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by dsimp only [F]; linarith
  have hu_c2 : ContDiff ℝ 2 u := contDiff_const.sub (contDiff_id.pow 2)
  have hv_c2 : ContDiff ℝ 2 v := contDiff_const
  have hu_sub : IsViscositySubsolution F Ω u :=
    (isViscositySubsolution_iff_classical isOpen_ball hu_c2.contDiffOn hF_cont hF_ell).mpr
      fun _ _ ↦ by dsimp only [F]; exact neg_nonpos.mpr (abs_nonneg _)
  have hv_sup : IsViscositySupersolution F Ω v :=
    (isViscositySupersolution_iff_classical isOpen_ball hv_c2.contDiffOn hF_cont hF_ell).mpr
      fun x _ ↦ by dsimp only [F, v]; simp [gradient]
  have hbd : ∀ x ∈ frontier Ω, u x ≤ v x := fun x hx ↦ by
    have hs : x ∈ sphere (0 : ℝ) 1 := by
      simpa [Ω, frontier_ball (0 : ℝ) one_ne_zero] using hx
    have habs : |x| = 1 := by simpa [Metric.mem_sphere, Real.dist_eq] using hs
    have hsq : x ^ 2 = 1 := by nlinarith [sq_abs x]
    dsimp only [u, v]; linarith
  exact ⟨hF_ell, hF_cil, fun _ _ _ _ _ _ _ ↦ by dsimp only [F]; linarith,
    hu_sub, hv_sup, hbd, by dsimp only [u, v]; norm_num⟩

/-- **Properness failure sharpness (whole space `Set.univ`, `γ = 0`)**: for the 1D Laplacian
operator `F(x, r, p, X) = -X(1)` on `ℝ`, every hypothesis of `comparison_univ` holds except
`0 < γ` (properness holds only with `γ = 0`), yet the constant viscosity solutions `u ≡ 1` and
`v ≡ 0` violate `u ≤ v` everywhere (`v 0 < u 0`). -/
theorem comparison_univ_sharpness_zero_properness :
    let F : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ := fun _ _ _ X ↦ -X 1
    let u : ℝ → ℝ := fun _ ↦ 1
    let v : ℝ → ℝ := fun _ ↦ 0
    IsDegenerateEllipticPDE F ∧
      IsCILStructuralModulus F Set.univ (fun _ ↦ 0) ∧
      (∀ R > 0, ∀ ε > 0, ∃ η > 0, ∀ x r p₁ p₂ X₁ X₂,
        |r| ≤ R → ‖p₁‖ ≤ R → ‖X₁‖ ≤ R → ‖p₁ - p₂‖ ≤ η → ‖X₁ - X₂‖ ≤ η →
        |F x r p₁ X₁ - F x r p₂ X₂| ≤ ε) ∧
      IsViscositySolution F Set.univ u ∧
      IsViscositySolution F Set.univ v ∧
      v 0 < u 0 := by
  intro F u v
  have hF_cont :
      Continuous (fun q : ℝ × ℝ × ℝ × (ℝ →L[ℝ] ℝ) ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp continuous_snd.snd.snd).neg
  have hF_ell : IsDegenerateEllipticPDE F := isDegenerateEllipticPDE_iff.mpr
    fun _ _ _ X Y _ _ hXY ↦ by dsimp only [F]; linarith [real_clm_le_of_inner hXY]
  have hF_cil : IsCILStructuralModulus F Set.univ (fun _ ↦ 0) := isCILStructuralModulus_of_loewner
    fun _ _ _ _ _ _ _ _ X Y _ _ _ hXY ↦ by dsimp only [F]; linarith [real_clm_le_of_inner hXY]
  have hF_unif : ∀ R > 0, ∀ ε > 0, ∃ η > 0, ∀ x r p₁ p₂ X₁ X₂,
      |r| ≤ R → ‖p₁‖ ≤ R → ‖X₁‖ ≤ R → ‖p₁ - p₂‖ ≤ η → ‖X₁ - X₂‖ ≤ η →
      |F x r p₁ X₁ - F x r p₂ X₂| ≤ ε := fun _ _ ε hε ↦ ⟨ε, hε, fun _ _ _ _ X₁ X₂ _ _ _ _ hX ↦ by
    dsimp only [F]
    calc |-X₁ 1 - -X₂ 1| = ‖(X₂ - X₁) 1‖ := by
          rw [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply]; congr 1; ring
      _ ≤ ‖X₂ - X₁‖ * ‖(1 : ℝ)‖ := (X₂ - X₁).le_opNorm 1
      _ = ‖X₁ - X₂‖ := by rw [norm_sub_rev, norm_one, mul_one]
      _ ≤ ε := hX⟩
  have hsol : ∀ c : ℝ, IsViscositySolution F Set.univ (fun _ ↦ c) := fun c ↦
    (isViscositySolution_iff_classical isOpen_univ contDiff_const.contDiffOn hF_cont hF_ell).mpr
      fun x _ ↦ by
        dsimp only [F]
        rw [hessianOperator_real_apply_one, iteratedDeriv_succ, iteratedDeriv_one]
        simp [deriv_const]
  exact ⟨hF_ell, hF_cil, hF_unif, hsol 1, hsol 0, by norm_num⟩

end Witnesses

end Optimization
