module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.BLineSobolev
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.HalfPlaneHardy
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.LowerBoundedMellin
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.PaleyWiener
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2_1P2.Weights

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Analytic Hardy–Sobolev and Paley–Wiener Subspaces of $H^N(b + i\mathbb{R})$

This module constructs the analytic subspaces of the vertical-line Sobolev jet space
`BLineSobolevSpace N`, their vertical Mellin–Sobolev unitaries, commutative split short exact
diagram, orthogonal decomposition, canonical holomorphic representatives, and scalar
point-evaluation derivative functionals:

1. **Analytic subspaces of $H^N(b + i\mathbb{R})$ and Mellin unitaries**:
   Defines `PaleyWienerSubspace`, `LeftHardySobolevSubspace`, `RightHardySobolevSubspace`, and
   `LowerBoundedHardySobolevSubspace` inside `BLineSobolevSpace N` by genuine holomorphic and
   Hardy-boundary conditions, proves closedness, completeness, and orthogonality, and constructs
   the isometric equivalences `mellinPaleyWienerEquiv`, `mellinLeftHardyEquiv`,
   `mellinRightHardyEquiv`, and `mellinLowerBoundedEquiv`.
2. **Commutative short exact diagram and orthogonal decomposition**:
   Constructs the canonical subspace inclusions and orthogonal projections on the analytic side,
   proves topological short exactness `analytic_shortExact`, square commutativity with the radial
   support exact sequence on $W_b^{2N,2}(\mathbb{R}_{>0})$, and the Pythagorean norm-squared
   identity.
3. **Canonical holomorphic representatives and point-evaluation functionals**:
   Constructs canonical holomorphic representatives `paleyWienerRep`, `leftHardyRep`,
   `rightHardyRep`, and `lowerBoundedHardyRep`, proves sharp Paley–Wiener growth bounds on
   `paleyWienerRep`, and builds bounded point-evaluation derivative functionals
   `hardySobolevPointEvalDerivCLM`, `paleyWienerPointEvalDerivCLM`, `paleyWienerPointEvalCLM`,
   and `bLineSobolevBoundaryEvalDerivCLM`.

## Main declarations

* `MeasureTheory.HardySobolev.PaleyWienerSubspace`,
  `MeasureTheory.HardySobolev.LeftHardySobolevSubspace`,
  `MeasureTheory.HardySobolev.RightHardySobolevSubspace`,
  `MeasureTheory.HardySobolev.LowerBoundedHardySobolevSubspace`.
* `MeasureTheory.HardySobolev.mellinPaleyWienerEquiv`,
  `MeasureTheory.HardySobolev.mellinLeftHardyEquiv`,
  `MeasureTheory.HardySobolev.mellinRightHardyEquiv`,
  `MeasureTheory.HardySobolev.mellinLowerBoundedEquiv`.
* `MeasureTheory.HardySobolev.analytic_shortExact`,
  `MeasureTheory.HardySobolev.lowerBoundedHardySobolev_decomp`,
  `MeasureTheory.HardySobolev.lowerBoundedHardySobolev_norm_sq_eq`.
* `MeasureTheory.HardySobolev.paleyWienerRep`,
  `MeasureTheory.HardySobolev.leftHardyRep`,
  `MeasureTheory.HardySobolev.rightHardyRep`,
  `MeasureTheory.HardySobolev.lowerBoundedHardyRep`.
* `MeasureTheory.HardySobolev.hardySobolevPointEvalDerivCLM`,
  `MeasureTheory.HardySobolev.paleyWienerPointEvalDerivCLM`,
  `MeasureTheory.HardySobolev.paleyWienerPointEvalCLM`,
  `MeasureTheory.HardySobolev.bLineSobolevBoundaryEvalDerivCLM`.

## Source correspondence

Analytic Hardy–Sobolev and Paley–Wiener subspaces of $H^N(b + i\mathbb{R})$, vertical Mellin
unitaries, the split short exact diagram and orthogonal decomposition on $\mathbb{R}_{>0}$, and
scalar point-evaluation derivative functionals.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace BigOperators

namespace MeasureTheory.HardySobolev

/-! ### 1. Analytic subspaces of `BLineSobolevSpace N` and vertical Mellin unitaries -/

section AnalyticSubspacesAndUnitaries

private lemma choose_pos_real {N : ℕ} (k : Fin (N + 1)) : 0 < (Nat.choose N k : ℝ) :=
  Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt))

private lemma coeFn_bLineSobolev_zero {N : ℕ} (k : Fin (N + 1)) :
    ((((0 : BLineSobolevSpace N) : SobolevJetAmbient N).ofLp k :
        Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
      0 :=
  (ae_smul_mellinVerticalMeasure_iff (choose_pos_real k)).mp (Lp.coeFn_zero ℂ 2 _)

private lemma coeFn_bLineSobolev_add {N : ℕ} (Φ Ψ : BLineSobolevSpace N) (k : Fin (N + 1)) :
    ((((Φ + Ψ : BLineSobolevSpace N) : SobolevJetAmbient N).ofLp k :
        Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
      (((Φ : SobolevJetAmbient N).ofLp k : ℝ → ℂ) +
        ((Ψ : SobolevJetAmbient N).ofLp k : ℝ → ℂ)) :=
  (ae_smul_mellinVerticalMeasure_iff (choose_pos_real k)).mp
    (Lp.coeFn_add ((Φ : SobolevJetAmbient N).ofLp k) ((Ψ : SobolevJetAmbient N).ofLp k))

private lemma coeFn_bLineSobolev_smul {N : ℕ} (c : ℂ) (Φ : BLineSobolevSpace N)
    (k : Fin (N + 1)) :
    ((((c • Φ : BLineSobolevSpace N) : SobolevJetAmbient N).ofLp k :
        Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
      c • (((Φ : SobolevJetAmbient N).ofLp k : ℝ → ℂ)) :=
  (ae_smul_mellinVerticalMeasure_iff (choose_pos_real k)).mp
    (Lp.coeFn_smul c ((Φ : SobolevJetAmbient N).ofLp k))

private lemma hasRightHardyBoundary_zero (b : ℝ) :
    HasRightHardyBoundary b (0 : ℂ → ℂ) (0 : ℝ → ℂ) := by
  rw [hasRightHardyBoundary_iff]
  refine Complex.isInHalfPlaneHardy_zero.congr fun z ↦ ?_
  by_cases hz : 0 < z.re <;> simp [hz]

private lemma hasLeftHardyBoundary_zero (b : ℝ) :
    HasLeftHardyBoundary b (0 : ℂ → ℂ) (0 : ℝ → ℂ) := by
  rw [hasLeftHardyBoundary_iff]
  refine Complex.isInHalfPlaneHardy_zero.congr fun z ↦ ?_
  by_cases hz : 0 < z.re <;> simp [hz]

private lemma hasRightHardyBoundary_add {b : ℝ} {F₁ F₂ : ℂ → ℂ} {g₁ g₂ : ℝ → ℂ}
    (h₁ : HasRightHardyBoundary b F₁ g₁) (h₂ : HasRightHardyBoundary b F₂ g₂) :
    HasRightHardyBoundary b (F₁ + F₂) (g₁ + g₂) := by
  rw [hasRightHardyBoundary_iff] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr fun z ↦ ?_
  by_cases hz : 0 < z.re <;> simp [hz]

private lemma hasLeftHardyBoundary_add {b : ℝ} {F₁ F₂ : ℂ → ℂ} {g₁ g₂ : ℝ → ℂ}
    (h₁ : HasLeftHardyBoundary b F₁ g₁) (h₂ : HasLeftHardyBoundary b F₂ g₂) :
    HasLeftHardyBoundary b (F₁ + F₂) (g₁ + g₂) := by
  rw [hasLeftHardyBoundary_iff] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr fun z ↦ ?_
  by_cases hz : 0 < z.re <;> simp [hz]

private lemma hasRightHardyBoundary_smul {b : ℝ} (c : ℂ) {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasRightHardyBoundary b F g) :
    HasRightHardyBoundary b (c • F) (c • g) := by
  rw [hasRightHardyBoundary_iff] at h ⊢
  refine (h.smul c).congr fun z ↦ ?_
  by_cases hz : 0 < z.re <;> simp [hz]

private lemma hasLeftHardyBoundary_smul {b : ℝ} (c : ℂ) {F : ℂ → ℂ} {g : ℝ → ℂ}
    (h : HasLeftHardyBoundary b F g) :
    HasLeftHardyBoundary b (c • F) (c • g) := by
  rw [hasLeftHardyBoundary_iff] at h ⊢
  refine (h.smul c).congr fun z ↦ ?_
  by_cases hz : 0 < z.re <;> simp [hz]

private lemma iteratedDeriv_add_on_open {U : Set ℂ} (hU : IsOpen U) {F₁ F₂ : ℂ → ℂ}
    (h₁ : DifferentiableOn ℂ F₁ U) (h₂ : DifferentiableOn ℂ F₂ U) (k : ℕ) {z : ℂ} (hz : z ∈ U) :
    iteratedDeriv k (F₁ + F₂) z = iteratedDeriv k F₁ z + iteratedDeriv k F₂ z :=
  iteratedDeriv_add ((h₁.contDiffOn hU).contDiffAt (hU.mem_nhds hz))
    ((h₂.contDiffOn hU).contDiffAt (hU.mem_nhds hz))

private lemma isInRightHardySobolev_zero (b : ℝ) (N : ℕ) :
    IsInRightHardySobolev b N (0 : ℂ → ℂ) :=
  (isInRightHardySobolev_iff b N _).mpr fun k ↦
    ⟨0, (hasRightHardyBoundary_zero b).congr_ae
      (fun z _ ↦ (iteratedDeriv_const_zero (n := (k : ℕ)) (x := z)).symm)
      (EventuallyEq.of_eq rfl)⟩

private lemma isInLeftHardySobolev_zero (b : ℝ) (N : ℕ) :
    IsInLeftHardySobolev b N (0 : ℂ → ℂ) :=
  (isInLeftHardySobolev_iff b N _).mpr fun k ↦
    ⟨0, (hasLeftHardyBoundary_zero b).congr_ae
      (fun z _ ↦ (iteratedDeriv_const_zero (n := (k : ℕ)) (x := z)).symm)
      (EventuallyEq.of_eq rfl)⟩

private lemma isInRightHardySobolev_add {b : ℝ} {N : ℕ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsInRightHardySobolev b N F₁) (h₂ : IsInRightHardySobolev b N F₂) :
    IsInRightHardySobolev b N (F₁ + F₂) := by
  rw [isInRightHardySobolev_iff]
  intro k
  obtain ⟨g₁, hg₁⟩ := (isInRightHardySobolev_iff b N F₁).mp h₁ k
  obtain ⟨g₂, hg₂⟩ := (isInRightHardySobolev_iff b N F₂).mp h₂ k
  refine ⟨g₁ + g₂, (hasRightHardyBoundary_add hg₁ hg₂).congr_ae (fun z hz ↦ ?_)
    (EventuallyEq.of_eq rfl)⟩
  exact (iteratedDeriv_add_on_open (isOpen_rightHalfPlane b)
    h₁.differentiableOn h₂.differentiableOn (k : ℕ) hz).symm

private lemma isInLeftHardySobolev_add {b : ℝ} {N : ℕ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsInLeftHardySobolev b N F₁) (h₂ : IsInLeftHardySobolev b N F₂) :
    IsInLeftHardySobolev b N (F₁ + F₂) := by
  rw [isInLeftHardySobolev_iff]
  intro k
  obtain ⟨g₁, hg₁⟩ := (isInLeftHardySobolev_iff b N F₁).mp h₁ k
  obtain ⟨g₂, hg₂⟩ := (isInLeftHardySobolev_iff b N F₂).mp h₂ k
  refine ⟨g₁ + g₂, (hasLeftHardyBoundary_add hg₁ hg₂).congr_ae (fun z hz ↦ ?_)
    (EventuallyEq.of_eq rfl)⟩
  exact (iteratedDeriv_add_on_open (isOpen_leftHalfPlane b)
    h₁.differentiableOn h₂.differentiableOn (k : ℕ) hz).symm

private lemma isInRightHardySobolev_smul {b : ℝ} {N : ℕ} (c : ℂ) {F : ℂ → ℂ}
    (h : IsInRightHardySobolev b N F) :
    IsInRightHardySobolev b N (c • F) := by
  rw [isInRightHardySobolev_iff]
  intro k
  obtain ⟨g, hg⟩ := (isInRightHardySobolev_iff b N F).mp h k
  refine ⟨c • g, (hasRightHardyBoundary_smul c hg).congr_ae (fun _ _ ↦ ?_)
    (EventuallyEq.of_eq rfl)⟩
  exact (iteratedDeriv_const_smul_field c F).symm

private lemma isInLeftHardySobolev_smul {b : ℝ} {N : ℕ} (c : ℂ) {F : ℂ → ℂ}
    (h : IsInLeftHardySobolev b N F) :
    IsInLeftHardySobolev b N (c • F) := by
  rw [isInLeftHardySobolev_iff]
  intro k
  obtain ⟨g, hg⟩ := (isInLeftHardySobolev_iff b N F).mp h k
  refine ⟨c • g, (hasLeftHardyBoundary_smul c hg).congr_ae (fun _ _ ↦ ?_)
    (EventuallyEq.of_eq rfl)⟩
  exact (iteratedDeriv_const_smul_field c F).symm

private lemma isInPaleyWiener_zero (b : ℝ) (N : ℕ) (a : ℝ) :
    IsInPaleyWiener b N a (0 : ℂ → ℂ) := by
  rw [isInPaleyWiener_iff]
  refine ⟨differentiable_const 0, isInRightHardySobolev_zero b N, ?_⟩
  have h0 : (fun s : ℂ ↦ ((a : ℂ) ^ s) * (0 : ℂ → ℂ) s) = 0 := by ext s; simp
  rw [h0]
  exact isInLeftHardySobolev_zero b N

private lemma isInPaleyWiener_add {b : ℝ} {N : ℕ} {a : ℝ} {ϕ₁ ϕ₂ : ℂ → ℂ}
    (h₁ : IsInPaleyWiener b N a ϕ₁) (h₂ : IsInPaleyWiener b N a ϕ₂) :
    IsInPaleyWiener b N a (ϕ₁ + ϕ₂) := by
  obtain ⟨hd₁, hr₁, hl₁⟩ := (isInPaleyWiener_iff b N a ϕ₁).mp h₁
  obtain ⟨hd₂, hr₂, hl₂⟩ := (isInPaleyWiener_iff b N a ϕ₂).mp h₂
  rw [isInPaleyWiener_iff]
  refine ⟨hd₁.add hd₂, isInRightHardySobolev_add hr₁ hr₂, ?_⟩
  have hadd : (fun s : ℂ ↦ ((a : ℂ) ^ s) * (ϕ₁ + ϕ₂) s) =
      (fun s : ℂ ↦ ((a : ℂ) ^ s) * ϕ₁ s) + (fun s : ℂ ↦ ((a : ℂ) ^ s) * ϕ₂ s) := by
    ext s; simp [mul_add]
  rw [hadd]
  exact isInLeftHardySobolev_add hl₁ hl₂

private lemma isInPaleyWiener_smul {b : ℝ} {N : ℕ} {a : ℝ} (c : ℂ) {ϕ : ℂ → ℂ}
    (h : IsInPaleyWiener b N a ϕ) :
    IsInPaleyWiener b N a (c • ϕ) := by
  obtain ⟨hd, hr, hl⟩ := (isInPaleyWiener_iff b N a ϕ).mp h
  rw [isInPaleyWiener_iff]
  refine ⟨hd.const_smul c, isInRightHardySobolev_smul c hr, ?_⟩
  have hsmul : (fun s : ℂ ↦ ((a : ℂ) ^ s) * (c • ϕ) s) =
      c • (fun s : ℂ ↦ ((a : ℂ) ^ s) * ϕ s) := by
    ext s; simp [mul_left_comm]
  rw [hsmul]
  exact isInLeftHardySobolev_smul c hl

/-- The Paley–Wiener subspace $\mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$ inside `BLineSobolevSpace N`,
cut out by entire functions `ϕ` in `IsInPaleyWiener b N a` whose vertical jets along `Re s = b`
represent the components of `Φ`. -/
noncomputable def PaleyWienerSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineSobolevSpace N) where
  carrier := { Φ : BLineSobolevSpace N |
    ∃ ϕ : ℂ → ℂ, IsInPaleyWiener b N a ϕ ∧
      ∀ k : Fin (N + 1),
        (((Φ : SobolevJetAmbient N).ofLp k :
            Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[
            volume]
          fun y : ℝ ↦ iteratedDeriv (k : ℕ) ϕ ((b : ℂ) + (y : ℂ) * Complex.I) }
  zero_mem' := ⟨0, isInPaleyWiener_zero b N a, fun k ↦
    (coeFn_bLineSobolev_zero k).trans (ae_of_all _ fun y ↦ by simp)⟩
  add_mem' := fun {Φ Ψ} ⟨ϕ₁, hϕ₁, hbd₁⟩ ⟨ϕ₂, hϕ₂, hbd₂⟩ ↦ by
    obtain ⟨hd₁, _, _⟩ := (isInPaleyWiener_iff b N a ϕ₁).mp hϕ₁
    obtain ⟨hd₂, _, _⟩ := (isInPaleyWiener_iff b N a ϕ₂).mp hϕ₂
    refine ⟨ϕ₁ + ϕ₂, isInPaleyWiener_add hϕ₁ hϕ₂, fun k ↦ ?_⟩
    filter_upwards [coeFn_bLineSobolev_add Φ Ψ k, hbd₁ k, hbd₂ k] with y hy h₁ h₂
    rw [hy, Pi.add_apply, h₁, h₂]
    exact (iteratedDeriv_add (hd₁.contDiff.contDiffAt) (hd₂.contDiff.contDiffAt)).symm
  smul_mem' := fun c {Φ} ⟨ϕ, hϕ, hbd⟩ ↦ by
    refine ⟨c • ϕ, isInPaleyWiener_smul c hϕ, fun k ↦ ?_⟩
    filter_upwards [coeFn_bLineSobolev_smul c Φ k, hbd k] with y hy h₁
    rw [hy, Pi.smul_apply, h₁, smul_eq_mul, ← smul_eq_mul]
    exact (iteratedDeriv_const_smul_field c ϕ).symm

/-- Membership characterization for `PaleyWienerSubspace b N a`. -/
@[simp]
theorem mem_paleyWienerSubspace_iff (b : ℝ) (N : ℕ) (a : ℝ) {Φ : BLineSobolevSpace N} :
    Φ ∈ PaleyWienerSubspace b N a ↔
      ∃ ϕ : ℂ → ℂ, IsInPaleyWiener b N a ϕ ∧
        ∀ k : Fin (N + 1),
          (((Φ : SobolevJetAmbient N).ofLp k :
              Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[
              volume]
            fun y : ℝ ↦ iteratedDeriv (k : ℕ) ϕ ((b : ℂ) + (y : ℂ) * Complex.I) := by
  rfl

/-- The shifted left half-plane Hardy–Sobolev subspace $H^{2N,2}(\mathbb{C}_{<b})$ inside
`BLineSobolevSpace N`, cut out by functions `F` in `IsInLeftHardySobolev b N` whose boundary
traces along `Re s = b` equal the components of `Φ`. -/
noncomputable def LeftHardySobolevSubspace (b : ℝ) (N : ℕ) :
    Submodule ℂ (BLineSobolevSpace N) where
  carrier := { Φ : BLineSobolevSpace N |
    ∃ F : ℂ → ℂ, IsInLeftHardySobolev b N F ∧
      ∀ k : Fin (N + 1),
        HasLeftHardyBoundary b (iteratedDeriv (k : ℕ) F)
          ((((Φ : SobolevJetAmbient N).ofLp k :
              Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ)) }
  zero_mem' := ⟨0, isInLeftHardySobolev_zero b N, fun k ↦
    (hasLeftHardyBoundary_zero b).congr_ae
      (fun z _ ↦ (iteratedDeriv_const_zero (n := (k : ℕ)) (x := z)).symm)
      (coeFn_bLineSobolev_zero k).symm⟩
  add_mem' := fun {Φ Ψ} ⟨F₁, hF₁, hbd₁⟩ ⟨F₂, hF₂, hbd₂⟩ ↦
    ⟨F₁ + F₂, isInLeftHardySobolev_add hF₁ hF₂, fun k ↦
      (hasLeftHardyBoundary_add (hbd₁ k) (hbd₂ k)).congr_ae
        (fun _ hz ↦ (iteratedDeriv_add_on_open (isOpen_leftHalfPlane b)
          hF₁.differentiableOn hF₂.differentiableOn (k : ℕ) hz).symm)
        (coeFn_bLineSobolev_add Φ Ψ k).symm⟩
  smul_mem' := fun c {Φ} ⟨F, hF, hbd⟩ ↦
    ⟨c • F, isInLeftHardySobolev_smul c hF, fun k ↦
      (hasLeftHardyBoundary_smul c (hbd k)).congr_ae
        (fun _ _ ↦ (iteratedDeriv_const_smul_field c F).symm)
        (coeFn_bLineSobolev_smul c Φ k).symm⟩

/-- Membership characterization for `LeftHardySobolevSubspace b N`. -/
@[simp]
theorem mem_leftHardySobolevSubspace_iff (b : ℝ) (N : ℕ) {Φ : BLineSobolevSpace N} :
    Φ ∈ LeftHardySobolevSubspace b N ↔
      ∃ F : ℂ → ℂ, IsInLeftHardySobolev b N F ∧
        ∀ k : Fin (N + 1),
          HasLeftHardyBoundary b (iteratedDeriv (k : ℕ) F)
            ((((Φ : SobolevJetAmbient N).ofLp k :
                Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) :
              ℝ → ℂ)) := by
  rfl

/-- The shifted right half-plane Hardy–Sobolev subspace $H^{2N,2}(\mathbb{C}_{>b})$ inside
`BLineSobolevSpace N`, cut out by functions `F` in `IsInRightHardySobolev b N` whose boundary
traces along `Re s = b` equal the components of `Φ`. -/
noncomputable def RightHardySobolevSubspace (b : ℝ) (N : ℕ) :
    Submodule ℂ (BLineSobolevSpace N) where
  carrier := { Φ : BLineSobolevSpace N |
    ∃ F : ℂ → ℂ, IsInRightHardySobolev b N F ∧
      ∀ k : Fin (N + 1),
        HasRightHardyBoundary b (iteratedDeriv (k : ℕ) F)
          ((((Φ : SobolevJetAmbient N).ofLp k :
              Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ)) }
  zero_mem' := ⟨0, isInRightHardySobolev_zero b N, fun k ↦
    (hasRightHardyBoundary_zero b).congr_ae
      (fun z _ ↦ (iteratedDeriv_const_zero (n := (k : ℕ)) (x := z)).symm)
      (coeFn_bLineSobolev_zero k).symm⟩
  add_mem' := fun {Φ Ψ} ⟨F₁, hF₁, hbd₁⟩ ⟨F₂, hF₂, hbd₂⟩ ↦
    ⟨F₁ + F₂, isInRightHardySobolev_add hF₁ hF₂, fun k ↦
      (hasRightHardyBoundary_add (hbd₁ k) (hbd₂ k)).congr_ae
        (fun _ hz ↦ (iteratedDeriv_add_on_open (isOpen_rightHalfPlane b)
          hF₁.differentiableOn hF₂.differentiableOn (k : ℕ) hz).symm)
        (coeFn_bLineSobolev_add Φ Ψ k).symm⟩
  smul_mem' := fun c {Φ} ⟨F, hF, hbd⟩ ↦
    ⟨c • F, isInRightHardySobolev_smul c hF, fun k ↦
      (hasRightHardyBoundary_smul c (hbd k)).congr_ae
        (fun _ _ ↦ (iteratedDeriv_const_smul_field c F).symm)
        (coeFn_bLineSobolev_smul c Φ k).symm⟩

/-- Membership characterization for `RightHardySobolevSubspace b N`. -/
@[simp]
theorem mem_rightHardySobolevSubspace_iff (b : ℝ) (N : ℕ) {Φ : BLineSobolevSpace N} :
    Φ ∈ RightHardySobolevSubspace b N ↔
      ∃ F : ℂ → ℂ, IsInRightHardySobolev b N F ∧
        ∀ k : Fin (N + 1),
          HasRightHardyBoundary b (iteratedDeriv (k : ℕ) F)
            ((((Φ : SobolevJetAmbient N).ofLp k :
                Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) :
              ℝ → ℂ)) := by
  rfl

/-- The lower-bounded Hardy–Sobolev subspace $H^{2N,2}_a(\mathbb{C}_{<b})$ inside
`BLineSobolevSpace N`, defined analytically as the internal sum
$\mathrm{PW}_b^{2N,2}(\mathbb{C}, a) + H^{2N,2}(\mathbb{C}_{<b})$. -/
noncomputable def LowerBoundedHardySobolevSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    Submodule ℂ (BLineSobolevSpace N) :=
  PaleyWienerSubspace b N a ⊔ LeftHardySobolevSubspace b N

/-- Definitional unfolding of `LowerBoundedHardySobolevSubspace`. -/
theorem lowerBoundedHardySobolevSubspace_def (b : ℝ) (N : ℕ) (a : ℝ) :
    LowerBoundedHardySobolevSubspace b N a =
      PaleyWienerSubspace b N a ⊔ LeftHardySobolevSubspace b N := by
  rfl

/-- `PaleyWienerSubspace b N a` is contained in `LowerBoundedHardySobolevSubspace b N a`. -/
theorem paleyWienerSubspace_le_lowerBoundedHardySobolevSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    PaleyWienerSubspace b N a ≤ LowerBoundedHardySobolevSubspace b N a :=
  le_sup_left

/-- `LeftHardySobolevSubspace b N` is contained in `LowerBoundedHardySobolevSubspace b N a`. -/
theorem leftHardySobolevSubspace_le_lowerBoundedHardySobolevSubspace (b : ℝ) (N : ℕ) (a : ℝ) :
    LeftHardySobolevSubspace b N ≤ LowerBoundedHardySobolevSubspace b N a :=
  le_sup_right

private lemma bLineSobolev_eq_mellinBLineEquiv_of_components {b : ℝ} {N : ℕ}
    {Φ : BLineSobolevSpace N} {u : BLineSpace b (2 * (N : ℝ))}
    (h : ∀ k : Fin (N + 1),
      (((Φ : SobolevJetAmbient N).ofLp k :
          Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
        (mellinPlancherelₗᵢ ℂ b ((memLp_log_pow_smul_mellinMeasure u k).toLp
          (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)) : ℝ → ℂ)) :
    Φ = mellinBLineEquiv b N u := by
  refine Subtype.ext ?_
  ext1 k
  refine Lp.ext ((ae_smul_mellinVerticalMeasure_iff (choose_pos_real k)).mpr ?_)
  exact (h k).trans (coeFn_mellinBLineEquiv_component b N u k).symm

/-- Forward membership of `mellinBLineEquiv b N u.1` in `LeftHardySobolevSubspace b N` for
`u : geOneSubspace b (2 * N)`. -/
theorem mellinBLineEquiv_mem_leftHardySobolevSubspace (b : ℝ) (N : ℕ)
    (u : geOneSubspace b (2 * (N : ℝ))) :
    mellinBLineEquiv b N u.1 ∈ LeftHardySobolevSubspace b N :=
  ⟨mellin (u.1 : ℝ → ℂ), isInLeftHardySobolev_mellin_geOne u, fun k ↦
    (hasLeftHardyBoundary_iteratedDeriv_mellin_geOne u k).congr_ae
      (fun _ _ ↦ rfl) (coeFn_mellinBLineEquiv_component b N u.1 k).symm⟩

/-- Exact Mellin characterization of `LeftHardySobolevSubspace b N` as the image of
`geOneSubspace b (2 * N)` under `mellinBLineEquiv b N`. -/
theorem mem_leftHardySobolevSubspace_iff_exists_geOne (b : ℝ) (N : ℕ)
    {Φ : BLineSobolevSpace N} :
    Φ ∈ LeftHardySobolevSubspace b N ↔
      ∃ u : geOneSubspace b (2 * (N : ℝ)), Φ = mellinBLineEquiv b N u.1 := by
  constructor
  · rintro ⟨F, hF, hbd⟩
    obtain ⟨u, ⟨_, hbu⟩, _⟩ := paleyWiener_leftHardySobolev_converse hF
    refine ⟨u, bLineSobolev_eq_mellinBLineEquiv_of_components fun k ↦ ?_⟩
    exact (hbd k).ae_eq (hbu k)
  · rintro ⟨u, rfl⟩
    exact mellinBLineEquiv_mem_leftHardySobolevSubspace b N u

/-- Forward membership of `mellinBLineEquiv b N u.1` in `RightHardySobolevSubspace b N` for
`u : leOneSubspace b (2 * N)`. -/
theorem mellinBLineEquiv_mem_rightHardySobolevSubspace (b : ℝ) (N : ℕ)
    (u : leOneSubspace b (2 * (N : ℝ))) :
    mellinBLineEquiv b N u.1 ∈ RightHardySobolevSubspace b N :=
  ⟨mellin (u.1 : ℝ → ℂ), isInRightHardySobolev_mellin_leOne u, fun k ↦
    (hasRightHardyBoundary_iteratedDeriv_mellin_leOne u k).congr_ae
      (fun _ _ ↦ rfl) (coeFn_mellinBLineEquiv_component b N u.1 k).symm⟩

/-- Exact Mellin characterization of `RightHardySobolevSubspace b N` as the image of
`leOneSubspace b (2 * N)` under `mellinBLineEquiv b N`. -/
theorem mem_rightHardySobolevSubspace_iff_exists_leOne (b : ℝ) (N : ℕ)
    {Φ : BLineSobolevSpace N} :
    Φ ∈ RightHardySobolevSubspace b N ↔
      ∃ u : leOneSubspace b (2 * (N : ℝ)), Φ = mellinBLineEquiv b N u.1 := by
  constructor
  · rintro ⟨F, hF, hbd⟩
    obtain ⟨u, ⟨_, hbu⟩, _⟩ := paleyWiener_rightHardySobolev_converse hF
    refine ⟨u, bLineSobolev_eq_mellinBLineEquiv_of_components fun k ↦ ?_⟩
    exact (hbd k).ae_eq (hbu k)
  · rintro ⟨u, rfl⟩
    exact mellinBLineEquiv_mem_rightHardySobolevSubspace b N u

/-- Forward membership of `mellinBLineEquiv b N u.1` in `PaleyWienerSubspace b N a` (`1 < a`) for
`u : compactSupportSubspace b (2 * N) a`. -/
theorem mellinBLineEquiv_mem_paleyWienerSubspace (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) :
    mellinBLineEquiv b N u.1 ∈ PaleyWienerSubspace b N a := by
  refine ⟨mellin (u.1 : ℝ → ℂ), isInPaleyWiener_mellin_compactSupport ha u, fun k ↦ ?_⟩
  have hmc : MellinConvergent
      (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u.1 : ℝ → ℂ) t) b := by
    simpa using mellinConvergent_compactSupport ha u (k : ℕ) (b : ℂ)
  have hfk := memLp_log_pow_smul_mellinMeasure u.1 k
  have h1 := coeFn_mellinBLineEquiv_component b N u.1 k
  have h2 := coeFn_mellinPlancherelₗᵢ_toLp hmc hfk
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, hy2, ← iteratedDeriv_mellin_compactSupport ha u (k : ℕ)]

/-- Exact Mellin characterization of `PaleyWienerSubspace b N a` (`1 < a`) as the image of
`compactSupportSubspace b (2 * N) a` under `mellinBLineEquiv b N`. -/
theorem mem_paleyWienerSubspace_iff_exists_compactSupport (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {Φ : BLineSobolevSpace N} :
    Φ ∈ PaleyWienerSubspace b N a ↔
      ∃ u : compactSupportSubspace b (2 * (N : ℝ)) a, Φ = mellinBLineEquiv b N u.1 := by
  constructor
  · rintro ⟨ϕ, hϕ, hbd⟩
    obtain ⟨u, ⟨_, hbu⟩, _⟩ := paleyWiener_converse_compactSupport ha hϕ
    exact ⟨u, bLineSobolev_eq_mellinBLineEquiv_of_components fun k ↦ (hbd k).trans (hbu k)⟩
  · rintro ⟨u, rfl⟩
    exact mellinBLineEquiv_mem_paleyWienerSubspace b N ha u

/-- Exact Mellin characterization of `LowerBoundedHardySobolevSubspace b N a` (`1 < a`) as the
image of `lowerBoundedSubspace b (2 * N) a` under `mellinBLineEquiv b N`. -/
theorem mem_lowerBoundedHardySobolevSubspace_iff (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {Φ : BLineSobolevSpace N} :
    Φ ∈ LowerBoundedHardySobolevSubspace b N a ↔
      ∃ u : lowerBoundedSubspace b (2 * (N : ℝ)) a, Φ = mellinBLineEquiv b N u.1 := by
  rw [LowerBoundedHardySobolevSubspace, Submodule.mem_sup]
  constructor
  · rintro ⟨Φ₁, hΦ₁, Φ₂, hΦ₂, rfl⟩
    obtain ⟨u₁, rfl⟩ := (mem_paleyWienerSubspace_iff_exists_compactSupport b N ha).mp hΦ₁
    obtain ⟨u₂, rfl⟩ := (mem_leftHardySobolevSubspace_iff_exists_geOne b N).mp hΦ₂
    refine ⟨compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) a u₁ +
      geOneToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha u₂, ?_⟩
    rw [Submodule.coe_add, coe_compactToLowerBoundedₗᵢ, coe_geOneToLowerBoundedₗᵢ, map_add]
  · rintro ⟨u, rfl⟩
    let u₁ := lowerBoundedToCompactL b (2 * (N : ℝ)) a u
    let u₂ := lowerBoundedToGeOneL b (2 * (N : ℝ)) a u
    have hd := congrArg Subtype.val (lowerBounded_decomp b (2 * (N : ℝ)) ha u)
    rw [Submodule.coe_add, coe_compactToLowerBoundedₗᵢ, coe_geOneToLowerBoundedₗᵢ] at hd
    refine ⟨mellinBLineEquiv b N u₁.1,
      mellinBLineEquiv_mem_paleyWienerSubspace b N ha u₁,
      mellinBLineEquiv b N u₂.1,
      mellinBLineEquiv_mem_leftHardySobolevSubspace b N u₂, ?_⟩
    rw [← map_add, ← hd]

private noncomputable def mellinLeftHardyEmb (b : ℝ) (N : ℕ) :
    geOneSubspace b (2 * (N : ℝ)) →ₗᵢ[ℂ] LeftHardySobolevSubspace b N where
  toLinearMap := ((mellinBLineEquiv b N).toLinearMap.comp
    (geOneSubspace b (2 * (N : ℝ))).subtype).codRestrict (LeftHardySobolevSubspace b N)
    (mellinBLineEquiv_mem_leftHardySobolevSubspace b N)
  norm_map' u := (mellinBLineEquiv b N).norm_map u.1

private theorem mellinLeftHardyEmb_surjective (b : ℝ) (N : ℕ) :
    Function.Surjective (mellinLeftHardyEmb b N) := fun Φ ↦
  let ⟨u, hu⟩ := (mem_leftHardySobolevSubspace_iff_exists_geOne b N).mp Φ.2
  ⟨u, Subtype.ext hu.symm⟩

/-- Vertical Mellin unitary $M_{[1, \infty)} W_b^{2N,2}(\mathbb{R}_{>0}) \simeq_{\mathrm{isom}}
H^{2N,2}(\mathbb{C}_{<b})$. -/
noncomputable def mellinLeftHardyEquiv (b : ℝ) (N : ℕ) :
    geOneSubspace b (2 * (N : ℝ)) ≃ₗᵢ[ℂ] LeftHardySobolevSubspace b N :=
  LinearIsometryEquiv.ofSurjective (mellinLeftHardyEmb b N) (mellinLeftHardyEmb_surjective b N)

/-- Underlying `BLineSobolevSpace N` coercion of `mellinLeftHardyEquiv`. -/
@[simp]
theorem coe_mellinLeftHardyEquiv (b : ℝ) (N : ℕ) (u : geOneSubspace b (2 * (N : ℝ))) :
    (mellinLeftHardyEquiv b N u : BLineSobolevSpace N) = mellinBLineEquiv b N u.1 := by
  have h := congrFun (LinearIsometryEquiv.coe_ofSurjective
    (mellinLeftHardyEmb b N) (mellinLeftHardyEmb_surjective b N)) u
  rw [mellinLeftHardyEquiv, h]
  rfl

private noncomputable def mellinRightHardyEmb (b : ℝ) (N : ℕ) :
    leOneSubspace b (2 * (N : ℝ)) →ₗᵢ[ℂ] RightHardySobolevSubspace b N where
  toLinearMap := ((mellinBLineEquiv b N).toLinearMap.comp
    (leOneSubspace b (2 * (N : ℝ))).subtype).codRestrict (RightHardySobolevSubspace b N)
    (mellinBLineEquiv_mem_rightHardySobolevSubspace b N)
  norm_map' u := (mellinBLineEquiv b N).norm_map u.1

private theorem mellinRightHardyEmb_surjective (b : ℝ) (N : ℕ) :
    Function.Surjective (mellinRightHardyEmb b N) := fun Φ ↦
  let ⟨u, hu⟩ := (mem_rightHardySobolevSubspace_iff_exists_leOne b N).mp Φ.2
  ⟨u, Subtype.ext hu.symm⟩

/-- Vertical Mellin unitary $M_{(0, 1]} W_b^{2N,2}(\mathbb{R}_{>0}) \simeq_{\mathrm{isom}}
H^{2N,2}(\mathbb{C}_{>b})$. -/
noncomputable def mellinRightHardyEquiv (b : ℝ) (N : ℕ) :
    leOneSubspace b (2 * (N : ℝ)) ≃ₗᵢ[ℂ] RightHardySobolevSubspace b N :=
  LinearIsometryEquiv.ofSurjective (mellinRightHardyEmb b N) (mellinRightHardyEmb_surjective b N)

/-- Underlying `BLineSobolevSpace N` coercion of `mellinRightHardyEquiv`. -/
@[simp]
theorem coe_mellinRightHardyEquiv (b : ℝ) (N : ℕ) (u : leOneSubspace b (2 * (N : ℝ))) :
    (mellinRightHardyEquiv b N u : BLineSobolevSpace N) = mellinBLineEquiv b N u.1 := by
  have h := congrFun (LinearIsometryEquiv.coe_ofSurjective
    (mellinRightHardyEmb b N) (mellinRightHardyEmb_surjective b N)) u
  rw [mellinRightHardyEquiv, h]
  rfl

private noncomputable def mellinPaleyWienerEmb (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    compactSupportSubspace b (2 * (N : ℝ)) a →ₗᵢ[ℂ] PaleyWienerSubspace b N a where
  toLinearMap := ((mellinBLineEquiv b N).toLinearMap.comp
    (compactSupportSubspace b (2 * (N : ℝ)) a).subtype).codRestrict (PaleyWienerSubspace b N a)
    (mellinBLineEquiv_mem_paleyWienerSubspace b N ha)
  norm_map' u := (mellinBLineEquiv b N).norm_map u.1

private theorem mellinPaleyWienerEmb_surjective (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    Function.Surjective (mellinPaleyWienerEmb b N ha) := fun Φ ↦
  let ⟨u, hu⟩ := (mem_paleyWienerSubspace_iff_exists_compactSupport b N ha).mp Φ.2
  ⟨u, Subtype.ext hu.symm⟩

/-- Vertical Mellin unitary $M_{[1/a, 1]} W_b^{2N,2}(\mathbb{R}_{>0}) \simeq_{\mathrm{isom}}
\mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$ for $1 < a$. -/
noncomputable def mellinPaleyWienerEquiv (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    compactSupportSubspace b (2 * (N : ℝ)) a ≃ₗᵢ[ℂ] PaleyWienerSubspace b N a :=
  LinearIsometryEquiv.ofSurjective
    (mellinPaleyWienerEmb b N ha) (mellinPaleyWienerEmb_surjective b N ha)

/-- Underlying `BLineSobolevSpace N` coercion of `mellinPaleyWienerEquiv`. -/
@[simp]
theorem coe_mellinPaleyWienerEquiv (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) :
    (mellinPaleyWienerEquiv b N ha u : BLineSobolevSpace N) = mellinBLineEquiv b N u.1 := by
  have h := congrFun (LinearIsometryEquiv.coe_ofSurjective
    (mellinPaleyWienerEmb b N ha) (mellinPaleyWienerEmb_surjective b N ha)) u
  rw [mellinPaleyWienerEquiv, h]
  rfl

private noncomputable def mellinLowerBoundedEmb (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    lowerBoundedSubspace b (2 * (N : ℝ)) a →ₗᵢ[ℂ] LowerBoundedHardySobolevSubspace b N a where
  toLinearMap := ((mellinBLineEquiv b N).toLinearMap.comp
    (lowerBoundedSubspace b (2 * (N : ℝ)) a).subtype).codRestrict
    (LowerBoundedHardySobolevSubspace b N a)
    (fun u ↦ (mem_lowerBoundedHardySobolevSubspace_iff b N ha).mpr ⟨u, rfl⟩)
  norm_map' u := (mellinBLineEquiv b N).norm_map u.1

private theorem mellinLowerBoundedEmb_surjective (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    Function.Surjective (mellinLowerBoundedEmb b N ha) := fun Φ ↦
  let ⟨u, hu⟩ := (mem_lowerBoundedHardySobolevSubspace_iff b N ha).mp Φ.2
  ⟨u, Subtype.ext hu.symm⟩

/-- Vertical Mellin unitary $M_{[1/a, \infty)} W_b^{2N,2}(\mathbb{R}_{>0}) \simeq_{\mathrm{isom}}
H^{2N,2}_a(\mathbb{C}_{<b})$ for $1 < a$. -/
noncomputable def mellinLowerBoundedEquiv (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    lowerBoundedSubspace b (2 * (N : ℝ)) a ≃ₗᵢ[ℂ] LowerBoundedHardySobolevSubspace b N a :=
  LinearIsometryEquiv.ofSurjective
    (mellinLowerBoundedEmb b N ha) (mellinLowerBoundedEmb_surjective b N ha)

/-- Underlying `BLineSobolevSpace N` coercion of `mellinLowerBoundedEquiv`. -/
@[simp]
theorem coe_mellinLowerBoundedEquiv (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) :
    (mellinLowerBoundedEquiv b N ha u : BLineSobolevSpace N) = mellinBLineEquiv b N u.1 := by
  have h := congrFun (LinearIsometryEquiv.coe_ofSurjective
    (mellinLowerBoundedEmb b N ha) (mellinLowerBoundedEmb_surjective b N ha)) u
  rw [mellinLowerBoundedEquiv, h]
  rfl

/-- `LeftHardySobolevSubspace b N` is a complete Hilbert space. -/
instance instCompleteSpaceLeftHardySobolevSubspace (b : ℝ) (N : ℕ) :
    CompleteSpace (LeftHardySobolevSubspace b N) :=
  (mellinLeftHardyEquiv b N).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- `LeftHardySobolevSubspace b N` is closed in `BLineSobolevSpace N`. -/
theorem isClosed_leftHardySobolevSubspace (b : ℝ) (N : ℕ) :
    IsClosed (LeftHardySobolevSubspace b N : Set (BLineSobolevSpace N)) :=
  (completeSpace_coe_iff_isComplete.mp (instCompleteSpaceLeftHardySobolevSubspace b N)).isClosed

/-- `RightHardySobolevSubspace b N` is a complete Hilbert space. -/
instance instCompleteSpaceRightHardySobolevSubspace (b : ℝ) (N : ℕ) :
    CompleteSpace (RightHardySobolevSubspace b N) :=
  (mellinRightHardyEquiv b N).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- `RightHardySobolevSubspace b N` is closed in `BLineSobolevSpace N`. -/
theorem isClosed_rightHardySobolevSubspace (b : ℝ) (N : ℕ) :
    IsClosed (RightHardySobolevSubspace b N : Set (BLineSobolevSpace N)) :=
  (completeSpace_coe_iff_isComplete.mp
    (instCompleteSpaceRightHardySobolevSubspace b N)).isClosed

/-- For `1 < a`, `PaleyWienerSubspace b N a` is a complete Hilbert space. -/
theorem completeSpace_paleyWienerSubspace (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    CompleteSpace (PaleyWienerSubspace b N a) :=
  (mellinPaleyWienerEquiv b N ha).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- For `1 < a`, `PaleyWienerSubspace b N a` is closed in `BLineSobolevSpace N`. -/
theorem isClosed_paleyWienerSubspace (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    IsClosed (PaleyWienerSubspace b N a : Set (BLineSobolevSpace N)) :=
  (completeSpace_coe_iff_isComplete.mp (completeSpace_paleyWienerSubspace b N ha)).isClosed

/-- For `1 < a`, `LowerBoundedHardySobolevSubspace b N a` is a complete Hilbert space. -/
theorem completeSpace_lowerBoundedHardySobolevSubspace (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    CompleteSpace (LowerBoundedHardySobolevSubspace b N a) :=
  (mellinLowerBoundedEquiv b N ha).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- For `1 < a`, `LowerBoundedHardySobolevSubspace b N a` is closed in `BLineSobolevSpace N`. -/
theorem isClosed_lowerBoundedHardySobolevSubspace (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    IsClosed (LowerBoundedHardySobolevSubspace b N a : Set (BLineSobolevSpace N)) :=
  (completeSpace_coe_iff_isComplete.mp
    (completeSpace_lowerBoundedHardySobolevSubspace b N ha)).isClosed

/-- Orthogonality of `PaleyWienerSubspace b N a` and `LeftHardySobolevSubspace b N` inside
`BLineSobolevSpace N` for `1 < a`. -/
theorem inner_eq_zero_of_mem_paleyWienerSubspace_leftHardySobolevSubspace
    (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {Φ Ψ : BLineSobolevSpace N} (hΦ : Φ ∈ PaleyWienerSubspace b N a)
    (hΨ : Ψ ∈ LeftHardySobolevSubspace b N) :
    ⟪Φ, Ψ⟫_ℂ = 0 := by
  obtain ⟨u, rfl⟩ := (mem_paleyWienerSubspace_iff_exists_compactSupport b N ha).mp hΦ
  obtain ⟨v, rfl⟩ := (mem_leftHardySobolevSubspace_iff_exists_geOne b N).mp hΨ
  rw [inner_mellinBLineEquiv]
  simpa only [Submodule.coe_inner, coe_compactToLowerBoundedₗᵢ, coe_geOneToLowerBoundedₗᵢ] using
    lowerBounded_inner_eq_zero b (2 * (N : ℝ)) ha u v

end AnalyticSubspacesAndUnitaries

/-! ### 2. Commutative short exact diagram, holomorphic representatives, and decomposition -/

section DiagramAndDecomposition

/-- Canonical isometric inclusion
$\mathrm{PW}_b^{2N,2}(\mathbb{C}, a) \hookrightarrow H^{2N,2}_a(\mathbb{C}_{<b})$. -/
noncomputable def paleyWienerToLowerBoundedₗᵢ (b : ℝ) (N : ℕ) (a : ℝ) :
    PaleyWienerSubspace b N a →ₗᵢ[ℂ] LowerBoundedHardySobolevSubspace b N a where
  toLinearMap := Submodule.inclusion
    (paleyWienerSubspace_le_lowerBoundedHardySobolevSubspace b N a)
  norm_map' _ := rfl

/-- Canonical isometric inclusion
$H^{2N,2}(\mathbb{C}_{<b}) \hookrightarrow H^{2N,2}_a(\mathbb{C}_{<b})$. -/
noncomputable def leftHardyToLowerBoundedₗᵢ (b : ℝ) (N : ℕ) (a : ℝ) :
    LeftHardySobolevSubspace b N →ₗᵢ[ℂ] LowerBoundedHardySobolevSubspace b N a where
  toLinearMap := Submodule.inclusion
    (leftHardySobolevSubspace_le_lowerBoundedHardySobolevSubspace b N a)
  norm_map' _ := rfl

/-- Underlying `BLineSobolevSpace N` coercion of `paleyWienerToLowerBoundedₗᵢ`. -/
@[simp]
theorem coe_paleyWienerToLowerBoundedₗᵢ (b : ℝ) (N : ℕ) (a : ℝ)
    (Φ : PaleyWienerSubspace b N a) :
    ((paleyWienerToLowerBoundedₗᵢ b N a Φ : LowerBoundedHardySobolevSubspace b N a) :
      BLineSobolevSpace N) = Φ.1 := by rfl

/-- Underlying `BLineSobolevSpace N` coercion of `leftHardyToLowerBoundedₗᵢ`. -/
@[simp]
theorem coe_leftHardyToLowerBoundedₗᵢ (b : ℝ) (N : ℕ) (a : ℝ)
    (Φ : LeftHardySobolevSubspace b N) :
    ((leftHardyToLowerBoundedₗᵢ b N a Φ : LowerBoundedHardySobolevSubspace b N a) :
      BLineSobolevSpace N) = Φ.1 := by rfl

/-- Orthogonal projection $H^{2N,2}_a(\mathbb{C}_{<b}) \to H^{2N,2}(\mathbb{C}_{<b})$ for
`1 < a`. -/
noncomputable def lowerBoundedToLeftHardyL (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    LowerBoundedHardySobolevSubspace b N a →L[ℂ] LeftHardySobolevSubspace b N :=
  (mellinLeftHardyEquiv b N).toLinearIsometry.toContinuousLinearMap ∘L
    lowerBoundedToGeOneL b (2 * (N : ℝ)) a ∘L
      (mellinLowerBoundedEquiv b N ha).symm.toLinearIsometry.toContinuousLinearMap

/-- Orthogonal projection $H^{2N,2}_a(\mathbb{C}_{<b}) \to \mathrm{PW}_b^{2N,2}(\mathbb{C}, a)$
for `1 < a`. -/
noncomputable def lowerBoundedToPaleyWienerL (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    LowerBoundedHardySobolevSubspace b N a →L[ℂ] PaleyWienerSubspace b N a :=
  (mellinPaleyWienerEquiv b N ha).toLinearIsometry.toContinuousLinearMap ∘L
    lowerBoundedToCompactL b (2 * (N : ℝ)) a ∘L
      (mellinLowerBoundedEquiv b N ha).symm.toLinearIsometry.toContinuousLinearMap

/-- Square commutativity of `mellinLowerBoundedEquiv` with `compactToLowerBoundedₗᵢ`. -/
theorem mellinLowerBoundedEquiv_comp_compactToLowerBoundedₗᵢ (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    (mellinLowerBoundedEquiv b N ha).toLinearIsometry.toContinuousLinearMap ∘L
        (compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) a).toContinuousLinearMap =
      (paleyWienerToLowerBoundedₗᵢ b N a).toContinuousLinearMap ∘L
        (mellinPaleyWienerEquiv b N ha).toLinearIsometry.toContinuousLinearMap := by
  ext1 u
  refine Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, coe_mellinLowerBoundedEquiv,
    coe_compactToLowerBoundedₗᵢ, coe_paleyWienerToLowerBoundedₗᵢ, coe_mellinPaleyWienerEquiv]

/-- Square commutativity of `mellinLowerBoundedEquiv` with `geOneToLowerBoundedₗᵢ`. -/
theorem mellinLowerBoundedEquiv_comp_geOneToLowerBoundedₗᵢ (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    (mellinLowerBoundedEquiv b N ha).toLinearIsometry.toContinuousLinearMap ∘L
        (geOneToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha).toContinuousLinearMap =
      (leftHardyToLowerBoundedₗᵢ b N a).toContinuousLinearMap ∘L
        (mellinLeftHardyEquiv b N).toLinearIsometry.toContinuousLinearMap := by
  ext1 u
  refine Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, coe_mellinLowerBoundedEquiv,
    coe_geOneToLowerBoundedₗᵢ, coe_leftHardyToLowerBoundedₗᵢ, coe_mellinLeftHardyEquiv]

/-- Square commutativity of `lowerBoundedToLeftHardyL` with `lowerBoundedToGeOneL`. -/
theorem mellinLeftHardyEquiv_comp_lowerBoundedToGeOneL (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (mellinLeftHardyEquiv b N).toLinearIsometry.toContinuousLinearMap ∘L
        lowerBoundedToGeOneL b (2 * (N : ℝ)) a =
      lowerBoundedToLeftHardyL b N ha ∘L
        (mellinLowerBoundedEquiv b N ha).toLinearIsometry.toContinuousLinearMap := by
  ext1 u
  simp [lowerBoundedToLeftHardyL]

/-- Square commutativity of `lowerBoundedToPaleyWienerL` with `lowerBoundedToCompactL`. -/
theorem mellinPaleyWienerEquiv_comp_lowerBoundedToCompactL (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    (mellinPaleyWienerEquiv b N ha).toLinearIsometry.toContinuousLinearMap ∘L
        lowerBoundedToCompactL b (2 * (N : ℝ)) a =
      lowerBoundedToPaleyWienerL b N ha ∘L
        (mellinLowerBoundedEquiv b N ha).toLinearIsometry.toContinuousLinearMap := by
  ext1 u
  simp [lowerBoundedToPaleyWienerL]

private lemma symm_mellinLowerBounded_paleyWiener (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerSubspace b N a) :
    (mellinLowerBoundedEquiv b N ha).symm (paleyWienerToLowerBoundedₗᵢ b N a Φ) =
      compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) a ((mellinPaleyWienerEquiv b N ha).symm Φ) := by
  refine (mellinLowerBoundedEquiv b N ha).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  rw [coe_mellinLowerBoundedEquiv, coe_compactToLowerBoundedₗᵢ, coe_paleyWienerToLowerBoundedₗᵢ,
    ← coe_mellinPaleyWienerEquiv b N ha ((mellinPaleyWienerEquiv b N ha).symm Φ),
    LinearIsometryEquiv.apply_symm_apply]

private lemma symm_mellinLowerBounded_leftHardy (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : LeftHardySobolevSubspace b N) :
    (mellinLowerBoundedEquiv b N ha).symm (leftHardyToLowerBoundedₗᵢ b N a Φ) =
      geOneToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha ((mellinLeftHardyEquiv b N).symm Φ) := by
  refine (mellinLowerBoundedEquiv b N ha).injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  rw [coe_mellinLowerBoundedEquiv, coe_geOneToLowerBoundedₗᵢ, coe_leftHardyToLowerBoundedₗᵢ,
    ← coe_mellinLeftHardyEquiv b N ((mellinLeftHardyEquiv b N).symm Φ),
    LinearIsometryEquiv.apply_symm_apply]

/-- `lowerBoundedToLeftHardyL` composed with `leftHardyToLowerBoundedₗᵢ` is the identity. -/
theorem lowerBoundedToLeftHardyL_comp_leftHardyToLowerBoundedₗᵢ (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    (lowerBoundedToLeftHardyL b N ha).comp
        (leftHardyToLowerBoundedₗᵢ b N a).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (LeftHardySobolevSubspace b N) := by
  ext1 Φ
  simp only [lowerBoundedToLeftHardyL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ContinuousLinearMap.id_apply, symm_mellinLowerBounded_leftHardy b N ha Φ]
  have h := congrArg (fun T : geOneSubspace b (2 * (N : ℝ)) →L[ℂ] geOneSubspace b (2 * (N : ℝ)) ↦
    T ((mellinLeftHardyEquiv b N).symm Φ))
    (lowerBoundedToGeOneL_comp_geOneToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.id_apply] at h
  rw [h, LinearIsometryEquiv.apply_symm_apply]

/-- `lowerBoundedToLeftHardyL` annihilates `paleyWienerToLowerBoundedₗᵢ`. -/
theorem lowerBoundedToLeftHardyL_comp_paleyWienerToLowerBoundedₗᵢ (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    (lowerBoundedToLeftHardyL b N ha).comp
        (paleyWienerToLowerBoundedₗᵢ b N a).toContinuousLinearMap = 0 := by
  ext1 Φ
  simp only [lowerBoundedToLeftHardyL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    zero_apply, symm_mellinLowerBounded_paleyWiener b N ha Φ]
  have h := congrArg (fun T : compactSupportSubspace b (2 * (N : ℝ)) a →L[ℂ]
    geOneSubspace b (2 * (N : ℝ)) ↦ T ((mellinPaleyWienerEquiv b N ha).symm Φ))
    (lowerBoundedToGeOneL_comp_compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    zero_apply] at h
  rw [h, (mellinLeftHardyEquiv b N).map_zero]

/-- `lowerBoundedToPaleyWienerL` composed with `paleyWienerToLowerBoundedₗᵢ` is the identity. -/
theorem lowerBoundedToPaleyWienerL_comp_paleyWienerToLowerBoundedₗᵢ (b : ℝ) (N : ℕ)
    {a : ℝ} (ha : 1 < a) :
    (lowerBoundedToPaleyWienerL b N ha).comp
        (paleyWienerToLowerBoundedₗᵢ b N a).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (PaleyWienerSubspace b N a) := by
  ext1 Φ
  simp only [lowerBoundedToPaleyWienerL, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    ContinuousLinearMap.id_apply, symm_mellinLowerBounded_paleyWiener b N ha Φ]
  have h := congrArg (fun T : compactSupportSubspace b (2 * (N : ℝ)) a →L[ℂ]
    compactSupportSubspace b (2 * (N : ℝ)) a ↦ T ((mellinPaleyWienerEquiv b N ha).symm Φ))
    (lowerBoundedToCompactL_comp_compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) a)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ContinuousLinearMap.id_apply] at h
  rw [h, LinearIsometryEquiv.apply_symm_apply]

/-- Orthogonal direct-sum decomposition of `LowerBoundedHardySobolevSubspace b N a` (`1 < a`) into
`PaleyWienerSubspace b N a` and `LeftHardySobolevSubspace b N`. -/
theorem lowerBoundedHardySobolev_decomp (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (F : LowerBoundedHardySobolevSubspace b N a) :
    F = paleyWienerToLowerBoundedₗᵢ b N a (lowerBoundedToPaleyWienerL b N ha F) +
        leftHardyToLowerBoundedₗᵢ b N a (lowerBoundedToLeftHardyL b N ha F) := by
  let u := (mellinLowerBoundedEquiv b N ha).symm F
  have hu : F = mellinLowerBoundedEquiv b N ha u :=
    (LinearIsometryEquiv.apply_symm_apply _ _).symm
  have hd := congrArg (mellinLowerBoundedEquiv b N ha) (lowerBounded_decomp b (2 * (N : ℝ)) ha u)
  rw [map_add] at hd
  have h1 : mellinLowerBoundedEquiv b N ha
      (compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) a (lowerBoundedToCompactL b (2 * (N : ℝ)) a u)) =
      paleyWienerToLowerBoundedₗᵢ b N a (lowerBoundedToPaleyWienerL b N ha F) := by
    have hc := congrArg (fun T ↦ T (lowerBoundedToCompactL b (2 * (N : ℝ)) a u))
      (mellinLowerBoundedEquiv_comp_compactToLowerBoundedₗᵢ b N ha)
    simpa [lowerBoundedToPaleyWienerL, u] using hc
  have h2 : mellinLowerBoundedEquiv b N ha
      (geOneToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha (lowerBoundedToGeOneL b (2 * (N : ℝ)) a u)) =
      leftHardyToLowerBoundedₗᵢ b N a (lowerBoundedToLeftHardyL b N ha F) := by
    have hc := congrArg (fun T ↦ T (lowerBoundedToGeOneL b (2 * (N : ℝ)) a u))
      (mellinLowerBoundedEquiv_comp_geOneToLowerBoundedₗᵢ b N ha)
    simpa [lowerBoundedToLeftHardyL, u] using hc
  rw [← hu, h1, h2] at hd
  exact hd

/-- Orthogonality of the Paley–Wiener and left Hardy–Sobolev inclusions inside
`LowerBoundedHardySobolevSubspace b N a` (`1 < a`). -/
theorem lowerBoundedHardySobolev_inner_eq_zero (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerSubspace b N a) (Ψ : LeftHardySobolevSubspace b N) :
    ⟪paleyWienerToLowerBoundedₗᵢ b N a Φ, leftHardyToLowerBoundedₗᵢ b N a Ψ⟫_ℂ = 0 := by
  change ⟪((paleyWienerToLowerBoundedₗᵢ b N a Φ : LowerBoundedHardySobolevSubspace b N a) :
      BLineSobolevSpace N),
    ((leftHardyToLowerBoundedₗᵢ b N a Ψ : LowerBoundedHardySobolevSubspace b N a) :
      BLineSobolevSpace N)⟫_ℂ = 0
  rw [coe_paleyWienerToLowerBoundedₗᵢ, coe_leftHardyToLowerBoundedₗᵢ]
  exact inner_eq_zero_of_mem_paleyWienerSubspace_leftHardySobolevSubspace b N ha Φ.2 Ψ.2

/-- Pythagorean norm-squared identity on `LowerBoundedHardySobolevSubspace b N a` (`1 < a`). -/
theorem lowerBoundedHardySobolev_norm_sq_eq (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (F : LowerBoundedHardySobolevSubspace b N a) :
    ‖F‖ ^ 2 =
      ‖lowerBoundedToPaleyWienerL b N ha F‖ ^ 2 +
        ‖lowerBoundedToLeftHardyL b N ha F‖ ^ 2 := by
  have hd := lowerBoundedHardySobolev_decomp b N ha F
  have horth := lowerBoundedHardySobolev_inner_eq_zero b N ha
    (lowerBoundedToPaleyWienerL b N ha F) (lowerBoundedToLeftHardyL b N ha F)
  calc ‖F‖ ^ 2
      = ‖paleyWienerToLowerBoundedₗᵢ b N a (lowerBoundedToPaleyWienerL b N ha F) +
          leftHardyToLowerBoundedₗᵢ b N a (lowerBoundedToLeftHardyL b N ha F)‖ ^ 2 := by
        rw [← hd]
    _ = ‖paleyWienerToLowerBoundedₗᵢ b N a (lowerBoundedToPaleyWienerL b N ha F)‖ ^ 2 +
          ‖leftHardyToLowerBoundedₗᵢ b N a (lowerBoundedToLeftHardyL b N ha F)‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    _ = ‖lowerBoundedToPaleyWienerL b N ha F‖ ^ 2 +
          ‖lowerBoundedToLeftHardyL b N ha F‖ ^ 2 := by
        rw [(paleyWienerToLowerBoundedₗᵢ b N a).norm_map,
          (leftHardyToLowerBoundedₗᵢ b N a).norm_map]

/-- Surjectivity of `lowerBoundedToLeftHardyL b N ha`. -/
theorem surjective_lowerBoundedToLeftHardyL (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    Function.Surjective (lowerBoundedToLeftHardyL b N ha) := fun Ψ ↦
  ⟨leftHardyToLowerBoundedₗᵢ b N a Ψ,
    congrArg (fun T ↦ T Ψ) (lowerBoundedToLeftHardyL_comp_leftHardyToLowerBoundedₗᵢ b N ha)⟩

/-- Exactness of the bottom analytic short exact sequence
$0 \to \mathrm{PW}_b^{2N,2}(\mathbb{C}, a) \to H^{2N,2}_a(\mathbb{C}_{<b}) \to
H^{2N,2}(\mathbb{C}_{<b}) \to 0$ for `1 < a`. -/
theorem analytic_shortExact (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    Function.Injective (paleyWienerToLowerBoundedₗᵢ b N a) ∧
      Function.Surjective (lowerBoundedToLeftHardyL b N ha) ∧
        LinearMap.range (paleyWienerToLowerBoundedₗᵢ b N a).toLinearMap =
          LinearMap.ker (lowerBoundedToLeftHardyL b N ha).toLinearMap := by
  refine ⟨(paleyWienerToLowerBoundedₗᵢ b N a).injective,
    surjective_lowerBoundedToLeftHardyL b N ha, ?_⟩
  ext F
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨Φ, rfl⟩
    exact congrArg (fun T ↦ T Φ) (lowerBoundedToLeftHardyL_comp_paleyWienerToLowerBoundedₗᵢ b N ha)
  · intro hker
    refine ⟨lowerBoundedToPaleyWienerL b N ha F, ?_⟩
    have hd := lowerBoundedHardySobolev_decomp b N ha F
    rw [hker, (leftHardyToLowerBoundedₗᵢ b N a).map_zero, add_zero] at hd
    exact hd.symm

/-- Closed range of `paleyWienerToLowerBoundedₗᵢ b N a` for `1 < a`. -/
theorem isClosed_range_paleyWienerToLowerBoundedₗᵢ (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    IsClosed (Set.range (paleyWienerToLowerBoundedₗᵢ b N a)) := by
  have := completeSpace_paleyWienerSubspace b N ha
  exact (paleyWienerToLowerBoundedₗᵢ b N a).isometry.isUniformInducing.isComplete_range.isClosed

/-- `lowerBoundedToLeftHardyL b N ha` is an open map. -/
theorem isOpenMap_lowerBoundedToLeftHardyL (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) :
    IsOpenMap (lowerBoundedToLeftHardyL b N ha) := by
  rw [lowerBoundedToLeftHardyL]
  exact (mellinLeftHardyEquiv b N).toHomeomorph.isOpenMap.comp
    ((isOpenMap_lowerBoundedToGeOneL b (2 * (N : ℝ)) ha).comp
      (mellinLowerBoundedEquiv b N ha).symm.toHomeomorph.isOpenMap)

end DiagramAndDecomposition

/-! ### 3. Canonical holomorphic representatives and point-evaluation functionals -/

section PointEvaluationFunctionals

/-- Canonical entire representative of `Φ : PaleyWienerSubspace b N a` (`1 < a`), defined as
`mellin ((mellinPaleyWienerEquiv b N ha).symm Φ).1`. -/
noncomputable def paleyWienerRep (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerSubspace b N a) : ℂ → ℂ :=
  mellin (((mellinPaleyWienerEquiv b N ha).symm Φ).1 : ℝ → ℂ)

/-- Canonical holomorphic representative on `leftHalfPlane b` of `Φ : LeftHardySobolevSubspace b N`,
defined as `mellin ((mellinLeftHardyEquiv b N).symm Φ).1`. -/
noncomputable def leftHardyRep (b : ℝ) (N : ℕ) (Φ : LeftHardySobolevSubspace b N) : ℂ → ℂ :=
  mellin (((mellinLeftHardyEquiv b N).symm Φ).1 : ℝ → ℂ)

/-- Canonical holomorphic representative on `rightHalfPlane b` of
`Φ : RightHardySobolevSubspace b N`, defined as `mellin ((mellinRightHardyEquiv b N).symm Φ).1`. -/
noncomputable def rightHardyRep (b : ℝ) (N : ℕ) (Φ : RightHardySobolevSubspace b N) : ℂ → ℂ :=
  mellin (((mellinRightHardyEquiv b N).symm Φ).1 : ℝ → ℂ)

/-- Canonical holomorphic representative on `leftHalfPlane b` of
`F : LowerBoundedHardySobolevSubspace b N a` (`1 < a`), defined as
`mellin ((mellinLowerBoundedEquiv b N ha).symm F).1`. -/
noncomputable def lowerBoundedHardyRep (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (F : LowerBoundedHardySobolevSubspace b N a) : ℂ → ℂ :=
  mellin (((mellinLowerBoundedEquiv b N ha).symm F).1 : ℝ → ℂ)

/-- `paleyWienerRep b N ha Φ` belongs to `IsInPaleyWiener b N a`. -/
theorem isInPaleyWiener_paleyWienerRep (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerSubspace b N a) :
    IsInPaleyWiener b N a (paleyWienerRep b N ha Φ) :=
  isInPaleyWiener_mellin_compactSupport ha ((mellinPaleyWienerEquiv b N ha).symm Φ)

/-- Entire differentiability of `paleyWienerRep b N ha Φ`. -/
theorem differentiable_paleyWienerRep (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerSubspace b N a) :
    Differentiable ℂ (paleyWienerRep b N ha Φ) :=
  differentiable_mellin_compactSupport ha ((mellinPaleyWienerEquiv b N ha).symm Φ)

/-- Vertical boundary jet identification and uniqueness of `paleyWienerRep b N ha Φ`. -/
theorem eq_paleyWienerRep_of_isInPaleyWiener (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerSubspace b N a) {ϕ : ℂ → ℂ} (hϕ : IsInPaleyWiener b N a ϕ)
    (hbd : ∀ k : Fin (N + 1),
      (((Φ.1 : SobolevJetAmbient N).ofLp k :
          Lp ℂ 2 (ENNReal.ofReal (Nat.choose N k : ℝ) • mellinVerticalMeasure)) : ℝ → ℂ) =ᵐ[volume]
        fun y : ℝ ↦ iteratedDeriv (k : ℕ) ϕ ((b : ℂ) + (y : ℂ) * Complex.I)) :
    ϕ = paleyWienerRep b N ha Φ := by
  obtain ⟨u, ⟨hu_eq, hbu⟩, _⟩ := paleyWiener_converse_compactSupport ha hϕ
  have hΦ : Φ.1 = mellinBLineEquiv b N u.1 :=
    bLineSobolev_eq_mellinBLineEquiv_of_components fun k ↦ (hbd k).trans (hbu k)
  have hu_symm : (mellinPaleyWienerEquiv b N ha).symm Φ = u := by
    refine (mellinPaleyWienerEquiv b N ha).injective ?_
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact Subtype.ext (hΦ.trans (coe_mellinPaleyWienerEquiv b N ha u).symm)
  ext s
  rw [paleyWienerRep, hu_symm, hu_eq s]

/-- `leftHardyRep b N Φ` belongs to `IsInLeftHardySobolev b N`. -/
theorem isInLeftHardySobolev_leftHardyRep (b : ℝ) (N : ℕ) (Φ : LeftHardySobolevSubspace b N) :
    IsInLeftHardySobolev b N (leftHardyRep b N Φ) :=
  isInLeftHardySobolev_mellin_geOne ((mellinLeftHardyEquiv b N).symm Φ)

/-- `lowerBoundedHardyRep b N ha F` is holomorphic on `leftHalfPlane b`. -/
theorem differentiableOn_lowerBoundedHardyRep (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (F : LowerBoundedHardySobolevSubspace b N a) :
    DifferentiableOn ℂ (lowerBoundedHardyRep b N ha F) (leftHalfPlane b) :=
  differentiableOn_mellin_lowerBounded ha ((mellinLowerBoundedEquiv b N ha).symm F)

/-- Holomorphic splitting of `lowerBoundedHardyRep b N ha F` on `leftHalfPlane b` into its
Paley–Wiener and left Hardy–Sobolev components. -/
theorem lowerBoundedHardyRep_eq_add (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (F : LowerBoundedHardySobolevSubspace b N a) {s : ℂ} (hs : s ∈ leftHalfPlane b) :
    lowerBoundedHardyRep b N ha F s =
      paleyWienerRep b N ha (lowerBoundedToPaleyWienerL b N ha F) s +
        leftHardyRep b N (lowerBoundedToLeftHardyL b N ha F) s := by
  let u := (mellinLowerBoundedEquiv b N ha).symm F
  let u₁ := lowerBoundedToCompactL b (2 * (N : ℝ)) a u
  let u₂ := lowerBoundedToGeOneL b (2 * (N : ℝ)) a u
  have hp1 : (mellinPaleyWienerEquiv b N ha).symm (lowerBoundedToPaleyWienerL b N ha F) = u₁ := by
    simp [lowerBoundedToPaleyWienerL, u, u₁]
  have hp2 : (mellinLeftHardyEquiv b N).symm (lowerBoundedToLeftHardyL b N ha F) = u₂ := by
    simp [lowerBoundedToLeftHardyL, u, u₂]
  have hd : u.1 = u₁.1 + u₂.1 := by
    have h := congrArg Subtype.val (lowerBounded_decomp b (2 * (N : ℝ)) ha u)
    simpa only [Submodule.coe_add, coe_compactToLowerBoundedₗᵢ, coe_geOneToLowerBoundedₗᵢ] using h
  have hc1 : MellinConvergent (u₁.1 : ℝ → ℂ) s := by
    simpa using mellinConvergent_lowerBounded ha (compactToLowerBoundedₗᵢ b (2 * (N : ℝ)) a u₁) 0 hs
  have hc2 : MellinConvergent (u₂.1 : ℝ → ℂ) s := by
    simpa using mellinConvergent_lowerBounded ha (geOneToLowerBoundedₗᵢ b (2 * (N : ℝ)) ha u₂) 0 hs
  have hadd := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp (Lp.coeFn_add u₁.1 u₂.1)
  rw [lowerBoundedHardyRep, paleyWienerRep, leftHardyRep, hp1, hp2]
  change mellin (u.1 : ℝ → ℂ) s = mellin (u₁.1 : ℝ → ℂ) s + mellin (u₂.1 : ℝ → ℂ) s
  rw [hd, ← (hasMellin_add hc1 hc2).2, mellin, mellin]
  exact integral_congr_ae (hadd.mono fun t ht ↦ by dsimp only; rw [ht, Pi.add_apply, smul_add])

/-- Shifted Paley–Wiener growth bounds transferred to `paleyWienerRep` on
`PaleyWienerSubspace b N a` (`1 < a`): off `Re s = b`, on `Re s = b`, and for `0 < Re s`. -/
theorem paleyWiener_mellin_eval_bounds (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (Φ : PaleyWienerSubspace b N a) :
    (∀ {s : ℂ}, s.re ≠ b →
      ‖paleyWienerRep b N ha Φ s‖ ≤
        ‖Φ‖ * Real.sqrt ((1 - a ^ (-2 * (s.re - b))) / (2 * (s.re - b)))) ∧
    (∀ {s : ℂ}, s.re = b →
      ‖paleyWienerRep b N ha Φ s‖ ≤ ‖Φ‖ * Real.sqrt (Real.log a)) ∧
    (∀ {s : ℂ}, 0 < s.re →
      ‖paleyWienerRep b N ha Φ s‖ ≤
        (max 1 (a ^ b) / Real.sqrt 2) * ‖Φ‖ *
          (Real.sqrt (1 - a ^ (-2 * s.re)) / Real.sqrt s.re)) := by
  let u := (mellinPaleyWienerEquiv b N ha).symm Φ
  have hnorm : ‖u‖ = ‖Φ‖ := (mellinPaleyWienerEquiv b N ha).symm.norm_map Φ
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
  · simpa only [paleyWienerRep, u, hnorm] using norm_mellin_compactSupport_le_of_re_ne_b ha u hs
  · simpa only [paleyWienerRep, u, hnorm] using norm_mellin_compactSupport_le_of_re_eq_b ha u hs
  · simpa only [paleyWienerRep, u, hnorm] using norm_mellin_compactSupport_le_of_re_pos ha u hs

/-- Continuous linear functional evaluating the `m`-th complex derivative of `lowerBoundedHardyRep`
at `z ∈ leftHalfPlane b` on `LowerBoundedHardySobolevSubspace b N a` (`1 < a`). -/
noncomputable def hardySobolevPointEvalDerivCLM (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {z : ℂ} (hz : z ∈ leftHalfPlane b) (m : ℕ) :
    LowerBoundedHardySobolevSubspace b N a →L[ℂ] ℂ :=
  lowerBoundedPointEvalDerivCLM b N ha hz m ∘L
    (mellinLowerBoundedEquiv b N ha).symm.toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `hardySobolevPointEvalDerivCLM` as `iteratedDeriv m (lowerBoundedHardyRep ...) z`.
-/
@[simp]
theorem hardySobolevPointEvalDerivCLM_apply (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {z : ℂ} (hz : z ∈ leftHalfPlane b) (m : ℕ) (F : LowerBoundedHardySobolevSubspace b N a) :
    hardySobolevPointEvalDerivCLM b N ha hz m F =
      iteratedDeriv m (lowerBoundedHardyRep b N ha F) z := by
  simp [hardySobolevPointEvalDerivCLM, lowerBoundedHardyRep]

/-- Mellin-moment representation of `hardySobolevPointEvalDerivCLM` on images of
`mellinLowerBoundedEquiv`. -/
theorem hardySobolevPointEvalDerivCLM_mellin (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {z : ℂ} (hz : z ∈ leftHalfPlane b) (m : ℕ)
    (u : lowerBoundedSubspace b (2 * (N : ℝ)) a) :
    hardySobolevPointEvalDerivCLM b N ha hz m (mellinLowerBoundedEquiv b N ha u) =
      mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t) z := by
  simp only [hardySobolevPointEvalDerivCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]
  exact lowerBoundedPointEvalDerivCLM_eq_mellin b N ha hz m u

private lemma norm_toLp_rpow_smul_Ioi_le_norm {b : ℝ} {N : ℕ}
    (u : BLineSpace b (2 * (N : ℝ)))
    (hu : MemLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u : ℝ → ℂ) t) 2 (volume.restrict (Set.Ioi 0))) :
    ‖hu.toLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u : ℝ → ℂ) t)‖ ≤ ‖u‖ := by
  let k0 : Fin (N + 1) := ⟨0, Nat.zero_lt_succ N⟩
  have hk0 := memLp_log_pow_smul_mellinMeasure u k0
  have heq : ‖hu.toLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u : ℝ → ℂ) t)‖ =
      ‖hk0.toLp (fun t : ℝ ↦ ((Real.log t) ^ (k0 : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, ← eLpNorm_two_mellinMeasure_eq_rpow_smul]
    congr 1
    refine eLpNorm_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp [k0]
  have hle : ‖hk0.toLp (fun t : ℝ ↦ ((Real.log t) ^ (k0 : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ ^ 2 ≤
      ‖u‖ ^ 2 := by
    have hsum := norm_sq_bLineSpace_eq_sum u
    have h1 : (Nat.choose N k0 : ℝ) *
        ‖hk0.toLp (fun t : ℝ ↦ ((Real.log t) ^ (k0 : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [hsum]
      exact Finset.single_le_sum
        (f := fun k : Fin (N + 1) ↦ (Nat.choose N k : ℝ) *
          ‖(memLp_log_pow_smul_mellinMeasure u k).toLp
            (fun t : ℝ ↦ ((Real.log t) ^ (k : ℕ) : ℝ) • (u : ℝ → ℂ) t)‖ ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ k0)
    simpa [k0] using h1
  exact heq.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle)

private lemma norm_iteratedDeriv_mellin_compactSupport_le {b : ℝ} {N : ℕ} {a : ℝ} (ha : 1 < a)
    (u : compactSupportSubspace b (2 * (N : ℝ)) a) (z : ℂ) (m : ℕ) :
    ‖iteratedDeriv m (mellin (u.1 : ℝ → ℂ)) z‖ ≤
      (max 1 (a ^ (b + 1 / 2 - z.re)) * (Real.log a) ^ m * Real.sqrt (1 - a⁻¹)) * ‖u‖ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hainv_pos : 0 < a⁻¹ := inv_pos.mpr ha0
  have hainv_le : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha.le
  let μ0 : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hsub : Set.Icc a⁻¹ 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ lt_of_lt_of_le hainv_pos ht.1
  let K : ℝ := max 1 (a ^ (b + 1 / 2 - z.re)) * (Real.log a) ^ m
  have hK0 : 0 ≤ K := mul_nonneg (le_trans zero_le_one (le_max_left _ _))
    (pow_nonneg (Real.log_pos ha).le m)
  have hu0 : MemLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t) 2 μ0 :=
    memLp_two_mellinMeasure_iff_rpow_smul.mp
      (by simpa using memLp_log_pow_smul_mellinMeasure u.1 ⟨0, Nat.zero_lt_succ N⟩)
  let φ : ℝ → ℝ := Set.indicator (Set.Icc a⁻¹ 1) (fun _ ↦ K)
  have hfin : μ0 (Set.Icc a⁻¹ 1) ≠ ⊤ := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  let uφ : Lp ℂ 2 μ0 := indicatorConstLp 2 measurableSet_Icc hfin (K : ℂ)
  have huφ_coe : (uφ : ℝ → ℂ) =ᵐ[μ0] fun t : ℝ ↦ (φ t : ℂ) := by
    refine indicatorConstLp_coeFn.trans (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc a⁻¹ 1 <;> simp [φ, ht]
  have hφ_norm : ‖uφ‖ = K * Real.sqrt (1 - a⁻¹) := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top, Complex.norm_real,
      Real.norm_of_nonneg hK0, Measure.real_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hsub, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hainv_le), Real.sqrt_eq_rpow]
    norm_num
  have hg_c : MemLp (fun t : ℝ ↦ (‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ : ℂ)) 2 μ0 :=
    Complex.ofRealCLM.comp_memLp' hu0.norm
  have hg_norm : ‖hg_c.toLp (fun t : ℝ ↦ (‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ : ℂ))‖ ≤ ‖u‖ := by
    have heq : ‖hg_c.toLp (fun t : ℝ ↦ (‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ : ℂ))‖ =
        ‖hu0.toLp (fun t : ℝ ↦ t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t)‖ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]
      congr 1
      refine eLpNorm_congr_norm_ae hg_c.aestronglyMeasurable hu0.aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact heq.trans_le (norm_toLp_rpow_smul_Ioi_le_norm u.1 hu0)
  have hsupp := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp
    ((mem_compactSupportSubspace_iff b _ a).mp u.2)
  have hpt : ∀ᵐ (t : ℝ) ∂μ0,
      ‖(t : ℂ) ^ (z - 1) • (((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t)‖ ≤
        φ t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hsupp] with t (ht0 : 0 < t) hts
    by_cases ht : t ∈ Set.Icc a⁻¹ 1
    · dsimp only [φ]
      rw [Set.indicator_of_mem ht, norm_smul, norm_smul, norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re,
        Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
      have hlog_low : -Real.log a ≤ Real.log t := by
        simpa [Real.log_inv] using Real.log_le_log hainv_pos ht.1
      have hlog_high : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht.2
      have habs_log : |Real.log t| ≤ Real.log a := by
        rw [abs_of_nonpos hlog_high]; linarith
      have hrpow_le : t ^ (z.re - b - 1 / 2) ≤ max 1 (a ^ (b + 1 / 2 - z.re)) := by
        rcases le_or_gt (z.re - b - 1 / 2) 0 with hle | hgt
        · refine le_trans ?_ (le_max_right _ _)
          rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos ha0]
          exact Real.exp_le_exp.mpr (by nlinarith)
        · exact (Real.rpow_le_one ht0.le ht.2 hgt.le).trans (le_max_left _ _)
      have hexp : t ^ (z.re - 1) = t ^ (z.re - b - 1 / 2) * t ^ (b - 1 / 2) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [hexp]
      calc t ^ (z.re - b - 1 / 2) * t ^ (b - 1 / 2) * (|Real.log t| ^ m * ‖(u.1 : ℝ → ℂ) t‖)
          = (t ^ (z.re - b - 1 / 2) * |Real.log t| ^ m) *
              (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖) := by ring
        _ ≤ K * (t ^ (b - 1 / 2) * ‖(u.1 : ℝ → ℂ) t‖) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hrpow_le (pow_le_pow_left₀ (abs_nonneg _) habs_log m)
                (pow_nonneg (abs_nonneg _) m) (le_trans zero_le_one (le_max_left _ _)))
              (mul_nonneg (Real.rpow_nonneg ht0.le _) (norm_nonneg _))
    · simp [φ, ht, hts ht]
  let ug := hg_c.toLp (fun t : ℝ ↦ (‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ : ℂ))
  have hinner : ⟪uφ, ug⟫_ℂ =
      ((∫ t, φ t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ ∂μ0 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [huφ_coe, hg_c.coeFn_toLp] with t hxφ hxg
    rw [hxφ, hxg, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  have hφg_int : Integrable (fun t : ℝ ↦ φ t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖) μ0 := by
    have hm : MemLp φ 2 μ0 :=
      memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet K (Or.inr hfin)
    exact hm.integrable_mul hu0.norm
  have hnn : 0 ≤ ∫ t, φ t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ ∂μ0 :=
    integral_nonneg_of_ae (ae_of_all _ fun t ↦ mul_nonneg
      (by by_cases ht : t ∈ Set.Icc a⁻¹ 1 <;> simp [φ, ht, hK0]) (norm_nonneg _))
  rw [iteratedDeriv_mellin_compactSupport ha u m z]
  calc ‖mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t) z‖
      ≤ ∫ t, ‖(t : ℂ) ^ (z - 1) • (((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t)‖ ∂μ0 :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, φ t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ ∂μ0 :=
        integral_mono_ae (mellinConvergent_compactSupport ha u m z).norm hφg_int hpt
    _ = ‖((∫ t, φ t * ‖t ^ (b - 1 / 2) • (u.1 : ℝ → ℂ) t‖ ∂μ0 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = ‖⟪uφ, ug⟫_ℂ‖ := by rw [hinner]
    _ ≤ ‖uφ‖ * ‖ug‖ := norm_inner_le_norm uφ ug
    _ ≤ (K * Real.sqrt (1 - a⁻¹)) * ‖u‖ := by
        rw [← hφ_norm]
        exact mul_le_mul_of_nonneg_left hg_norm (norm_nonneg _)

private noncomputable def compactSupportPointEvalDerivCLM (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (z : ℂ) (m : ℕ) :
    compactSupportSubspace b (2 * (N : ℝ)) a →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ iteratedDeriv m (mellin (u.1 : ℝ → ℂ)) z
      map_add' := fun u v ↦ by
        rw [iteratedDeriv_mellin_compactSupport ha (u + v) m z,
          iteratedDeriv_mellin_compactSupport ha u m z,
          iteratedDeriv_mellin_compactSupport ha v m z]
        have hadd := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp (Lp.coeFn_add u.1 v.1)
        have hcongr : mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) •
              (((u + v).1 : BLineSpace b (2 * (N : ℝ))) : ℝ → ℂ) t) z =
            mellin (fun t : ℝ ↦ ((Real.log t) ^ m : ℝ) • (u.1 : ℝ → ℂ) t +
              ((Real.log t) ^ m : ℝ) • (v.1 : ℝ → ℂ) t) z := by
          rw [show (u + v).1 = u.1 + v.1 from rfl, mellin, mellin]
          refine integral_congr_ae (hadd.mono fun t ht ↦ ?_)
          dsimp only; rw [ht, Pi.add_apply, smul_add, smul_add]
        rw [hcongr]
        exact (hasMellin_add (mellinConvergent_compactSupport ha u m z)
          (mellinConvergent_compactSupport ha v m z)).2
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, smul_eq_mul, iteratedDeriv_mellin_compactSupport ha (c • u) m z,
          iteratedDeriv_mellin_compactSupport ha u m z]
        have hsmul := (ae_bLineMeasure_iff b (2 * (N : ℝ))).mp (Lp.coeFn_smul c u.1)
        rw [show (c • u).1 = c • u.1 from rfl, mellin, mellin, ← integral_const_mul]
        refine integral_congr_ae (hsmul.mono fun t ht ↦ ?_)
        dsimp only
        rw [ht, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.real_smul,
          Complex.real_smul]
        ring }
    (max 1 (a ^ (b + 1 / 2 - z.re)) * (Real.log a) ^ m * Real.sqrt (1 - a⁻¹))
    (fun u ↦ norm_iteratedDeriv_mellin_compactSupport_le ha u z m)

/-- Continuous linear functional evaluating the `m`-th complex derivative of `paleyWienerRep` at
any `z : ℂ` on `PaleyWienerSubspace b N a` (`1 < a`). -/
noncomputable def paleyWienerPointEvalDerivCLM (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (z : ℂ) (m : ℕ) :
    PaleyWienerSubspace b N a →L[ℂ] ℂ :=
  compactSupportPointEvalDerivCLM b N ha z m ∘L
    (mellinPaleyWienerEquiv b N ha).symm.toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `paleyWienerPointEvalDerivCLM` as `iteratedDeriv m (paleyWienerRep ...) z`. -/
@[simp]
theorem paleyWienerPointEvalDerivCLM_apply (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (z : ℂ) (m : ℕ) (Φ : PaleyWienerSubspace b N a) :
    paleyWienerPointEvalDerivCLM b N ha z m Φ =
      iteratedDeriv m (paleyWienerRep b N ha Φ) z := by
  simp [paleyWienerPointEvalDerivCLM, compactSupportPointEvalDerivCLM, paleyWienerRep]

/-- Operator-norm bound on `paleyWienerPointEvalDerivCLM` for every `z : ℂ` and `m : ℕ`:
$\lVert E_{b, N, a, z}^{\mathrm{PW}, (m)} \rVert \le
\max(1, a^{b + 1/2 - \mathrm{Re}(z)})\,(\log a)^m \sqrt{1 - a^{-1}}$. -/
theorem norm_paleyWienerPointEvalDerivCLM_le (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (z : ℂ) (m : ℕ) :
    ‖paleyWienerPointEvalDerivCLM b N ha z m‖ ≤
      max 1 (a ^ (b + 1 / 2 - z.re)) * (Real.log a) ^ m * Real.sqrt (1 - a⁻¹) := by
  have hnn : 0 ≤ max 1 (a ^ (b + 1 / 2 - z.re)) * (Real.log a) ^ m * Real.sqrt (1 - a⁻¹) :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (pow_nonneg (Real.log_pos ha).le m)) (Real.sqrt_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ hnn fun Φ ↦ ?_
  rw [paleyWienerPointEvalDerivCLM_apply]
  simpa only [paleyWienerRep, (mellinPaleyWienerEquiv b N ha).symm.norm_map] using
    norm_iteratedDeriv_mellin_compactSupport_le ha
      ((mellinPaleyWienerEquiv b N ha).symm Φ) z m

/-- Point-evaluation continuous linear functional `Φ ↦ paleyWienerRep b N ha Φ s` at any `s : ℂ`
on `PaleyWienerSubspace b N a` (`1 < a`). -/
noncomputable def paleyWienerPointEvalCLM (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a) (s : ℂ) :
    PaleyWienerSubspace b N a →L[ℂ] ℂ :=
  paleyWienerPointEvalDerivCLM b N ha s 0

/-- Evaluation of `paleyWienerPointEvalCLM` as `paleyWienerRep b N ha Φ s`. -/
@[simp]
theorem paleyWienerPointEvalCLM_apply (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    (s : ℂ) (Φ : PaleyWienerSubspace b N a) :
    paleyWienerPointEvalCLM b N ha s Φ = paleyWienerRep b N ha Φ s := by
  simp [paleyWienerPointEvalCLM]

/-- Operator-norm bound on `paleyWienerPointEvalCLM` for `s.re ≠ b`. -/
theorem norm_paleyWienerPointEvalCLM_le_of_re_ne_b (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {s : ℂ} (hs : s.re ≠ b) :
    ‖paleyWienerPointEvalCLM b N ha s‖ ≤
      Real.sqrt ((1 - a ^ (-2 * (s.re - b))) / (2 * (s.re - b))) := by
  refine ContinuousLinearMap.opNorm_le_bound
    (paleyWienerPointEvalCLM b N ha s) (Real.sqrt_nonneg _) fun Φ ↦ ?_
  rw [paleyWienerPointEvalCLM_apply, mul_comm]
  exact (paleyWiener_mellin_eval_bounds b N ha Φ).1 hs

/-- Operator-norm bound on `paleyWienerPointEvalCLM` along the line `s.re = b`. -/
theorem norm_paleyWienerPointEvalCLM_le_of_re_eq_b (b : ℝ) (N : ℕ) {a : ℝ} (ha : 1 < a)
    {s : ℂ} (hs : s.re = b) :
    ‖paleyWienerPointEvalCLM b N ha s‖ ≤ Real.sqrt (Real.log a) := by
  refine ContinuousLinearMap.opNorm_le_bound
    (paleyWienerPointEvalCLM b N ha s) (Real.sqrt_nonneg _) fun Φ ↦ ?_
  rw [paleyWienerPointEvalCLM_apply, mul_comm]
  exact (paleyWiener_mellin_eval_bounds b N ha Φ).2.1 hs

/-- Boundary Sobolev derivative evaluation functional on `BLineSobolevSpace N` for `m < N` at
`b + y * I`, transported from `bLineBoundaryEvalDerivCLM` along `(mellinBLineEquiv b N).symm`. -/
noncomputable def bLineSobolevBoundaryEvalDerivCLM (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ) :
    BLineSobolevSpace N →L[ℂ] ℂ :=
  bLineBoundaryEvalDerivCLM b hm y ∘L
    (mellinBLineEquiv b N).symm.toLinearIsometry.toContinuousLinearMap

/-- Evaluation of `bLineSobolevBoundaryEvalDerivCLM`. -/
@[simp]
theorem bLineSobolevBoundaryEvalDerivCLM_apply (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ)
    (Φ : BLineSobolevSpace N) :
    bLineSobolevBoundaryEvalDerivCLM b hm y Φ =
      bLineBoundaryEvalDerivCLM b hm y ((mellinBLineEquiv b N).symm Φ) := by rfl

/-- On `PaleyWienerSubspace b N a` (`1 < a`), `bLineSobolevBoundaryEvalDerivCLM b hm y` evaluates
the genuine `m`-th complex derivative `iteratedDeriv m (paleyWienerRep b N ha Φ) (b + y * I)`. -/
theorem bLineSobolevBoundaryEvalDerivCLM_paleyWiener (b : ℝ) {N m : ℕ} (hm : m < N)
    {a : ℝ} (ha : 1 < a) (y : ℝ) (Φ : PaleyWienerSubspace b N a) :
    bLineSobolevBoundaryEvalDerivCLM b hm y Φ.1 =
      iteratedDeriv m (paleyWienerRep b N ha Φ) ((b : ℂ) + (y : ℂ) * Complex.I) := by
  let u := (mellinPaleyWienerEquiv b N ha).symm Φ
  have hΦ : Φ.1 = mellinBLineEquiv b N u.1 := by
    rw [← coe_mellinPaleyWienerEquiv b N ha u, LinearIsometryEquiv.apply_symm_apply]
  rw [bLineSobolevBoundaryEvalDerivCLM_apply, hΦ, LinearIsometryEquiv.symm_apply_apply,
    bLineBoundaryEvalDerivCLM_apply, paleyWienerRep,
    iteratedDeriv_mellin_compactSupport ha u m ((b : ℂ) + (y : ℂ) * Complex.I)]

/-- Operator-norm bound `‖bLineSobolevBoundaryEvalDerivCLM b hm y‖ ≤ √π` for `m < N`. -/
theorem norm_bLineSobolevBoundaryEvalDerivCLM_le (b : ℝ) {N m : ℕ} (hm : m < N) (y : ℝ) :
    ‖bLineSobolevBoundaryEvalDerivCLM b hm y‖ ≤ Real.sqrt Real.pi := by
  refine ContinuousLinearMap.opNorm_le_bound (bLineSobolevBoundaryEvalDerivCLM b hm y)
    (Real.sqrt_nonneg _) fun Φ ↦ ?_
  rw [bLineSobolevBoundaryEvalDerivCLM_apply]
  calc ‖bLineBoundaryEvalDerivCLM b hm y ((mellinBLineEquiv b N).symm Φ)‖
      ≤ ‖bLineBoundaryEvalDerivCLM b hm y‖ * ‖(mellinBLineEquiv b N).symm Φ‖ :=
        (bLineBoundaryEvalDerivCLM b hm y).le_opNorm _
    _ = ‖bLineBoundaryEvalDerivCLM b hm y‖ * ‖Φ‖ := by
        rw [(mellinBLineEquiv b N).symm.norm_map]
    _ ≤ Real.sqrt Real.pi * ‖Φ‖ :=
        mul_le_mul_of_nonneg_right (norm_bLineBoundaryEvalDerivCLM_le b hm y) (norm_nonneg Φ)

end PointEvaluationFunctionals

end MeasureTheory.HardySobolev
