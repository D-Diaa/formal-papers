module

public import PaperLib.Dynamics.EscapeRate.GibbsTransfer
public import PaperLib.Dynamics.Hyperbolic.Livsic
public import Mathlib.Dynamics.BirkhoffSum.Basic

import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# One-Sided Full-Shift Livšic Theorem and Cohomology Invariance

Periodic-orbit Livšic cohomology for Hölder observables on one-sided full shifts
`OneSidedMarkovSpace (FullRel ι)`, uniqueness of Hölder transfer functions up to an additive
constant, and cohomology invariance of symbolic topological pressure and Bowen–Gibbs equilibrium
measures.

## Main declarations
- Periodic full-shift words: `Dynamics.periodicSeq`, `Dynamics.periodicSeq_val_apply`,
  `Dynamics.periodicSeq_mem_oneSidedCylinder`, `Dynamics.isPeriodicPt_periodicSeq`,
  `Dynamics.oneSidedAgreesUpTo_periodicSeq`, `Dynamics.eq_periodicSeq_of_isPeriodicPt`,
  `Dynamics.birkhoffSum_mul_of_isPeriodicPt`, `Dynamics.birkhoffSum_periodicSeq_repeat`.
- Bounded coboundaries & cohomology: `Dynamics.IsFullShiftCoboundary`,
  `Dynamics.IsFullShiftCohomologous`, `Dynamics.fullShiftCohomologousSetoid`,
  `Dynamics.IsFullShiftCoboundary.birkhoffSum_eq_zero_of_isPeriodicPt`,
  `Dynamics.IsFullShiftCohomologous.birkhoffSum_periodicSeq_eq`.
- One-sided distortion: `Dynamics.abs_birkhoffSum_sub_le_of_agrees_add`,
  `Dynamics.abs_birkhoffSum_sub_le_of_agrees`.
- One-sided full-shift Livšic theorem: `Dynamics.exists_dense_forwardOrbit_oneSidedMarkovSpace`,
  `Dynamics.fullShiftLivsicTransfer`, `Dynamics.isFullShiftCoboundary_tfae`,
  `Dynamics.isFullShiftCoboundary_iff_exists_isOneSidedHolder`,
  `Dynamics.isFullShiftCoboundary_iff_forall_periodicSeq`,
  `Dynamics.isFullShiftCoboundary_iff_isContCoboundary`,
  `Dynamics.isFullShiftCohomologous_iff_exists_isOneSidedHolder`,
  `Dynamics.isFullShiftCohomologous_iff_forall_periodicSeq`,
  `Dynamics.isFullShiftCohomologous_iff_isContCohomologous`,
  `Dynamics.exists_const_add_of_isOneSidedHolder_coboundary`.
- Cohomology invariance of pressure & Gibbs measures:
  `Dynamics.sftTopologicalPressure_eq_of_isFullShiftCohomologous`,
  `Dynamics.isOneSidedGibbsMeasure_iff_of_isFullShiftCohomologous`,
  `Dynamics.eq_measure_and_pressure_eq_of_isFullShiftCohomologous`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped ENNReal

namespace Dynamics

/-! ### 1. Periodic Words, Full-Shift Coboundaries, and Symbolic Cohomology -/

section PeriodicOrbitsAndCoboundaries

variable {ι : Type*}

/-- Periodic full-shift sequence obtained by repeating a nonempty finite word `w : Fin l → ι`. -/
def periodicSeq {l : ℕ} (hl : 0 < l) (w : Fin l → ι) : OneSidedMarkovSpace (FullRel ι) :=
  ⟨fun k ↦ w ⟨k % l, Nat.mod_lt k hl⟩, fun _ ↦ trivial⟩

lemma periodicSeq_def {l : ℕ} (hl : 0 < l) (w : Fin l → ι) :
    periodicSeq hl w = ⟨fun k ↦ w ⟨k % l, Nat.mod_lt k hl⟩, fun _ ↦ trivial⟩ := rfl

@[simp, grind =] lemma periodicSeq_val_apply {l : ℕ} (hl : 0 < l) (w : Fin l → ι) (k : ℕ) :
    (periodicSeq hl w).1 k = w ⟨k % l, Nat.mod_lt k hl⟩ := rfl

lemma periodicSeq_mem_oneSidedCylinder {l : ℕ} (hl : 0 < l) (w : Fin l → ι) :
    periodicSeq hl w ∈ oneSidedCylinder (FullRel ι) w := fun j ↦ by
  simp [Nat.mod_eq_of_lt j.2]

lemma isPeriodicPt_periodicSeq {l : ℕ} (hl : 0 < l) (w : Fin l → ι) :
    Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) l (periodicSeq hl w) := by
  ext k; simp [oneSidedMarkovShift_iterate_val_apply, Nat.add_mod_right]

lemma oneSidedAgreesUpTo_periodicSeq {l : ℕ} (hl : 0 < l) (w : Fin l → ι)
    {x : OneSidedMarkovSpace (FullRel ι)} (hx : ∀ j : Fin l, x.1 j.1 = w j) :
    OneSidedAgreesUpTo l x (periodicSeq hl w) := fun k hk ↦ by
  simp [hx ⟨k, hk⟩, Nat.mod_eq_of_lt hk]

lemma eq_periodicSeq_of_isPeriodicPt {l : ℕ} (hl : 0 < l) {x : OneSidedMarkovSpace (FullRel ι)}
    (hx : Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) l x) :
    x = periodicSeq hl (fun j : Fin l ↦ x.1 j.1) := by
  ext k
  have hmod : ∀ m : ℕ, x.1 (m * l + k % l) = x.1 (k % l) := fun m ↦ by
    have hm : (oneSidedMarkovShift (FullRel ι))^[m * l] x = x := (hx.const_mul m).eq
    simpa [oneSidedMarkovShift_iterate_val_apply, add_comm] using
      congrArg (fun z ↦ z.1 (k % l)) hm
  have hdiv : k / l * l + k % l = k := by rw [Nat.mul_comm, Nat.div_add_mod]
  simpa [hdiv] using hmod (k / l)

/-- Multiplicativity of Birkhoff sums along multiples of a period `l`. -/
theorem birkhoffSum_mul_of_isPeriodicPt {X G : Type*} [AddCommMonoid G] {f : X → X}
    (φ : X → G) {x : X} {l : ℕ} (hl : Function.IsPeriodicPt f l x) (q : ℕ) :
    birkhoffSum f φ (q * l) x = q • birkhoffSum f φ l x := by
  induction q with
  | zero => simp [birkhoffSum_zero]
  | succ k ih =>
    rw [Nat.succ_mul, birkhoffSum_add_right_apply, ih, (hl.const_mul k).eq, add_nsmul, one_nsmul]

lemma birkhoffSum_periodicSeq_repeat {l : ℕ} (hl : 0 < l) (w : Fin l → ι) (q : ℕ)
    (hq : 0 < q) (φ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    let hql : 0 < q * l := Nat.mul_pos hq hl
    let wq : Fin (q * l) → ι := fun j ↦ w ⟨j.1 % l, Nat.mod_lt j.1 hl⟩
    periodicSeq hql wq = periodicSeq hl w ∧
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ (q * l) (periodicSeq hql wq) =
        (q : ℝ) * birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ l (periodicSeq hl w) := by
  intro hql wq
  have hseq : periodicSeq hql wq = periodicSeq hl w := by
    ext k; simp [wq, Nat.mod_mod_of_dvd k (dvd_mul_left l q)]
  refine ⟨hseq, ?_⟩
  rw [hseq, birkhoffSum_mul_of_isPeriodicPt φ (isPeriodicPt_periodicSeq hl w) q, nsmul_eq_mul]

/-- A real observable `ξ` on `OneSidedMarkovSpace (FullRel ι)` is a full-shift bounded coboundary
if `ξ x = η x - η (σ x)` for some bounded function `η`. -/
def IsFullShiftCoboundary (ξ : OneSidedMarkovSpace (FullRel ι) → ℝ) : Prop :=
  ∃ η : OneSidedMarkovSpace (FullRel ι) → ℝ,
    (∃ B : ℝ, ∀ x, |η x| ≤ B) ∧ ∀ x, ξ x = η x - η (oneSidedMarkovShift (FullRel ι) x)

lemma isFullShiftCoboundary_def (ξ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    IsFullShiftCoboundary ξ = ∃ η : OneSidedMarkovSpace (FullRel ι) → ℝ,
      (∃ B : ℝ, ∀ x, |η x| ≤ B) ∧ ∀ x, ξ x = η x - η (oneSidedMarkovShift (FullRel ι) x) := rfl

@[simp, grind =] lemma isFullShiftCoboundary_iff {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} :
    IsFullShiftCoboundary ξ ↔ ∃ η : OneSidedMarkovSpace (FullRel ι) → ℝ,
      (∃ B : ℝ, ∀ x, |η x| ≤ B) ∧ ∀ x, ξ x = η x - η (oneSidedMarkovShift (FullRel ι) x) :=
  Iff.rfl

/-- Two real observables `ψ, ξ` on `OneSidedMarkovSpace (FullRel ι)` are cohomologous in the
full-shift bounded sense if `ψ - ξ` is a `Dynamics.IsFullShiftCoboundary`. -/
def IsFullShiftCohomologous (ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ) : Prop :=
  IsFullShiftCoboundary (ψ - ξ)

lemma isFullShiftCohomologous_def (ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    IsFullShiftCohomologous ψ ξ = IsFullShiftCoboundary (ψ - ξ) := rfl

@[simp, grind =] lemma isFullShiftCohomologous_iff
    {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} :
    IsFullShiftCohomologous ψ ξ ↔ IsFullShiftCoboundary (ψ - ξ) := Iff.rfl

lemma isFullShiftCoboundary_iff_isFullShiftCohomologous_zero
    (ξ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    IsFullShiftCoboundary ξ ↔ IsFullShiftCohomologous ξ 0 := by
  simp [IsFullShiftCohomologous]

theorem IsFullShiftCoboundary.zero :
    IsFullShiftCoboundary (0 : OneSidedMarkovSpace (FullRel ι) → ℝ) :=
  ⟨0, ⟨0, fun _ ↦ by simp⟩, fun _ ↦ by simp⟩

theorem IsFullShiftCoboundary.neg {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h : IsFullShiftCoboundary ξ) : IsFullShiftCoboundary (-ξ) := by
  obtain ⟨η, ⟨B, hB⟩, hη⟩ := h
  exact ⟨-η, ⟨B, fun x ↦ by simpa using hB x⟩, fun x ↦ by simp [hη x]; ring⟩

theorem IsFullShiftCoboundary.add {ξ₁ ξ₂ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h₁ : IsFullShiftCoboundary ξ₁) (h₂ : IsFullShiftCoboundary ξ₂) :
    IsFullShiftCoboundary (ξ₁ + ξ₂) := by
  obtain ⟨η₁, ⟨B₁, hB₁⟩, hη₁⟩ := h₁; obtain ⟨η₂, ⟨B₂, hB₂⟩, hη₂⟩ := h₂
  exact ⟨η₁ + η₂, ⟨B₁ + B₂, fun x ↦ (abs_add_le _ _).trans (add_le_add (hB₁ x) (hB₂ x))⟩,
    fun x ↦ by simp [hη₁ x, hη₂ x]; ring⟩

theorem IsFullShiftCoboundary.sub {ξ₁ ξ₂ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h₁ : IsFullShiftCoboundary ξ₁) (h₂ : IsFullShiftCoboundary ξ₂) :
    IsFullShiftCoboundary (ξ₁ - ξ₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsFullShiftCoboundary.smul (c : ℝ) {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h : IsFullShiftCoboundary ξ) : IsFullShiftCoboundary (c • ξ) := by
  obtain ⟨η, ⟨B, hB⟩, hη⟩ := h
  exact ⟨c • η, ⟨|c| * B, fun x ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hB x) (abs_nonneg c)⟩,
    fun x ↦ by simp [hη x, mul_sub]⟩

theorem IsFullShiftCoboundary.birkhoffSum_eq {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h : IsFullShiftCoboundary ξ) (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)) :
    ∃ η : OneSidedMarkovSpace (FullRel ι) → ℝ, (∃ B : ℝ, ∀ y, |η y| ≤ B) ∧
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n x =
        η x - η ((oneSidedMarkovShift (FullRel ι))^[n] x) := by
  obtain ⟨η, hB, hη⟩ := h
  refine ⟨η, hB, ?_⟩
  induction n generalizing x with
  | zero => simp [birkhoffSum_zero]
  | succ k ih =>
    rw [birkhoffSum_succ_apply, ih, hη ((oneSidedMarkovShift (FullRel ι))^[k] x),
      Function.iterate_succ_apply']; ring

theorem IsFullShiftCoboundary.abs_birkhoffSum_le {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h : IsFullShiftCoboundary ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)),
      |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n x| ≤ C := by
  obtain ⟨η, ⟨B, hB⟩, hη⟩ := h
  refine ⟨2 * max B 0, by positivity, fun n x ↦ ?_⟩
  have hS : birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n x =
      η x - η ((oneSidedMarkovShift (FullRel ι))^[n] x) := by
    induction n generalizing x with
    | zero => simp [birkhoffSum_zero]
    | succ k ih =>
      rw [birkhoffSum_succ_apply, ih, hη ((oneSidedMarkovShift (FullRel ι))^[k] x),
        Function.iterate_succ_apply']; ring
  rw [hS]
  exact (abs_sub _ _).trans (by
    linarith [hB x, hB ((oneSidedMarkovShift (FullRel ι))^[n] x), le_max_left B 0])

theorem IsFullShiftCoboundary.birkhoffSum_eq_zero_of_isPeriodicPt
    {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (h : IsFullShiftCoboundary ξ)
    {x : OneSidedMarkovSpace (FullRel ι)} {n : ℕ}
    (hx : Function.IsPeriodicPt (oneSidedMarkovShift (FullRel ι)) n x) :
    birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n x = 0 := by
  obtain ⟨η, -, hη⟩ := h.birkhoffSum_eq n x
  rw [hη, hx.eq, sub_self]

theorem IsFullShiftCohomologous.refl (ψ : OneSidedMarkovSpace (FullRel ι) → ℝ) :
    IsFullShiftCohomologous ψ ψ := by
  rw [isFullShiftCohomologous_iff, sub_self]; exact IsFullShiftCoboundary.zero

theorem IsFullShiftCohomologous.symm {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h : IsFullShiftCohomologous ψ ξ) : IsFullShiftCohomologous ξ ψ := by
  rw [isFullShiftCohomologous_iff, ← neg_sub]; exact IsFullShiftCoboundary.neg h

theorem IsFullShiftCohomologous.trans {ψ₁ ψ₂ ψ₃ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h₁ : IsFullShiftCohomologous ψ₁ ψ₂) (h₂ : IsFullShiftCohomologous ψ₂ ψ₃) :
    IsFullShiftCohomologous ψ₁ ψ₃ := by
  rw [isFullShiftCohomologous_iff, show ψ₁ - ψ₃ = (ψ₁ - ψ₂) + (ψ₂ - ψ₃) by ext x; simp]
  exact IsFullShiftCoboundary.add h₁ h₂

theorem equivalence_isFullShiftCohomologous :
    Equivalence (IsFullShiftCohomologous (ι := ι)) :=
  ⟨IsFullShiftCohomologous.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of `Dynamics.IsFullShiftCohomologous` on real observables of
`OneSidedMarkovSpace (FullRel ι)`. -/
def fullShiftCohomologousSetoid (ι : Type*) :
    Setoid (OneSidedMarkovSpace (FullRel ι) → ℝ) :=
  ⟨IsFullShiftCohomologous, equivalence_isFullShiftCohomologous⟩

theorem IsFullShiftCohomologous.add {ψ₁ ψ₂ ξ₁ ξ₂ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h₁ : IsFullShiftCohomologous ψ₁ ξ₁) (h₂ : IsFullShiftCohomologous ψ₂ ξ₂) :
    IsFullShiftCohomologous (ψ₁ + ψ₂) (ξ₁ + ξ₂) := by
  rw [isFullShiftCohomologous_iff, show (ψ₁ + ψ₂) - (ξ₁ + ξ₂) = (ψ₁ - ξ₁) + (ψ₂ - ξ₂) by
    ext x; simp; ring]
  exact IsFullShiftCoboundary.add h₁ h₂

theorem IsFullShiftCohomologous.sub {ψ₁ ψ₂ ξ₁ ξ₂ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h₁ : IsFullShiftCohomologous ψ₁ ξ₁) (h₂ : IsFullShiftCohomologous ψ₂ ξ₂) :
    IsFullShiftCohomologous (ψ₁ - ψ₂) (ξ₁ - ξ₂) := by
  rw [isFullShiftCohomologous_iff, show (ψ₁ - ψ₂) - (ξ₁ - ξ₂) = (ψ₁ - ξ₁) - (ψ₂ - ξ₂) by
    ext x; simp; ring]
  exact IsFullShiftCoboundary.sub h₁ h₂

theorem IsFullShiftCohomologous.smul (c : ℝ) {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h : IsFullShiftCohomologous ψ ξ) : IsFullShiftCohomologous (c • ψ) (c • ξ) := by
  rw [isFullShiftCohomologous_iff, show c • ψ - c • ξ = c • (ψ - ξ) by ext x; simp; ring]
  exact IsFullShiftCoboundary.smul c h

theorem IsFullShiftCohomologous.abs_birkhoffSum_sub_le
    {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (h : IsFullShiftCohomologous ψ ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)),
      |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ n x -
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := IsFullShiftCoboundary.abs_birkhoffSum_le h
  exact ⟨C, hC, fun n x ↦ by simpa [birkhoffSum_sub_apply] using hbd n x⟩

theorem IsFullShiftCohomologous.birkhoffSum_periodicSeq_eq
    {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (h : IsFullShiftCohomologous ψ ξ)
    {l : ℕ} (hl : 0 < l) (w : Fin l → ι) :
    birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l (periodicSeq hl w) =
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w) := by
  have h0 := IsFullShiftCoboundary.birkhoffSum_eq_zero_of_isPeriodicPt h
    (isPeriodicPt_periodicSeq hl w)
  rw [birkhoffSum_sub_apply, sub_eq_zero] at h0; exact h0

lemma exists_isFullShiftCoboundary_of_isContCoboundary [TopologicalSpace ι]
    [Finite ι] [DiscreteTopology ι] {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (h : IsContCoboundary (oneSidedMarkovShift (FullRel ι)) ξ) :
    IsFullShiftCoboundary ξ := by
  obtain ⟨η, hcont, hcob⟩ := h
  rcases isEmpty_or_nonempty (OneSidedMarkovSpace (FullRel ι)) with hemp | _
  · exact ⟨-η, ⟨0, fun x ↦ hemp.elim x⟩, fun x ↦ hemp.elim x⟩
  · obtain ⟨x₀, _, hmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.abs.continuousOn
    exact ⟨-η, ⟨|η x₀|, fun x ↦ by simpa using hmax (Set.mem_univ x)⟩, fun x ↦ by
      have hx := hcob x
      simp only [Pi.neg_apply, sub_neg_eq_add]
      linarith⟩

end PeriodicOrbitsAndCoboundaries

/-! ### 2. One-Sided Symbolic Distortion Bounds -/

section SymbolicDistortion

variable {ι : Type*}

private lemma sum_pow_shift_le_geom {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n k : ℕ) :
    ∑ j ∈ Finset.range n, ρ ^ (n + k - j) ≤ ρ ^ (k + 1) / (1 - ρ) := by
  have hrew : ∑ j ∈ Finset.range n, ρ ^ (n + k - j) =
      ρ ^ (k + 1) * ∑ i ∈ Finset.range n, ρ ^ i := by
    rw [Finset.mul_sum, show ∑ j ∈ Finset.range n, ρ ^ (n + k - j) =
        ∑ i ∈ Finset.range n, ρ ^ (k + 1 + i) from Finset.sum_nbij' (fun j ↦ n - 1 - j)
      (fun i ↦ n - 1 - i)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; congr 1; omega)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]
  rw [hrew, geom_sum_eq hρ1.ne]
  have hle : (ρ ^ n - 1) / (ρ - 1) ≤ 1 / (1 - ρ) := by
    rw [show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0.le n]) (sub_pos.mpr hρ1).le
  exact (mul_le_mul_of_nonneg_left hle (pow_nonneg hρ0.le _)).trans_eq (by ring)

/-- Sharpened Birkhoff-sum distortion bound when `x` and `y` agree on `n + k` coordinates. -/
theorem abs_birkhoffSum_sub_le_of_agrees_add {T : ι → ι → Prop} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) {n k : ℕ}
    {x y : OneSidedMarkovSpace T} (hagree : OneSidedAgreesUpTo (n + k) x y) :
    |birkhoffSum (oneSidedMarkovShift T) ψ n x - birkhoffSum (oneSidedMarkovShift T) ψ n y| ≤
      oneSidedHolderSeminorm ρ ψ * (ρ ^ (k + 1) / (1 - ρ)) := by
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦
    abs_sub_le_oneSidedHolderSeminorm_mul_pow (n := n + k - j) hψ fun i hi ↦ by
      simp only [oneSidedMarkovShift_iterate_val_apply]
      exact hagree (i + j) (by rw [Finset.mem_range] at hj; omega)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pow_shift_le_geom hρ0 hρ1 n k)
    (oneSidedHolderSeminorm_nonneg hρ0 ψ)

/-- Birkhoff-sum distortion bound for `OneSidedAgreesUpTo n x y`. -/
theorem abs_birkhoffSum_sub_le_of_agrees {T : ι → ι → Prop} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) {n : ℕ}
    {x y : OneSidedMarkovSpace T} (hagree : OneSidedAgreesUpTo n x y) :
    |birkhoffSum (oneSidedMarkovShift T) ψ n x - birkhoffSum (oneSidedMarkovShift T) ψ n y| ≤
      oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ)) := by
  simpa using abs_birkhoffSum_sub_le_of_agrees_add hρ0 hρ1 hψ (k := 0) (by simpa using hagree)

end SymbolicDistortion

/-! ### 3. One-Sided Full-Shift Livšic Theorem -/

section FullShiftLivsicTheorem

variable {ι : Type*}

/-- Every finite-alphabet one-sided full shift admits a point whose forward orbit meets every
finite prefix cylinder (hence is dense in the discrete product topology). -/
theorem exists_dense_forwardOrbit_oneSidedMarkovSpace [Finite ι] [Nonempty ι] :
    ∃ x₀ : OneSidedMarkovSpace (FullRel ι), ∀ (m : ℕ) (w : Fin m → ι),
      ∃ n : ℕ, (oneSidedMarkovShift (FullRel ι))^[n] x₀ ∈ oneSidedCylinder (FullRel ι) w := by
  classical
  let W : Type _ := Σ m : ℕ, Fin m → ι
  have : Nonempty W := ⟨⟨0, Fin.elim0⟩⟩
  have : Countable W := inferInstance
  obtain ⟨e, he⟩ := exists_surjective_nat W
  let len : ℕ → ℕ := fun k ↦ (e k).1
  let start : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, (len i + 1)
  have hstart_succ (k : ℕ) : start (k + 1) = start k + (len k + 1) := by
    simp [start, Finset.sum_range_succ]
  have hstart_mono : Monotone start := monotone_nat_of_le_succ fun k ↦ by
    rw [hstart_succ]; omega
  have hstart_zero : start 0 = 0 := by simp [start]
  have hslot : ∀ t : ℕ, ∃ k : ℕ, start k ≤ t ∧ t < start (k + 1) := fun t ↦ by
    induction t with
    | zero => exact ⟨0, by simp [hstart_zero, hstart_succ]⟩
    | succ t ih =>
      obtain ⟨k, _, hk2⟩ := ih
      by_cases hlt : t + 1 < start (k + 1)
      · exact ⟨k, by omega, hlt⟩
      · exact ⟨k + 1, by omega, by rw [hstart_succ (k + 1)]; omega⟩
  let a₀ : ι := Classical.arbitrary ι
  let x₀ : OneSidedMarkovSpace (FullRel ι) := ⟨fun t ↦ by
    let k := Nat.find (show ∃ k : ℕ, t < start (k + 1) from
      let ⟨k, _, hk⟩ := hslot t; ⟨k, hk⟩)
    exact if h : t - start k < len k then (e k).2 ⟨t - start k, h⟩ else a₀, fun _ ↦ trivial⟩
  have hx₀_block (k : ℕ) (j : Fin (len k)) : x₀.1 (start k + j.1) = (e k).2 j := by
    have hk_eq : Nat.find (show ∃ m : ℕ, start k + j.1 < start (m + 1) from
        ⟨k, by rw [hstart_succ]; omega⟩) = k := by
      refine le_antisymm (Nat.find_min' _ (by rw [hstart_succ]; omega)) ?_
      by_contra hlt
      have hex : ∃ m : ℕ, start k + j.1 < start (m + 1) := ⟨k, by rw [hstart_succ]; omega⟩
      have hk1 : Nat.find hex + 1 ≤ k := Nat.lt_of_not_ge hlt
      have hspec : start k + j.1 < start (Nat.find hex + 1) := Nat.find_spec hex
      have hle : start (Nat.find hex + 1) ≤ start k := hstart_mono hk1
      omega
    dsimp only [x₀]
    rw [hk_eq, dite_eq_left (show start k + j.1 - start k < len k by omega)]
    exact congrArg (e k).2 (Fin.ext (by simp))
  refine ⟨x₀, fun m w ↦ ?_⟩
  obtain ⟨k, hk⟩ := he ⟨m, w⟩
  refine ⟨start k, fun j ↦ ?_⟩
  rw [oneSidedMarkovShift_iterate_val_apply, add_comm j.1 (start k)]
  have hm_eq : len k = m := congrArg Sigma.fst hk
  rw [hx₀_block k ⟨j.1, hm_eq ▸ j.2⟩]
  have hcast : ∀ {a b : ℕ} (ha : a = b) (u : Fin a → ι) (v : Fin b → ι)
      (huv : (⟨a, u⟩ : W) = ⟨b, v⟩) (i : Fin b), u ⟨i.1, ha ▸ i.2⟩ = v i := by
    rintro a _ rfl u v huv i; cases huv; rfl
  exact hcast hm_eq (e k).2 w hk j

/-- Basepoint-normalized Livšic transfer function constructed from a transitive point `x₀`
by cylinder approximation limits of `-S_m(ξ)(x₀)`. -/
noncomputable def fullShiftLivsicTransfer (ξ : OneSidedMarkovSpace (FullRel ι) → ℝ)
    (x₀ x : OneSidedMarkovSpace (FullRel ι)) : ℝ := by
  classical
  exact limUnder atTop fun j : ℕ ↦
    if h : ∃ n : ℕ, (oneSidedMarkovShift (FullRel ι))^[n] x₀ ∈
        oneSidedCylinder (FullRel ι) (fun i : Fin j ↦ x.1 i.1) then
      -birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ (Nat.find h) x₀
    else 0

lemma fullShiftLivsicTransfer_def (ξ : OneSidedMarkovSpace (FullRel ι) → ℝ)
    (x₀ x : OneSidedMarkovSpace (FullRel ι)) :
    fullShiftLivsicTransfer ξ x₀ x = (by
      classical
      exact limUnder atTop fun j : ℕ ↦
        if h : ∃ n : ℕ, (oneSidedMarkovShift (FullRel ι))^[n] x₀ ∈
            oneSidedCylinder (FullRel ι) (fun i : Fin j ↦ x.1 i.1) then
          -birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ (Nat.find h) x₀
        else 0) := rfl

private lemma fullShift_periodic_closing_bound {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hξ : IsOneSidedHolder ρ ξ)
    (hper : ∀ {l : ℕ} (hl : 0 < l) (w : Fin l → ι),
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w) = 0)
    {x₀ : OneSidedMarkovSpace (FullRel ι)} {n₁ n₂ j : ℕ} (hn : n₁ ≤ n₂)
    (hagr : OneSidedAgreesUpTo j ((oneSidedMarkovShift (FullRel ι))^[n₁] x₀)
      ((oneSidedMarkovShift (FullRel ι))^[n₂] x₀)) :
    |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₂ x₀ -
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₁ x₀| ≤
      oneSidedHolderSeminorm ρ ξ * (ρ / (1 - ρ)) * ρ ^ j := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp only [sub_self, abs_zero]
    positivity [oneSidedHolderSeminorm_nonneg hρ0 ξ]
  · set m := n₂ - n₁
    have hm_pos : 0 < m := Nat.sub_pos_of_lt hlt
    have hn₂ : n₂ = n₁ + m := (Nat.add_sub_cancel' hn).symm
    rw [hn₂, birkhoffSum_add_right_apply, add_sub_cancel_left]
    let w : Fin m → ι := fun i ↦ x₀.1 (n₁ + i.1)
    let p := periodicSeq hm_pos w
    have hp_zero : birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ m p = 0 := hper hm_pos w
    have hagr_mp : OneSidedAgreesUpTo (m + j) ((oneSidedMarkovShift (FullRel ι))^[n₁] x₀) p := by
      intro k hk
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hkm : k < m
        · rw [oneSidedMarkovShift_iterate_val_apply, periodicSeq_val_apply]
          simp only [w, Nat.mod_eq_of_lt hkm, add_comm k n₁]
        · have hkj : k - m < j := by omega
          have h1 : x₀.1 ((k - m) + n₁) = x₀.1 (k + n₁) := by
            have ha := hagr (k - m) hkj
            rwa [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply,
              show k - m + n₂ = k + n₁ by omega] at ha
          have h2 : x₀.1 ((k - m) + n₁) = p.1 (k - m) := by
            simpa [oneSidedMarkovShift_iterate_val_apply] using ih (k - m) (by omega) (by omega)
          have h3 : p.1 (k - m) = p.1 k := by
            simp only [p, periodicSeq_val_apply]
            have hmod : (k - m) % m = k % m := by
              conv_rhs => rw [show k = (k - m) + m by omega]
              rw [Nat.add_mod_right]
            simp [hmod]
          rw [oneSidedMarkovShift_iterate_val_apply]
          exact h1.symm.trans (h2.trans h3)
    have hdist := abs_birkhoffSum_sub_le_of_agrees_add hρ0 hρ1 hξ hagr_mp
    rw [hp_zero, sub_zero] at hdist
    calc |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ m
            ((oneSidedMarkovShift (FullRel ι))^[n₁] x₀)|
        ≤ oneSidedHolderSeminorm ρ ξ * (ρ ^ (j + 1) / (1 - ρ)) := hdist
      _ = oneSidedHolderSeminorm ρ ξ * (ρ / (1 - ρ)) * ρ ^ j := by rw [pow_succ']; ring

private lemma fullShift_periodic_closing_symm {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hξ : IsOneSidedHolder ρ ξ)
    (hper : ∀ {l : ℕ} (hl : 0 < l) (w : Fin l → ι),
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w) = 0)
    {x₀ : OneSidedMarkovSpace (FullRel ι)} {n₁ n₂ j : ℕ}
    (hagr : OneSidedAgreesUpTo j ((oneSidedMarkovShift (FullRel ι))^[n₁] x₀)
      ((oneSidedMarkovShift (FullRel ι))^[n₂] x₀)) :
    |(-birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₁ x₀) -
        (-birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₂ x₀)| ≤
      oneSidedHolderSeminorm ρ ξ * (ρ / (1 - ρ)) * ρ ^ j := by
  rcases le_total n₁ n₂ with hn | hn
  · rw [show (-birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₁ x₀) -
        (-birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₂ x₀) =
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₂ x₀ -
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₁ x₀ by ring]
    exact fullShift_periodic_closing_bound hρ0 hρ1 hξ hper hn hagr
  · rw [show (-birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₁ x₀) -
        (-birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₂ x₀) =
        -(birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₁ x₀ -
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n₂ x₀) by ring, abs_neg]
    exact fullShift_periodic_closing_bound hρ0 hρ1 hξ hper hn fun k hk ↦ (hagr k hk).symm

private lemma fullShiftLivsicTransfer_props {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hξ : IsOneSidedHolder ρ ξ)
    (hper : ∀ {l : ℕ} (hl : 0 < l) (w : Fin l → ι),
      birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w) = 0)
    {x₀ : OneSidedMarkovSpace (FullRel ι)}
    (hdense : ∀ (m : ℕ) (w : Fin m → ι),
      ∃ n : ℕ, (oneSidedMarkovShift (FullRel ι))^[n] x₀ ∈ oneSidedCylinder (FullRel ι) w) :
    IsOneSidedHolder ρ (fullShiftLivsicTransfer ξ x₀) ∧
      oneSidedHolderSeminorm ρ (fullShiftLivsicTransfer ξ x₀) ≤
        oneSidedHolderSeminorm ρ ξ * (ρ / (1 - ρ)) ∧
      fullShiftLivsicTransfer ξ x₀ x₀ = 0 ∧
      ∀ x : OneSidedMarkovSpace (FullRel ι),
        ξ x = fullShiftLivsicTransfer ξ x₀ x -
          fullShiftLivsicTransfer ξ x₀ (oneSidedMarkovShift (FullRel ι) x) := by
  classical
  set σ := oneSidedMarkovShift (FullRel ι)
  set C := oneSidedHolderSeminorm ρ ξ * (ρ / (1 - ρ))
  have hC0 : 0 ≤ C := mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 ξ)
    (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
  let seq : OneSidedMarkovSpace (FullRel ι) → ℕ → ℝ := fun x j ↦
    if h : ∃ n : ℕ, σ^[n] x₀ ∈ oneSidedCylinder (FullRel ι) (fun i : Fin j ↦ x.1 i.1) then
      -birkhoffSum σ ξ (Nat.find h) x₀
    else 0
  let idx : OneSidedMarkovSpace (FullRel ι) → ℕ → ℕ := fun x j ↦
    Nat.find (hdense j (fun i : Fin j ↦ x.1 i.1))
  have hseq_eq (x : OneSidedMarkovSpace (FullRel ι)) (j : ℕ) :
      seq x j = -birkhoffSum σ ξ (idx x j) x₀ := by
    dsimp only [seq, idx]; rw [dite_eq_left (hdense j (fun i : Fin j ↦ x.1 i.1))]
  have hidx_agr (x : OneSidedMarkovSpace (FullRel ι)) (j : ℕ) :
      OneSidedAgreesUpTo j (σ^[idx x j] x₀) x := fun k hk ↦
    (Nat.find_spec (hdense j (fun i : Fin j ↦ x.1 i.1))) ⟨k, hk⟩
  have hseq_tendsto (x : OneSidedMarkovSpace (FullRel ι)) :
      Tendsto (seq x) atTop (𝓝 (fullShiftLivsicTransfer ξ x₀ x)) := by
    have hcauchy : CauchySeq (seq x) := by
      refine cauchySeq_of_le_geometric ρ C hρ1 fun j ↦ ?_
      rw [Real.dist_eq, hseq_eq x j, hseq_eq x (j + 1)]
      refine fullShift_periodic_closing_symm hρ0 hρ1 hξ hper fun k hk ↦ ?_
      exact (hidx_agr x j k hk).trans (hidx_agr x (j + 1) k (Nat.lt_succ_of_lt hk)).symm
    simpa only [fullShiftLivsicTransfer, seq] using hcauchy.tendsto_limUnder
  have hdiff_le {k : ℕ} {x y : OneSidedMarkovSpace (FullRel ι)}
      (hxy : OneSidedAgreesUpTo k x y) :
      |fullShiftLivsicTransfer ξ x₀ x - fullShiftLivsicTransfer ξ x₀ y| ≤ C * ρ ^ k := by
    have ht : Tendsto (fun j ↦ |seq x (j + k) - seq y (j + k)|) atTop
        (𝓝 |fullShiftLivsicTransfer ξ x₀ x - fullShiftLivsicTransfer ξ x₀ y|) :=
      ((hseq_tendsto x).comp (tendsto_add_atTop_nat k)).sub
        ((hseq_tendsto y).comp (tendsto_add_atTop_nat k)) |>.abs
    refine le_of_tendsto ht (Eventually.of_forall fun j ↦ ?_)
    rw [hseq_eq x (j + k), hseq_eq y (j + k)]
    refine fullShift_periodic_closing_symm hρ0 hρ1 hξ hper fun i hi ↦ ?_
    exact (hidx_agr x (j + k) i (by omega)).trans
      ((hxy i hi).trans (hidx_agr y (j + k) i (by omega)).symm)
  have hx₀_zero : fullShiftLivsicTransfer ξ x₀ x₀ = 0 := by
    have hx₀_tend : Tendsto (fun j ↦ |seq x₀ j|) atTop (𝓝 |fullShiftLivsicTransfer ξ x₀ x₀|) :=
      (hseq_tendsto x₀).abs
    have hbound : ∀ j : ℕ, |seq x₀ j| ≤ C * ρ ^ j := fun j ↦ by
      rw [hseq_eq x₀ j, ← sub_zero (-birkhoffSum σ ξ (idx x₀ j) x₀),
        show (0 : ℝ) = -birkhoffSum σ ξ 0 x₀ by simp [birkhoffSum_zero]]
      exact fullShift_periodic_closing_symm hρ0 hρ1 hξ hper fun i hi ↦
        (hidx_agr x₀ j i hi).trans (by simp)
    have ht0 : Tendsto (fun j : ℕ ↦ C * ρ ^ j) atTop (𝓝 0) := by
      simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    exact abs_nonpos_iff.mp (le_of_tendsto_of_tendsto' hx₀_tend ht0 hbound)
  have hsup_le : ∀ x : OneSidedMarkovSpace (FullRel ι),
      |fullShiftLivsicTransfer ξ x₀ x| ≤ C := fun x ↦ by
    have h0 := hdiff_le (k := 0) (x := x) (y := x₀) fun _ hk ↦ absurd hk (Nat.not_lt_zero _)
    simpa [hx₀_zero] using h0
  obtain ⟨hhol, _, hsemi, _⟩ := isOneSidedHolder_of_bounds hρ0 hC0 hC0 hsup_le fun k x y hxy ↦
    hdiff_le hxy
  refine ⟨hhol, hsemi, hx₀_zero, fun x ↦ ?_⟩
  have hshift_tend : Tendsto (fun j ↦ seq x (j + 1) - seq (σ x) j) atTop
      (𝓝 (fullShiftLivsicTransfer ξ x₀ x - fullShiftLivsicTransfer ξ x₀ (σ x))) :=
    ((hseq_tendsto x).comp (tendsto_add_atTop_nat 1)).sub (hseq_tendsto (σ x))
  have hξ_tend : Tendsto (fun j : ℕ ↦ ξ (σ^[idx x (j + 1)] x₀)) atTop (𝓝 (ξ x)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have ht0 : Tendsto (fun j : ℕ ↦ oneSidedHolderSeminorm ρ ξ * ρ ^ (j + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat 1))
    filter_upwards [ht0.eventually (gt_mem_nhds hε)] with j hj
    rw [Real.dist_eq]
    exact (abs_sub_le_oneSidedHolderSeminorm_mul_pow hξ fun i hi ↦
      hidx_agr x (j + 1) i hi).trans_lt hj
  have hdiff_tend : Tendsto (fun j : ℕ ↦
      (seq x (j + 1) - seq (σ x) j) - ξ (σ^[idx x (j + 1)] x₀)) atTop (𝓝 0) := by
    have hbound : ∀ j : ℕ,
        |(seq x (j + 1) - seq (σ x) j) - ξ (σ^[idx x (j + 1)] x₀)| ≤ C * ρ ^ j := fun j ↦ by
      rw [hseq_eq x (j + 1), hseq_eq (σ x) j,
        show (-birkhoffSum σ ξ (idx x (j + 1)) x₀ - (-birkhoffSum σ ξ (idx (σ x) j) x₀)) -
            ξ (σ^[idx x (j + 1)] x₀) =
          (-birkhoffSum σ ξ (idx x (j + 1) + 1) x₀) -
            (-birkhoffSum σ ξ (idx (σ x) j) x₀) by rw [birkhoffSum_succ_apply]; ring]
      refine fullShift_periodic_closing_symm hρ0 hρ1 hξ hper fun i hi ↦ ?_
      rw [oneSidedMarkovShift_iterate_val_apply,
        show i + (idx x (j + 1) + 1) = (i + 1) + idx x (j + 1) by omega]
      have h1 : x₀.1 ((i + 1) + idx x (j + 1)) = x.1 (i + 1) := by
        have ha := hidx_agr x (j + 1) (i + 1) (by omega)
        rwa [oneSidedMarkovShift_iterate_val_apply] at ha
      have h2 : (σ^[idx (σ x) j] x₀).1 i = x.1 (i + 1) := hidx_agr (σ x) j i hi
      exact h1.trans h2.symm
    have ht0 : Tendsto (fun j : ℕ ↦ C * ρ ^ j) atTop (𝓝 0) := by
      simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ (Real.norm_eq_abs _).trans_le (hbound j)) ht0
  have hlim_sub : Tendsto (fun j ↦ (seq x (j + 1) - seq (σ x) j) -
      ((seq x (j + 1) - seq (σ x) j) - ξ (σ^[idx x (j + 1)] x₀))) atTop
      (𝓝 ((fullShiftLivsicTransfer ξ x₀ x - fullShiftLivsicTransfer ξ x₀ (σ x)) - 0)) :=
    hshift_tend.sub hdiff_tend
  have hlim_eq : Tendsto (fun j ↦ ξ (σ^[idx x (j + 1)] x₀)) atTop
      (𝓝 (fullShiftLivsicTransfer ξ x₀ x - fullShiftLivsicTransfer ξ x₀ (σ x))) := by
    simpa using hlim_sub
  exact tendsto_nhds_unique hξ_tend hlim_eq

/-- **Uniqueness of Hölder Livšic transfer functions up to an additive constant** on a finite
one-sided full shift. -/
theorem exists_const_add_of_isOneSidedHolder_coboundary [Finite ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ξ η₁ η₂ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hη₁ : IsOneSidedHolder ρ η₁) (hη₂ : IsOneSidedHolder ρ η₂)
    (hcob₁ : ∀ x, ξ x = η₁ x - η₁ (oneSidedMarkovShift (FullRel ι) x))
    (hcob₂ : ∀ x, ξ x = η₂ x - η₂ (oneSidedMarkovShift (FullRel ι) x)) :
    ∃ c : ℝ, ∀ x, η₁ x = η₂ x + c := by
  obtain ⟨x₀, hdense⟩ := exists_dense_forwardOrbit_oneSidedMarkovSpace (ι := ι)
  set σ := oneSidedMarkovShift (FullRel ι)
  let δ := η₁ - η₂
  have hδ : IsOneSidedHolder ρ δ := hη₁.sub hη₂
  have hδ_inv : ∀ x, δ (σ x) = δ x := fun x ↦ by dsimp [δ]; linarith [hcob₁ x, hcob₂ x]
  have hδ_iter : ∀ n : ℕ, δ (σ^[n] x₀) = δ x₀ := fun n ↦ by
    induction n with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply', hδ_inv, ih]
  refine ⟨δ x₀, fun x ↦ ?_⟩
  have hδ_eq : δ x = δ x₀ := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    have ht0 : Tendsto (fun j : ℕ ↦ oneSidedHolderSeminorm ρ δ * ρ ^ j) atTop (𝓝 0) := by
      simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    obtain ⟨j, hj⟩ := (ht0.eventually (gt_mem_nhds hε)).exists
    obtain ⟨n, hn⟩ := hdense j (fun i : Fin j ↦ x.1 i.1)
    have hagr : OneSidedAgreesUpTo j x (σ^[n] x₀) := fun i hi ↦ (hn ⟨i, hi⟩).symm
    have hd := abs_sub_le_oneSidedHolderSeminorm_mul_pow hδ hagr
    rw [hδ_iter n] at hd
    exact (Real.dist_eq _ _).symm ▸ hd.trans hj.le
  change η₁ x - η₂ x = δ x₀ at hδ_eq; linarith

/-- **One-Sided Full-Shift Livšic Theorem (`List.TFAE` form)**: for a `ρ`-Hölder observable `ξ`
(`0 < ρ < 1`) on `OneSidedMarkovSpace (FullRel ι)` over a finite nonempty alphabet, bounded
coboundary, `ρ`-Hölder coboundary, continuous coboundary (for discrete `ι`), vanishing of all
periodic-word Birkhoff sums, and uniform boundedness of all Birkhoff sums are all equivalent. -/
theorem isFullShiftCoboundary_tfae [Finite ι] [Nonempty ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hξ : IsOneSidedHolder ρ ξ) :
    [IsFullShiftCoboundary ξ,
      ∃ η : OneSidedMarkovSpace (FullRel ι) → ℝ,
        IsOneSidedHolder ρ η ∧ ∀ x, ξ x = η x - η (oneSidedMarkovShift (FullRel ι) x),
      IsContCoboundary (oneSidedMarkovShift (FullRel ι)) ξ,
      ∀ {l : ℕ} (hl : 0 < l) (w : Fin l → ι),
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w) = 0,
      ∃ C : ℝ, ∀ (n : ℕ) (x : OneSidedMarkovSpace (FullRel ι)),
        |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ n x| ≤ C].TFAE := by
  tfae_have 2 → 1 := by
    rintro ⟨η, hη, hcob⟩
    exact ⟨η, ⟨oneSidedSupNorm η, abs_apply_le_oneSidedSupNorm hη⟩, hcob⟩
  tfae_have 2 → 3 := by
    rintro ⟨η, hη, hcob⟩
    exact ⟨-η, (hη.continuous hρ1).neg, fun x ↦ by simp only [Pi.neg_apply, hcob x]; ring⟩
  tfae_have 3 → 1 := fun h ↦ exists_isFullShiftCoboundary_of_isContCoboundary h
  tfae_have 1 → 5 := fun h ↦ let ⟨C, _, hbd⟩ := h.abs_birkhoffSum_le; ⟨C, hbd⟩
  tfae_have 5 → 4 := by
    rintro ⟨C, hC⟩ l hl w; by_contra hne
    have hpos : 0 < |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w)| :=
      abs_pos.mpr hne
    obtain ⟨q, hq⟩ := exists_nat_gt
      (C / |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w)|)
    have hmul := hC (q * l) (periodicSeq hl w)
    rw [birkhoffSum_mul_of_isPeriodicPt ξ (isPeriodicPt_periodicSeq hl w) q, nsmul_eq_mul,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg q)] at hmul
    have hgt :
        C < (q : ℝ) * |birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w)| :=
      (div_lt_iff₀ hpos).mp hq
    linarith
  tfae_have 4 → 2 := by
    intro hper
    obtain ⟨x₀, hdense⟩ := exists_dense_forwardOrbit_oneSidedMarkovSpace (ι := ι)
    obtain ⟨hhol, _, _, hcob⟩ := fullShiftLivsicTransfer_props hρ0 hρ1 hξ hper hdense
    exact ⟨fullShiftLivsicTransfer ξ x₀, hhol, hcob⟩
  tfae_finish

/-- Equivalence between `IsFullShiftCoboundary ξ` and existence of a `ρ`-Hölder transfer function
(without requiring topological instances on `ι`). -/
theorem isFullShiftCoboundary_iff_exists_isOneSidedHolder [Finite ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hξ : IsOneSidedHolder ρ ξ) :
    IsFullShiftCoboundary ξ ↔
      ∃ η : OneSidedMarkovSpace (FullRel ι) → ℝ,
        IsOneSidedHolder ρ η ∧ ∀ x, ξ x = η x - η (oneSidedMarkovShift (FullRel ι) x) := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact (isFullShiftCoboundary_tfae hρ0 hρ1 hξ).out 1 2

/-- Periodic-orbit characterization of `IsFullShiftCoboundary ξ` for `ρ`-Hölder `ξ`. -/
theorem isFullShiftCoboundary_iff_forall_periodicSeq [Finite ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hξ : IsOneSidedHolder ρ ξ) :
    IsFullShiftCoboundary ξ ↔
      ∀ {l : ℕ} (hl : 0 < l) (w : Fin l → ι),
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w) = 0 := by
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact (isFullShiftCoboundary_tfae hρ0 hρ1 hξ).out 1 4

/-- Equivalence between `IsFullShiftCoboundary ξ` and `IsContCoboundary` over discrete finite
alphabets. -/
theorem isFullShiftCoboundary_iff_isContCoboundary [Finite ι] [Nonempty ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hξ : IsOneSidedHolder ρ ξ) :
    IsFullShiftCoboundary ξ ↔ IsContCoboundary (oneSidedMarkovShift (FullRel ι)) ξ :=
  (isFullShiftCoboundary_tfae hρ0 hρ1 hξ).out 1 3

/-- Equivalence between `IsFullShiftCohomologous ψ ξ` and existence of a `ρ`-Hölder transfer
function `η` with `ψ - ξ = η - η ∘ σ`. -/
theorem isFullShiftCohomologous_iff_exists_isOneSidedHolder [Finite ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hξ : IsOneSidedHolder ρ ξ) :
    IsFullShiftCohomologous ψ ξ ↔
      ∃ η : OneSidedMarkovSpace (FullRel ι) → ℝ,
        IsOneSidedHolder ρ η ∧ ∀ x, ψ x - ξ x = η x - η (oneSidedMarkovShift (FullRel ι) x) := by
  simpa [IsFullShiftCohomologous] using
    isFullShiftCoboundary_iff_exists_isOneSidedHolder hρ0 hρ1 (hψ.sub hξ)

/-- Periodic-orbit characterization of `IsFullShiftCohomologous ψ ξ` for `ρ`-Hölder `ψ, ξ`. -/
theorem isFullShiftCohomologous_iff_forall_periodicSeq [Finite ι] [Nonempty ι] {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hξ : IsOneSidedHolder ρ ξ) :
    IsFullShiftCohomologous ψ ξ ↔
      ∀ {l : ℕ} (hl : 0 < l) (w : Fin l → ι),
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) ψ l (periodicSeq hl w) =
          birkhoffSum (oneSidedMarkovShift (FullRel ι)) ξ l (periodicSeq hl w) := by
  rw [isFullShiftCohomologous_iff, isFullShiftCoboundary_iff_forall_periodicSeq hρ0 hρ1 (hψ.sub hξ)]
  refine forall₃_congr fun l hl w ↦ ?_
  rw [birkhoffSum_sub_apply, sub_eq_zero]

/-- Equivalence between `IsFullShiftCohomologous ψ ξ` and `IsContCohomologous` over discrete
finite alphabets. -/
theorem isFullShiftCohomologous_iff_isContCohomologous [Finite ι] [Nonempty ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hξ : IsOneSidedHolder ρ ξ) :
    IsFullShiftCohomologous ψ ξ ↔ IsContCohomologous (oneSidedMarkovShift (FullRel ι)) ψ ξ :=
  isFullShiftCoboundary_iff_isContCoboundary hρ0 hρ1 (hψ.sub hξ)

end FullShiftLivsicTheorem

/-! ### 4. Cohomology Invariance of Topological Pressure and Gibbs Equilibrium Measures -/

section CohomologyInvariance

variable {ι : Type*}

/-- Cohomologous bounded potentials on a nonempty finite full shift have equal symbolic
topological pressure. -/
theorem sftTopologicalPressure_eq_of_isFullShiftCohomologous [Fintype ι] [Nonempty ι]
    {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} {B : ℝ} (hB : ∀ x, |ξ x| ≤ B)
    (hcoh : IsFullShiftCohomologous ψ ξ) :
    sftTopologicalPressure (FullRel ι) ψ = sftTopologicalPressure (FullRel ι) ξ := by
  have : Nonempty (OneSidedMarkovSpace (FullRel ι)) := ⟨constOneSidedFull (Classical.arbitrary ι)⟩
  obtain ⟨η, ⟨Bη, hBη⟩, hη⟩ := hcoh
  have hψ_eq : ψ = fun y ↦ ξ y + η y - η (oneSidedMarkovShift (FullRel ι) y) := funext fun y ↦ by
    have hy : ψ y - ξ y = η y - η (oneSidedMarkovShift (FullRel ι) y) := hη y
    linarith
  rw [hψ_eq]
  exact sftTopologicalPressure_add_coboundary hB hBη

/-- Cohomologous `ρ`-Hölder potentials on a finite nonempty full shift have equal symbolic
topological pressure. -/
theorem sftTopologicalPressure_eq_of_isFullShiftCohomologous_of_isOneSidedHolder
    [Fintype ι] [Nonempty ι] {ρ : ℝ} {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    (hξ : IsOneSidedHolder ρ ξ) (hcoh : IsFullShiftCohomologous ψ ξ) :
    sftTopologicalPressure (FullRel ι) ψ = sftTopologicalPressure (FullRel ι) ξ :=
  sftTopologicalPressure_eq_of_isFullShiftCohomologous (abs_apply_le_oneSidedSupNorm hξ) hcoh

/-- Cohomology invariance of the Bowen–Gibbs measure property `IsOneSidedGibbsMeasure`. -/
theorem isOneSidedGibbsMeasure_iff_of_isFullShiftCohomologous [MeasurableSpace ι]
    {ψ ξ : OneSidedMarkovSpace (FullRel ι) → ℝ} (hcoh : IsFullShiftCohomologous ψ ξ)
    (P : ℝ) (μ : Measure (OneSidedMarkovSpace (FullRel ι))) :
    IsOneSidedGibbsMeasure (FullRel ι) ψ P μ ↔ IsOneSidedGibbsMeasure (FullRel ι) ξ P μ := by
  obtain ⟨C, _, hC⟩ := hcoh.abs_birkhoffSum_sub_le
  have hstep : ∀ {φ₁ φ₂ : OneSidedMarkovSpace (FullRel ι) → ℝ},
      (∀ n x, |birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ₁ n x -
        birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ₂ n x| ≤ C) →
      IsOneSidedGibbsMeasure (FullRel ι) φ₁ P μ → IsOneSidedGibbsMeasure (FullRel ι) φ₂ P μ := by
    intro φ₁ φ₂ hdiff ⟨hprob, hmp, c₁, hc₁, c₂, hc₂, hb⟩
    refine ⟨hprob, hmp, c₁ * Real.exp (-C), mul_pos hc₁ (Real.exp_pos _),
      c₂ * Real.exp C, mul_pos hc₂ (Real.exp_pos _), fun n hn x ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hb n hn x
    have hbd := abs_le.mp (hdiff n x)
    set E₁ := Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ₁ n x)
    set E₂ := Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ₂ n x)
    have hE₂ : 0 < E₂ := Real.exp_pos _
    have hrat₁ : E₁ ≤ Real.exp C * E₂ := by
      rw [show Real.exp C * E₂ = Real.exp (-P * (n : ℝ) +
          (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ₂ n x + C)) by
        dsimp [E₂]; rw [← Real.exp_add]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by linarith [hbd.2])
    have hrat₂ : Real.exp (-C) * E₂ ≤ E₁ := by
      rw [show Real.exp (-C) * E₂ = Real.exp (-P * (n : ℝ) +
          (birkhoffSum (oneSidedMarkovShift (FullRel ι)) φ₂ n x - C)) by
        dsimp [E₂]; rw [← Real.exp_add]; congr 1; ring]
      exact Real.exp_le_exp.mpr (by linarith [hbd.1])
    set r := μ.real (oneSidedCylinder (FullRel ι) (fun j : Fin n ↦ x.1 j.1))
    rw [div_le_iff₀ (Real.exp_pos _)] at hhi
    rw [le_div_iff₀ (Real.exp_pos _)] at hlo
    refine ⟨(le_div_iff₀ hE₂).mpr ?_, (div_le_iff₀ hE₂).mpr ?_⟩
    · calc c₁ * Real.exp (-C) * E₂ = c₁ * (Real.exp (-C) * E₂) := by ring
        _ ≤ c₁ * E₁ := mul_le_mul_of_nonneg_left hrat₂ hc₁.le
        _ ≤ r := hlo
    · calc r ≤ c₂ * E₁ := hhi
        _ ≤ c₂ * (Real.exp C * E₂) := mul_le_mul_of_nonneg_left hrat₁ hc₂.le
        _ = c₂ * Real.exp C * E₂ := by ring
  refine ⟨hstep hC, hstep fun n x ↦ by rw [abs_sub_comm]; exact hC n x⟩

/-- Cohomologous `ρ`-Hölder potentials on a finite nonempty full shift admit identical unique
Gibbs equilibrium measures and equal topological pressures. -/
theorem eq_measure_and_pressure_eq_of_isFullShiftCohomologous [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {ρ lam₁ lam₂ : ℝ} {ψ ξ h₁ h₂ : OneSidedMarkovSpace (FullRel ι) → ℝ}
    {m₁ ν₁ m₂ ν₂ : Measure (OneSidedMarkovSpace (FullRel ι))}
    {νHat₁ νHat₂ : Measure (TwoSidedMarkovSpace (FullRel ι))}
    (H₁ : IsRuelleGibbsEquilibrium (FullRel ι) ρ ψ lam₁ h₁ m₁ ν₁ νHat₁)
    (H₂ : IsRuelleGibbsEquilibrium (FullRel ι) ρ ξ lam₂ h₂ m₂ ν₂ νHat₂)
    (hcoh : IsFullShiftCohomologous ψ ξ) :
    ν₁ = ν₂ ∧ lam₁ = lam₂ ∧
      sftTopologicalPressure (FullRel ι) ψ = sftTopologicalPressure (FullRel ι) ξ := by
  classical
  have hprim := isPrimitive_transitionMatrix_fullRel (A := ι)
  have hν₁_gibbs : IsOneSidedGibbsMeasure (FullRel ι) ξ (Real.log lam₁) ν₁ :=
    (isOneSidedGibbsMeasure_iff_of_isFullShiftCohomologous hcoh (Real.log lam₁) ν₁).mp
      (H₁.isOneSidedGibbsMeasure_nu hprim)
  obtain ⟨hlog, _, hμ⟩ := H₂.eq_and_pressure_eq_of_isOneSidedGibbsMeasure hprim hν₁_gibbs
  exact ⟨hμ, Real.log_injOn_pos H₁.eigval_pos H₂.eigval_pos hlog,
    sftTopologicalPressure_eq_of_isFullShiftCohomologous_of_isOneSidedHolder
      H₂.isOneSidedHolder_potential hcoh⟩

end CohomologyInvariance

end Dynamics
