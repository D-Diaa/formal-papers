module

public import PaperLib.Probability.FiltrationEnlargement.Decoupling
public import PaperLib.Probability.Martingale.AccessibleCompensator
public import PaperLib.Probability.Martingale.StableSubspace
public import PaperLib.Probability.StochasticProcess.AccessibleStopping
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Yoeurp Three-Way Martingale Decomposition, Atom Singularity Criterion, and Rank Obstructions

Yoeurp's three-way orthogonal martingale decomposition (`IsYoeurpDecomp`) into continuous,
accessible-jump, and totally-inaccessible-jump parts with uniqueness and independent-join
pure-jump covariation reduction, the deterministic-atom Fubini equivalence between vanishing
pure-jump covariation and mutual singularity of purely atomic predictable variations, Gram-matrix
rank obstructions for finite martingale representation bases, and `[Nontrivial]` `Bool`, `ℝ`, and
`(Fin 2 → Bool)` witnesses.

## Main declarations

* `MeasureTheory.IsAccessibleJumpProcess`, `MeasureTheory.IsTotallyInaccessibleJumpProcess`,
  `MeasureTheory.IsYoeurpDecomp`, `MeasureTheory.IsYoeurpDecomp.ae_eq_unique`,
  `MeasureTheory.ae_pureJumpBracket_eq_zero_of_accessible_of_totallyInaccessible`,
  `ProbabilityTheory.IsCovariationJumpDecomp.isStronglyOrthogonal_of_accessible_ti`,
  `MeasureTheory.ae_pureJumpBracket_eq_zero_of_totallyInaccessible_of_indep`,
  `MeasureTheory.ae_pureJumpBracket_eq_accessible_of_indep`,
  `MeasureTheory.ae_pureJumpBracket_eq_accessible_of_indep_of_absolutelyContinuous`.
* `MeasureTheory.pos_measure_atom_iff_pos_measure_jump_of_integral_sq_eq`,
  `MeasureTheory.ae_pureJumpBracket_eq_zero_iff_mutuallySingular_of_indep`.
* `MeasureTheory.not_exists_matrix_factor_diagonal_pos`,
  `MeasureTheory.mul_eq_zero_of_factor_diagonal_two`,
  `MeasureTheory.mutuallySingular_of_single_driver_brackets`,
  `MeasureTheory.exists_eq_zero_of_factor_diagonal_three`,
  `MeasureTheory.not_exists_two_driver_factor_diagonal_three_pos`.
* `MeasureTheory.exists_yoeurpDecomp_singleJump_bool`,
  `MeasureTheory.exists_totallyInaccessibleJumpProcess_real`,
  `MeasureTheory.exists_indep_coin_jump_nonSingular_and_rankThree_obstruction`.
-/

@[expose] public section

noncomputable section

open Filter MeasurableSpace ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology MeasureTheory Matrix

namespace MeasureTheory

/-! ### 2. Yoeurp three-way martingale decomposition and pure-jump covariation vanishing -/

section YoeurpDecomposition
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Càdlàg process whose jump times are covered `P`-a.s. by countably many accessible stopping
times. -/
def IsAccessibleJumpProcess (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ ω, IsCadlag (fun t ↦ Z t ω)) ∧ ∃ ζ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsAccessibleStoppingTime ℱ P (ζ n)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpProcess Z t ω ≠ 0 → ∃ n, ζ n ω = (t : WithTop ℝ≥0)

theorem isAccessibleJumpProcess_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) :
    IsAccessibleJumpProcess ℱ P Z = ((∀ ω, IsCadlag (fun t ↦ Z t ω)) ∧
      ∃ ζ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsAccessibleStoppingTime ℱ P (ζ n)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpProcess Z t ω ≠ 0 → ∃ n, ζ n ω = (t : WithTop ℝ≥0)) := rfl

@[simp, grind =] theorem isAccessibleJumpProcess_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ} : IsAccessibleJumpProcess ℱ P Z ↔ (∀ ω, IsCadlag (fun t ↦ Z t ω)) ∧
      ∃ ζ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsAccessibleStoppingTime ℱ P (ζ n)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpProcess Z t ω ≠ 0 → ∃ n, ζ n ω = (t : WithTop ℝ≥0) := .rfl

theorem isAccessibleJumpProcess_of_continuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t ↦ Z t ω)) :
    IsAccessibleJumpProcess ℱ P Z :=
  ⟨fun ω ↦ (hZ ω).isCadlag, fun _ _ ↦ ⊤, fun _ ↦ isAccessibleStoppingTime_top ℱ P,
    .of_forall fun ω _ ht ↦
      False.elim (ht (jumpProcess_eq_zero_of_continuousAt (hZ ω).continuousAt))⟩

theorem isAccessibleJumpProcess_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    IsAccessibleJumpProcess ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
  isAccessibleJumpProcess_of_continuous fun _ ↦ continuous_const

/-- Càdlàg process whose jump times are covered `P`-a.s. by countably many totally inaccessible
stopping times. -/
def IsTotallyInaccessibleJumpProcess (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ ω, IsCadlag (fun t ↦ Z t ω)) ∧ ∃ ζ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsTotallyInaccessibleStoppingTime ℱ P (ζ n)) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpProcess Z t ω ≠ 0 → ∃ n, ζ n ω = (t : WithTop ℝ≥0)

theorem isTotallyInaccessibleJumpProcess_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Z : ℝ≥0 → Ω → ℝ) :
    IsTotallyInaccessibleJumpProcess ℱ P Z = ((∀ ω, IsCadlag (fun t ↦ Z t ω)) ∧
      ∃ ζ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsTotallyInaccessibleStoppingTime ℱ P (ζ n)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpProcess Z t ω ≠ 0 → ∃ n, ζ n ω = (t : WithTop ℝ≥0)) := rfl

@[simp, grind =] theorem isTotallyInaccessibleJumpProcess_iff {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} :
    IsTotallyInaccessibleJumpProcess ℱ P Z ↔ (∀ ω, IsCadlag (fun t ↦ Z t ω)) ∧
      ∃ ζ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsTotallyInaccessibleStoppingTime ℱ P (ζ n)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpProcess Z t ω ≠ 0 → ∃ n, ζ n ω = (t : WithTop ℝ≥0) := .rfl

theorem isTotallyInaccessibleJumpProcess_of_continuous {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ ω, Continuous (fun t ↦ Z t ω)) :
    IsTotallyInaccessibleJumpProcess ℱ P Z :=
  ⟨fun ω ↦ (hZ ω).isCadlag, fun _ _ ↦ ⊤, fun _ ↦ isTotallyInaccessibleStoppingTime_top ℱ P,
    .of_forall fun ω _ ht ↦
      False.elim (ht (jumpProcess_eq_zero_of_continuousAt (hZ ω).continuousAt))⟩

theorem isTotallyInaccessibleJumpProcess_zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    IsTotallyInaccessibleJumpProcess ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
  isTotallyInaccessibleJumpProcess_of_continuous fun _ ↦ continuous_const

/-- **Yoeurp three-way martingale decomposition predicate**: `Z = Zc + Zdp + Zdq` into continuous,
accessible pure-jump, and totally inaccessible pure-jump centered `L²` martingales, where `Zdp` is
strongly orthogonal to every centered `L²` martingale with at most totally inaccessible jump times
(including all continuous martingales) and `Zdq` is strongly orthogonal to every centered `L²`
martingale with at most accessible jump times (including all continuous martingales). -/
def IsYoeurpDecomp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (Z Zc Zdp Zdq : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCenteredL2Martingale ℱ P 0 Zc ∧ IsCenteredL2Martingale ℱ P 0 Zdp ∧
    IsCenteredL2Martingale ℱ P 0 Zdq ∧ (∀ ω, Continuous (fun t ↦ Zc t ω)) ∧
    IsAccessibleJumpProcess ℱ P Zdp ∧ IsTotallyInaccessibleJumpProcess ℱ P Zdq ∧
    (∀ N : ℝ≥0 → Ω → ℝ, IsCenteredL2Martingale ℱ P 0 N →
      IsTotallyInaccessibleJumpProcess ℱ P N →
        IsStronglyOrthogonalMartingales ℱ P 0 Zdp N) ∧
    (∀ N : ℝ≥0 → Ω → ℝ, IsCenteredL2Martingale ℱ P 0 N →
      IsAccessibleJumpProcess ℱ P N →
        IsStronglyOrthogonalMartingales ℱ P 0 Zdq N) ∧
    ∀ t : ℝ≥0, Z t =ᵐ[P] fun ω ↦ Zc t ω + Zdp t ω + Zdq t ω

theorem isYoeurpDecomp_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Z Zc Zdp Zdq : ℝ≥0 → Ω → ℝ) :
    IsYoeurpDecomp ℱ P Z Zc Zdp Zdq =
      (IsCenteredL2Martingale ℱ P 0 Zc ∧ IsCenteredL2Martingale ℱ P 0 Zdp ∧
        IsCenteredL2Martingale ℱ P 0 Zdq ∧ (∀ ω, Continuous (fun t ↦ Zc t ω)) ∧
        IsAccessibleJumpProcess ℱ P Zdp ∧ IsTotallyInaccessibleJumpProcess ℱ P Zdq ∧
        (∀ N : ℝ≥0 → Ω → ℝ, IsCenteredL2Martingale ℱ P 0 N →
          IsTotallyInaccessibleJumpProcess ℱ P N →
            IsStronglyOrthogonalMartingales ℱ P 0 Zdp N) ∧
        (∀ N : ℝ≥0 → Ω → ℝ, IsCenteredL2Martingale ℱ P 0 N →
          IsAccessibleJumpProcess ℱ P N →
            IsStronglyOrthogonalMartingales ℱ P 0 Zdq N) ∧
        ∀ t : ℝ≥0, Z t =ᵐ[P] fun ω ↦ Zc t ω + Zdp t ω + Zdq t ω) := rfl

@[simp, grind =] theorem isYoeurpDecomp_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {Z Zc Zdp Zdq : ℝ≥0 → Ω → ℝ} : IsYoeurpDecomp ℱ P Z Zc Zdp Zdq ↔
      IsCenteredL2Martingale ℱ P 0 Zc ∧ IsCenteredL2Martingale ℱ P 0 Zdp ∧
        IsCenteredL2Martingale ℱ P 0 Zdq ∧ (∀ ω, Continuous (fun t ↦ Zc t ω)) ∧
        IsAccessibleJumpProcess ℱ P Zdp ∧ IsTotallyInaccessibleJumpProcess ℱ P Zdq ∧
        (∀ N : ℝ≥0 → Ω → ℝ, IsCenteredL2Martingale ℱ P 0 N →
          IsTotallyInaccessibleJumpProcess ℱ P N →
            IsStronglyOrthogonalMartingales ℱ P 0 Zdp N) ∧
        (∀ N : ℝ≥0 → Ω → ℝ, IsCenteredL2Martingale ℱ P 0 N →
          IsAccessibleJumpProcess ℱ P N →
            IsStronglyOrthogonalMartingales ℱ P 0 Zdq N) ∧
        ∀ t : ℝ≥0, Z t =ᵐ[P] fun ω ↦ Zc t ω + Zdp t ω + Zdq t ω := .rfl

namespace IsYoeurpDecomp
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {Z Zc Zdp Zdq : ℝ≥0 → Ω → ℝ}

theorem stronglyOrthogonal_zc_zdp (h : IsYoeurpDecomp ℱ P Z Zc Zdp Zdq) :
    IsStronglyOrthogonalMartingales ℱ P 0 Zc Zdp :=
  (h.2.2.2.2.2.2.1 Zc h.1 (isTotallyInaccessibleJumpProcess_of_continuous h.2.2.2.1)).symm

theorem stronglyOrthogonal_zc_zdq (h : IsYoeurpDecomp ℱ P Z Zc Zdp Zdq) :
    IsStronglyOrthogonalMartingales ℱ P 0 Zc Zdq :=
  (h.2.2.2.2.2.2.2.1 Zc h.1 (isAccessibleJumpProcess_of_continuous h.2.2.2.1)).symm

theorem stronglyOrthogonal_zdp_zdq (h : IsYoeurpDecomp ℱ P Z Zc Zdp Zdq) :
    IsStronglyOrthogonalMartingales ℱ P 0 Zdp Zdq :=
  h.2.2.2.2.2.2.1 Zdq h.2.2.1 h.2.2.2.2.2.1

theorem isCenteredL2Martingale (h : IsYoeurpDecomp ℱ P Z Zc Zdp Zdq)
    (hZ_adp : StronglyAdapted ℱ Z) : IsCenteredL2Martingale ℱ P 0 Z :=
  ((h.1.add h.2.1).add h.2.2.1).congr hZ_adp fun t ↦ (h.2.2.2.2.2.2.2.2 t).symm

/-- **Uniqueness of the Yoeurp three-way decomposition**: any two Yoeurp decompositions of `Z`
coincide componentwise `P`-a.e. at every time `t : ℝ≥0`. -/
theorem ae_eq_unique [SigmaFiniteFiltration P ℱ] {Zc₁ Zdp₁ Zdq₁ Zc₂ Zdp₂ Zdq₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsYoeurpDecomp ℱ P Z Zc₁ Zdp₁ Zdq₁) (h₂ : IsYoeurpDecomp ℱ P Z Zc₂ Zdp₂ Zdq₂)
    (t : ℝ≥0) :
    Zc₁ t =ᵐ[P] Zc₂ t ∧ Zdp₁ t =ᵐ[P] Zdp₂ t ∧ Zdq₁ t =ᵐ[P] Zdq₂ t := by
  have hDc := h₁.1.sub h₂.1; have hDq := h₁.2.2.1.sub h₂.2.2.1
  have hDc_cont : ∀ ω, Continuous (fun s ↦ (Zc₁ - Zc₂) s ω) :=
    fun ω ↦ (h₁.2.2.2.1 ω).sub (h₂.2.2.2.1 ω)
  have hsub_eq (A B : ℝ≥0 → Ω → ℝ) : A + (-1 : ℝ) • B = A - B := by
    ext s ω; simp [Pi.add_apply, Pi.sub_apply, sub_eq_add_neg]
  have hocp : IsStronglyOrthogonalMartingales ℱ P 0 (Zc₁ - Zc₂) (Zdp₁ - Zdp₂) := by
    rw [← hsub_eq Zdp₁ Zdp₂]
    have hDc_ti := isTotallyInaccessibleJumpProcess_of_continuous (ℱ := ℱ) (P := P) hDc_cont
    exact ((h₁.2.2.2.2.2.2.1 _ hDc hDc_ti).add_left
      ((h₂.2.2.2.2.2.2.1 _ hDc hDc_ti).smul_left (-1))).symm
  have hocq : IsStronglyOrthogonalMartingales ℱ P 0 (Zc₁ - Zc₂) (Zdq₁ - Zdq₂) := by
    rw [← hsub_eq Zdq₁ Zdq₂]
    have hDc_acc := isAccessibleJumpProcess_of_continuous (ℱ := ℱ) (P := P) hDc_cont
    exact ((h₁.2.2.2.2.2.2.2.1 _ hDc hDc_acc).add_left
      ((h₂.2.2.2.2.2.2.2.1 _ hDc hDc_acc).smul_left (-1))).symm
  have horth : IsStronglyOrthogonalMartingales ℱ P 0 (Zdp₁ - Zdp₂) (Zdq₁ - Zdq₂) := by
    have h1q : IsStronglyOrthogonalMartingales ℱ P 0 Zdp₁ (Zdq₁ - Zdq₂) := by
      rw [← hsub_eq Zdq₁ Zdq₂]
      exact ((h₁.2.2.2.2.2.2.1 _ h₁.2.2.1 h₁.2.2.2.2.2.1).symm.add_left
        ((h₁.2.2.2.2.2.2.1 _ h₂.2.2.1 h₂.2.2.2.2.2.1).symm.smul_left (-1))).symm
    have h2q : IsStronglyOrthogonalMartingales ℱ P 0 Zdp₂ (Zdq₁ - Zdq₂) := by
      rw [← hsub_eq Zdq₁ Zdq₂]
      exact ((h₂.2.2.2.2.2.2.1 _ h₁.2.2.1 h₁.2.2.2.2.2.1).symm.add_left
        ((h₂.2.2.2.2.2.2.1 _ h₂.2.2.1 h₂.2.2.2.2.2.1).symm.smul_left (-1))).symm
    rw [← hsub_eq Zdp₁ Zdp₂]
    exact h1q.add_left (h2q.smul_left (-1))
  have hsum0 : martingaleL2NormSq P t ((Zc₁ - Zc₂) + (Zdp₁ - Zdp₂) + (Zdq₁ - Zdq₂)) = 0 := by
    rw [martingaleL2NormSq_apply]; refine integral_eq_zero_of_ae ?_
    filter_upwards [h₁.2.2.2.2.2.2.2.2 t, h₂.2.2.2.2.2.2.2.2 t] with ω hω₁ hω₂
    have hpt : ((Zc₁ - Zc₂) + (Zdp₁ - Zdp₂) + (Zdq₁ - Zdq₂)) t ω =
        (Zc₁ t ω + Zdp₁ t ω + Zdq₁ t ω) - (Zc₂ t ω + Zdp₂ t ω + Zdq₂ t ω) := by
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    simp only [Pi.zero_apply, hpt, ← hω₁, ← hω₂, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [(hocq.add_left horth).martingaleL2NormSq_add_eq
        (hDq.2.mono fun _ hω ↦ by simp [hω]) zero_le,
    hocp.martingaleL2NormSq_add_eq (hDc.2.mono fun _ hω ↦ by simp [hω]) zero_le] at hsum0
  have hn1 := martingaleL2NormSq_nonneg P t (Zc₁ - Zc₂)
  have hn2 := martingaleL2NormSq_nonneg P t (Zdp₁ - Zdp₂)
  have hn3 := martingaleL2NormSq_nonneg P t (Zdq₁ - Zdq₂)
  exact ⟨h₁.1.1.ae_eq_of_normSq_sub_eq_zero h₂.1.1 (by linarith) le_rfl,
    h₁.2.1.1.ae_eq_of_normSq_sub_eq_zero h₂.2.1.1 (by linarith) le_rfl,
    h₁.2.2.1.1.ae_eq_of_normSq_sub_eq_zero h₂.2.2.1.1 (by linarith) le_rfl⟩

end IsYoeurpDecomp

private lemma ae_ne_of_totallyInaccessible_of_indep
    {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P) {η σ : Ω → WithTop ℝ≥0}
    (hη : IsTotallyInaccessibleStoppingTime ℱ P η) (hσ : IsStoppingTime ℋ σ) :
    ∀ᵐ ω ∂P, ¬ (η ω = σ ω ∧ η ω < ⊤) := ae_iff.mpr <| by
  have hIF : IndepFun η σ P := indep_of_indep_of_le hInd
    hη.isStoppingTime.measurable_iSup.comap_le hσ.measurable_iSup.comap_le
  simpa only [not_not] using hη.measure_eq_of_indep hσ.measurable' hIF

private lemma mul_jumpProcess_eq_zero_of_disjoint_cover {X Y : ℝ≥0 → Ω → ℝ}
    {ζ η : ℕ → Ω → WithTop ℝ≥0} {ω : Ω} {s : ℝ≥0}
    (hXc : ∀ s, jumpProcess X s ω ≠ 0 → ∃ n, ζ n ω = (s : WithTop ℝ≥0))
    (hYc : ∀ s, jumpProcess Y s ω ≠ 0 → ∃ l, η l ω = (s : WithTop ℝ≥0))
    (hno : ∀ n l, ¬ (ζ n ω = η l ω ∧ ζ n ω < ⊤)) :
    jumpProcess X s ω * jumpProcess Y s ω = 0 := by
  by_cases hXs : jumpProcess X s ω = 0; · rw [hXs, zero_mul]
  by_cases hYs : jumpProcess Y s ω = 0; · rw [hYs, mul_zero]
  obtain ⟨n, hn⟩ := hXc s hXs; obtain ⟨l, hl⟩ := hYc s hYs
  exact False.elim (hno n l ⟨hn.trans hl.symm, hn ▸ WithTop.coe_lt_top s⟩)

/-- **Pure-jump covariation vanishing (accessible vs totally inaccessible)**. -/
theorem ae_pureJumpBracket_eq_zero_of_accessible_of_totallyInaccessible
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsAccessibleJumpProcess ℱ P X) (hY : IsTotallyInaccessibleJumpProcess ℱ P Y) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pureJumpBracket (jumpProcess X) (jumpProcess Y) t ω = 0 := by
  obtain ⟨_, ζ, hζ_acc, hX_cov⟩ := hX; obtain ⟨_, η, hη_ti, hY_cov⟩ := hY
  have hdisj (l n : ℕ) : ∀ᵐ ω ∂P, ¬ (η l ω = ζ n ω ∧ η l ω < ⊤) := ae_iff.mpr <| by
    simpa only [not_not] using (hη_ti l).measure_eq_of_isAccessibleStoppingTime (hζ_acc n)
  filter_upwards [hX_cov, hY_cov, ae_all_iff.mpr fun l ↦ ae_all_iff.mpr (hdisj l)]
    with ω hXc hYc hno t
  rw [pureJumpBracket_apply]; refine (tsum_congr fun s ↦ ?_).trans tsum_zero
  by_cases hst : s ≤ t
  · rw [ite_eq_left hst, mul_comm]; exact mul_jumpProcess_eq_zero_of_disjoint_cover hYc hXc hno
  · rw [ite_eq_right hst]

/-- **Strong orthogonality of accessible and totally inaccessible pure-jump martingales**:
if `X` has accessible jump times, `Y` has totally inaccessible jump times, and their covariation
has vanishing continuous part (`contCovar = 0`), then `X` and `Y` are strongly orthogonal. -/
theorem _root_.ProbabilityTheory.IsCovariationJumpDecomp.isStronglyOrthogonal_of_accessible_ti
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X Y covar : ℝ≥0 → Ω → ℝ}
    (hDecomp : IsCovariationJumpDecomp ℱ P X Y 0 covar (jumpProcess X) (jumpProcess Y))
    (hX : IsCenteredL2Martingale ℱ P 0 X) (hY : IsCenteredL2Martingale ℱ P 0 Y)
    (hX_acc : IsAccessibleJumpProcess ℱ P X) (hY_ti : IsTotallyInaccessibleJumpProcess ℱ P Y) :
    IsStronglyOrthogonalMartingales ℱ P 0 X Y :=
  hDecomp.isStronglyOrthogonalMartingales_of_zero_jump hX.1 hY.1 (fun _ ↦ EventuallyEq.rfl)
    (fun t ↦ (ae_pureJumpBracket_eq_zero_of_accessible_of_totallyInaccessible hX_acc hY_ti).mono
      fun _ h ↦ h t) (Or.inl hX.2)

/-- **Pure-jump covariation vanishing (totally inaccessible vs independent càdlàg)**. -/
theorem ae_pureJumpBracket_eq_zero_of_totallyInaccessible_of_indep
    {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P)
    (hX : IsTotallyInaccessibleJumpProcess ℱ P X)
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : ∀ l, IsStoppingTime ℋ (σ l))
    (hY_cov : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpProcess Y t ω ≠ 0 → ∃ l, σ l ω = (t : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pureJumpBracket (jumpProcess X) (jumpProcess Y) t ω = 0 := by
  obtain ⟨_, η, hη_ti, hX_cov⟩ := hX
  filter_upwards [hX_cov, hY_cov, ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun l ↦
      ae_ne_of_totallyInaccessible_of_indep hInd (hη_ti n) (hσ l)] with ω hXc hYc hno t
  rw [pureJumpBracket_apply]; refine (tsum_congr fun s ↦ ?_).trans tsum_zero
  by_cases hst : s ≤ t
  · rw [ite_eq_left hst]; exact mul_jumpProcess_eq_zero_of_disjoint_cover hXc hYc hno
  · rw [ite_eq_right hst]

/-- **Reduction of independent pure-jump covariation to accessible parts**:
under `Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P`, for càdlàg decompositions `M = Mc + Mdp + Mdq` in `ℱ`
and `N = Nc + Ndp + Ndq` in `ℋ`, `pureJumpBracket (jumpProcess M) (jumpProcess N)` equals
`pureJumpBracket (jumpProcess Mdp) (jumpProcess Ndp)` `P`-a.s. at every time `t`. -/
theorem ae_pureJumpBracket_eq_accessible_of_indep
    {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M Mc Mdp Mdq N Nc Ndp Ndq : ℝ≥0 → Ω → ℝ} (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P)
    (hMc : ∀ ω, Continuous (fun t ↦ Mc t ω)) (hNc : ∀ ω, Continuous (fun t ↦ Nc t ω))
    (hMdp : IsAccessibleJumpProcess ℱ P Mdp) (hNdp : IsAccessibleJumpProcess ℋ P Ndp)
    (hMdq : IsTotallyInaccessibleJumpProcess ℱ P Mdq)
    (hNdq : IsTotallyInaccessibleJumpProcess ℋ P Ndq)
    (hM_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω = Mc t ω + Mdp t ω + Mdq t ω)
    (hN_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, N t ω = Nc t ω + Ndp t ω + Ndq t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      pureJumpBracket (jumpProcess M) (jumpProcess N) t ω =
        pureJumpBracket (jumpProcess Mdp) (jumpProcess Ndp) t ω := by
  obtain ⟨hMdp_cad, ζM, hζM_acc, hMdp_cov⟩ := hMdp
  obtain ⟨hNdp_cad, ζN, hζN_acc, hNdp_cov⟩ := hNdp
  obtain ⟨hMdq_cad, ηM, hηM_ti, hMdq_cov⟩ := hMdq
  obtain ⟨hNdq_cad, ηN, hηN_ti, hNdq_cov⟩ := hNdq
  filter_upwards [hM_eq, hN_eq, hMdp_cov, hNdp_cov, hMdq_cov, hNdq_cov,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun l ↦
        ae_ne_of_totallyInaccessible_of_indep hInd (hηM_ti n) (hζN_acc l).isStoppingTime,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun l ↦
        ae_ne_of_totallyInaccessible_of_indep hInd.symm (hηN_ti n) (hζM_acc l).isStoppingTime,
      ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun l ↦
        ae_ne_of_totallyInaccessible_of_indep hInd (hηM_ti n) (hηN_ti l).isStoppingTime]
    with ω hMω hNω hMpc hNpc hMqc hNqc h1 h2 h3 t
  have hj_add (f g : ℝ≥0 → ℝ) (hf : IsCadlag f) (hg : IsCadlag g) (s : ℝ≥0) :
      (f s + g s) - Function.leftLim (fun r ↦ f r + g r) s =
        (f s - Function.leftLim f s) + (g s - Function.leftLim g s) := by
    by_cases hs : s = 0
    · subst hs; rw [show Function.leftLim (fun r ↦ f r + g r) (0 : ℝ≥0) = f 0 + g 0 from
          leftLim_eq_of_isBot isBot_bot,
        show Function.leftLim f (0 : ℝ≥0) = f 0 from leftLim_eq_of_isBot isBot_bot,
        show Function.leftLim g (0 : ℝ≥0) = g 0 from leftLim_eq_of_isBot isBot_bot]; ring
    · have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.mpr hs⟩
      rw [leftLim_eq_of_tendsto ((hf.tendsto_nhdsLT_leftLim s).add (hg.tendsto_nhdsLT_leftLim s))]
      ring
  have hΔ_split (A Ac Adp Adq : ℝ≥0 → Ω → ℝ) (hAc : Continuous (fun r ↦ Ac r ω))
      (hAdp : IsCadlag (fun r ↦ Adp r ω)) (hAdq : IsCadlag (fun r ↦ Adq r ω))
      (hA : ∀ r : ℝ≥0, A r ω = Ac r ω + Adp r ω + Adq r ω) (s : ℝ≥0) :
      jumpProcess A s ω = jumpProcess Adp s ω + jumpProcess Adq s ω := by
    rw [jumpProcess_apply, leftLimProcess_apply, show (fun r ↦ A r ω) =
        fun r ↦ (Ac r ω + Adp r ω) + Adq r ω from funext hA, hA s,
      hj_add _ _ (hAc.isCadlag.continuous_comp₂ hAdp continuous_add) hAdq s,
      hj_add _ _ hAc.isCadlag hAdp s,
      show Ac s ω - Function.leftLim (fun r ↦ Ac r ω) s = 0 from
        jumpProcess_eq_zero_of_continuousAt hAc.continuousAt, zero_add]; rfl
  rw [pureJumpBracket_apply, pureJumpBracket_apply]; refine tsum_congr fun s ↦ ?_
  by_cases hst : s ≤ t
  · rw [ite_eq_left hst, ite_eq_left hst,
      hΔ_split M Mc Mdp Mdq (hMc ω) (hMdp_cad ω) (hMdq_cad ω) hMω s,
      hΔ_split N Nc Ndp Ndq (hNc ω) (hNdp_cad ω) (hNdq_cad ω) hNω s]
    have hMqNp := mul_jumpProcess_eq_zero_of_disjoint_cover (s := s) hMqc hNpc h1
    have hNqMp := mul_jumpProcess_eq_zero_of_disjoint_cover (s := s) hNqc hMpc h2
    have hMqNq := mul_jumpProcess_eq_zero_of_disjoint_cover (s := s) hMqc hNqc h3
    linarith
  · rw [ite_eq_right hst, ite_eq_right hst]

/-- Absolute-continuity transfer (`P ≪ Pstar`) for `ae_pureJumpBracket_eq_accessible_of_indep`. -/
theorem ae_pureJumpBracket_eq_accessible_of_indep_of_absolutelyContinuous
    {ℱ ℋ : Filtration ℝ≥0 mΩ} {P Pstar : Measure Ω} [IsProbabilityMeasure Pstar]
    (hPPstar : P ≪ Pstar) {M Mc Mdp Mdq N Nc Ndp Ndq : ℝ≥0 → Ω → ℝ}
    (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) Pstar)
    (hMc : ∀ ω, Continuous (fun t ↦ Mc t ω)) (hNc : ∀ ω, Continuous (fun t ↦ Nc t ω))
    (hMdp : IsAccessibleJumpProcess ℱ Pstar Mdp) (hNdp : IsAccessibleJumpProcess ℋ Pstar Ndp)
    (hMdq : IsTotallyInaccessibleJumpProcess ℱ Pstar Mdq)
    (hNdq : IsTotallyInaccessibleJumpProcess ℋ Pstar Ndq)
    (hM_eq : ∀ᵐ ω ∂Pstar, ∀ t : ℝ≥0, M t ω = Mc t ω + Mdp t ω + Mdq t ω)
    (hN_eq : ∀ᵐ ω ∂Pstar, ∀ t : ℝ≥0, N t ω = Nc t ω + Ndp t ω + Ndq t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      pureJumpBracket (jumpProcess M) (jumpProcess N) t ω =
        pureJumpBracket (jumpProcess Mdp) (jumpProcess Ndp) t ω :=
  hPPstar.ae_le
    (ae_pureJumpBracket_eq_accessible_of_indep hInd hMc hNc hMdp hNdp hMdq hNdq hM_eq hN_eq)

end YoeurpDecomposition

/-! ### 3. Deterministic-atom Fubini criterion for independent accessible-jump covariation -/

section DeterministicAtomCriterion
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Second-moment deterministic-atom link**: if
`∫ ω, (ΔX t ω)^2 ∂P = ∫ ω, ((AX ω).measure {t}).toReal ∂P` with integrable `(ΔX t)^2` and finite
`AX`-atom mass, then `t` is a positive-probability atom of `AX` iff `X` jumps at `t` with positive
probability. -/
theorem pos_measure_atom_iff_pos_measure_jump_of_integral_sq_eq {P : Measure Ω}
    {ΔX : ℝ≥0 → Ω → ℝ} {AX : Ω → StieltjesFunction ℝ} {t : ℝ≥0}
    (hΔ_int : Integrable (fun ω ↦ (ΔX t ω) ^ 2) P)
    (hA_int : Integrable (fun ω ↦ ((AX ω).measure {(t : ℝ)}).toReal) P)
    (hA_ne_top : ∀ᵐ ω ∂P, (AX ω).measure {(t : ℝ)} ≠ ⊤)
    (heq : ∫ ω, (ΔX t ω) ^ 2 ∂P = ∫ ω, ((AX ω).measure {(t : ℝ)}).toReal ∂P) :
    0 < P {ω | 0 < (AX ω).measure {(t : ℝ)}} ↔ 0 < P {ω | ΔX t ω ≠ 0} := by
  classical
  have hiff_zero : P {ω | 0 < (AX ω).measure {(t : ℝ)}} = 0 ↔ P {ω | ΔX t ω ≠ 0} = 0 := by
    have h1 : P {ω | ΔX t ω ≠ 0} = 0 ↔ ∫ ω, (ΔX t ω) ^ 2 ∂P = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hΔ_int]
      simp only [EventuallyEq, Pi.zero_apply, ae_iff, sq_eq_zero_iff]
    have h2 : P {ω | 0 < (AX ω).measure {(t : ℝ)}} = 0 ↔
        ∫ ω, ((AX ω).measure {(t : ℝ)}).toReal ∂P = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hA_int]
      refine ⟨fun h0 ↦ ?_, fun hae ↦ measure_mono_null
        (t := {ω | (AX ω).measure {(t : ℝ)} = ⊤} ∪ {ω | ((AX ω).measure {(t : ℝ)}).toReal ≠ 0})
        (fun ω hω ↦ if htop : (AX ω).measure {(t : ℝ)} = ⊤ then Or.inl htop
          else Or.inr (ENNReal.toReal_pos (pos_iff_ne_zero.mp hω) htop).ne')
        (measure_union_null (by simpa only [not_not] using ae_iff.mp hA_ne_top) (ae_iff.mp hae))⟩
      have hae0 : ∀ᵐ ω ∂P, ¬ (0 < (AX ω).measure {(t : ℝ)}) :=
        ae_iff.mpr (by simpa only [not_not] using h0)
      exact hae0.mono fun ω hω ↦ by
        simp only [Pi.zero_apply, not_lt, nonpos_iff_eq_zero] at hω ⊢; simp [hω]
    rw [h1, h2, heq]
  rw [pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not]; exact hiff_zero

private lemma measure_eq_zero_of_countable_of_forall_singleton {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} {S : Set α} (hS : S.Countable) (h0 : ∀ x ∈ S, μ {x} = 0) : μ S = 0 := by
  rw [← Set.biUnion_of_singleton S, (measure_biUnion_null_iff hS).mpr h0]

private lemma ae_mem_common_atoms_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {τ σ : Ω → WithTop ℝ≥0} (hτ : Measurable τ) (hσ : Measurable σ) (hInd : IndepFun τ σ P) :
    ∃ D : Set ℝ≥0, D.Countable ∧
      ∀ᵐ ω ∂P, τ ω = σ ω → τ ω < ⊤ →
        ∃ t ∈ D, τ ω = (t : WithTop ℝ≥0) ∧ σ ω = (t : WithTop ℝ≥0) := by
  classical
  have : IsProbabilityMeasure (P.map τ) := ⟨by rw [Measure.map_apply hτ .univ]; simp⟩
  have : IsProbabilityMeasure (P.map σ) := ⟨by rw [Measure.map_apply hσ .univ]; simp⟩
  let D : Set ℝ≥0 := {t | 0 < P {ω | τ ω = (t : WithTop ℝ≥0)} ∧
    0 < P {ω | σ ω = (t : WithTop ℝ≥0)}}
  have hD_count : D.Countable := by
    have hcount_τ : {y : WithTop ℝ≥0 | 0 < (P.map τ) {y}}.Countable :=
      (Measure.countable_meas_level_set_pos (μ := P.map τ) measurable_id).mono fun y hy ↦ by
        simpa only [mem_ofPred_eq, id_eq, Set.ofPred_eq_eq_singleton] using hy
    exact countable_of_injective_of_countable_image
      (WithTop.coe_injective (α := ℝ≥0)).injOn (hcount_τ.mono fun _ ⟨t, ht, hy⟩ ↦ by
        subst hy; rw [mem_ofPred_eq, Measure.map_apply hτ (measurableSet_singleton _)]; exact ht.1)
  let E : Set Ω := ⋃ t ∈ D, {ω | τ ω = (t : WithTop ℝ≥0)}
  have hEm : MeasurableSet[MeasurableSpace.comap τ inferInstance] E :=
    MeasurableSet.biUnion hD_count fun t _ ↦ ⟨{(t : WithTop ℝ≥0)}, measurableSet_singleton _, rfl⟩
  let τ' : Ω → WithTop ℝ≥0 := fun ω ↦ if ω ∈ E then ⊤ else τ ω
  have hτ'_comap : Measurable[MeasurableSpace.comap τ inferInstance] τ' :=
    Measurable.ite hEm measurable_const (fun _ hs ↦ ⟨_, hs, rfl⟩)
  have hτ'_m : Measurable τ' := hτ'_comap.mono hτ.comap_le le_rfl
  have hIF' : IndepFun τ' σ P := indep_of_indep_of_le hInd hτ'_comap.comap_le le_rfl
  have : IsProbabilityMeasure (P.map τ') := ⟨by rw [Measure.map_apply hτ'_m .univ]; simp⟩
  let S : Set (WithTop ℝ≥0 × WithTop ℝ≥0) := {p | p.1 = p.2 ∧ p.1 < ⊤}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun measurable_fst measurable_snd).inter (measurable_fst measurableSet_Iio)
  have hnull : P {ω | τ' ω = σ ω ∧ τ' ω < ⊤} = 0 := by
    rw [show {ω | τ' ω = σ ω ∧ τ' ω < ⊤} = (fun ω ↦ (τ' ω, σ ω)) ⁻¹' S from rfl,
      ← Measure.map_apply (hτ'_m.prodMk hσ) hS,
      hIF'.map_prod_eq_prod_map_map hτ'_m.aemeasurable hσ.aemeasurable, Measure.prod_apply_symm hS]
    have hval_top : (P.map τ') ((fun x ↦ (x, (⊤ : WithTop ℝ≥0))) ⁻¹' S) = 0 := by
      rw [show (fun x ↦ (x, (⊤ : WithTop ℝ≥0))) ⁻¹' S = ∅ by ext; simp [S], measure_empty]
    have hval_coe (t : ℝ≥0) : (P.map τ') ((fun x ↦ (x, (t : WithTop ℝ≥0))) ⁻¹' S) =
        P {ω | τ' ω = (t : WithTop ℝ≥0)} := by
      have hs : (fun x ↦ (x, (t : WithTop ℝ≥0))) ⁻¹' S = {(t : WithTop ℝ≥0)} := by
        ext x; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, S, and_iff_left_iff_imp]
        intro h; rw [h]; exact WithTop.coe_lt_top t
      rw [hs, Measure.map_apply hτ'_m (measurableSet_singleton _)]; rfl
    have hcount_τ' : {y : WithTop ℝ≥0 | 0 < (P.map τ') {y}}.Countable :=
      (Measure.countable_meas_level_set_pos (μ := P.map τ') measurable_id).mono fun y hy ↦ by
        simpa only [mem_ofPred_eq, id_eq, Set.ofPred_eq_eq_singleton] using hy
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)).mpr (ae_iff.mpr ?_)
    refine measure_eq_zero_of_countable_of_forall_singleton
      (hcount_τ'.mono fun y hy ↦ ?_) fun y hy ↦ ?_
    · change (P.map τ') ((fun x ↦ (x, y)) ⁻¹' S) ≠ 0 at hy
      cases y with
      | top => exact False.elim (hy hval_top)
      | coe t =>
        rw [hval_coe t] at hy
        rw [mem_ofPred_eq, Measure.map_apply hτ'_m (measurableSet_singleton _)]
        exact pos_iff_ne_zero.mpr hy
    · change ¬ (P.map τ') ((fun x ↦ (x, y)) ⁻¹' S) = 0 at hy
      cases y with
      | top => exact False.elim (hy hval_top)
      | coe t =>
        rw [hval_coe t] at hy; rw [Measure.map_apply hσ (measurableSet_singleton _)]
        by_cases htD : t ∈ D
        · exfalso; refine hy ?_
          rw [show {ω | τ' ω = (t : WithTop ℝ≥0)} = ∅ by
            ext ω; simp only [τ', mem_ofPred_eq, mem_empty_iff_false, iff_false]
            by_cases hωE : ω ∈ E
            · rw [ite_eq_left hωE]; exact WithTop.top_ne_coe
            · rw [ite_eq_right hωE]; exact fun heq ↦ hωE (mem_biUnion htD heq), measure_empty]
        · have hpos_τ : 0 < P {ω | τ ω = (t : WithTop ℝ≥0)} := pos_iff_ne_zero.mpr fun h0 ↦ hy <|
            measure_mono_null (fun ω hω ↦ by
              simp only [τ', mem_ofPred_eq] at hω ⊢
              by_cases hωE : ω ∈ E
              · rw [ite_eq_left hωE] at hω; exact False.elim (WithTop.top_ne_coe hω)
              · rwa [ite_eq_right hωE] at hω) h0
          exact nonpos_iff_eq_zero.mp (not_lt.mp fun hpos_σ ↦ htD ⟨hpos_τ, hpos_σ⟩)
  have hae_ne : ∀ᵐ ω ∂P, ¬ (τ' ω = σ ω ∧ τ' ω < ⊤) :=
    ae_iff.mpr (by simpa only [not_not] using hnull)
  refine ⟨D, hD_count, hae_ne.mono fun ω hω heq hlt ↦ ?_⟩
  by_cases hωE : ω ∈ E
  · rcases mem_iUnion₂.mp hωE with ⟨t, htD, hτt⟩; exact ⟨t, htD, hτt, heq.symm.trans hτt⟩
  · exact False.elim (hω ⟨(ite_eq_right hωE).trans heq, (ite_eq_right hωE).trans_lt hlt⟩)

private lemma ae_mem_common_atoms_pair_prop {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P)
    {τ σ : ℕ → Ω → WithTop ℝ≥0} {Q : ℝ≥0 → Ω → Prop}
    (hτ : ∀ n, IsStoppingTime ℱ (τ n)) (hσ : ∀ l, IsStoppingTime ℋ (σ l))
    (hQ : ∀ r ∈ Set.Ioc (0 : ℝ≥0) T, ∀ᵐ ω ∂P, Q r ω) (n l : ℕ) :
    ∀ᵐ ω ∂P, τ n ω = σ l ω → ((0 : ℝ≥0) : WithTop ℝ≥0) < τ n ω →
      τ n ω ≤ (T : WithTop ℝ≥0) → Q (τ n ω).untopA ω := by
  obtain ⟨D, hD_count, haeD⟩ := ae_mem_common_atoms_of_indep (hτ n).measurable'
    (hσ l).measurable' (indep_of_indep_of_le hInd (hτ n).measurable_iSup.comap_le
      (hσ l).measurable_iSup.comap_le)
  filter_upwards [haeD, (ae_ball_iff (hD_count.mono Set.inter_subset_left)).mpr
    fun r hr ↦ hQ r hr.2] with ω hωD hωQ heq hpos hle
  obtain ⟨r, hrD, hτr, _⟩ := hωD heq (lt_of_le_of_lt hle (WithTop.coe_lt_top T))
  rw [hτr, WithTop.untopA, WithTop.untopD_coe]
  exact hωQ r ⟨hrD, WithTop.coe_lt_coe.mp (hτr ▸ hpos), WithTop.coe_le_coe.mp (hτr ▸ hle)⟩

private lemma ae_pureJumpBracket_eq_zero_iff_forall_atom_zero {ℱ ℋ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {X Y : ℝ≥0 → Ω → ℝ}
    (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P) (hX0 : ∀ᵐ ω ∂P, jumpProcess X 0 ω = 0)
    (hX_sum : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Summable fun s : ℝ≥0 ↦ if s ≤ t then jumpProcess X s ω * jumpProcess Y s ω else 0)
    {ηX ηY : ℕ → Ω → WithTop ℝ≥0}
    (hηX : ∀ n, IsStoppingTime ℱ (ηX n)) (hηY : ∀ l, IsStoppingTime ℋ (ηY l))
    (hX_cov : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, jumpProcess X t ω ≠ 0 → ∃ n, ηX n ω = t)
    (hY_cov : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, jumpProcess Y t ω ≠ 0 → ∃ l, ηY l ω = t)
    (hX_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, MeasurableSet[⨆ s, ℱ s] {ω | jumpProcess X t ω ≠ 0})
    (hY_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, MeasurableSet[⨆ s, ℋ s] {ω | jumpProcess Y t ω ≠ 0}) :
    (∀ᵐ ω ∂P, ∀ t ≤ T, pureJumpBracket (jumpProcess X) (jumpProcess Y) t ω = 0) ↔
      ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
        P {ω | jumpProcess X t ω ≠ 0} = 0 ∨ P {ω | jumpProcess Y t ω ≠ 0} = 0 := by
  classical
  constructor
  · intro hzero t₀ ht₀
    have hboth : P ({ω | jumpProcess X t₀ ω ≠ 0} ∩ {ω | jumpProcess Y t₀ ω ≠ 0}) = 0 := by
      refine measure_mono_null (t := {ω | ¬ (∀ r ≤ T,
          pureJumpBracket (jumpProcess X) (jumpProcess Y) r ω = 0)} ∪
          {ω | ¬ (∀ r ≤ T, Summable fun s : ℝ≥0 ↦
            if s ≤ r then jumpProcess X s ω * jumpProcess Y s ω else 0)}) (fun ω ⟨hX, hY⟩ ↦ ?_)
        (measure_union_null (ae_iff.mp hzero) (ae_iff.mp hX_sum))
      by_contra hnot
      have hz : ∀ r ≤ T, pureJumpBracket (jumpProcess X) (jumpProcess Y) r ω = 0 :=
        fun r hr ↦ by by_contra hc; exact hnot (Or.inl fun h ↦ hc (h r hr))
      have hs : ∀ r ≤ T, Summable fun s : ℝ≥0 ↦
          if s ≤ r then jumpProcess X s ω * jumpProcess Y s ω else 0 :=
        fun r hr ↦ by by_contra hc; exact hnot (Or.inr fun h ↦ hc (h r hr))
      have hpos : 0 < t₀ := ht₀.1; have hsum_t := hs t₀ ht₀.2
      have hsub (u : ℝ≥0) (hut : u < t₀) : ∑' s : ℝ≥0,
          (if u < s ∧ s ≤ t₀ then jumpProcess X s ω * jumpProcess Y s ω else 0) = 0 := by
        have hsum_u : Summable fun s : ℝ≥0 ↦
            if s ≤ u then jumpProcess X s ω * jumpProcess Y s ω else 0 :=
          Summable.of_norm_bounded hsum_t.norm fun s ↦ by
            by_cases hsu : s ≤ u
            · rw [ite_eq_left hsu, ite_eq_left (hsu.trans hut.le)]
            · rw [ite_eq_right hsu, norm_zero]; exact norm_nonneg _
        have hdiff := hsum_t.tsum_sub hsum_u
        have hz_t := hz t₀ ht₀.2; have hz_u := hz u (hut.le.trans ht₀.2)
        simp only [pureJumpBracket_apply] at hz_t hz_u; rw [hz_t, hz_u, sub_self] at hdiff
        refine (tsum_congr fun s ↦ ?_).trans hdiff
        by_cases hsu : s ≤ u
        · rw [ite_eq_right (fun hc ↦ (not_lt.mpr hsu) hc.1), ite_eq_left (hsu.trans hut.le),
            ite_eq_left hsu, sub_self]
        · by_cases hst : s ≤ t₀
          · rw [ite_eq_left ⟨lt_of_not_ge hsu, hst⟩, ite_eq_left hst, ite_eq_right hsu, sub_zero]
          · rw [ite_eq_right (fun hc ↦ hst hc.2), ite_eq_right hst, ite_eq_right hsu, sub_zero]
      have hpt (s : ℝ≥0) : Tendsto (fun n : ℕ ↦
          if t₀ - 1 / ((n : ℝ≥0) + 1) < s ∧ s ≤ t₀ then
            jumpProcess X s ω * jumpProcess Y s ω else 0)
          atTop (𝓝 (if s = t₀ then jumpProcess X t₀ ω * jumpProcess Y t₀ ω else 0)) := by
        by_cases hst : s = t₀
        · subst hst; exact tendsto_const_nhds.congr fun n ↦ by
            rw [ite_eq_left rfl, ite_eq_left ⟨tsub_lt_self hpos (by positivity), le_rfl⟩]
        · by_cases hle : s ≤ t₀
          · have htend : Tendsto (fun n : ℕ ↦ t₀ - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 t₀) := by
              simpa only [tsub_zero] using (tendsto_const_nhds (x := t₀)).sub
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
            refine tendsto_const_nhds.congr' ((htend.eventually
              (Ioi_mem_nhds (lt_of_le_of_ne hle hst))).mono fun n hn ↦ ?_)
            dsimp only; rw [ite_eq_right hst, ite_eq_right (fun hc ↦ (not_lt.mpr hn.le) hc.1)]
          · exact tendsto_const_nhds.congr fun n ↦ by
              rw [ite_eq_right hst, ite_eq_right (fun hc ↦ hle hc.2)]
      have hlim : Tendsto (fun n : ℕ ↦ ∑' s : ℝ≥0,
          if t₀ - 1 / ((n : ℝ≥0) + 1) < s ∧ s ≤ t₀ then
            jumpProcess X s ω * jumpProcess Y s ω else 0)
          atTop (𝓝 (jumpProcess X t₀ ω * jumpProcess Y t₀ ω)) := by
        simpa only [tsum_ite_eq] using
          tendsto_tsum_of_dominated_convergence hsum_t.norm hpt (.of_forall fun n s ↦ by
            by_cases hc : t₀ - 1 / ((n : ℝ≥0) + 1) < s ∧ s ≤ t₀
            · rw [ite_eq_left hc, ite_eq_left hc.2]
            · rw [ite_eq_right hc, norm_zero]; exact norm_nonneg _)
      exact mul_ne_zero hX hY (tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr fun n ↦ (hsub _ (tsub_lt_self hpos (by positivity))).symm))
    rw [(Indep_iff _ _ _).mp hInd _ _ (hX_meas t₀ ht₀) (hY_meas t₀ ht₀)] at hboth
    exact mul_eq_zero.mp hboth
  · intro hno
    have hatoms := ae_mem_common_atoms_pair_prop hInd hηX hηY
      (Q := fun r ω ↦ jumpProcess X r ω * jumpProcess Y r ω = 0) fun r hr ↦ by
        rcases hno r hr with h0 | h0
        · exact (ae_iff.mpr (by simpa only [not_not] using h0)).mono fun _ h ↦ by rw [h, zero_mul]
        · exact (ae_iff.mpr (by simpa only [not_not] using h0)).mono fun _ h ↦ by rw [h, mul_zero]
    filter_upwards [hX0, hX_cov, hY_cov,
        ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hatoms n)] with ω h0 hXc hYc hat t ht
    rw [pureJumpBracket_apply]; refine (tsum_congr fun s ↦ ?_).trans tsum_zero
    by_cases hst : s ≤ t
    · rw [ite_eq_left hst]
      by_cases hs0 : s = 0; · subst hs0; rw [h0, zero_mul]
      have hs_mem : s ∈ Set.Ioc (0 : ℝ≥0) T := ⟨pos_iff_ne_zero.mpr hs0, hst.trans ht⟩
      by_cases hXs : jumpProcess X s ω = 0; · rw [hXs, zero_mul]
      by_cases hYs : jumpProcess Y s ω = 0; · rw [hYs, mul_zero]
      obtain ⟨n, hn⟩ := hXc s hs_mem hXs; obtain ⟨l, hl⟩ := hYc s hs_mem hYs
      have h0_s := hat n l (hn.trans hl.symm) (hn ▸ WithTop.coe_lt_coe.mpr hs_mem.1)
        (hn ▸ WithTop.coe_le_coe.mpr hs_mem.2)
      rwa [hn, WithTop.untopA, WithTop.untopD_coe] at h0_s
    · rw [ite_eq_right hst]

private lemma ae_mutuallySingular_iff_forall_atom_zero {ℱ ℋ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {AX AY : Ω → StieltjesFunction ℝ}
    (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P) {ζX ζY : ℕ → Ω → WithTop ℝ≥0}
    (hζX : ∀ n, IsStoppingTime ℱ (ζX n)) (hζY : ∀ l, IsStoppingTime ℋ (ζY l))
    (hAX_supp : ∀ᵐ ω ∂P, ((AX ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))
      ((⋃ n : ℕ, {x : ℝ | ∃ r : ℝ≥0, ζX n ω = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)})ᶜ) = 0)
    (hAY_supp : ∀ᵐ ω ∂P, ((AY ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))
      ((⋃ l : ℕ, {x : ℝ | ∃ r : ℝ≥0, ζY l ω = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)})ᶜ) = 0)
    (hAX_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      MeasurableSet[⨆ s, ℱ s] {ω | 0 < (AX ω).measure {(t : ℝ)}})
    (hAY_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      MeasurableSet[⨆ s, ℋ s] {ω | 0 < (AY ω).measure {(t : ℝ)}}) :
    (∀ᵐ ω ∂P, (AX ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) ⟂ₘ
        (AY ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) ↔
      ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
        P {ω | 0 < (AX ω).measure {(t : ℝ)}} = 0 ∨ P {ω | 0 < (AY ω).measure {(t : ℝ)}} = 0 := by
  constructor
  · intro hsing t ht
    have hboth : P ({ω | 0 < (AX ω).measure {(t : ℝ)}} ∩
        {ω | 0 < (AY ω).measure {(t : ℝ)}}) = 0 := by
      refine measure_mono_null (t := {ω | ¬ ((AX ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) ⟂ₘ
          (AY ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))})
        (fun ω ⟨hA, hB⟩ ⟨S, hSm, hAS, hBS⟩ ↦ ?_) (ae_iff.mp hsing)
      have ht_mem : (t : ℝ) ∈ Set.Ioc (0 : ℝ) (T : ℝ) :=
        ⟨NNReal.coe_pos.mpr ht.1, NNReal.coe_le_coe.mpr ht.2⟩
      by_cases htS : (t : ℝ) ∈ S
      · exact hA.ne' (le_antisymm ((show (AX ω).measure {(t : ℝ)} ≤
            (AX ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) S by
          rw [Measure.restrict_apply hSm]
          exact measure_mono (Set.singleton_subset_iff.mpr ⟨htS, ht_mem⟩)).trans hAS.le) zero_le)
      · exact hB.ne' (le_antisymm ((show (AY ω).measure {(t : ℝ)} ≤
            (AY ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) Sᶜ by
          rw [Measure.restrict_apply hSm.compl]
          exact measure_mono (Set.singleton_subset_iff.mpr ⟨htS, ht_mem⟩)).trans hBS.le) zero_le)
    rw [(Indep_iff _ _ _).mp hInd _ _ (hAX_meas t ht) (hAY_meas t ht)] at hboth
    exact mul_eq_zero.mp hboth
  · intro hno
    have hatoms := ae_mem_common_atoms_pair_prop hInd hζX hζY
      (Q := fun r ω ↦ (AX ω).measure {(r : ℝ)} = 0 ∨ (AY ω).measure {(r : ℝ)} = 0) fun r hr ↦ by
        rcases hno r hr with h0 | h0
        · exact (ae_iff.mpr (by simpa only [not_not] using h0)).mono fun _ h ↦
            Or.inl (nonpos_iff_eq_zero.mp (not_lt.mp h))
        · exact (ae_iff.mpr (by simpa only [not_not] using h0)).mono fun _ h ↦
            Or.inr (nonpos_iff_eq_zero.mp (not_lt.mp h))
    filter_upwards [hAX_supp, hAY_supp,
        ae_all_iff.mpr fun n ↦ ae_all_iff.mpr (hatoms n)] with ω hAXs hAYs hat
    let μ := (AX ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ))
    let SX : Set ℝ := ⋃ n : ℕ, {x : ℝ | ∃ r : ℝ≥0, ζX n ω = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)}
    let SY : Set ℝ := ⋃ l : ℕ, {x : ℝ | ∃ r : ℝ≥0, ζY l ω = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)}
    have hSX_count : SX.Countable := Set.countable_iUnion fun n ↦ by
      cases hζ : ζX n ω with
      | top =>
        rw [show {x : ℝ | ∃ r : ℝ≥0, (⊤ : WithTop ℝ≥0) = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)} = ∅ by
          ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
          exact fun _ htop _ ↦ WithTop.top_ne_coe htop]
        exact Set.countable_empty
      | coe c =>
        rw [show {x : ℝ | ∃ r : ℝ≥0, (c : WithTop ℝ≥0) = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)} =
            {(c : ℝ)} by
          ext x; simp only [mem_ofPred_eq, WithTop.coe_eq_coe, mem_singleton_iff]
          exact ⟨fun ⟨r, hcr, hxr⟩ ↦ hxr.trans (congrArg _ hcr.symm), fun hx ↦ ⟨c, rfl, hx⟩⟩]
        exact Set.countable_singleton (c : ℝ)
    let Spos : Set ℝ := {x | x ∈ SX ∧ 0 < μ {x}}
    have hSpos_count : Spos.Countable := hSX_count.mono fun _ h ↦ h.1
    refine ⟨Sposᶜ, hSpos_count.measurableSet.compl, ?_, ?_⟩
    · refine le_antisymm ((measure_mono (show Sposᶜ ⊆ SXᶜ ∪ (SX \ Spos) by
          intro x hx; by_cases hxS : x ∈ SX; exacts [Or.inr ⟨hxS, hx⟩, Or.inl hxS])).trans
        ((measure_union_le _ _).trans ?_)) zero_le
      rw [hAXs, zero_add]
      exact (measure_eq_zero_of_countable_of_forall_singleton (hSX_count.mono Set.sdiff_subset)
        fun x hx ↦ nonpos_iff_eq_zero.mp (not_lt.mp fun hp ↦
          hx.2 (show x ∈ Spos from ⟨hx.1, hp⟩))).le
    · rw [compl_compl]
      refine measure_eq_zero_of_countable_of_forall_singleton hSpos_count
        fun x ⟨hxSX, hx_pos⟩ ↦ ?_
      have hxI : x ∈ Set.Ioc (0 : ℝ) (T : ℝ) := by
        by_contra hxI
        rw [Measure.restrict_apply (measurableSet_singleton x),
          Set.singleton_inter_eq_empty.mpr hxI, measure_empty] at hx_pos
        exact lt_irrefl 0 hx_pos
      by_cases hxSY : x ∈ SY
      · rcases mem_iUnion.mp hxSX with ⟨n, r₁, hr₁, rfl⟩
        rcases mem_iUnion.mp hxSY with ⟨l, r₂, hr₂, hreq⟩
        have hr_eq : r₁ = r₂ := NNReal.coe_injective hreq; subst hr_eq
        have h0_or := hat n l (hr₁.trans hr₂.symm)
          (hr₁ ▸ WithTop.coe_lt_coe.mpr (NNReal.coe_pos.mp hxI.1))
          (hr₁ ▸ WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp hxI.2))
        rw [hr₁, WithTop.untopA, WithTop.untopD_coe] at h0_or
        rcases h0_or with hAX0 | hAY0
        · exfalso; refine hx_pos.ne' ?_
          rw [Measure.restrict_apply (measurableSet_singleton _)]
          exact le_antisymm ((measure_mono Set.inter_subset_left).trans hAX0.le) zero_le
        · rw [Measure.restrict_apply (measurableSet_singleton _)]
          exact le_antisymm ((measure_mono Set.inter_subset_left).trans hAY0.le) zero_le
      · exact measure_mono_null (Set.singleton_subset_iff.mpr hxSY) hAYs

/-- **Deterministic-atom Fubini criterion for independent accessible-jump covariation**:
under `Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P`, if `X, Y` have jumps on `(0, T]` covered a.s. by countable
families of `ℱ`- and `ℋ`-stopping times, `AX, AY : Ω → StieltjesFunction ℝ` are purely atomic on
`(0, T]` with atoms covered a.s. by countable families of `ℱ`- and `ℋ`-stopping times, and `AX, AY`
share deterministic positive-probability atoms with `ΔX, ΔY` on `(0, T]`, then the pure-jump
covariation vanishes on `[0, T]` a.s. iff `(AX ω).measure|_{(0, T]} ⟂ₘ (AY ω).measure|_{(0, T]}`
`P`-a.s. -/
theorem ae_pureJumpBracket_eq_zero_iff_mutuallySingular_of_indep
    {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0}
    {X Y : ℝ≥0 → Ω → ℝ} {AX AY : Ω → StieltjesFunction ℝ}
    (hInd : Indep (⨆ t, ℱ t) (⨆ t, ℋ t) P) (hX0 : ∀ᵐ ω ∂P, jumpProcess X 0 ω = 0)
    (hX_sum : ∀ᵐ ω ∂P, ∀ t ≤ T,
      Summable fun s : ℝ≥0 ↦ if s ≤ t then jumpProcess X s ω * jumpProcess Y s ω else 0)
    {ηX ζX ηY ζY : ℕ → Ω → WithTop ℝ≥0}
    (hηX : ∀ n, IsStoppingTime ℱ (ηX n)) (hηY : ∀ l, IsStoppingTime ℋ (ηY l))
    (hζX : ∀ n, IsStoppingTime ℱ (ζX n)) (hζY : ∀ l, IsStoppingTime ℋ (ζY l))
    (hX_cov : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, jumpProcess X t ω ≠ 0 → ∃ n, ηX n ω = t)
    (hY_cov : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, jumpProcess Y t ω ≠ 0 → ∃ l, ηY l ω = t)
    (hAX_supp : ∀ᵐ ω ∂P, ((AX ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))
      ((⋃ n : ℕ, {x : ℝ | ∃ r : ℝ≥0, ζX n ω = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)})ᶜ) = 0)
    (hAY_supp : ∀ᵐ ω ∂P, ((AY ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)))
      ((⋃ l : ℕ, {x : ℝ | ∃ r : ℝ≥0, ζY l ω = (r : WithTop ℝ≥0) ∧ x = (r : ℝ)})ᶜ) = 0)
    (hX_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, MeasurableSet[⨆ s, ℱ s] {ω | jumpProcess X t ω ≠ 0})
    (hY_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, MeasurableSet[⨆ s, ℋ s] {ω | jumpProcess Y t ω ≠ 0})
    (hAX_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      MeasurableSet[⨆ s, ℱ s] {ω | 0 < (AX ω).measure {(t : ℝ)}})
    (hAY_meas : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      MeasurableSet[⨆ s, ℋ s] {ω | 0 < (AY ω).measure {(t : ℝ)}})
    (hlinkX : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      0 < P {ω | 0 < (AX ω).measure {(t : ℝ)}} ↔ 0 < P {ω | jumpProcess X t ω ≠ 0})
    (hlinkY : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      0 < P {ω | 0 < (AY ω).measure {(t : ℝ)}} ↔ 0 < P {ω | jumpProcess Y t ω ≠ 0}) :
    (∀ᵐ ω ∂P, ∀ t ≤ T, pureJumpBracket (jumpProcess X) (jumpProcess Y) t ω = 0) ↔
      (∀ᵐ ω ∂P, (AX ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) ⟂ₘ
        (AY ω).measure.restrict (Set.Ioc (0 : ℝ) (T : ℝ))) := by
  refine (ae_pureJumpBracket_eq_zero_iff_forall_atom_zero hInd hX0 hX_sum hηX hηY hX_cov hY_cov
    hX_meas hY_meas).trans ((forall₂_congr fun t ht ↦ ?_).trans
      (ae_mutuallySingular_iff_forall_atom_zero hInd hζX hζY hAX_supp hAY_supp
        hAX_meas hAY_meas).symm)
  have hx := hlinkX t ht; rw [pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not] at hx
  have hy := hlinkY t ht; rw [pos_iff_ne_zero, pos_iff_ne_zero, not_iff_not] at hy
  rw [hx, hy]

end DeterministicAtomCriterion

/-! ### 4. Gram-matrix rank obstructions for martingale basis dimension -/

section RankObstruction

/-- **Gram-matrix rank obstruction**: a positive diagonal `ι × ι` matrix cannot factor as
`A * G * Aᵀ` through `κ` with `Fintype.card κ < Fintype.card ι`. -/
theorem not_exists_matrix_factor_diagonal_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (hk : Fintype.card κ < Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ¬ ∃ (A : Matrix ι κ ℝ) (G : Matrix κ κ ℝ), A * G * Aᵀ = Matrix.diagonal d := by
  rintro ⟨A, G, hfac⟩
  have hrank_diag : (Matrix.diagonal d).rank = Fintype.card ι :=
    Matrix.rank_of_det_ne_zero (by
      rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne')
  have hrank_le : (A * G * Aᵀ).rank ≤ Fintype.card κ :=
    ((Matrix.rank_mul_le_left (A * G) Aᵀ).trans (Matrix.rank_mul_le_left A G)).trans
      (Matrix.rank_le_card_width A)
  rw [hfac, hrank_diag] at hrank_le; omega

/-- **2-by-1 diagonal factorization dichotomy**: if a nonnegative `2 × 2` diagonal matrix factors
through `Fin 1`, then at least one diagonal entry vanishes. -/
theorem mul_eq_zero_of_factor_diagonal_two {d : Fin 2 → ℝ} (hd : ∀ i, 0 ≤ d i)
    {A : Matrix (Fin 2) (Fin 1) ℝ} {G : Matrix (Fin 1) (Fin 1) ℝ}
    (hfac : A * G * Aᵀ = Matrix.diagonal d) : d 0 = 0 ∨ d 1 = 0 := by
  by_contra h; push Not at h
  exact not_exists_matrix_factor_diagonal_pos (ι := Fin 2) (κ := Fin 1) (by decide)
    (fun i ↦ by fin_cases i; exacts [lt_of_le_of_ne (hd 0) (Ne.symm h.1),
      lt_of_le_of_ne (hd 1) (Ne.symm h.2)]) ⟨A, G, hfac⟩

/-- **Single-driver mutual singularity**: if `dA = α² dZ` and `dB = β² dZ` on `(0, T]` with
`α t * β t = 0` for `Z.measure`-a.e. `t ∈ (0, T]`, then `A.measure` and `B.measure` are mutually
singular on `(0, T]`. -/
theorem mutuallySingular_of_single_driver_brackets {A B Z : StieltjesFunction ℝ} {T : ℝ}
    {α β : ℝ → ℝ} (hα_m : Measurable α) (hβ_m : Measurable β)
    (hA_dens : A.measure.restrict (Set.Ioc 0 T) =
      (Z.measure.restrict (Set.Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal ((α t) ^ 2)))
    (hB_dens : B.measure.restrict (Set.Ioc 0 T) =
      (Z.measure.restrict (Set.Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal ((β t) ^ 2)))
    (hzero : ∀ᵐ t ∂(Z.measure.restrict (Set.Ioc 0 T)), α t * β t = 0) :
    A.measure.restrict (Set.Ioc 0 T) ⟂ₘ B.measure.restrict (Set.Ioc 0 T) := by
  let S : Set ℝ := {t | α t = 0}
  have hSm : MeasurableSet S := hα_m (measurableSet_singleton 0)
  refine ⟨S, hSm, ?_, ?_⟩
  · rw [hA_dens, withDensity_apply _ hSm]
    refine (lintegral_eq_zero_iff (hα_m.pow_const 2).ennreal_ofReal).mpr ?_
    filter_upwards [ae_restrict_mem hSm] with t ht; have hα0 : α t = 0 := ht; simp [hα0]
  · rw [hB_dens, withDensity_apply _ hSm.compl]
    refine (lintegral_eq_zero_iff (hβ_m.pow_const 2).ennreal_ofReal).mpr ?_
    filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hSm.compl] with t hz hne
    have hβ0 : β t = 0 := (mul_eq_zero.mp hz).resolve_left hne; simp [hβ0]

/-- **3-by-2 diagonal factorization obstruction**: if a nonnegative `3 × 3` diagonal matrix factors
as `A * G * Aᵀ` through `Fin 2`, then at least one diagonal entry vanishes. -/
theorem exists_eq_zero_of_factor_diagonal_three {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i)
    {A : Matrix (Fin 3) (Fin 2) ℝ} {G : Matrix (Fin 2) (Fin 2) ℝ}
    (hfac : A * G * Aᵀ = Matrix.diagonal d) : ∃ i : Fin 3, d i = 0 := by
  by_contra h; push Not at h
  exact not_exists_matrix_factor_diagonal_pos (ι := Fin 3) (κ := Fin 2) (by decide)
    (fun i ↦ lt_of_le_of_ne (hd i) (Ne.symm (h i))) ⟨A, G, hfac⟩

/-- **Probability-space 3-martingale rank obstruction**: on any event `E` with `0 < P E` where three
diagonal bracket weights `d i ω` (`i : Fin 3`) are `P`-a.e. strictly positive, no `3 × 2` integrand
matrix `H` and `2 × 2` Gram matrix `G` can factor `Matrix.diagonal (d · ω)` `P`-a.e. on `E`. -/
theorem not_exists_two_driver_factor_diagonal_three_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {E : Set Ω} (hE_pos : 0 < P E) {d : Fin 3 → Ω → ℝ}
    (hd_pos : ∀ᵐ ω ∂P, ω ∈ E → ∀ i : Fin 3, 0 < d i ω) :
    ¬ ∃ (H : Ω → Matrix (Fin 3) (Fin 2) ℝ) (G : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      ∀ᵐ ω ∂P, ω ∈ E → H ω * G ω * (H ω)ᵀ = Matrix.diagonal (fun i ↦ d i ω) := by
  classical
  rintro ⟨H, G, hfac⟩
  have hae : ∀ᵐ ω ∂P, ω ∉ E := by
    filter_upwards [hd_pos, hfac] with ω hdω hfω hωE
    obtain ⟨i, hi0⟩ := exists_eq_zero_of_factor_diagonal_three (fun i ↦ (hdω hωE i).le) (hfω hωE)
    exact (hdω hωE i).ne' hi0
  exact hE_pos.ne' (measure_mono_null (fun _ h ↦ not_not.mpr h) (ae_iff.mp hae))

end RankObstruction

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable abbrev yoeurpCoinProb : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable abbrev yoeurpTwoCoinProb : Measure (Fin 2 → Bool) :=
  Measure.pi fun _ : Fin 2 ↦ yoeurpCoinProb

private def coinJumpFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) where
  seq t := if (1 : ℝ≥0) ≤ t then inferInstance else ⊥
  mono' _ _ hst := by
    dsimp only; split_ifs with h1 h2 h2
    exacts [le_rfl, False.elim (h2 (h1.trans hst)), bot_le, le_rfl]
  le' _ := by split_ifs; exacts [le_rfl, bot_le]

private def coinJumpVal (b : Bool) : ℝ := if b then 1 else -1

private lemma integral_coinJumpVal : ∫ b, coinJumpVal b ∂yoeurpCoinProb = 0 := by
  simp only [yoeurpCoinProb, ProbabilityTheory.integral_bernoulliMeasure, coinJumpVal, smul_eq_mul]
  norm_num

private lemma strictlyPriorSigma_coinJump_one :
    coinJumpFiltration.strictlyPriorSigma (fun _ : Bool ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) = ⊥ := by
  rw [Filtration.strictlyPriorSigma_const]
  refine le_antisymm (sup_le (by simp [coinJumpFiltration]) (iSup₂_le fun s hs ↦ ?_)) bot_le
  simp [coinJumpFiltration, not_le.mpr hs]

private noncomputable def stieltjesDiracOne : StieltjesFunction ℝ where
  toFun x := if (1 : ℝ) ≤ x then 1 else 0
  mono' _ _ hxy := by dsimp only; split_ifs <;> linarith
  right_continuous' x := by
    by_cases hx : (1 : ℝ) ≤ x
    · rw [ContinuousWithinAt, ite_eq_left hx]
      exact tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
        fun y (hy : x ≤ y) ↦ (ite_eq_left (hx.trans hy)).symm)
    · push Not at hx; rw [ContinuousWithinAt, ite_eq_right (not_le.mpr hx)]
      exact tendsto_const_nhds.congr' (eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hx))
        fun y (hy : y < 1) ↦ (ite_eq_right (not_le.mpr hy)).symm)

/-- **Non-vacuity witness on `Bool`**: a fair-coin jump martingale `M` at deterministic time `1`
has identically zero `singleJumpCompensator`, satisfies `IsYoeurpDecomp ℱ P M 0 M 0`, and is not
totally inaccessible. -/
theorem exists_yoeurpDecomp_singleJump_bool :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool)) (P : Measure Bool)
      (ξ : Bool → ℝ) (M : ℝ≥0 → Bool → ℝ),
      Nontrivial Bool ∧ IsProbabilityMeasure P ∧ ξ true ≠ ξ false ∧
      M = singleJumpProcess (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) ξ ∧
      (∀ t b, singleJumpCompensator ℱ P (fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)) ξ t b = 0) ∧
      IsYoeurpDecomp ℱ P M 0 M 0 ∧ ¬ IsTotallyInaccessibleJumpProcess ℱ P M := by
  let ζ : Bool → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
  let M : ℝ≥0 → Bool → ℝ := singleJumpProcess ζ coinJumpVal
  have hce0 : yoeurpCoinProb[coinJumpVal | coinJumpFiltration.strictlyPriorSigma ζ] = 0 := by
    rw [strictlyPriorSigma_coinJump_one, condExp_bot' (μ := yoeurpCoinProb) (f := coinJumpVal)]
    ext b; simp [integral_coinJumpVal]
  have hcomp0 (t : ℝ≥0) (b : Bool) :
      singleJumpCompensator coinJumpFiltration yoeurpCoinProb ζ coinJumpVal t b = 0 := by
    rw [singleJumpCompensator_apply, hce0]; simp only [Pi.zero_apply, ite_self]
  have hM_adp : StronglyAdapted coinJumpFiltration M := fun t ↦ by
    by_cases ht : (1 : ℝ≥0) ≤ t
    · rw [show coinJumpFiltration t = (inferInstance : MeasurableSpace Bool) from ite_eq_left ht]
      exact (Measurable.of_discrete).stronglyMeasurable
    · rw [show coinJumpFiltration t = ⊥ from ite_eq_right ht,
        show M t = fun _ ↦ (0 : ℝ) from funext fun b ↦
          singleJumpProcess_of_lt (WithTop.coe_lt_coe.mpr (lt_of_not_ge ht))]
      exact stronglyMeasurable_const
  have hM_mg : Martingale M coinJumpFiltration yoeurpCoinProb := by
    have hsub := martingale_singleJumpProcess_sub_compensator
      (isAnnouncedStoppingTime_const_nnreal coinJumpFiltration 1) hM_adp
      (Integrable.of_finite : Integrable coinJumpVal yoeurpCoinProb)
    have heq : singleJumpProcess ζ coinJumpVal -
        singleJumpCompensator coinJumpFiltration yoeurpCoinProb ζ coinJumpVal = M := by
      ext t b; change singleJumpProcess ζ coinJumpVal t b - _ = M t b; rw [hcomp0 t b, sub_zero]
    rwa [heq] at hsub
  have hM_L2 : IsCenteredL2Martingale coinJumpFiltration yoeurpCoinProb 0 M :=
    ⟨⟨hM_mg, fun t ↦ MemLp.of_bound
        ((hM_adp t).mono (coinJumpFiltration.le t)).aestronglyMeasurable 1
        (.of_forall fun b ↦ by
          simp only [M, singleJumpProcess_apply, coinJumpVal]; split_ifs <;> norm_num)⟩,
      .of_forall fun b ↦ singleJumpProcess_of_lt (WithTop.coe_lt_coe.mpr zero_lt_one)⟩
  have hζ_pos (b : Bool) : ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ b := WithTop.coe_lt_coe.mpr zero_lt_one
  have hM_acc : IsAccessibleJumpProcess coinJumpFiltration yoeurpCoinProb M :=
    ⟨fun b ↦ isCadlag_singleJumpProcess ζ coinJumpVal b, fun _ ↦ ζ,
      fun _ ↦ isAccessibleStoppingTime_const_nnreal coinJumpFiltration yoeurpCoinProb 1,
      .of_forall fun b t hne ↦ by
        rw [show jumpProcess M t b = if ζ b = (t : WithTop ℝ≥0) then coinJumpVal b else 0 from
          jumpProcess_singleJumpProcess_eq_ite (hζ_pos b) t] at hne
        by_cases h1 : ζ b = (t : WithTop ℝ≥0)
        · exact ⟨0, h1⟩
        · exact False.elim (hne (ite_eq_right h1))⟩
  have hM_orth_ti : ∀ N : ℝ≥0 → Bool → ℝ,
      IsCenteredL2Martingale coinJumpFiltration yoeurpCoinProb 0 N →
      IsTotallyInaccessibleJumpProcess coinJumpFiltration yoeurpCoinProb N →
      IsStronglyOrthogonalMartingales coinJumpFiltration yoeurpCoinProb 0 M N := by
    intro N hN ⟨_, η, hη_ti, hN_cov⟩
    have hpos_sing (b : Bool) : yoeurpCoinProb {b} ≠ 0 := by
      cases b <;> simp [yoeurpCoinProb, ProbabilityTheory.bernoulliMeasure, ← NNReal.coe_ne_zero]
      norm_num
    have hN_zero (t : ℝ≥0) : ∀ b : Bool, N t b = 0 := by
      have hN_pre (s : ℝ≥0) (hs : s < 1) (b : Bool) : N s b = 0 := by
        have hm := hN.1.1.stronglyMeasurable s
        rw [show coinJumpFiltration s = ⊥ from ite_eq_right (not_le.mpr hs)] at hm
        have hconst (b₁ b₂ : Bool) : N s b₁ = N s b₂ := by
          rcases MeasurableSpace.measurableSet_bot_iff.mp
              (hm.measurable (measurableSet_singleton (N s b₁))) with hemp | huniv
          · exact False.elim (Set.notMem_empty b₁ (hemp ▸ (rfl : b₁ ∈ {b | N s b = N s b₁})))
          · exact (Set.eq_univ_iff_forall.mp huniv b₂).symm
        have hint : ∫ x, N s x ∂yoeurpCoinProb = 0 := hN.integral_eq_zero zero_le
        rw [show N s = fun _ ↦ N s b from funext fun x ↦ hconst x b] at hint; simpa using hint
      have hN_one (b : Bool) : N 1 b = 0 := by
        have hll0 : leftLimProcess N 1 b = 0 := by
          rw [leftLimProcess_apply]
          have hne : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
          exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr'
            (eventually_nhdsWithin_of_forall fun s hs ↦ (hN_pre s hs b).symm))
        have hcov_b : ∀ s : ℝ≥0, jumpProcess N s b ≠ 0 → ∃ n, η n b = (s : WithTop ℝ≥0) := by
          by_contra hnot
          exact hpos_sing b (measure_mono_null (Set.singleton_subset_iff.mpr hnot)
            (ae_iff.mp hN_cov))
        by_contra hne
        have hjne : jumpProcess N 1 b ≠ 0 := by
          rw [jumpProcess_apply, hll0, sub_zero]; exact hne
        obtain ⟨n, hn⟩ := hcov_b 1 hjne
        exact hpos_sing b (measure_mono_null (Set.singleton_subset_iff.mpr hn)
          ((hη_ti n).measure_eq_const_zero 1))
      by_cases ht : t < 1; · exact hN_pre t ht
      intro b
      have hmb : MeasurableSet[coinJumpFiltration 1] ({b} : Set Bool) := by
        rw [show coinJumpFiltration 1 = (inferInstance : MeasurableSpace Bool) from
          ite_eq_left le_rfl]; trivial
      have hset := hN.1.1.setIntegral_eq (le_of_not_gt ht) hmb
      rw [integral_singleton, integral_singleton, hN_one b, smul_zero, smul_eq_mul] at hset
      have hpos : yoeurpCoinProb.real {b} ≠ 0 := by
        cases b <;> simp [Measure.real, yoeurpCoinProb, ProbabilityTheory.bernoulliMeasure]
        norm_num
      exact (mul_eq_zero.mp hset.symm).resolve_left hpos
    have hprod_adp : StronglyAdapted coinJumpFiltration
        (fun t b ↦ M t b * N t b - M 0 b * N 0 b) := fun t ↦
      ((hM_adp t).mul (hN.1.1.stronglyMeasurable t)).sub
        (((hM_adp 0).mono (coinJumpFiltration.mono zero_le)).mul
          ((hN.1.1.stronglyMeasurable 0).mono (coinJumpFiltration.mono zero_le)))
    have hprod_mg := (martingale_zero ℝ coinJumpFiltration yoeurpCoinProb).congr hprod_adp
      fun t ↦ .of_forall fun b ↦ by simp [hN_zero t b, hN_zero 0 b]
    exact ⟨hM_L2.1, hN.1, hprod_mg⟩
  refine ⟨coinJumpFiltration, yoeurpCoinProb, coinJumpVal, M, inferInstance, inferInstance,
    by norm_num [coinJumpVal], rfl, hcomp0,
    ⟨isCenteredL2Martingale_zero _ _ 0, hM_L2, isCenteredL2Martingale_zero _ _ 0,
      fun _ ↦ continuous_const, hM_acc, isTotallyInaccessibleJumpProcess_zero _ _, hM_orth_ti,
      fun _ hN _ ↦ isStronglyOrthogonalMartingales_zero_left 0 hN.1,
      fun t ↦ .of_forall fun b ↦ by simp⟩, fun ⟨_, η, hη_ti, hcov⟩ ↦ ?_⟩
  have h1_jump (b : Bool) : jumpProcess M 1 b ≠ 0 := by
    rw [show jumpProcess M 1 b = if ζ b = ((1 : ℝ≥0) : WithTop ℝ≥0) then coinJumpVal b else 0 from
      jumpProcess_singleJumpProcess_eq_ite (hζ_pos b) 1, ite_eq_left rfl]
    cases b <;> norm_num [coinJumpVal]
  have hnull : yoeurpCoinProb (Set.univ : Set Bool) = 0 := by
    classical
    refine measure_mono_null
      (t := {b | ¬ (∀ t : ℝ≥0, jumpProcess M t b ≠ 0 → ∃ n, η n b = (t : WithTop ℝ≥0))} ∪
        ⋃ n : ℕ, {b | η n b = ((1 : ℝ≥0) : WithTop ℝ≥0)})
      (fun b _ ↦ if h : ∀ t : ℝ≥0, jumpProcess M t b ≠ 0 → ∃ n, η n b = (t : WithTop ℝ≥0)
        then let ⟨n, hn⟩ := h 1 (h1_jump b); Or.inr (mem_iUnion.mpr ⟨n, hn⟩) else Or.inl h)
      (measure_union_null (ae_iff.mp hcov)
        (measure_iUnion_null fun n ↦ (hη_ti n).measure_eq_const_zero 1))
  rw [measure_univ] at hnull; exact one_ne_zero hnull

/-- **Non-vacuity and separation witness on `ℝ`**: the `Exp(1)` default-indicator jump process
`t ↦ 1_{x.toNNReal ≤ t}` has a `P`-a.s. nonzero jump of size `1` at `x.toNNReal`, satisfies
`IsTotallyInaccessibleJumpProcess`, and fails `IsAccessibleJumpProcess`. -/
theorem exists_totallyInaccessibleJumpProcess_real :
    ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ)) (P : Measure ℝ)
      (Z : ℝ≥0 → ℝ → ℝ),
      Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
      (∀ᵐ x ∂P, ∃ t : ℝ≥0, jumpProcess Z t x ≠ 0) ∧
      IsTotallyInaccessibleJumpProcess ℱ P Z ∧ ¬ IsAccessibleJumpProcess ℱ P Z := by
  let τ : ℝ → ℝ≥0 := fun x ↦ x.toNNReal
  let hτ : Measurable τ := measurable_id.real_toNNReal
  let τW : ℝ → WithTop ℝ≥0 := fun x ↦ (τ x : WithTop ℝ≥0)
  let μ : Measure ℝ := ProbabilityTheory.expMeasure 1
  have hμ_prob : IsProbabilityMeasure μ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let Z : ℝ≥0 → ℝ → ℝ := singleJumpProcess τW (fun _ ↦ 1)
  have hpos : ∀ᵐ x ∂μ, (0 : ℝ) < x := TauCeti.Probability.ae_pos_expMeasure 1
  have hτ_pos : ∀ᵐ x ∂μ, ((0 : ℝ≥0) : WithTop ℝ≥0) < τW x :=
    hpos.mono fun x hx ↦ WithTop.coe_lt_coe.mpr (Real.toNNReal_pos.mpr hx)
  have hti := isTotallyInaccessibleStoppingTime_expOne.1
  have hjump (x : ℝ) (hx : ((0 : ℝ≥0) : WithTop ℝ≥0) < τW x) (t : ℝ≥0) :
      jumpProcess Z t x = if τW x = (t : WithTop ℝ≥0) then 1 else 0 :=
    jumpProcess_singleJumpProcess_eq_ite (ζ := τW) (ξ := fun _ ↦ (1 : ℝ)) hx t
  refine ⟨PaperLib.Probability.defaultFiltration hτ, μ, Z, inferInstance, hμ_prob, ?_, ?_, ?_⟩
  · refine hτ_pos.mono fun x hx ↦ ⟨τ x, ?_⟩
    rw [hjump x hx (τ x), ite_eq_left rfl]; exact one_ne_zero
  · refine ⟨fun x ↦ isCadlag_singleJumpProcess _ _ x, fun _ ↦ τW,
      fun _ ↦ hti, hτ_pos.mono fun x hx t ht ↦ ?_⟩
    rw [hjump x hx t] at ht
    by_cases h : τW x = (t : WithTop ℝ≥0)
    · exact ⟨0, h⟩
    · exact False.elim (ht (ite_eq_right h))
  · rintro ⟨_, ζ, hζ_acc, hcov⟩
    have hdisj (n : ℕ) : ∀ᵐ x ∂μ, ¬ (τW x = ζ n x ∧ τW x < ⊤) := ae_iff.mpr <| by
      simpa only [not_not] using hti.measure_eq_of_isAccessibleStoppingTime (hζ_acc n)
    have hbot : ∀ᵐ x ∂μ, False := by
      filter_upwards [hτ_pos, hcov, ae_all_iff.mpr hdisj] with x hx hcx hdx
      have hj : jumpProcess Z (τ x) x ≠ 0 := by
        rw [hjump x hx (τ x), ite_eq_left rfl]; exact one_ne_zero
      obtain ⟨n, hn⟩ := hcx (τ x) hj
      exact hdx n ⟨hn.symm, WithTop.coe_lt_top (τ x)⟩
    have huniv0 : μ Set.univ = 0 := by
      simpa only [not_false_eq_true, Set.ofPred_true] using ae_iff.mp hbot
    rw [measure_univ] at huniv0; exact one_ne_zero huniv0

/-- **Non-vacuity witness on `(Fin 2 → Bool)`**: two independent fair-coin jumps at `t = 1` have
non-singular discrete Stieltjes brackets `δ₁` vs `δ₁`, nonzero pure-jump covariation `[M, N]₁ ≠ 0`,
and three strictly positive diagonal bracket weights obstruct factorization through `Fin 2`. -/
theorem exists_indep_coin_jump_nonSingular_and_rankThree_obstruction :
    ∃ (P : Measure (Fin 2 → Bool)) (M N : ℝ≥0 → (Fin 2 → Bool) → ℝ)
      (A B : (Fin 2 → Bool) → StieltjesFunction ℝ),
      Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure P ∧
      (∀ ω, ¬ ((A ω).measure.restrict (Set.Ioc (0 : ℝ) 1) ⟂ₘ
        (B ω).measure.restrict (Set.Ioc (0 : ℝ) 1))) ∧
      (∀ ω, pureJumpBracket (jumpProcess M) (jumpProcess N) 1 ω ≠ 0) ∧
      ¬ ∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ),
        H * G * Hᵀ = Matrix.diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) := by
  let ζ : (Fin 2 → Bool) → WithTop ℝ≥0 := fun _ ↦ ((1 : ℝ≥0) : WithTop ℝ≥0)
  let M : ℝ≥0 → (Fin 2 → Bool) → ℝ := singleJumpProcess ζ fun ω ↦ coinJumpVal (ω 0)
  let N : ℝ≥0 → (Fin 2 → Bool) → ℝ := singleJumpProcess ζ fun ω ↦ coinJumpVal (ω 1)
  have hζ_pos (ω : Fin 2 → Bool) : ((0 : ℝ≥0) : WithTop ℝ≥0) < ζ ω :=
    WithTop.coe_lt_coe.mpr zero_lt_one
  have hdirac_pos : (stieltjesDiracOne.measure.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ ≠ 0 := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, stieltjesDiracOne.measure_Ioc]
    have h0 : stieltjesDiracOne 0 = 0 := ite_eq_right (by norm_num)
    have h1 : stieltjesDiracOne 1 = 1 := ite_eq_left le_rfl
    rw [h0, h1]; norm_num
  refine ⟨yoeurpTwoCoinProb, M, N, fun _ ↦ stieltjesDiracOne, fun _ ↦ stieltjesDiracOne,
    inferInstance, inferInstance, fun _ hms ↦ ?_, fun ω ↦ ?_,
    not_exists_matrix_factor_diagonal_pos (by decide) fun _ ↦ zero_lt_one⟩
  · rw [Measure.MutuallySingular.self_iff] at hms; exact hdirac_pos (by rw [hms]; rfl)
  · rw [pureJumpBracket_apply]
    have hterm (s : ℝ≥0) :
        (if s ≤ (1 : ℝ≥0) then jumpProcess M s ω * jumpProcess N s ω else 0) =
          if s = 1 then coinJumpVal (ω 0) * coinJumpVal (ω 1) else 0 := by
      rw [show jumpProcess M s ω = if ζ ω = (s : WithTop ℝ≥0) then coinJumpVal (ω 0) else 0 from
          jumpProcess_singleJumpProcess_eq_ite (hζ_pos ω) s,
        show jumpProcess N s ω = if ζ ω = (s : WithTop ℝ≥0) then coinJumpVal (ω 1) else 0 from
          jumpProcess_singleJumpProcess_eq_ite (hζ_pos ω) s]
      by_cases hs : s = 1
      · subst hs; simp [ζ]
      · have hne : ζ ω ≠ (s : WithTop ℝ≥0) := fun h ↦ hs (WithTop.coe_eq_coe.mp h).symm
        rw [ite_eq_right hne, zero_mul, ite_eq_right hs, ite_self]
    rw [tsum_congr hterm, tsum_ite_eq]
    have h0 : coinJumpVal (ω 0) ≠ 0 := by cases ω 0 <;> norm_num [coinJumpVal]
    have h1 : coinJumpVal (ω 1) ≠ 0 := by cases ω 1 <;> norm_num [coinJumpVal]
    exact mul_ne_zero h0 h1

end Witnesses

end MeasureTheory
