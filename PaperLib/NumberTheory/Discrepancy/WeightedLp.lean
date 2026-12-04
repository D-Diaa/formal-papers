module

public import PaperLib.NumberTheory.Discrepancy.Basic
public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Weighted $L_p$ Geometric Discrepancies and Complexity Predicates

Foundational theory of weighted local discrepancy and general parametric $L_p$ geometric
discrepancy for $p \in [1, \infty]$, minimal and inverse discrepancies across unconstrained,
non-negative, and QMC weight classes, curse of dimensionality and polynomial tractability
predicates, and star, extreme, and periodic weighted $L_p$-discrepancies.

## Main declarations

* `NumberTheory.Discrepancy.WeightConstraint`, `NumberTheory.Discrepancy.AdmissibleWeights`,
  `NumberTheory.Discrepancy.qmcWeights`: weight constraints (`unconstrained`, `nonneg`, `qmc`).
* `NumberTheory.Discrepancy.weightedLocalDiscrepancy`: weighted local discrepancy
  $\Delta_{\mathcal{P}, \mathcal{A}}(B) = \sum_{k} a_k \mathbf{1}_B(P_k) - \lambda(B)$.
* `NumberTheory.Discrepancy.weightedLpDiscrepancy`: general parametric $L_p$ discrepancy on a
  measurable parameter space $(\Omega, \mu)$ for $p \in [1, \infty]$.
* `NumberTheory.Discrepancy.minWeightedDiscrepancy`,
  `NumberTheory.Discrepancy.initWeightedDiscrepancy`,
  `NumberTheory.Discrepancy.invWeightedDiscrepancy`,
  `NumberTheory.Discrepancy.SuffersCurseOfDimensionality`,
  `NumberTheory.Discrepancy.IsDiscrepancyPolynomiallyTractable`: minimal, initial, inverse
  discrepancy, and information-based tractability / curse predicates.
* `NumberTheory.Discrepancy.orderedBoxDomain`,
  `NumberTheory.Discrepancy.weightedPeriodicIco`,
  `NumberTheory.Discrepancy.weightedPeriodicBox`,
  `NumberTheory.Discrepancy.weightedLpStarDiscrepancy`,
  `NumberTheory.Discrepancy.weightedLpExtremeDiscrepancy`,
  `NumberTheory.Discrepancy.weightedLpPeriodicDiscrepancy`: test-domain geometries and star,
  extreme, and periodic weighted $L_p$-discrepancies.
-/

public section

open Filter MeasureTheory Set
open PaperLib.MeasureTheory hiding zero_mem_unitCube
open scoped BigOperators ENNReal Topology

namespace NumberTheory.Discrepancy

/-! ### 1. Weight Constraints and Weighted Local Discrepancy -/

/-- Weight constraint mode for $N$-point quadrature / discrepancy rules: unconstrained real weights,
non-negative real weights $a_k \ge 0$, or quasi-Monte Carlo equal weights $a_k = 1 / N$. -/
inductive WeightConstraint : Type
  /-- Arbitrary real weights $a_k \in \mathbb{R}$. -/
  | unconstrained : WeightConstraint
  /-- Non-negative real weights $a_k \ge 0$. -/
  | nonneg : WeightConstraint
  /-- Equal quasi-Monte Carlo weights $a_k = 1 / N$. -/
  | qmc : WeightConstraint
  deriving DecidableEq, Repr

/-- Canonical quasi-Monte Carlo equal weights $a_k = 1 / N$. -/
noncomputable def qmcWeights (N : ℕ) : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹

theorem qmcWeights_def (N : ℕ) : qmcWeights N = fun _ ↦ (N : ℝ)⁻¹ := by rfl

@[simp]
theorem qmcWeights_apply (N : ℕ) (k : Fin N) : qmcWeights N k = (N : ℝ)⁻¹ := by rfl

/-- Admissibility predicate for weight vector `A : Fin N → ℝ` under constraint `w`. -/
def AdmissibleWeights (w : WeightConstraint) (N : ℕ) (A : Fin N → ℝ) : Prop :=
  match w with
  | .unconstrained => True
  | .nonneg => ∀ k : Fin N, 0 ≤ A k
  | .qmc => A = qmcWeights N

theorem admissibleWeights_def (w : WeightConstraint) (N : ℕ) (A : Fin N → ℝ) :
    AdmissibleWeights w N A =
      match w with
      | .unconstrained => True
      | .nonneg => ∀ k : Fin N, 0 ≤ A k
      | .qmc => A = qmcWeights N := by rfl

@[simp]
theorem admissibleWeights_unconstrained (N : ℕ) (A : Fin N → ℝ) :
    AdmissibleWeights .unconstrained N A ↔ True := by rfl

@[simp]
theorem admissibleWeights_nonneg (N : ℕ) (A : Fin N → ℝ) :
    AdmissibleWeights .nonneg N A ↔ ∀ k : Fin N, 0 ≤ A k := by rfl

@[simp]
theorem admissibleWeights_qmc (N : ℕ) (A : Fin N → ℝ) :
    AdmissibleWeights .qmc N A ↔ A = qmcWeights N := by rfl

theorem admissibleWeights_qmc_imp_nonneg {N : ℕ} {A : Fin N → ℝ}
    (hA : AdmissibleWeights .qmc N A) : AdmissibleWeights .nonneg N A := by
  rw [admissibleWeights_qmc] at hA
  rw [hA, admissibleWeights_nonneg]
  intro k; simp [inv_nonneg]

theorem admissibleWeights_nonneg_imp_unconstrained {N : ℕ} {A : Fin N → ℝ}
    (_hA : AdmissibleWeights .nonneg N A) : AdmissibleWeights .unconstrained N A := trivial

/-- Weighted local discrepancy
$\Delta_{\mathcal{P}, \mathcal{A}}(B) = \sum_{k=0}^{N-1} a_k \mathbf{1}_B(P_k) - \lambda(B)$. -/
noncomputable def weightedLocalDiscrepancy {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) (B : Set (Fin d → ℝ)) : ℝ :=
  (∑ k : Fin N, A k * B.indicator (1 : (Fin d → ℝ) → ℝ) (P k)) - volume.real B

theorem weightedLocalDiscrepancy_def {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) (B : Set (Fin d → ℝ)) :
    weightedLocalDiscrepancy P A B =
      (∑ k : Fin N, A k * B.indicator (1 : (Fin d → ℝ) → ℝ) (P k)) - volume.real B := by rfl

@[simp]
theorem weightedLocalDiscrepancy_empty {d N : ℕ} (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    weightedLocalDiscrepancy P A (∅ : Set (Fin d → ℝ)) = 0 := by
  simp [weightedLocalDiscrepancy_def]

theorem weightedLocalDiscrepancy_zero_points {d : ℕ} (P : Fin 0 → Fin d → ℝ) (A : Fin 0 → ℝ)
    (B : Set (Fin d → ℝ)) : weightedLocalDiscrepancy P A B = -volume.real B := by
  simp [weightedLocalDiscrepancy_def]

theorem weightedLocalDiscrepancy_qmc {d N : ℕ} (hN : N ≠ 0)
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    weightedLocalDiscrepancy P (qmcWeights N) B =
      -(BracketingCover.normLocalDiscrepancy P B) := by
  rw [weightedLocalDiscrepancy_def, BracketingCover.normLocalDiscrepancy_eq_sub P B hN,
    cast_pointCount_eq_sum_indicator]
  simp only [qmcWeights_apply, ← Finset.mul_sum, div_eq_inv_mul, neg_sub]

theorem weightedLocalDiscrepancy_qmc_eq_localDiscrepancy_div {d N : ℕ} (hN : N ≠ 0)
    (P : Fin N → Fin d → ℝ) (B : Set (Fin d → ℝ)) :
    weightedLocalDiscrepancy P (qmcWeights N) B = localDiscrepancy P B / (N : ℝ) := by
  rw [weightedLocalDiscrepancy_qmc hN, BracketingCover.normLocalDiscrepancy_def, neg_neg]

theorem abs_weightedLocalDiscrepancy_le {d N : ℕ}
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) (B : Set (Fin d → ℝ)) :
    |weightedLocalDiscrepancy P A B| ≤ (∑ k : Fin N, |A k|) + volume.real B := by
  rw [weightedLocalDiscrepancy_def]
  refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq (abs_of_nonneg measureReal_nonneg)))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  by_cases h : P k ∈ B <;> simp [h]

theorem weightedLocalDiscrepancy_comp_equiv {d M N : ℕ} (P : Fin N → Fin d → ℝ)
    (A : Fin N → ℝ) (B : Set (Fin d → ℝ)) (e : Fin M ≃ Fin N) :
    weightedLocalDiscrepancy (P ∘ e) (A ∘ e) B = weightedLocalDiscrepancy P A B := by
  simp only [weightedLocalDiscrepancy_def, Function.comp_apply]
  congr 1
  exact e.sum_comp fun k ↦ A k * B.indicator (1 : (Fin d → ℝ) → ℝ) (P k)

/-! ### 2. Parametric $L_p$ Discrepancy, Minimal/Inverse Discrepancy, and Complexity -/

/-- Parametric weighted $L_p$ discrepancy over a measurable parameter space `(Ω, μ)` indexing
test sets `B : Ω → Set (Fin d → ℝ)`, for any `p : ℝ≥0∞` (finite `p ∈ [1, ∞)` or `p = ⊤`). -/
noncomputable def weightedLpDiscrepancy {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (μ : Measure Ω) (B : Ω → Set (Fin d → ℝ)) (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) : ℝ :=
  (eLpNorm (fun ω : Ω ↦ weightedLocalDiscrepancy P A (B ω)) p μ).toReal

theorem weightedLpDiscrepancy_def {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (μ : Measure Ω) (B : Ω → Set (Fin d → ℝ)) (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    weightedLpDiscrepancy μ B p P A =
      (eLpNorm (fun ω : Ω ↦ weightedLocalDiscrepancy P A (B ω)) p μ).toReal := by rfl

theorem weightedLpDiscrepancy_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} (μ : Measure Ω) (B : Ω → Set (Fin d → ℝ)) (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    0 ≤ weightedLpDiscrepancy μ B p P A := ENNReal.toReal_nonneg

theorem weightedLpDiscrepancy_zero_points {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (μ : Measure Ω) (B : Ω → Set (Fin d → ℝ)) (p : ℝ≥0∞)
    (P : Fin 0 → Fin d → ℝ) (A : Fin 0 → ℝ) :
    weightedLpDiscrepancy μ B p P A =
      (eLpNorm (fun ω : Ω ↦ volume.real (B ω)) p μ).toReal := by
  rw [weightedLpDiscrepancy_def]
  have hfn : (fun ω : Ω ↦ weightedLocalDiscrepancy P A (B ω)) =
      -(fun ω : Ω ↦ volume.real (B ω)) := by
    ext ω; exact weightedLocalDiscrepancy_zero_points P A (B ω)
  rw [hfn, eLpNorm_neg]

theorem weightedLpDiscrepancy_eq_rpow {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} {μ : Measure Ω} {B : Ω → Set (Fin d → ℝ)} {p : ℝ} (hp : 0 < p)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ)
    (hm : AEStronglyMeasurable (fun ω : Ω ↦ weightedLocalDiscrepancy P A (B ω)) μ)
    (hint : Integrable (fun ω : Ω ↦ |weightedLocalDiscrepancy P A (B ω)| ^ p) μ) :
    weightedLpDiscrepancy μ B (ENNReal.ofReal p) P A =
      (∫ ω : Ω, |weightedLocalDiscrepancy P A (B ω)| ^ p ∂μ) ^ p⁻¹ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [weightedLpDiscrepancy_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm]
  simp only [ENNReal.toReal_ofReal hp.le, Real.eNorm_eq_ofReal_abs, one_div]
  have hlint : ∫⁻ ω : Ω, ENNReal.ofReal (|weightedLocalDiscrepancy P A (B ω)|) ^ p ∂μ =
      ENNReal.ofReal (∫ ω : Ω, |weightedLocalDiscrepancy P A (B ω)| ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le
  rw [hlint, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)]

theorem weightedLpDiscrepancy_rpow_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {d N : ℕ} {μ : Measure Ω} {B : Ω → Set (Fin d → ℝ)} {p : ℝ} (hp : 0 < p)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ)
    (hm : AEStronglyMeasurable (fun ω : Ω ↦ weightedLocalDiscrepancy P A (B ω)) μ)
    (hint : Integrable (fun ω : Ω ↦ |weightedLocalDiscrepancy P A (B ω)| ^ p) μ) :
    (weightedLpDiscrepancy μ B (ENNReal.ofReal p) P A) ^ p =
      ∫ ω : Ω, |weightedLocalDiscrepancy P A (B ω)| ^ p ∂μ := by
  rw [weightedLpDiscrepancy_eq_rpow hp P A hm hint,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Minimal weighted discrepancy $\mathrm{disc}^{\bullet}(N, d)$ for weight constraint `w`,
taking the infimum over all $N$-point sets in $[0, 1)^d$ and admissible weights. -/
noncomputable def minWeightedDiscrepancy {d : ℕ} (w : WeightConstraint)
    (D : ∀ N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) (N : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧
    ∃ A : Fin N → ℝ, AdmissibleWeights w N A ∧ D N P A = r}

theorem minWeightedDiscrepancy_def {d : ℕ} (w : WeightConstraint)
    (D : ∀ N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) (N : ℕ) :
    minWeightedDiscrepancy w D N =
      sInf {r : ℝ | ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧
        ∃ A : Fin N → ℝ, AdmissibleWeights w N A ∧ D N P A = r} := by rfl

private lemma zero_mem_unitCube (d : ℕ) : (0 : Fin d → ℝ) ∈ unitCube d :=
  mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩

theorem minWeightedDiscrepancy_nonneg {d : ℕ} (w : WeightConstraint)
    {D : ∀ N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hnn : ∀ N P A, 0 ≤ D N P A) (N : ℕ) :
    0 ≤ minWeightedDiscrepancy w D N := by
  rw [minWeightedDiscrepancy_def]
  refine le_csInf ?_ ?_
  · refine ⟨D N (fun _ ↦ 0) (qmcWeights N), fun _ ↦ 0, fun _ ↦ zero_mem_unitCube d,
      qmcWeights N, ?_, rfl⟩
    cases w <;> simp [admissibleWeights_def]
  · rintro r ⟨P, _, A, _, rfl⟩; exact hnn N P A

theorem minWeightedDiscrepancy_le {d : ℕ} {w : WeightConstraint}
    {D : ∀ N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hnn : ∀ N P A, 0 ≤ D N P A) {N : ℕ}
    {P : Fin N → Fin d → ℝ} (hP : ∀ k, P k ∈ unitCube d)
    {A : Fin N → ℝ} (hA : AdmissibleWeights w N A) :
    minWeightedDiscrepancy w D N ≤ D N P A := by
  rw [minWeightedDiscrepancy_def]
  exact csInf_le ⟨0, by rintro _ ⟨P', _, A', _, rfl⟩; exact hnn N P' A'⟩ ⟨P, hP, A, hA, rfl⟩

theorem le_minWeightedDiscrepancy_iff {d : ℕ} {w : WeightConstraint}
    {D : ∀ N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hnn : ∀ N P A, 0 ≤ D N P A) {N : ℕ} {r : ℝ} :
    r ≤ minWeightedDiscrepancy w D N ↔
      ∀ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ unitCube d) →
        ∀ A : Fin N → ℝ, AdmissibleWeights w N A → r ≤ D N P A := by
  refine ⟨fun h P hP A hA ↦ h.trans (minWeightedDiscrepancy_le hnn hP hA), fun h ↦ ?_⟩
  rw [minWeightedDiscrepancy_def]
  refine le_csInf ?_ ?_
  · refine ⟨D N (fun _ ↦ 0) (qmcWeights N), fun _ ↦ 0, fun _ ↦ zero_mem_unitCube d,
      qmcWeights N, ?_, rfl⟩
    cases w <;> simp [admissibleWeights_def]
  · rintro _ ⟨P, hP, A, hA, rfl⟩; exact h P hP A hA

theorem minWeightedDiscrepancy_unconstrained_le_nonneg {d : ℕ}
    {D : ∀ N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hnn : ∀ N P A, 0 ≤ D N P A) (N : ℕ) :
    minWeightedDiscrepancy .unconstrained D N ≤ minWeightedDiscrepancy .nonneg D N := by
  rw [minWeightedDiscrepancy_def (w := .nonneg)]
  refine le_csInf ?_ ?_
  · exact ⟨_, fun _ ↦ 0, fun _ ↦ zero_mem_unitCube d, qmcWeights N,
      admissibleWeights_qmc_imp_nonneg rfl, rfl⟩
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    exact minWeightedDiscrepancy_le hnn hP (admissibleWeights_nonneg_imp_unconstrained hA)

theorem minWeightedDiscrepancy_nonneg_le_qmc {d : ℕ}
    {D : ∀ N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hnn : ∀ N P A, 0 ≤ D N P A) (N : ℕ) :
    minWeightedDiscrepancy .nonneg D N ≤ minWeightedDiscrepancy .qmc D N := by
  rw [minWeightedDiscrepancy_def (w := .qmc)]
  refine le_csInf ?_ ?_
  · exact ⟨_, fun _ ↦ 0, fun _ ↦ zero_mem_unitCube d, qmcWeights N, rfl, rfl⟩
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    exact minWeightedDiscrepancy_le hnn hP (admissibleWeights_qmc_imp_nonneg hA)

/-- Initial weighted discrepancy $\mathrm{disc}(0, d)$ (at $N = 0$ points). -/
noncomputable def initWeightedDiscrepancy
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) (d : ℕ) : ℝ :=
  D d 0 Fin.elim0 Fin.elim0

theorem initWeightedDiscrepancy_def
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) (d : ℕ) :
    initWeightedDiscrepancy D d = D d 0 Fin.elim0 Fin.elim0 := by rfl

theorem minWeightedDiscrepancy_zero_eq {d : ℕ} (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) :
    minWeightedDiscrepancy w (D d) 0 = initWeightedDiscrepancy D d := by
  rw [minWeightedDiscrepancy_def, initWeightedDiscrepancy_def]
  have hset : {r : ℝ | ∃ P : Fin 0 → Fin d → ℝ, (∀ k, P k ∈ unitCube d) ∧
      ∃ A : Fin 0 → ℝ, AdmissibleWeights w 0 A ∧ D d 0 P A = r} =
      {D d 0 Fin.elim0 Fin.elim0} := by
    ext r; constructor
    · rintro ⟨P, _, A, _, rfl⟩
      rw [Subsingleton.elim P Fin.elim0, Subsingleton.elim A Fin.elim0]; rfl
    · rintro rfl
      refine ⟨Fin.elim0, fun k ↦ Fin.elim0 k, Fin.elim0, ?_, rfl⟩
      cases w with
      | unconstrained => trivial
      | nonneg => exact fun k ↦ Fin.elim0 k
      | qmc => exact Subsingleton.elim _ _
  rw [hset, csInf_singleton]

/-- Inverse discrepancy
$N_{\mathrm{disc}}^{\bullet}(\varepsilon, d) =
\inf \{N \in \mathbb{Z}_{\ge 1} : \mathrm{disc}^{\bullet}(N, d) \le
\varepsilon\,\mathrm{disc}(0, d)\} \in \mathbb{N}_\infty$. -/
noncomputable def invWeightedDiscrepancy (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) (ε : ℝ) (d : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ N : ℕ, 1 ≤ N ∧ m = (N : ℕ∞) ∧
    minWeightedDiscrepancy w (D d) N ≤ ε * initWeightedDiscrepancy D d}

theorem invWeightedDiscrepancy_def (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) (ε : ℝ) (d : ℕ) :
    invWeightedDiscrepancy w D ε d =
      sInf {m : ℕ∞ | ∃ N : ℕ, 1 ≤ N ∧ m = (N : ℕ∞) ∧
        minWeightedDiscrepancy w (D d) N ≤ ε * initWeightedDiscrepancy D d} := by rfl

theorem one_le_invWeightedDiscrepancy (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) (ε : ℝ) (d : ℕ) :
    1 ≤ invWeightedDiscrepancy w D ε d := by
  rw [invWeightedDiscrepancy_def]
  exact le_sInf fun _ ⟨_, hN, hm, _⟩ ↦ hm ▸ Nat.one_le_cast.mpr hN

theorem invWeightedDiscrepancy_le {w : WeightConstraint}
    {D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ} {ε : ℝ} {d N : ℕ}
    (hN : 1 ≤ N) (h : minWeightedDiscrepancy w (D d) N ≤ ε * initWeightedDiscrepancy D d) :
    invWeightedDiscrepancy w D ε d ≤ (N : ℕ∞) := by
  rw [invWeightedDiscrepancy_def]
  exact sInf_le ⟨N, hN, rfl, h⟩

theorem invWeightedDiscrepancy_anti {w : WeightConstraint}
    {D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hinit : ∀ d, 0 ≤ initWeightedDiscrepancy D d) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (d : ℕ) :
    invWeightedDiscrepancy w D ε₂ d ≤ invWeightedDiscrepancy w D ε₁ d := by
  rw [invWeightedDiscrepancy_def]
  exact le_sInf fun _ ⟨N, hN, hm, h⟩ ↦ hm ▸ invWeightedDiscrepancy_le hN
    (h.trans (mul_le_mul_of_nonneg_right hε (hinit d)))

theorem le_invWeightedDiscrepancy_of_forall {w : WeightConstraint}
    {D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ} {ε : ℝ} {d : ℕ} {M : ℝ}
    (h : ∀ N : ℕ, 1 ≤ N →
      minWeightedDiscrepancy w (D d) N ≤ ε * initWeightedDiscrepancy D d → M ≤ (N : ℝ)) :
    ENNReal.ofReal M ≤ (invWeightedDiscrepancy w D ε d : ℝ≥0∞) := by
  by_cases hne : invWeightedDiscrepancy w D ε d = ⊤
  · simp [hne]
  · obtain ⟨N₀, hN₀, h₀⟩ : ∃ N : ℕ, 1 ≤ N ∧
        minWeightedDiscrepancy w (D d) N ≤ ε * initWeightedDiscrepancy D d := by
      by_contra! hall
      have hemp : {m : ℕ∞ | ∃ N : ℕ, 1 ≤ N ∧ m = (N : ℕ∞) ∧
          minWeightedDiscrepancy w (D d) N ≤ ε * initWeightedDiscrepancy D d} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨N, hN, _, hN'⟩ ↦ (hall N hN).not_ge hN'
      exact hne (by rw [invWeightedDiscrepancy_def, hemp, sInf_empty])
    rcases csInf_mem (s := {m : ℕ∞ | ∃ N : ℕ, 1 ≤ N ∧ m = (N : ℕ∞) ∧
        minWeightedDiscrepancy w (D d) N ≤ ε * initWeightedDiscrepancy D d})
      ⟨(N₀ : ℕ∞), N₀, hN₀, rfl, h₀⟩ with ⟨N, hN, hm, hle⟩
    rw [invWeightedDiscrepancy_def, hm]
    simpa using ENNReal.ofReal_le_ofReal (h N hN hle)

theorem invWeightedDiscrepancy_unconstrained_le_nonneg
    {D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hnn : ∀ d N P A, 0 ≤ D d N P A) (ε : ℝ) (d : ℕ) :
    invWeightedDiscrepancy .unconstrained D ε d ≤ invWeightedDiscrepancy .nonneg D ε d := by
  rw [invWeightedDiscrepancy_def (w := .nonneg)]
  exact le_sInf fun _ ⟨N, hN, hm, h⟩ ↦ hm ▸ invWeightedDiscrepancy_le hN
    ((minWeightedDiscrepancy_unconstrained_le_nonneg (hnn d) N).trans h)

theorem invWeightedDiscrepancy_nonneg_le_qmc
    {D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hnn : ∀ d N P A, 0 ≤ D d N P A) (ε : ℝ) (d : ℕ) :
    invWeightedDiscrepancy .nonneg D ε d ≤ invWeightedDiscrepancy .qmc D ε d := by
  rw [invWeightedDiscrepancy_def (w := .qmc)]
  exact le_sInf fun _ ⟨N, hN, hm, h⟩ ↦ hm ▸ invWeightedDiscrepancy_le hN
    ((minWeightedDiscrepancy_nonneg_le_qmc (hnn d) N).trans h)

/-- Curse of dimensionality for a weighted discrepancy family `D` under weight constraint `w`:
there exist $\varepsilon \in (0, 1)$ and $C > 1$ such that
$N_{\mathrm{disc}}^{\bullet}(\varepsilon, d) \ge C^d$ for infinitely many $d \in \mathbb{N}$. -/
def SuffersCurseOfDimensionality (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (1 : ℝ),
    Set.Infinite {d : ℕ | ENNReal.ofReal (C ^ d) ≤ (invWeightedDiscrepancy w D ε d : ℝ≥0∞)}

theorem suffersCurseOfDimensionality_def (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) :
    SuffersCurseOfDimensionality w D =
      (∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (1 : ℝ), Set.Infinite
        {d : ℕ | ENNReal.ofReal (C ^ d) ≤ (invWeightedDiscrepancy w D ε d : ℝ≥0∞)}) := by rfl

@[simp]
theorem suffersCurseOfDimensionality_iff (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) :
    SuffersCurseOfDimensionality w D ↔
      ∃ ε ∈ Set.Ioo (0 : ℝ) 1, ∃ C > (1 : ℝ), Set.Infinite
        {d : ℕ | ENNReal.ofReal (C ^ d) ≤ (invWeightedDiscrepancy w D ε d : ℝ≥0∞)} := by rfl

theorem suffersCurseOfDimensionality_of_exponential_lower_bound {w : WeightConstraint}
    {D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ} {C : ℝ} (hC : 1 < C)
    (hbound : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal (C ^ d * (1 - 2 * ε)) ≤ (invWeightedDiscrepancy w D ε d : ℝ≥0∞)) :
    SuffersCurseOfDimensionality w D := by
  refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, (1 + C) / 2, by linarith, ?_⟩
  have hlt : (1 + C) / 2 < C := by linarith
  have hratio : 1 < C / ((1 + C) / 2) := (one_lt_div (by linarith)).mpr hlt
  obtain ⟨d₀, hd₀⟩ := pow_unbounded_of_one_lt (2 : ℝ) hratio
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  let d := max (max d₀ M + 1) 1
  refine ⟨d, ?_, by omega⟩
  have h1 : 1 ≤ d := le_max_right _ _
  have hd₀_lt : d₀ < d := by omega
  have hpow : (2 : ℝ) ≤ (C / ((1 + C) / 2)) ^ d := by
    have hlt_pow : (2 : ℝ) < (C / ((1 + C) / 2)) ^ d₀ := hd₀
    exact hlt_pow.le.trans (pow_le_pow_right₀ hratio.le hd₀_lt.le)
  have hle : ((1 + C) / 2) ^ d ≤ C ^ d * (1 - 2 * (1 / 4 : ℝ)) := by
    have hpos : (0 : ℝ) < ((1 + C) / 2) ^ d := by positivity
    rw [div_pow, le_div_iff₀ hpos] at hpow
    linarith
  have hbd := hbound d h1 (1 / 4) ⟨by norm_num, by norm_num⟩
  exact (ENNReal.ofReal_le_ofReal hle).trans hbd

/-- Polynomial tractability for a weighted discrepancy family `D` under weight constraint `w`:
there exist constants $C \ge 0$, $\sigma > 0$, $\tau \ge 0$ such that
$N_{\mathrm{disc}}^{\bullet}(\varepsilon, d) \le C d^\tau \varepsilon^{-\sigma}$
for all $d \ge 1$ and $\varepsilon \in (0, 1)$. -/
def IsDiscrepancyPolynomiallyTractable (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ σ > (0 : ℝ), ∃ τ ≥ (0 : ℝ),
    ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (invWeightedDiscrepancy w D ε d : ℝ≥0∞) ≤ ENNReal.ofReal (C * (d : ℝ) ^ τ * ε⁻¹ ^ σ)

theorem isDiscrepancyPolynomiallyTractable_def (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) :
    IsDiscrepancyPolynomiallyTractable w D =
      (∃ C ≥ (0 : ℝ), ∃ σ > (0 : ℝ), ∃ τ ≥ (0 : ℝ),
        ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (invWeightedDiscrepancy w D ε d : ℝ≥0∞) ≤
            ENNReal.ofReal (C * (d : ℝ) ^ τ * ε⁻¹ ^ σ)) := by rfl

@[simp]
theorem isDiscrepancyPolynomiallyTractable_iff (w : WeightConstraint)
    (D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ) :
    IsDiscrepancyPolynomiallyTractable w D ↔
      ∃ C ≥ (0 : ℝ), ∃ σ > (0 : ℝ), ∃ τ ≥ (0 : ℝ),
        ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          (invWeightedDiscrepancy w D ε d : ℝ≥0∞) ≤
            ENNReal.ofReal (C * (d : ℝ) ^ τ * ε⁻¹ ^ σ) := by rfl

theorem not_isDiscrepancyPolynomiallyTractable_of_curse {w : WeightConstraint}
    {D : ∀ d N : ℕ, (Fin N → Fin d → ℝ) → (Fin N → ℝ) → ℝ}
    (hcurse : SuffersCurseOfDimensionality w D) :
    ¬ IsDiscrepancyPolynomiallyTractable w D := by
  rintro ⟨M, hM, σ, hσ, τ, hτ, hpt⟩
  rcases hcurse with ⟨ε, hε, C, hC, hinf⟩
  have hKpos : 0 < M * ε⁻¹ ^ σ := by
    by_cases hM0 : M = 0
    · obtain ⟨d, _, hd_gt⟩ := hinf.exists_gt 1
      have h1 : 1 ≤ (invWeightedDiscrepancy w D ε d : ℝ≥0∞) := by
        exact_mod_cast one_le_invWeightedDiscrepancy w D ε d
      have h0 : (invWeightedDiscrepancy w D ε d : ℝ≥0∞) ≤ 0 := by
        simpa [hM0] using hpt d (by omega) ε hε
      exact absurd (h1.trans h0) (by norm_num)
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      have hεinv : 0 < ε⁻¹ ^ σ := Real.rpow_pos_of_pos (inv_pos.mpr hε.1) σ
      exact mul_pos hMpos hεinv
  let K : ℝ := M * ε⁻¹ ^ σ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℝ) > τ := exists_nat_gt τ
  have hlog : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (k : ℝ) / C ^ d) atTop (nhds 0) := by
    simpa [Real.rpow_natCast] using tendsto_pow_const_div_const_pow_of_one_lt k hC
  have hlt_ev : ∀ᶠ d : ℕ in atTop, K * (d : ℝ) ^ k < C ^ d := by
    have h0 : ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ (k : ℝ) / C ^ d < (2 * K)⁻¹ :=
      hlog.eventually_lt_const (inv_pos.mpr (by linarith))
    filter_upwards [h0, eventually_ge_atTop 1] with d hd1 _
    have hCpos : 0 < C ^ d := pow_pos (by linarith) d
    rw [Real.rpow_natCast, div_lt_iff₀ hCpos] at hd1
    have hmul : K * (d : ℝ) ^ k < K * ((2 * K)⁻¹ * C ^ d) :=
      mul_lt_mul_of_pos_left hd1 hKpos
    have hrhs : K * ((2 * K)⁻¹ * C ^ d) = (1 / 2 : ℝ) * C ^ d := by
      rw [← mul_assoc, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul, one_div]
    linarith
  rw [Filter.eventually_atTop] at hlt_ev
  rcases hlt_ev with ⟨D₀, hD₀⟩
  obtain ⟨d, hd_mem, hd_gt⟩ := hinf.exists_gt (max D₀ 1)
  have hd1 : 1 ≤ d := by omega
  have hdD₀ : D₀ ≤ d := by omega
  have hptd := hpt d hd1 ε hε
  have h1 : ENNReal.ofReal (C ^ d) ≤ ENNReal.ofReal (K * (d : ℝ) ^ τ) := by
    refine (hd_mem.trans hptd).trans_eq ?_
    congr 1; dsimp only [K]; ring
  have h2 : C ^ d ≤ K * (d : ℝ) ^ τ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have h3 : (d : ℝ) ^ τ ≤ (d : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd1) hk.le
  have h4 : K * (d : ℝ) ^ τ ≤ K * (d : ℝ) ^ k := mul_le_mul_of_nonneg_left h3 hKpos.le
  exact (hD₀ d hdD₀).not_ge (h2.trans h4)

/-! ### 3. Star, Extreme, and Periodic Weighted $L_p$ Discrepancies -/

/-- The ordered-box triangle domain $\mathbb{D}_d = \{(\mathbf{x}, \mathbf{y}) \in [0, 1]^{2d} :
\mathbf{x} \le \mathbf{y}\}$. -/
def orderedBoxDomain (d : ℕ) : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
  {q | q.1 ∈ BracketingCover.closedUnitCube d ∧ q.2 ∈ BracketingCover.closedUnitCube d ∧
    ∀ i : Fin d, q.1 i ≤ q.2 i}

theorem orderedBoxDomain_def (d : ℕ) :
    orderedBoxDomain d = {q : (Fin d → ℝ) × (Fin d → ℝ) |
      q.1 ∈ BracketingCover.closedUnitCube d ∧ q.2 ∈ BracketingCover.closedUnitCube d ∧
        ∀ i : Fin d, q.1 i ≤ q.2 i} := by rfl

@[simp]
theorem mem_orderedBoxDomain_iff {d : ℕ} {q : (Fin d → ℝ) × (Fin d → ℝ)} :
    q ∈ orderedBoxDomain d ↔
      q.1 ∈ BracketingCover.closedUnitCube d ∧ q.2 ∈ BracketingCover.closedUnitCube d ∧
        ∀ i : Fin d, q.1 i ≤ q.2 i := by rfl

@[measurability]
theorem measurableSet_orderedBoxDomain (d : ℕ) : MeasurableSet (orderedBoxDomain d) := by
  have hEq : orderedBoxDomain d =
      ((BracketingCover.closedUnitCube d) ×ˢ (BracketingCover.closedUnitCube d)) ∩
        ⋂ i : Fin d, {q : (Fin d → ℝ) × (Fin d → ℝ) | q.1 i ≤ q.2 i} := by
    ext q
    simp [orderedBoxDomain_def, Set.mem_prod, Set.mem_iInter, and_assoc]
  rw [hEq]
  refine ((BracketingCover.measurableSet_closedUnitCube d).prod
    (BracketingCover.measurableSet_closedUnitCube d)).inter (MeasurableSet.iInter fun i ↦ ?_)
  exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd)

/-- 1D periodic half-open interval $I(x, y)$ matching $I(x, x) = \emptyset$ (`[x, y)` for $x \le y$,
`[0, y) ∪ [x, 1)` for $x > y$). -/
noncomputable def weightedPeriodicIco (x y : ℝ) : Set ℝ :=
  if x ≤ y then Set.Ico x y else Set.Ico 0 y ∪ Set.Ico x 1

theorem weightedPeriodicIco_def (x y : ℝ) :
    weightedPeriodicIco x y = if x ≤ y then Set.Ico x y else Set.Ico 0 y ∪ Set.Ico x 1 := by rfl

@[simp]
theorem mem_weightedPeriodicIco {x y z : ℝ} :
    z ∈ weightedPeriodicIco x y ↔
      if x ≤ y then z ∈ Set.Ico x y else z ∈ Set.Ico 0 y ∪ Set.Ico x 1 := by
  rw [weightedPeriodicIco_def]; split_ifs <;> simp

@[simp]
theorem weightedPeriodicIco_self (x : ℝ) : weightedPeriodicIco x x = ∅ := by
  simp [weightedPeriodicIco_def]

theorem weightedPeriodicIco_eq_periodicIco_of_ne {x y : ℝ} (hne : x ≠ y) :
    weightedPeriodicIco x y = periodicIco x y := by
  rw [weightedPeriodicIco_def, periodicIco_def]
  rcases lt_trichotomy x y with hlt | heq | hgt
  · simp [hlt, hlt.le]
  · exact absurd heq hne
  · simp [hgt.not_gt, hgt.not_ge, Set.union_comm]

@[measurability]
theorem measurableSet_weightedPeriodicIco (x y : ℝ) :
    MeasurableSet (weightedPeriodicIco x y) := by
  rw [weightedPeriodicIco_def]; split_ifs
  · exact measurableSet_Ico
  · exact measurableSet_Ico.union measurableSet_Ico

/-- Multidimensional periodic half-open box $B(\mathbf{x}, \mathbf{y}) =
\prod_{i=1}^d I(x_i, y_i)$. -/
noncomputable def weightedPeriodicBox {d : ℕ} (x y : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ weightedPeriodicIco (x i) (y i)

theorem weightedPeriodicBox_def {d : ℕ} (x y : Fin d → ℝ) :
    weightedPeriodicBox x y =
      Set.pi Set.univ fun i ↦ weightedPeriodicIco (x i) (y i) := by rfl

@[simp]
theorem mem_weightedPeriodicBox {d : ℕ} {x y z : Fin d → ℝ} :
    z ∈ weightedPeriodicBox x y ↔ ∀ i, z i ∈ weightedPeriodicIco (x i) (y i) := by
  simp [weightedPeriodicBox_def]

@[measurability]
theorem measurableSet_weightedPeriodicBox {d : ℕ} (x y : Fin d → ℝ) :
    MeasurableSet (weightedPeriodicBox x y) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_weightedPeriodicIco _ _

theorem volume_real_weightedPeriodicIco {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (weightedPeriodicIco x y) = if x ≤ y then y - x else 1 - (x - y) := by
  rw [weightedPeriodicIco_def]; split_ifs with hxy
  · rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  · have hdisj : Disjoint (Set.Ico 0 y) (Set.Ico x 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hxy (h2.1.trans_lt h1.2).le
    rw [measureReal_def, measure_union hdisj measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hx.2),
      ENNReal.toReal_ofReal (by linarith [hy.1, hx.2])]
    ring

theorem volume_real_weightedPeriodicBox {d : ℕ} {x y : Fin d → ℝ}
    (hx : x ∈ BracketingCover.closedUnitCube d) (hy : y ∈ BracketingCover.closedUnitCube d) :
    volume.real (weightedPeriodicBox x y) =
      ∏ i : Fin d, if x i ≤ y i then y i - x i else 1 - (x i - y i) := by
  rw [measureReal_def, weightedPeriodicBox_def, volume_pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, volume_real_weightedPeriodicIco
    (BracketingCover.mem_closedUnitCube_iff.mp hx i)
    (BracketingCover.mem_closedUnitCube_iff.mp hy i)]

/-- Weighted star $L_p$ discrepancy $L_{p, N}^*(\mathcal{P}, \mathcal{A}) =
\|\Delta_{\mathcal{P}, \mathcal{A}}([\mathbf{0}, \cdot))\|_{L_p([0, 1]^d)}$. -/
noncomputable def weightedLpStarDiscrepancy {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) : ℝ :=
  weightedLpDiscrepancy (volume.restrict (unitCube d))
    (fun t ↦ axisBox 0 t) p P A

theorem weightedLpStarDiscrepancy_def {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    weightedLpStarDiscrepancy p P A =
      weightedLpDiscrepancy (volume.restrict (unitCube d))
        (fun t ↦ axisBox 0 t) p P A := by rfl

theorem weightedLpStarDiscrepancy_nonneg {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    0 ≤ weightedLpStarDiscrepancy p P A :=
  weightedLpDiscrepancy_nonneg _ _ _ _ _

/-- Weighted extreme $L_p$ discrepancy $L_{p, N}^{\mathrm{ex}}(\mathcal{P}, \mathcal{A}) =
\|\Delta_{\mathcal{P}, \mathcal{A}}([\cdot, \cdot))\|_{L_p(\mathbb{D}_d)}$. -/
noncomputable def weightedLpExtremeDiscrepancy {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) : ℝ :=
  weightedLpDiscrepancy (volume.restrict (orderedBoxDomain d))
    (fun q ↦ axisBox q.1 q.2) p P A

theorem weightedLpExtremeDiscrepancy_def {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    weightedLpExtremeDiscrepancy p P A =
      weightedLpDiscrepancy (volume.restrict (orderedBoxDomain d))
        (fun q ↦ axisBox q.1 q.2) p P A := by rfl

theorem weightedLpExtremeDiscrepancy_nonneg {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    0 ≤ weightedLpExtremeDiscrepancy p P A :=
  weightedLpDiscrepancy_nonneg _ _ _ _ _

/-- Weighted periodic $L_p$ discrepancy $L_{p, N}^{\mathrm{per}}(\mathcal{P}, \mathcal{A}) =
\|\Delta_{\mathcal{P}, \mathcal{A}}(B(\cdot, \cdot))\|_{L_p([0, 1)^{2d})}$. -/
noncomputable def weightedLpPeriodicDiscrepancy {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) : ℝ :=
  weightedLpDiscrepancy
    ((volume.restrict (unitCube d)).prod (volume.restrict (unitCube d)))
    (fun q ↦ weightedPeriodicBox q.1 q.2) p P A

theorem weightedLpPeriodicDiscrepancy_def {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    weightedLpPeriodicDiscrepancy p P A =
      weightedLpDiscrepancy
        ((volume.restrict (unitCube d)).prod (volume.restrict (unitCube d)))
        (fun q ↦ weightedPeriodicBox q.1 q.2) p P A := by rfl

theorem weightedLpPeriodicDiscrepancy_nonneg {d N : ℕ} (p : ℝ≥0∞)
    (P : Fin N → Fin d → ℝ) (A : Fin N → ℝ) :
    0 ≤ weightedLpPeriodicDiscrepancy p P A :=
  weightedLpDiscrepancy_nonneg _ _ _ _ _

end NumberTheory.Discrepancy
