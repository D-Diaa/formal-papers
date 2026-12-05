module

public import PaperLib.MeasureTheory.Covering.OuterDensity
public import PaperLib.MeasureTheory.Geometric.LinearFormsPacking
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Constrained Systems of Linear Forms and Multi-Round Vitali Plane Packing

Constrained linear-form resonant sets and $\limsup$ sets on $[0, 1]^{nm}$ parameterized by an
integer-pair constraint $P : \mathbb{Z}^m \times \mathbb{Z}^n \to \mathrm{Prop}$, a linear
transformation $\Phi \in \mathbb{R}^{m \times m}$, and an inhomogeneous shift $y \in \mathbb{R}^m$:
- Probability-measure outer-regularity full-measure specializations
  (`measure_eq_one_of_forall_isOpen_measureReal_le`, `measure_eq_one_of_forall_isOpen_le`),
  complementing `MeasureTheory.measure_eq_univ_of_forall_isOpen_measureReal_le` and
  `MeasureTheory.measure_eq_univ_of_forall_isOpen_le` from
  `PaperLib.MeasureTheory.Covering.OuterDensity`.
- Constrained affine shifts (`linFormConstrainedShift`), resonant sets
  (`linFormConstrainedResonantSet`), and $\limsup$ sets (`linFormConstrainedLimsupSet`), with
  monotonicity, Borel measurability, identity and diagonal specializations, and torus-ball
  correspondence.
- Affine resonant-plane ball inclusion (`closedBall_subset_linFormConstrainedResonantSet`), finite
  Vitali covering (`exists_finset_linFormConstrainedVitali`), and multi-round $(6\rho_c)$-separated
  Vitali plane-grid packing (`ConstrainedVitaliBall`, `IsConstrainedResonantBall`,
  `IsConstrainedVitaliRoundFamily`, `exists_constrainedVitaliRoundFamily`).
- Concrete evaluation and hypothesis-sharpness witnesses
  (`not_measure_eq_univ_of_forall_isOpen_zero`,
  `zero_mem_linFormConstrainedResonantSet_diagonal_even`,
  `not_mem_linFormConstrainedResonantSet_diagonal_even_one`).

## Main declarations

- `MeasureTheory.measure_eq_one_of_forall_isOpen_measureReal_le`,
  `MeasureTheory.measure_eq_one_of_forall_isOpen_le`
- `MeasureTheory.linFormConstrainedShift`, `MeasureTheory.linFormConstrainedShift_def`,
  `MeasureTheory.linFormConstrainedShift_apply`, `MeasureTheory.linFormConstrainedShift_one_apply`,
  `MeasureTheory.linFormConstrainedShift_diagonal_apply`
- `MeasureTheory.linFormConstrainedResonantSet`, `MeasureTheory.linFormConstrainedResonantSet_def`,
  `MeasureTheory.mem_linFormConstrainedResonantSet_iff`,
  `MeasureTheory.linFormConstrainedResonantSet_subset_Icc`,
  `MeasureTheory.linFormConstrainedResonantSet_mono`,
  `MeasureTheory.linFormConstrainedResonantSet_mono_pred`,
  `MeasureTheory.linFormConstrainedResonantSet_of_nonpos`,
  `MeasureTheory.measurableSet_linFormConstrainedResonantSet`,
  `MeasureTheory.linFormConstrainedResonantSet_one_eq`,
  `MeasureTheory.mem_linFormConstrainedResonantSet_one_iff`,
  `MeasureTheory.linFormConstrainedResonantSet_diagonal_eq`,
  `MeasureTheory.linFormConstrainedResonantSet_false_eq_empty`,
  `MeasureTheory.linFormConstrainedResonantSet_true_one_eq_linFormResonantSet`
- `MeasureTheory.linFormConstrainedLimsupSet`, `MeasureTheory.linFormConstrainedLimsupSet_def`,
  `MeasureTheory.mem_linFormConstrainedLimsupSet_iff`,
  `MeasureTheory.linFormConstrainedLimsupSet_subset_Icc`,
  `MeasureTheory.linFormConstrainedLimsupSet_mono`,
  `MeasureTheory.linFormConstrainedLimsupSet_mono_pred`,
  `MeasureTheory.measurableSet_linFormConstrainedLimsupSet`,
  `MeasureTheory.mem_linFormConstrainedLimsupSet_iff_frequently`,
  `MeasureTheory.linFormConstrainedLimsupSet_false_eq_empty`,
  `MeasureTheory.linFormConstrainedLimsupSet_true_one_eq_linFormLimsupSet`
- `MeasureTheory.volume_ball_linFormMatrix`, `MeasureTheory.volume_closedBall_linFormMatrix`,
  `MeasureTheory.sum_pow_le_of_pairwiseDisjoint_closedBall`,
  `MeasureTheory.closedBall_subset_linFormConstrainedResonantSet`,
  `MeasureTheory.exists_finset_linFormConstrainedVitali`
- `MeasureTheory.ConstrainedVitaliBall`, `MeasureTheory.constrainedVitaliConst`,
  `MeasureTheory.constrainedRoundExcl`, `MeasureTheory.IsConstrainedResonantBall`,
  `MeasureTheory.IsConstrainedVitaliRoundFamily`,
  `MeasureTheory.exists_constrainedVitaliRoundFamily`
- `MeasureTheory.not_measure_eq_univ_of_forall_isOpen_zero`,
  `MeasureTheory.zero_mem_linFormConstrainedResonantSet_diagonal_even`,
  `MeasureTheory.not_mem_linFormConstrainedResonantSet_diagonal_even_one`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Metric Outer-Regularity Full-Measure Criterion -/

section BDVOuterRegularity

/-- Probability-measure specialization of
`MeasureTheory.measure_eq_univ_of_forall_isOpen_measureReal_le`: if `μ` is a Borel probability
measure on a pseudometric space `X`, `A` is measurable, `f : ℝ → ℝ` is monotone on `[0, ∞)` and
strictly positive on `(0, ∞)`, and `f (μ.real U) ≤ μ.real (A ∩ U)` for every open set `U ⊆ X`,
then `μ A = 1`. -/
theorem measure_eq_one_of_forall_isOpen_measureReal_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hopen : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) : μ A = 1 :=
  (measure_eq_univ_of_forall_isOpen_measureReal_le μ hA hf_pos hf_mono hopen).trans measure_univ

/-- Probability-measure specialization of `MeasureTheory.measure_eq_univ_of_forall_isOpen_le`: if
`μ` is a Borel probability measure on a pseudometric space `X`, `A` is measurable, `f : ℝ → ℝ` is
monotone on `[0, ∞)` and strictly positive on `(0, ∞)`, and
`ENNReal.ofReal (f (μ.real U)) ≤ μ (A ∩ U)` for every open set `U ⊆ X`, then `μ A = 1`. -/
theorem measure_eq_one_of_forall_isOpen_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hopen : ∀ U : Set X, IsOpen U → ENNReal.ofReal (f (μ.real U)) ≤ μ (A ∩ U)) : μ A = 1 :=
  (measure_eq_univ_of_forall_isOpen_le μ hA hf_pos hf_mono hopen).trans measure_univ

end BDVOuterRegularity

/-! ### Constrained Linear-Form Affine Shifts, Resonant Sets, and Limsup Sets -/

section ConstrainedLinFormBasics

/-- Inhomogeneous linear-form target center `j ↦ (∑ k, p k * Φ k j) + y j` in `ℝ^m` associated to
a matrix `Φ : Matrix (Fin m) (Fin m) ℝ`, a shift `y : Fin m → ℝ`, and an integer vector
`p : Fin m → ℤ`. -/
def linFormConstrainedShift {m : ℕ} (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : Fin m → ℤ) : Fin m → ℝ :=
  fun j ↦ (∑ k : Fin m, (p k : ℝ) * Φ k j) + y j

/-- Definitional unfolding of `MeasureTheory.linFormConstrainedShift`. -/
theorem linFormConstrainedShift_def {m : ℕ} (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : Fin m → ℤ) :
    linFormConstrainedShift Φ y p = fun j ↦ (∑ k : Fin m, (p k : ℝ) * Φ k j) + y j := rfl

@[simp, grind =]
theorem linFormConstrainedShift_apply {m : ℕ} (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (p : Fin m → ℤ) (j : Fin m) :
    linFormConstrainedShift Φ y p j = (∑ k : Fin m, (p k : ℝ) * Φ k j) + y j := rfl

/-- Evaluation of `MeasureTheory.linFormConstrainedShift` at the identity matrix `Φ = 1`. -/
theorem linFormConstrainedShift_one_apply {m : ℕ} (y : Fin m → ℝ) (p : Fin m → ℤ) (j : Fin m) :
    linFormConstrainedShift 1 y p j = (p j : ℝ) + y j := by
  simp [linFormConstrainedShift_apply, Matrix.one_apply]

/-- Evaluation of `MeasureTheory.linFormConstrainedShift` at a diagonal matrix
`Φ = Matrix.diagonal d`. -/
theorem linFormConstrainedShift_diagonal_apply {m : ℕ} (d y : Fin m → ℝ) (p : Fin m → ℤ)
    (j : Fin m) :
    linFormConstrainedShift (Matrix.diagonal d) y p j = (p j : ℝ) * d j + y j := by
  simp [linFormConstrainedShift_apply, Matrix.diagonal_apply]

/-- Resonant set in `[0, 1]^{nm}` associated to a constraint predicate `P p q`, a matrix
`Φ : Matrix (Fin m) (Fin m) ℝ`, an inhomogeneous shift `y : Fin m → ℝ`, an integer vector
`q : Fin n → ℤ`, and a tolerance `r : ℝ`. -/
def linFormConstrainedResonantSet (n m : ℕ) (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (q : Fin n → ℤ) (r : ℝ) :
    Set (Fin n × Fin m → ℝ) :=
  {x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 |
    ∃ p : Fin m → ℤ, P p q ∧
      ∀ j : Fin m, |linFormMul q x j - (∑ k : Fin m, (p k : ℝ) * Φ k j) - y j| < r}

/-- Definitional unfolding of `MeasureTheory.linFormConstrainedResonantSet`. -/
theorem linFormConstrainedResonantSet_def (n m : ℕ) (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (q : Fin n → ℤ) (r : ℝ) :
    linFormConstrainedResonantSet n m P Φ y q r =
      {x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 |
        ∃ p : Fin m → ℤ, P p q ∧
          ∀ j : Fin m, |linFormMul q x j - (∑ k : Fin m, (p k : ℝ) * Φ k j) - y j| < r} := rfl

@[simp, grind =]
theorem mem_linFormConstrainedResonantSet_iff {n m : ℕ}
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {q : Fin n → ℤ} {r : ℝ} {x : Fin n × Fin m → ℝ} :
    x ∈ linFormConstrainedResonantSet n m P Φ y q r ↔
      x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∧
      ∃ p : Fin m → ℤ, P p q ∧
        ∀ j : Fin m, |linFormMul q x j - (∑ k : Fin m, (p k : ℝ) * Φ k j) - y j| < r := Iff.rfl

/-- Every constrained linear-form resonant set lies in `[0, 1]^{nm}`. -/
theorem linFormConstrainedResonantSet_subset_Icc (n m : ℕ) (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (q : Fin n → ℤ) (r : ℝ) :
    linFormConstrainedResonantSet n m P Φ y q r ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `linFormConstrainedResonantSet` in the tolerance radius `r`. -/
theorem linFormConstrainedResonantSet_mono {n m : ℕ} {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop}
    {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {q : Fin n → ℤ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    linFormConstrainedResonantSet n m P Φ y q r₁ ⊆
      linFormConstrainedResonantSet n m P Φ y q r₂ :=
  fun _ ⟨hxI, p, hp, hlt⟩ ↦ ⟨hxI, p, hp, fun j ↦ (hlt j).trans_le hr⟩

/-- Monotonicity of `linFormConstrainedResonantSet` in the constraint predicate `P`. -/
theorem linFormConstrainedResonantSet_mono_pred {n m : ℕ}
    {P₁ P₂ : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {q : Fin n → ℤ} {r : ℝ} (hP : ∀ p, P₁ p q → P₂ p q) :
    linFormConstrainedResonantSet n m P₁ Φ y q r ⊆
      linFormConstrainedResonantSet n m P₂ Φ y q r :=
  fun _ ⟨hxI, p, hp, hlt⟩ ↦ ⟨hxI, p, hP p hp, hlt⟩

/-- For `1 ≤ m` and `r ≤ 0`, `linFormConstrainedResonantSet` is empty. -/
theorem linFormConstrainedResonantSet_of_nonpos {n m : ℕ} (hm : 1 ≤ m)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (q : Fin n → ℤ) {r : ℝ} (hr : r ≤ 0) :
    linFormConstrainedResonantSet n m P Φ y q r = ∅ := by
  ext x; simp only [mem_linFormConstrainedResonantSet_iff, mem_empty_iff_false, iff_false, not_and]
  rintro _ ⟨_, _, hlt⟩; exact absurd (hlt ⟨0, hm⟩) (not_lt.mpr (hr.trans (abs_nonneg _)))

/-- Every constrained linear-form resonant set is Borel measurable. -/
theorem measurableSet_linFormConstrainedResonantSet (n m : ℕ)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (q : Fin n → ℤ) (r : ℝ) : MeasurableSet (linFormConstrainedResonantSet n m P Φ y q r) := by
  have heq : linFormConstrainedResonantSet n m P Φ y q r = Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∩
      ⋃ (p : Fin m → ℤ) (_ : P p q), ⋂ j : Fin m,
        {x : Fin n × Fin m → ℝ | |linFormMul q x j - (∑ k, (p k : ℝ) * Φ k j) - y j| < r} := by
    ext x; simp [mem_linFormConstrainedResonantSet_iff]
  rw [heq]; refine measurableSet_Icc.inter (IsOpen.measurableSet ?_)
  refine isOpen_iUnion fun p ↦ isOpen_iUnion fun _ ↦ isOpen_iInter_of_finite fun j ↦ ?_
  exact isOpen_Iio.preimage (((continuous_apply j).comp (continuous_linFormMul q)
    |>.sub continuous_const |>.sub continuous_const).abs)

/-- Simplification of `linFormConstrainedResonantSet` when `Φ = 1`. -/
theorem linFormConstrainedResonantSet_one_eq (n m : ℕ) (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop)
    (y : Fin m → ℝ) (q : Fin n → ℤ) (r : ℝ) :
    linFormConstrainedResonantSet n m P 1 y q r =
      {x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 |
        ∃ p : Fin m → ℤ, P p q ∧ ∀ j : Fin m, |linFormMul q x j - (p j : ℝ) - y j| < r} := by
  ext x; simp [mem_linFormConstrainedResonantSet_iff, Matrix.one_apply]

/-- Membership characterization of `linFormConstrainedResonantSet` when `Φ = 1`. -/
theorem mem_linFormConstrainedResonantSet_one_iff {n m : ℕ}
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {y : Fin m → ℝ} {q : Fin n → ℤ} {r : ℝ}
    {x : Fin n × Fin m → ℝ} :
    x ∈ linFormConstrainedResonantSet n m P 1 y q r ↔
      x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∧
      ∃ p : Fin m → ℤ, P p q ∧ ∀ j : Fin m, |linFormMul q x j - (p j : ℝ) - y j| < r := by
  rw [linFormConstrainedResonantSet_one_eq]; rfl

/-- Simplification of `linFormConstrainedResonantSet` when `Φ = Matrix.diagonal d`. -/
theorem linFormConstrainedResonantSet_diagonal_eq (n m : ℕ)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (d y : Fin m → ℝ) (q : Fin n → ℤ) (r : ℝ) :
    linFormConstrainedResonantSet n m P (Matrix.diagonal d) y q r =
      {x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 |
        ∃ p : Fin m → ℤ, P p q ∧
          ∀ j : Fin m, |linFormMul q x j - (p j : ℝ) * d j - y j| < r} := by
  ext x; simp [mem_linFormConstrainedResonantSet_iff, Matrix.diagonal_apply]

/-- When `P := fun _ _ ↦ False`, every constrained linear-form resonant set is empty. -/
theorem linFormConstrainedResonantSet_false_eq_empty (n m : ℕ) (Φ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (q : Fin n → ℤ) (r : ℝ) :
    linFormConstrainedResonantSet n m (fun _ _ ↦ False) Φ y q r = ∅ := by ext x; simp

/-- When `P := fun _ _ ↦ True`, `Φ = 1`, and `1 ≤ m`, `linFormConstrainedResonantSet` agrees with
the torus resonant set `linFormResonantSet` centered at `(y j : UnitAddCircle)`. -/
theorem linFormConstrainedResonantSet_true_one_eq_linFormResonantSet {n m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (q : Fin n → ℤ) (r : ℝ) :
    linFormConstrainedResonantSet n m (fun _ _ ↦ True) 1 y q r =
      linFormResonantSet n m q (Metric.ball (fun j ↦ (y j : UnitAddCircle)) r) := by
  ext x; rw [mem_linFormConstrainedResonantSet_one_iff, mem_linFormResonantSet_iff]
  refine and_congr_right fun _ ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]; simp only [mem_empty_iff_false, iff_false]
    rintro ⟨_, -, hlt⟩; exact absurd (hlt ⟨0, hm⟩) (not_lt.mpr (hr.trans (abs_nonneg _)))
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]; constructor
    · rintro ⟨p, -, hp⟩ j; rw [linFormTorusProj_apply]
      refine dist_addCircle_lt_of_abs_sub_lt (p := p j) ?_
      simpa only [show linFormMul q x j - (y j + (p j : ℝ)) =
        linFormMul q x j - (p j : ℝ) - y j by ring] using hp j
    · intro h
      have hp : ∀ j : Fin m, ∃ pj : ℤ, |linFormMul q x j - (pj : ℝ) - y j| < r := fun j ↦ by
        obtain ⟨pj, hpj⟩ := exists_int_abs_sub_lt_of_dist_addCircle_lt (h j)
        exact ⟨pj, (show linFormMul q x j - (pj : ℝ) - y j =
          linFormMul q x j - (y j + (pj : ℝ)) by ring) ▸ hpj⟩
      exact ⟨fun j ↦ Classical.choose (hp j), trivial, fun j ↦ Classical.choose_spec (hp j)⟩

/-- Constrained linear-form $\limsup$ set in `[0, 1]^{nm}` over nonzero integer vectors
`q : Fin n → ℤ` with tolerance `r (linFormSupNorm q)`. -/
def linFormConstrainedLimsupSet (n m : ℕ) (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (r : ℕ → ℝ) : Set (Fin n × Fin m → ℝ) :=
  ⋂ Q : ℕ, ⋃ (q : Fin n → ℤ) (_ : max 1 Q ≤ linFormSupNorm q),
    linFormConstrainedResonantSet n m P Φ y q (r (linFormSupNorm q))

/-- Definitional unfolding of `MeasureTheory.linFormConstrainedLimsupSet`. -/
theorem linFormConstrainedLimsupSet_def (n m : ℕ) (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (r : ℕ → ℝ) :
    linFormConstrainedLimsupSet n m P Φ y r =
      ⋂ Q : ℕ, ⋃ (q : Fin n → ℤ) (_ : max 1 Q ≤ linFormSupNorm q),
        linFormConstrainedResonantSet n m P Φ y q (r (linFormSupNorm q)) := rfl

@[simp, grind =]
theorem mem_linFormConstrainedLimsupSet_iff {n m : ℕ}
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} {x : Fin n × Fin m → ℝ} :
    x ∈ linFormConstrainedLimsupSet n m P Φ y r ↔
      ∀ Q : ℕ, ∃ q : Fin n → ℤ, max 1 Q ≤ linFormSupNorm q ∧
        x ∈ linFormConstrainedResonantSet n m P Φ y q (r (linFormSupNorm q)) := by
  simp only [linFormConstrainedLimsupSet_def, mem_iInter, mem_iUnion, exists_prop]

/-- Every constrained linear-form $\limsup$ set is contained in `[0, 1]^{nm}`. -/
theorem linFormConstrainedLimsupSet_subset_Icc (n m : ℕ) (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop)
    (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) (r : ℕ → ℝ) :
    linFormConstrainedLimsupSet n m P Φ y r ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 :=
  (iInter_subset _ 0).trans
    (iUnion₂_subset fun _ _ ↦ linFormConstrainedResonantSet_subset_Icc n m P Φ y _ _)

/-- Monotonicity of `linFormConstrainedLimsupSet` in the radius sequence `r`. -/
theorem linFormConstrainedLimsupSet_mono {n m : ℕ} {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop}
    {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ} {r₁ r₂ : ℕ → ℝ} (hr : ∀ k, r₁ k ≤ r₂ k) :
    linFormConstrainedLimsupSet n m P Φ y r₁ ⊆ linFormConstrainedLimsupSet n m P Φ y r₂ :=
  iInter_mono fun _ ↦ iUnion₂_mono fun _ _ ↦ linFormConstrainedResonantSet_mono (hr _)

/-- Monotonicity of `linFormConstrainedLimsupSet` in the constraint predicate `P`. -/
theorem linFormConstrainedLimsupSet_mono_pred {n m : ℕ}
    {P₁ P₂ : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} (hP : ∀ p q, P₁ p q → P₂ p q) :
    linFormConstrainedLimsupSet n m P₁ Φ y r ⊆ linFormConstrainedLimsupSet n m P₂ Φ y r :=
  iInter_mono fun _ ↦ iUnion₂_mono fun q _ ↦
    linFormConstrainedResonantSet_mono_pred (fun p ↦ hP p q)

/-- Every constrained linear-form $\limsup$ set is Borel measurable. -/
theorem measurableSet_linFormConstrainedLimsupSet (n m : ℕ)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (r : ℕ → ℝ) : MeasurableSet (linFormConstrainedLimsupSet n m P Φ y r) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_linFormConstrainedResonantSet n m P Φ y q (r (linFormSupNorm q))

/-- Equivalence between membership in `linFormConstrainedLimsupSet` and frequent hitting along
supremum-norm shells `linFormSupNorm q = k`. -/
theorem mem_linFormConstrainedLimsupSet_iff_frequently {n m : ℕ}
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} {x : Fin n × Fin m → ℝ} :
    x ∈ linFormConstrainedLimsupSet n m P Φ y r ↔
      ∃ᶠ k in Filter.atTop, ∃ q : Fin n → ℤ,
        linFormSupNorm q = k ∧ x ∈ linFormConstrainedResonantSet n m P Φ y q (r k) := by
  simp only [mem_linFormConstrainedLimsupSet_iff, Filter.frequently_atTop]
  refine ⟨fun hx Q ↦ ?_, fun hx Q ↦ ?_⟩
  · obtain ⟨q, hq, hxq⟩ := hx (max 1 Q)
    exact ⟨linFormSupNorm q, (le_max_right 1 Q).trans ((le_max_right 1 _).trans hq), q, rfl, hxq⟩
  · obtain ⟨_, hk, q, rfl, hxq⟩ := hx (max 1 Q); exact ⟨q, hk, hxq⟩

/-- When `P := fun _ _ ↦ False`, `linFormConstrainedLimsupSet` is empty. -/
theorem linFormConstrainedLimsupSet_false_eq_empty (n m : ℕ) (Φ : Matrix (Fin m) (Fin m) ℝ)
    (y : Fin m → ℝ) (r : ℕ → ℝ) :
    linFormConstrainedLimsupSet n m (fun _ _ ↦ False) Φ y r = ∅ := by ext x; simp

/-- When `P := fun _ _ ↦ True`, `Φ = 1`, and `1 ≤ m`, `linFormConstrainedLimsupSet` agrees with
`linFormLimsupSet` for torus balls centered at `(y j : UnitAddCircle)`. -/
theorem linFormConstrainedLimsupSet_true_one_eq_linFormLimsupSet {n m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (r : ℕ → ℝ) :
    linFormConstrainedLimsupSet n m (fun _ _ ↦ True) 1 y r =
      linFormLimsupSet n m (fun k ↦ Metric.ball (fun j ↦ (y j : UnitAddCircle)) (r k)) := by
  simp only [linFormConstrainedLimsupSet_def, linFormLimsupSet_def,
    linFormConstrainedResonantSet_true_one_eq_linFormResonantSet hm]

end ConstrainedLinFormBasics

/-! ### Affine Resonant-Plane Geometry and Multi-Round Vitali Packing -/

section ConstrainedPacking

private abbrev CMat (n m : ℕ) := Fin n × Fin m → ℝ

/-- If `g t = t ^ (-(k : ℝ)) * f t` for `t > 0`, then `f t = t ^ k * g t`. -/
theorem eq_pow_mul_of_rpow_neg_natCast {f g : ℝ → ℝ} {k : ℕ} {t : ℝ} (ht : 0 < t)
    (hg : g t = t ^ (-(k : ℝ)) * f t) : f t = t ^ k * g t := by
  rw [hg, ← mul_assoc, ← Real.rpow_natCast t k, ← Real.rpow_add ht, add_neg_cancel,
    Real.rpow_zero, one_mul]

/-- Lebesgue volume of an open `d_∞`-ball of positive radius `r` in `Fin n × Fin m → ℝ`. -/
theorem volume_ball_linFormMatrix {n m : ℕ} (x : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal ((2 * r) ^ (n * m)) := by
  rw [Real.volume_pi_ball x hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Lebesgue volume of a closed `d_∞`-ball of nonnegative radius `r` in `Fin n × Fin m → ℝ`. -/
theorem volume_closedBall_linFormMatrix {n m : ℕ} (x : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ (n * m)) := by
  rw [Real.volume_pi_closedBall x hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Volume-packing bound for a finite family of pairwise disjoint closed `d_∞`-balls contained in
a set `U ⊆ (Fin n × Fin m → ℝ)` of Lebesgue measure at most `ENNReal.ofReal V`. -/
theorem sum_pow_le_of_pairwiseDisjoint_closedBall {n m : ℕ} {ι : Type*} {s : Finset ι}
    {c : ι → Fin n × Fin m → ℝ} {r : ι → ℝ} {U : Set (Fin n × Fin m → ℝ)} {V : ℝ}
    (hr : ∀ i ∈ s, 0 ≤ r i)
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ Metric.closedBall (c i) (r i))
    (hsub : ∀ i ∈ s, Metric.closedBall (c i) (r i) ⊆ U)
    (hU : volume U ≤ ENNReal.ofReal V) (hV : 0 ≤ V) :
    ∑ i ∈ s, (2 * r i) ^ (n * m) ≤ V := by
  refine (ENNReal.ofReal_le_ofReal_iff hV).mp ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ pow_nonneg (mul_nonneg (by norm_num) (hr i hi)) _]
  exact ((Finset.sum_congr rfl fun i hi ↦
      (volume_closedBall_linFormMatrix (c i) (hr i hi)).symm).trans
    (measure_biUnion_finset hd fun _ _ ↦ measurableSet_closedBall).symm).trans_le
    ((measure_mono (iUnion₂_subset hsub)).trans hU)

/-- Every closed `d_∞`-ball `closedBall w ρ ⊆ [0, 1]^{nm}` centered at a point `w` satisfying the
affine resonant-plane identity `linFormMul q w = linFormConstrainedShift Φ y p` with `P p q`,
`linFormSupNorm q = Q`, and `n * Q * ρ < R` lies in `linFormConstrainedResonantSet`. -/
theorem closedBall_subset_linFormConstrainedResonantSet {n m Q : ℕ}
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {q : Fin n → ℤ} {p : Fin m → ℤ} (hsup : linFormSupNorm q = Q) (hP : P p q)
    {w : Fin n × Fin m → ℝ} (hw : ∀ j, linFormMul q w j = linFormConstrainedShift Φ y p j)
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hbound : (n : ℝ) * Q * ρ < R)
    (hIcc : Metric.closedBall w ρ ⊆ Set.Icc 0 1) :
    Metric.closedBall w ρ ⊆ linFormConstrainedResonantSet n m P Φ y q R := fun z hz ↦ by
  refine ⟨hIcc hz, p, hP, fun j ↦ ?_⟩
  have hzw : ∀ i, |z (i, j) - w (i, j)| ≤ ρ := fun i ↦ by
    simpa [Real.dist_eq] using (dist_pi_le_iff hρ).mp (mem_closedBall.mp hz) (i, j)
  have hdiff : linFormMul q z j - (∑ k : Fin m, (p k : ℝ) * Φ k j) - y j =
      ∑ i : Fin n, (q i : ℝ) * (z (i, j) - w (i, j)) := by
    have hwj := hw j; rw [linFormConstrainedShift_apply] at hwj
    rw [show linFormMul q z j - (∑ k : Fin m, (p k : ℝ) * Φ k j) - y j =
      linFormMul q z j - linFormMul q w j by linarith,
      linFormMul_apply, linFormMul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc |linFormMul q z j - (∑ k : Fin m, (p k : ℝ) * Φ k j) - y j|
      ≤ ∑ i : Fin n, |(q i : ℝ) * (z (i, j) - w (i, j))| := hdiff ▸ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (Q : ℝ) * ρ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; refine mul_le_mul ?_ (hzw i) (abs_nonneg _) (by positivity)
        rw [← Int.cast_abs, ← Int.natCast_natAbs, ← hsup]
        exact_mod_cast natAbs_le_linFormSupNorm q i
    _ = (n : ℝ) * Q * ρ := by simp [mul_assoc]
    _ < R := hbound

private noncomputable def cGridPt {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n) (c : Fin m → ℝ)
    (w : CMat n m) (L_g h : ℝ) {N : ℕ} (k : {i : Fin n // i ≠ i₀} × Fin m → Fin N) : CMat n m :=
  linFormPlaneLift q i₀ c 0 fun (i, j) ↦
    if hi : i = i₀ then w (i, j) else w (i, j) - L_g + (k (⟨i, hi⟩, j) : ℝ) * h

private lemma cGridPt_dist_le {n m Q : ℕ} (hn : 1 ≤ n) {q : Fin n → ℤ} (hQ : 1 ≤ Q)
    (hsup : linFormSupNorm q = Q) {i₀ : Fin n} (hi₀ : (q i₀).natAbs = Q)
    (c : Fin m → ℝ) (w : CMat n m) (hw : ∀ j, linFormMul q w j = c j) {L_g h : ℝ} (hL : 0 ≤ L_g)
    (hh : 0 < h) (N : ℕ) (hN : N = Nat.floor (2 * L_g / h) + 1)
    (k : {i : Fin n // i ≠ i₀} × Fin m → Fin N) :
    dist (cGridPt q i₀ c w L_g h k) w ≤ (n : ℝ) * L_g := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqne : q i₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hi₀; omega
  let z := cGridPt q i₀ c w L_g h k
  have hz : ∀ j, linFormMul q z j = c j := fun j ↦ by
    dsimp only [z, cGridPt]; simpa using linFormMul_linFormPlaneLift hqne c 0 _ j
  have hfree : ∀ i, i ≠ i₀ → ∀ j, |z (i, j) - w (i, j)| ≤ L_g := fun i hi j ↦ by
    dsimp only [z, cGridPt]; simp only [linFormPlaneLift_apply_of_ne _ _ _ _ _ hi, hi, ↓reduceDIte]
    have hk_le : (k (⟨i, hi⟩, j) : ℝ) ≤ 2 * L_g / h :=
      (Nat.cast_le.mpr (by have := (k (⟨i, hi⟩, j)).isLt; omega)).trans
        (Nat.floor_le (div_nonneg (by linarith) hh.le))
    have hmul := (mul_le_mul_of_nonneg_right hk_le hh.le).trans_eq (div_mul_cancel₀ _ hh.ne')
    have h0 : 0 ≤ (k (⟨i, hi⟩, j) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    rw [show w (i, j) - L_g + (k (⟨i, hi⟩, j) : ℝ) * h - w (i, j) =
      (k (⟨i, hi⟩, j) : ℝ) * h - L_g by ring, abs_le]; constructor <;> linarith
  rw [dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg _) hL)]; rintro ⟨i, j⟩; rw [Real.dist_eq]
  by_cases hi : i = i₀
  · subst hi
    have hqi₀ : |(q i : ℝ)| = Q := by rw [← Int.cast_abs, ← Int.natCast_natAbs, hi₀]; norm_cast
    have hsum_eq : (q i : ℝ) * (z (i, j) - w (i, j)) =
        -∑ i' ∈ Finset.univ.erase i, (q i' : ℝ) * (z (i', j) - w (i', j)) := by
      have h0 : linFormMul q z j - linFormMul q w j = 0 := by rw [hz j, hw j, sub_self]
      simp only [linFormMul_apply, ← Finset.sum_sub_distrib, ← mul_sub] at h0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0; linarith
    refine (le_of_mul_le_mul_left ?_ hQpos).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1 : (((n - 1 : ℕ) : ℝ)) ≤ n) hL)
    calc Q * |z (i, j) - w (i, j)|
        = |∑ i' ∈ Finset.univ.erase i, (q i' : ℝ) * (z (i', j) - w (i', j))| := by
          rw [← hqi₀, ← abs_mul, hsum_eq, abs_neg]
      _ ≤ ∑ i' ∈ Finset.univ.erase i, |(q i' : ℝ) * (z (i', j) - w (i', j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i' ∈ Finset.univ.erase i, (Q : ℝ) * L_g := Finset.sum_le_sum fun i' hi' ↦ by
          rw [abs_mul]; refine mul_le_mul ?_ (hfree i' (Finset.ne_of_mem_erase hi') j)
            (abs_nonneg _) hQpos.le
          rw [← Int.cast_abs, ← Int.natCast_natAbs, ← hsup]
          exact_mod_cast natAbs_le_linFormSupNorm q i'
      _ = Q * (((n - 1 : ℕ) : ℝ) * L_g) := by simp; ring
  · exact (hfree i hi j).trans (le_mul_of_one_le_left hL (by exact_mod_cast hn))

private lemma cGridPt_disj3 {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n) (c : Fin m → ℝ) (w : CMat n m)
    (L_g : ℝ) {ρ_c : ℝ} (hρc : 0 < ρ_c) {N : ℕ}
    {k₁ k₂ : {i : Fin n // i ≠ i₀} × Fin m → Fin N} (hne : k₁ ≠ k₂) :
    Disjoint (closedBall (cGridPt q i₀ c w L_g (7 * ρ_c) k₁) (3 * ρ_c))
      (closedBall (cGridPt q i₀ c w L_g (7 * ρ_c) k₂) (3 * ρ_c)) := by
  obtain ⟨⟨⟨i, hi⟩, j⟩, hk⟩ := Function.ne_iff.mp hne; rw [disjoint_left]; intro x hx₁ hx₂
  have h1 : |x (i, j) - cGridPt q i₀ c w L_g (7 * ρ_c) k₁ (i, j)| ≤ 3 * ρ_c := by
    simpa [Real.dist_eq] using (dist_pi_le_iff (by positivity)).mp (mem_closedBall.mp hx₁) _
  have h2 : |x (i, j) - cGridPt q i₀ c w L_g (7 * ρ_c) k₂ (i, j)| ≤ 3 * ρ_c := by
    simpa [Real.dist_eq] using (dist_pi_le_iff (by positivity)).mp (mem_closedBall.mp hx₂) _
  have hdiff : 1 ≤ |(k₁ (⟨i, hi⟩, j) : ℝ) - (k₂ (⟨i, hi⟩, j) : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hk (Fin.ext h)) with hlt | hgt
    · have : ((k₁ (⟨i, hi⟩, j) : ℕ) + 1 : ℝ) ≤ (k₂ (⟨i, hi⟩, j) : ℕ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((k₂ (⟨i, hi⟩, j) : ℕ) + 1 : ℝ) ≤ (k₁ (⟨i, hi⟩, j) : ℕ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hsep : 7 * ρ_c ≤ |cGridPt q i₀ c w L_g (7 * ρ_c) k₁ (i, j) -
      cGridPt q i₀ c w L_g (7 * ρ_c) k₂ (i, j)| := by
    simp only [cGridPt, linFormPlaneLift_apply_of_ne _ _ _ _ _ hi, hi, ↓reduceDIte]
    rw [show w (i, j) - L_g + (k₁ (⟨i, hi⟩, j) : ℝ) * (7 * ρ_c) -
        (w (i, j) - L_g + (k₂ (⟨i, hi⟩, j) : ℝ) * (7 * ρ_c)) =
        ((k₁ (⟨i, hi⟩, j) : ℝ) - (k₂ (⟨i, hi⟩, j) : ℝ)) * (7 * ρ_c) by ring,
      abs_mul, abs_of_pos (mul_pos (by norm_num) hρc)]; nlinarith
  have htri := abs_sub_le (cGridPt q i₀ c w L_g (7 * ρ_c) k₁ (i, j)) (x (i, j))
    (cGridPt q i₀ c w L_g (7 * ρ_c) k₂ (i, j))
  rw [abs_sub_comm _ (x (i, j))] at htri; linarith

private lemma cGridPt_meet_card_le {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n) (c : Fin m → ℝ)
    (w : CMat n m) (L_g : ℝ) {ρ_c : ℝ} (hρc : 0 < ρ_c) {N : ℕ} (z₀ : CMat n m) {ρ : ℝ}
    (hρ : ρ_c ≤ ρ) (Km : Finset ({i : Fin n // i ≠ i₀} × Fin m → Fin N))
    (hmeet : ∀ k ∈ Km, (closedBall (cGridPt q i₀ c w L_g (7 * ρ_c) k) ρ_c ∩ ball z₀ ρ).Nonempty) :
    (Km.card : ℝ) ≤ (2 * ρ / ρ_c) ^ (m * (n - 1)) := by
  classical
  have hρ_pos : 0 < ρ := hρc.trans_le hρ
  let S : {i : Fin n // i ≠ i₀} × Fin m → Finset (Fin N) := fun α ↦ Finset.univ.filter fun a ↦
    |w (α.1.1, α.2) - L_g + (a : ℝ) * (7 * ρ_c) - z₀ (α.1.1, α.2)| < ρ + ρ_c
  have hsub : Km ⊆ Fintype.piFinset S := fun k hk ↦ by
    obtain ⟨v, hvB, hvV⟩ := hmeet k hk
    refine Fintype.mem_piFinset.mpr fun α ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : |v (α.1.1, α.2) - cGridPt q i₀ c w L_g (7 * ρ_c) k (α.1.1, α.2)| ≤ ρ_c := by
      simpa [Real.dist_eq] using (dist_pi_le_iff hρc.le).mp (mem_closedBall.mp hvB) _
    have h2 : |v (α.1.1, α.2) - z₀ (α.1.1, α.2)| < ρ := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hρ_pos).mp (mem_ball.mp hvV) _
    simp only [cGridPt, linFormPlaneLift_apply_of_ne _ _ _ _ _ α.1.2, α.1.2, ↓reduceDIte] at h1
    rw [abs_le] at h1; rw [abs_lt] at h2 ⊢; constructor <;> linarith
  have hcoord : ∀ α, ((S α).card : ℝ) ≤ 2 * ρ / ρ_c := fun α ↦ by
    rcases (S α).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · let a_min := (S α).min' hne; let a_max := (S α).max' hne
      have hmin_mem := abs_lt.mp (Finset.mem_filter.mp ((S α).min'_mem hne)).2
      have hmax_mem := abs_lt.mp (Finset.mem_filter.mp ((S α).max'_mem hne)).2
      have hmin_le : a_min.1 ≤ a_max.1 := (S α).min'_le a_max ((S α).max'_mem hne)
      have hcard_le : (S α).card ≤ a_max.1 - a_min.1 + 1 := by
        have hsub_i : (S α).image Fin.val ⊆ Finset.Icc a_min.1 a_max.1 :=
          Finset.image_subset_iff.mpr fun b hb ↦
            Finset.mem_Icc.mpr ⟨(S α).min'_le b hb, (S α).le_max' b hb⟩
        calc (S α).card = ((S α).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Icc a_min.1 a_max.1).card := Finset.card_le_card hsub_i
          _ = a_max.1 - a_min.1 + 1 := by rw [Nat.card_Icc]; omega
      have hdiff_div : ((a_max.1 - a_min.1 : ℕ) : ℝ) < ρ / ρ_c := by
        rw [Nat.cast_sub hmin_le, lt_div_iff₀ hρc]; nlinarith [hρ]
      have h1_le : (1 : ℝ) ≤ ρ / ρ_c := (one_le_div hρc).mpr hρ
      have hcast : ((S α).card : ℝ) ≤ ((a_max.1 - a_min.1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      rw [mul_div_assoc]; linarith
  calc (Km.card : ℝ) ≤ ((Fintype.piFinset S).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ∏ α, ((S α).card : ℝ) := by simp [Fintype.card_piFinset]
    _ ≤ ∏ _α : {i : Fin n // i ≠ i₀} × Fin m, (2 * ρ / ρ_c) := by gcongr with α; exact hcoord α
    _ = (2 * ρ / ρ_c) ^ (m * (n - 1)) := by rw [Finset.prod_const, Finset.card_univ, card_freeIdx]

/-- Finite Vitali covering extraction for constrained linear forms on an open subset
`U ⊆ [0, 1]^{nm}`: when `linFormConstrainedLimsupSet n m P Φ y r_rad` has full Lebesgue measure `1`
and `ENNReal.ofReal V_lo < volume U`, there exists a finite subfamily `G` of pairwise disjoint
`4 δ_rad`-closed balls inside `U` centered on constrained resonant planes above shell `Q_cut` whose
`20 δ_rad`-enlargements have total Lebesgue volume at least `V_lo`. -/
theorem exists_finset_linFormConstrainedVitali {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r_rad δ_rad : ℕ → ℝ} (hr_nn : ∀ q, 0 ≤ r_rad q)
    (hδ_eq : ∀ Q, 1 ≤ Q → 0 < r_rad Q → δ_rad Q = r_rad Q / Q)
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y r_rad) = 1)
    {U : Set (Fin n × Fin m → ℝ)} (hU_open : IsOpen U) (hUIcc : U ⊆ Set.Icc 0 1)
    {Q_cut : ℕ} (hQc : 1 ≤ Q_cut) {R_ub V_lo : ℝ} (hV_lt : ENNReal.ofReal V_lo < volume U)
    (hδ_ub : ∀ Q, Q_cut ≤ Q → 0 < r_rad Q → δ_rad Q ≤ R_ub)
    (hδ_small : ∀ ε > 0, ∃ Q_ε : ℕ, ∀ Q ≥ Q_ε, 0 < r_rad Q → δ_rad Q ≤ ε) :
    ∃ G : Finset (LinFormVitaliIdx n m),
      (∀ idx ∈ G, Q_cut ≤ linFormSupNorm idx.1 ∧ 0 < r_rad (linFormSupNorm idx.1) ∧
        0 < δ_rad (linFormSupNorm idx.1) ∧ P idx.2.1 idx.1 ∧
        (∀ j, linFormMul idx.1 idx.2.2 j = linFormConstrainedShift Φ y idx.2.1 j) ∧
        Metric.closedBall idx.2.2 (4 * δ_rad (linFormSupNorm idx.1)) ⊆ U) ∧
      (G : Set (LinFormVitaliIdx n m)).PairwiseDisjoint
        (fun idx ↦ Metric.closedBall idx.2.2 (4 * δ_rad (linFormSupNorm idx.1))) ∧
      V_lo ≤ ∑ idx ∈ G, (40 * δ_rad (linFormSupNorm idx.1)) ^ (n * m) := by
  classical
  let I : Set (LinFormVitaliIdx n m) := {idx |
    Q_cut ≤ linFormSupNorm idx.1 ∧ 0 < r_rad (linFormSupNorm idx.1) ∧ P idx.2.1 idx.1 ∧
    (∀ j, linFormMul idx.1 idx.2.2 j = linFormConstrainedShift Φ y idx.2.1 j) ∧
    closedBall idx.2.2 (4 * δ_rad (linFormSupNorm idx.1)) ⊆ U}
  have hδp : ∀ idx ∈ I, 0 < δ_rad (linFormSupNorm idx.1) := fun idx hidx ↦ by
    have hQ : 1 ≤ linFormSupNorm idx.1 := hQc.trans hidx.1
    rw [hδ_eq _ hQ hidx.2.1]; exact div_pos hidx.2.1 (by exact_mod_cast hQ)
  obtain ⟨J, hJI, hJ_disj, hJ_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall I (fun idx ↦ idx.2.2)
      (fun idx ↦ 4 * δ_rad (linFormSupNorm idx.1)) (4 * R_ub)
      (fun idx hidx ↦ by linarith [hδ_ub _ hidx.1 hidx.2.1]) 5 (by norm_num)
  let W := linFormConstrainedLimsupSet n m P Φ y r_rad
  have hcov : U ∩ W ⊆ ⋃ idx ∈ J, closedBall idx.2.2 (20 * δ_rad (linFormSupNorm idx.1)) := by
    intro x ⟨hxU, hxW⟩
    obtain ⟨ε_x, hε_x, hx_ball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨Q_x, hQx⟩ := hδ_small (ε_x / 5) (by positivity)
    obtain ⟨q, hq_ge, -, p, hPpq, hp_lt⟩ :=
      (mem_linFormConstrainedLimsupSet_iff.mp hxW) (max Q_cut Q_x)
    let Q := linFormSupNorm q
    have hq_cut : Q_cut ≤ Q := (le_max_left Q_cut Q_x).trans ((le_max_right 1 _).trans hq_ge)
    have hq_x : Q_x ≤ Q := (le_max_right Q_cut Q_x).trans ((le_max_right 1 _).trans hq_ge)
    have hQ : 1 ≤ Q := hQc.trans hq_cut
    have hr_pos : 0 < r_rad Q := (hr_nn Q).eq_or_lt.resolve_left fun h0 ↦ by
      have hlt0 := hp_lt ⟨0, hm⟩; rw [show r_rad Q = 0 from h0.symm] at hlt0
      exact absurd hlt0 (not_lt.mpr (abs_nonneg _))
    obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm hn q
    let w := linFormPlaneLift q i₀ (linFormConstrainedShift Φ y p) 0 x
    have hqne : q i₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hi₀; omega
    have hdw : dist x w < δ_rad Q := (hδ_eq Q hQ hr_pos).symm ▸
      dist_linFormPlaneLift_lt hQ hi₀ (linFormConstrainedShift Φ y p) 0 hr_pos
        fun j ↦ by simpa [linFormConstrainedShift_apply, sub_sub] using hp_lt j
    have hwU : closedBall w (4 * δ_rad Q) ⊆ U := fun z hz ↦ hx_ball <| by
      rw [mem_ball]; rw [mem_closedBall] at hz
      linarith [dist_triangle z w x, dist_comm w x, hQx Q hq_x hr_pos]
    have hwI : (q, p, w) ∈ I := ⟨hq_cut, hr_pos, hPpq, fun j ↦ by
      simpa using linFormMul_linFormPlaneLift hqne (linFormConstrainedShift Φ y p) 0 x j, hwU⟩
    obtain ⟨idx', hidx'J, hsub⟩ := hJ_cov (q, p, w) hwI
    have hδp' : 0 < δ_rad Q := hδp (q, p, w) hwI
    exact mem_iUnion₂.mpr ⟨idx', hidx'J, mem_closedBall.mpr ((mem_closedBall.mp
      (hsub (mem_closedBall.mpr (by change dist x w ≤ 4 * δ_rad Q; linarith)))).trans_eq
      (by ring))⟩
  have hJ_count : J.Countable :=
    Set.PairwiseDisjoint.countable_of_isOpen (ι := LinFormVitaliIdx n m)
      (fun _ ha _ hb hab ↦ (hJ_disj ha hb hab).mono ball_subset_closedBall ball_subset_closedBall)
      (fun _ _ ↦ isOpen_ball) fun idx hidx ↦
        ⟨idx.2.2, mem_ball_self (mul_pos (by norm_num) (hδp idx (hJI hidx)))⟩
  have hUW_vol : volume (U ∩ W) = volume U := by
    have hnull : volume (Icc (0 : CMat n m) 1 \ W) = 0 := by
      rw [measure_sdiff (linFormConstrainedLimsupSet_subset_Icc n m _ _ _ _)
        (measurableSet_linFormConstrainedLimsupSet n m _ _ _ _).nullMeasurableSet
        (by rw [hfull]; exact ENNReal.one_ne_top), volume_Icc_zero_one, hfull, tsub_self]
    have hsub_u : U ⊆ (U ∩ W) ∪ (Icc 0 1 \ W) := fun x hx ↦
      (em (x ∈ W)).elim (fun h ↦ Or.inl ⟨hx, h⟩) fun h ↦ Or.inr ⟨hUIcc hx, h⟩
    exact le_antisymm (measure_mono inter_subset_left)
      ((measure_mono hsub_u).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
  have hlt_tsum : ENNReal.ofReal V_lo <
      ∑' idx : J, ENNReal.ofReal ((40 * δ_rad (linFormSupNorm idx.1.1)) ^ (n * m)) := by
    have hC : Countable J := hJ_count.to_subtype
    refine hV_lt.trans_le (hUW_vol ▸ (measure_mono hcov).trans ?_)
    rw [biUnion_eq_iUnion]; refine (measure_iUnion_le _).trans_eq (tsum_congr fun idx ↦ ?_)
    rw [volume_closedBall_linFormMatrix _ (by linarith [hδp idx.1 (hJI idx.2)])]; congr 2; ring
  rw [tsum_eq_iSup_sum] at hlt_tsum; obtain ⟨G_J, hG_gt⟩ := lt_iSup_iff.mp hlt_tsum
  let G : Finset (LinFormVitaliIdx n m) := G_J.image Subtype.val
  refine ⟨G, fun idx hidx ↦ ?_, fun a ha b hb hab ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hidx with ⟨j, -, rfl⟩
    have hj := hJI j.2; exact ⟨hj.1, hj.2.1, hδp j.1 hj, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2⟩
  · rcases Finset.mem_image.mp ha with ⟨aJ, -, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨bJ, -, rfl⟩; exact hJ_disj aJ.2 bJ.2 hab
  · rw [← ENNReal.ofReal_sum_of_nonneg fun idx _ ↦
      pow_nonneg (by linarith [hδp idx.1 (hJI idx.2)]) _] at hG_gt
    exact (le_of_not_ge fun hle ↦ hG_gt.not_ge (ENNReal.ofReal_le_ofReal hle)).trans_eq
      (Finset.sum_image (s := G_J) (g := Subtype.val)
        (f := fun idx : LinFormVitaliIdx n m ↦ (40 * δ_rad (linFormSupNorm idx.1)) ^ (n * m))
        (fun _ _ _ _ hab ↦ Subtype.ext hab)).symm

/-- Single Vitali ball on a constrained resonant plane together with its finite `(6 * ρc)`-separated
family of child grid centers. -/
@[ext]
structure ConstrainedVitaliBall (n m : ℕ) where
  /-- Resonant integer vector `q ∈ ℤ^n`. -/
  q : Fin n → ℤ
  /-- Vitali ball center `w ∈ ℝ^{n × m}` on the constrained affine resonant plane. -/
  w : Fin n × Fin m → ℝ
  /-- Transformed Vitali ball radius `δg`. -/
  δg : ℝ
  /-- Child grid ball radius `ρc = (r |q|_∞ / |q|_∞) / (2 n)`. -/
  ρc : ℝ
  /-- Finite `(6 * ρc)`-separated set of child grid centers in `closedBall w (δg / 2)`. -/
  pts : Finset (Fin n × Fin m → ℝ)

/-- Combined per-round Vitali and affine-plane-grid geometric constant in dimension `n × m`. -/
noncomputable def constrainedVitaliConst (n m : ℕ) : ℝ :=
  (1 / (4 * (160 : ℝ) ^ (n * m))) * (1 / ((7 * (n : ℝ)) ^ (m * (n - 1)) * (2 * (n : ℝ)) ^ m))

/-- Definitional unfolding of `MeasureTheory.constrainedVitaliConst`. -/
theorem constrainedVitaliConst_def (n m : ℕ) :
    constrainedVitaliConst n m =
      (1 / (4 * (160 : ℝ) ^ (n * m))) *
        (1 / ((7 * (n : ℝ)) ^ (m * (n - 1)) * (2 * (n : ℝ)) ^ m)) := rfl

/-- Positivity of `MeasureTheory.constrainedVitaliConst` when `1 ≤ n`. -/
theorem constrainedVitaliConst_pos {n m : ℕ} (hn : 1 ≤ n) : 0 < constrainedVitaliConst n m := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [constrainedVitaliConst_def]; positivity

/-- Cumulative closed `(3 * ρc)`-halo exclusion set removed prior to round `u` in multi-round
Vitali packing. -/
def constrainedRoundExcl {n m : ℕ} (rounds : ℕ → Finset (ConstrainedVitaliBall n m)) (u : ℕ) :
    Set (Fin n × Fin m → ℝ) :=
  ⋃ k ∈ Finset.range u, ⋃ b ∈ rounds k, ⋃ z ∈ b.pts, Metric.closedBall z (3 * b.ρc)

/-- Definitional unfolding of `MeasureTheory.constrainedRoundExcl`. -/
theorem constrainedRoundExcl_def {n m : ℕ} (rounds : ℕ → Finset (ConstrainedVitaliBall n m))
    (u : ℕ) :
    constrainedRoundExcl rounds u =
      ⋃ k ∈ Finset.range u, ⋃ b ∈ rounds k, ⋃ z ∈ b.pts, Metric.closedBall z (3 * b.ρc) := rfl

@[simp, grind =]
theorem mem_constrainedRoundExcl_iff {n m : ℕ} {rounds : ℕ → Finset (ConstrainedVitaliBall n m)}
    {u : ℕ} {x : Fin n × Fin m → ℝ} :
    x ∈ constrainedRoundExcl rounds u ↔
      ∃ k < u, ∃ b ∈ rounds k, ∃ z ∈ b.pts, x ∈ Metric.closedBall z (3 * b.ρc) := by
  simp [constrainedRoundExcl_def]

/-- Every cumulative round exclusion set `constrainedRoundExcl rounds u` is closed. -/
theorem isClosed_constrainedRoundExcl {n m : ℕ} (rounds : ℕ → Finset (ConstrainedVitaliBall n m))
    (u : ℕ) : IsClosed (constrainedRoundExcl rounds u) :=
  (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦
    (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦
      (Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ isClosed_closedBall

/-- Geometric and measure-theoretic invariants of a constrained Vitali ball `b` inside an open set
`U` with shell threshold `Q_min` and radius cap `η_rad`. -/
structure IsConstrainedResonantBall {n m : ℕ} (f : ℝ → ℝ)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (r : ℕ → ℝ) (U : Set (Fin n × Fin m → ℝ)) (Q_min : ℕ) (η_rad : ℝ)
    (b : ConstrainedVitaliBall n m) : Prop where
  /-- Supremum-norm shell lower bound `max 1 Q_min ≤ |b.q|_∞`. -/
  sup_norm_ge : max 1 Q_min ≤ linFormSupNorm b.q
  /-- Positivity of transformed Vitali radius `b.δg`. -/
  δg_pos : 0 < b.δg
  /-- Positivity of child grid radius `b.ρc`. -/
  ρc_pos : 0 < b.ρc
  /-- Upper bound `b.δg ≤ η_rad`. -/
  δg_le : b.δg ≤ η_rad
  /-- Separation ratio `14 * n * b.ρc ≤ b.δg` between child and parent scales. -/
  ρc_le_δg : 14 * (n : ℝ) * b.ρc ≤ b.δg
  /-- Inclusion of `closedBall b.w (4 * b.δg)` in `U`. -/
  closed_ball_subset : Metric.closedBall b.w (4 * b.δg) ⊆ U
  /-- Nonemptiness of the child grid center set `b.pts`. -/
  pts_nonempty : b.pts.Nonempty
  /-- Pairwise disjointness of `(3 * b.ρc)`-closed halos around child grid centers. -/
  pts_disjoint : (b.pts : Set (Fin n × Fin m → ℝ)).PairwiseDisjoint
    (fun z ↦ Metric.closedBall z (3 * b.ρc))
  /-- Every child center lies in `closedBall b.w (b.δg / 2)`, with `(3 * b.ρc)`-halo inside
  `closedBall b.w (4 * b.δg)` and `b.ρc`-ball inside the constrained resonant set. -/
  pts_mem : ∀ z ∈ b.pts, z ∈ Metric.closedBall b.w (b.δg / 2) ∧
    Metric.closedBall z (3 * b.ρc) ⊆ Metric.closedBall b.w (4 * b.δg) ∧
    Metric.closedBall z b.ρc ⊆
      linFormConstrainedResonantSet n m P Φ y b.q (r (linFormSupNorm b.q))
  /-- Affine-plane counting bound on child balls meeting any open `d_∞`-ball `ball z₀ ρ` of radius
  `ρ ≥ b.ρc`. -/
  pts_card_meet_le : ∀ (z₀ : Fin n × Fin m → ℝ) (ρ : ℝ) (S : Finset (Fin n × Fin m → ℝ)),
    b.ρc ≤ ρ → S ⊆ b.pts → (∀ z ∈ S, (Metric.closedBall z b.ρc ∩ Metric.ball z₀ ρ).Nonempty) →
    (S.card : ℝ) ≤ (2 * ρ / b.ρc) ^ (m * (n - 1))
  /-- Gauge-weight upper bound `|b.pts| * f b.ρc ≤ b.δg ^ (n * m)`. -/
  pts_weight_le : (b.pts.card : ℝ) * f b.ρc ≤ b.δg ^ (n * m)

/-- Multi-round Vitali family of constrained resonant balls inside `ball c' (r_L / 8)` across `T`
rounds, with pairwise disjointness within each round, round-to-round halo exclusion, and uniform
per-round gauge-weight lower bound. -/
structure IsConstrainedVitaliRoundFamily {n m : ℕ} (f : ℝ → ℝ)
    (P : (Fin m → ℤ) → (Fin n → ℤ) → Prop) (Φ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ)
    (r : ℕ → ℝ) (c' : Fin n × Fin m → ℝ) (r_L : ℝ) (Q_min : ℕ) (η_rad : ℝ) (T : ℕ)
    (rounds : ℕ → Finset (ConstrainedVitaliBall n m)) : Prop where
  /-- Within each round `u < T`, the `4 * b.δg` Vitali closed balls are pairwise disjoint. -/
  pairwise_disjoint : ∀ u < T, ((rounds u : Set (ConstrainedVitaliBall n m)).PairwiseDisjoint
    fun b ↦ Metric.closedBall b.w (4 * b.δg))
  /-- Every ball in round `u < T` is a constrained resonant ball in `ball c' (r_L / 8)` outside the
  prior exclusion set `constrainedRoundExcl rounds u`. -/
  ball_resonant : ∀ u < T, ∀ b ∈ rounds u,
    IsConstrainedResonantBall f P Φ y r (Metric.ball c' (r_L / 8) \ constrainedRoundExcl rounds u)
      Q_min η_rad b
  /-- Uniform per-round raw `f`-weight lower bound `constrainedVitaliConst n m * r_L ^ (n * m)`. -/
  sum_weight_ge : ∀ u < T,
    constrainedVitaliConst n m * r_L ^ (n * m) ≤ ∑ b ∈ rounds u, (b.pts.card : ℝ) * f b.ρc

private structure ConstrainedDivCtx (n m : ℕ) where
  hn : 1 ≤ n
  hm : 1 ≤ m
  f : ℝ → ℝ
  g : ℝ → ℝ
  hf : IsDimensionFunction f
  hg : IsDimensionFunction g
  hg_eq : ∀ t : ℝ, 0 < t → g t = t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t
  hanti : AntitoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Ioi 0)
  hdiv : Tendsto (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) atTop
  P : (Fin m → ℤ) → (Fin n → ℤ) → Prop
  Φ : Matrix (Fin m) (Fin m) ℝ
  y : Fin m → ℝ
  r : ℕ → ℝ
  hr : ∀ q : ℕ, 0 ≤ r q
  hr_tend : Tendsto (fun q : ℕ ↦ r q / (q : ℝ)) atTop (𝓝 0)
  hfull : volume (linFormConstrainedLimsupSet n m P Φ y fun q ↦
    if r q = 0 then 0 else (q : ℝ) * (g (r q / q)) ^ ((1 : ℝ) / m)) = 1

namespace ConstrainedDivCtx

private noncomputable def δ {n m : ℕ} (ctx : ConstrainedDivCtx n m) (Q : ℕ) : ℝ := ctx.r Q / Q

private noncomputable def δg {n m : ℕ} (ctx : ConstrainedDivCtx n m) (Q : ℕ) : ℝ :=
  (ctx.g (ctx.δ Q)) ^ ((1 : ℝ) / m)

private noncomputable def rTrans {n m : ℕ} (ctx : ConstrainedDivCtx n m) (Q : ℕ) : ℝ :=
  if ctx.r Q = 0 then 0 else (Q : ℝ) * ctx.δg Q

private noncomputable def cRound {n m : ℕ} (_ : ConstrainedDivCtx n m) : ℝ :=
  1 / (4 * (160 : ℝ) ^ (n * m))

private noncomputable def cGrid {n m : ℕ} (_ : ConstrainedDivCtx n m) : ℝ :=
  1 / ((7 * (n : ℝ)) ^ (m * (n - 1)) * (2 * (n : ℝ)) ^ m)

private lemma f_eq_pow_mul_g {n m : ℕ} (ctx : ConstrainedDivCtx n m) {t : ℝ} (ht : 0 < t) :
    ctx.f t = t ^ (m * (n - 1)) * ctx.g t :=
  eq_pow_mul_of_rpow_neg_natCast ht (ctx.hg_eq t ht)

private lemma g_div_pow_eq {n m : ℕ} (ctx : ConstrainedDivCtx n m) {t : ℝ} (ht : 0 < t) :
    ctx.g t / t ^ m = ctx.f t / t ^ ((n * m : ℕ) : ℝ) := by
  rw [ctx.f_eq_pow_mul_g ht, ← Real.rpow_natCast t m, ← Real.rpow_natCast t (m * (n - 1))]
  have h1 : m * (n - 1) + m = n * m := by
    rw [show m * (n - 1) + m = m * (n - 1 + 1) by ring, Nat.sub_add_cancel ctx.hn, mul_comm]
  rw [← (by exact_mod_cast h1 : ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) = ((n * m : ℕ) : ℝ)),
    Real.rpow_add ht]; field_simp [(Real.rpow_pos_of_pos ht _).ne']

private lemma exists_Q_thresholds {n m : ℕ} (ctx : ConstrainedDivCtx n m) {ε_rad M_div : ℝ}
    (hε : 0 < ε_rad) : ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ Q ≥ Q₀, 0 < ctx.r Q →
      ctx.δg Q ≤ ε_rad ∧ M_div ≤ ctx.g (ctx.δ Q) / (ctx.δ Q) ^ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast ctx.hm
  obtain ⟨t₁, ht₁, ht₁_big⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ctx.hdiv.eventually (eventually_ge_atTop M_div)))
  obtain ⟨t₂, ht₂, ht₂_small⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ctx.hg.tendsto_zero.eventually (gt_mem_nhds (pow_pos hε m))))
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp (ctx.hr_tend.eventually (gt_mem_nhds (lt_min ht₁ ht₂)))
  refine ⟨max 1 Q₁, le_max_left _ _, fun Q hQ hrQ ↦ ?_⟩
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (le_max_left 1 Q₁).trans hQ
  have hδ_pos : 0 < ctx.δ Q := by dsimp only [δ]; positivity
  have hδ_lt : ctx.δ Q < min t₁ t₂ := hQ₁ Q ((le_max_right 1 Q₁).trans hQ)
  have hg_lt : ctx.g (ctx.δ Q) < ε_rad ^ m := ht₂_small
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt.trans_le (min_le_right _ _))
    (mem_Ioi.mpr hδ_pos)
  refine ⟨(Real.rpow_le_rpow (ctx.hg.pos hδ_pos).le hg_lt.le (by positivity)).trans_eq ?_,
    (ctx.g_div_pow_eq hδ_pos).symm ▸ ht₁_big
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt.trans_le (min_le_left _ _))
      (mem_Ioi.mpr hδ_pos)⟩
  rw [← Real.rpow_natCast ε_rad m, ← Real.rpow_mul hε.le, mul_one_div_cancel hm_pos.ne',
    Real.rpow_one]

private lemma build_ball {n m : ℕ} (ctx : ConstrainedDivCtx n m)
    {U : Set (CMat n m)} {Q_min : ℕ} {η_rad M_div : ℝ} (hM : 7 ^ m ≤ M_div) {q : Fin n → ℤ}
    (hq_min : max 1 Q_min ≤ linFormSupNorm q) (hr_pos : 0 < ctx.r (linFormSupNorm q))
    (hδg_le : ctx.δg (linFormSupNorm q) ≤ η_rad)
    (hdiv_ge : M_div ≤ ctx.g (ctx.δ (linFormSupNorm q)) / (ctx.δ (linFormSupNorm q)) ^ m)
    {p : Fin m → ℤ} (hP : ctx.P p q) {w : CMat n m}
    (hw_eq : ∀ j, linFormMul q w j = linFormConstrainedShift ctx.Φ ctx.y p j)
    (hU : closedBall w (4 * ctx.δg (linFormSupNorm q)) ⊆ U) (hIcc : U ⊆ Icc 0 1) :
    ∃ b : ConstrainedVitaliBall n m,
      IsConstrainedResonantBall ctx.f ctx.P ctx.Φ ctx.y ctx.r U Q_min η_rad b ∧
      b.w = w ∧ b.δg = ctx.δg (linFormSupNorm q) ∧
      ctx.cGrid * b.δg ^ (n * m) ≤ (b.pts.card : ℝ) * ctx.f b.ρc ∧
      (b.pts.card : ℝ) * (6 * b.ρc) ^ (n * m) ≤
        ((6 : ℝ) ^ (n * m) / M_div) * b.δg ^ (n * m) := by
  classical
  let Q := linFormSupNorm q; have hQ : 1 ≤ Q := (le_max_left 1 Q_min).trans hq_min
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast ctx.hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast ctx.hm
  let δ := ctx.δ Q; let δg := ctx.δg Q; let ρ_c := δ / (2 * n)
  have hδ_pos : 0 < δ := by dsimp only [δ, ConstrainedDivCtx.δ]; positivity
  have hg_pos : 0 < ctx.g δ := ctx.hg.pos hδ_pos
  have hδg_pos : 0 < δg := Real.rpow_pos_of_pos hg_pos _
  have hρc_pos : 0 < ρ_c := by positivity
  have hδg_pow : δg ^ m = ctx.g δ := by
    dsimp only [δg, ConstrainedDivCtx.δg]
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hg_pos.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hρc_le_δg : 14 * n * ρ_c ≤ δg := by
    rw [show 14 * (n : ℝ) * ρ_c = 7 * δ by dsimp only [ρ_c]; field_simp [hn_pos.ne']; norm_num]
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt ctx.hm) hδg_pos.le <| by
      rw [hδg_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right (hM.trans hdiv_ge) (pow_pos hδ_pos m).le).trans_eq
        (div_mul_cancel₀ _ (pow_pos hδ_pos m).ne')
  obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm ctx.hn q
  let L_g : ℝ := δg / (2 * n); let h : ℝ := 7 * ρ_c; let N : ℕ := Nat.floor (2 * L_g / h) + 1
  have hrat_eq : 2 * L_g / h = δg / (7 * n * ρ_c) := by dsimp only [L_g, h]; field_simp [hn_pos.ne']
  have hN_lb : δg / (7 * n * ρ_c) ≤ (N : ℝ) := by
    rw [← hrat_eq]; dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hN_ub : (N : ℝ) ≤ 2 * δg / (7 * n * ρ_c) := by
    have hfl := Nat.floor_le (by positivity : 0 ≤ 2 * L_g / h)
    have h2 : 2 ≤ 2 * L_g / h := by rw [hrat_eq, le_div_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc, ← hrat_eq]; dsimp only [N]; push_cast; linarith
  let cShift := linFormConstrainedShift ctx.Φ ctx.y p
  let gridPt := cGridPt q i₀ cShift w L_g h (N := N)
  have hgrid_inj : Function.Injective gridPt := fun k₁ k₂ heq ↦ by
    by_contra hne
    exact not_disjoint_iff.mpr ⟨gridPt k₁, mem_closedBall_self (by positivity), by
      rw [heq]; exact mem_closedBall_self (by positivity)⟩
      (cGridPt_disj3 q i₀ cShift w L_g hρc_pos hne)
  let pts : Finset (CMat n m) := Finset.univ.image gridPt
  have hpts_card : pts.card = N ^ (m * (n - 1)) := by
    rw [Finset.card_image_of_injective _ hgrid_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, card_freeIdx]
  have hpts_disj : (pts : Set (CMat n m)).PairwiseDisjoint (fun z ↦ closedBall z (3 * ρ_c)) :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ by
      rcases Finset.mem_image.mp hz₁ with ⟨k₁, -, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨k₂, -, rfl⟩
      exact cGridPt_disj3 q i₀ cShift w L_g hρc_pos (fun h ↦ hne (congrArg gridPt h))
  have hpts_mem : ∀ z ∈ pts, z ∈ closedBall w (δg / 2) ∧
      closedBall z (3 * ρ_c) ⊆ closedBall w (4 * δg) ∧
      closedBall z ρ_c ⊆ linFormConstrainedResonantSet n m ctx.P ctx.Φ ctx.y q (ctx.r Q) := by
    intro z hz; rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    have hdz : dist (gridPt k) w ≤ δg / 2 := (cGridPt_dist_le ctx.hn hQ rfl hi₀ cShift w hw_eq
      (by positivity) (by positivity) N rfl k).trans_eq
      (by dsimp only [L_g]; field_simp [hn_pos.ne'])
    have hsub3 : closedBall (gridPt k) (3 * ρ_c) ⊆ closedBall w (4 * δg) := fun z' hy ↦
      mem_closedBall.mpr <| (dist_triangle z' (gridPt k) w).trans <| by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ctx.hn
        nlinarith [mem_closedBall.mp hy, hρc_le_δg, hρc_pos]
    have hqne : q i₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hi₀; omega
    have hbd : (n : ℝ) * Q * ρ_c < ctx.r Q := by
      rw [show (n : ℝ) * Q * ρ_c = ctx.r Q / 2 by
        dsimp only [ρ_c, δ, ConstrainedDivCtx.δ]; field_simp [hn_pos.ne', hQpos.ne']]
      exact half_lt_self hr_pos
    exact ⟨mem_closedBall.mpr hdz, hsub3, closedBall_subset_linFormConstrainedResonantSet rfl
      hP (fun j ↦ by
        dsimp only [gridPt, cGridPt]
        simpa only [Pi.zero_apply, Int.cast_zero, add_zero] using
          linFormMul_linFormPlaneLift hqne cShift 0 _ j)
      hρc_pos.le hbd ((closedBall_subset_closedBall (by linarith)).trans
        (hsub3.trans (hU.trans hIcc)))⟩
  have hpts_meet : ∀ (z₀ : CMat n m) (ρ : ℝ) (S : Finset (CMat n m)), ρ_c ≤ ρ → S ⊆ pts →
      (∀ z ∈ S, (closedBall z ρ_c ∩ ball z₀ ρ).Nonempty) →
      (S.card : ℝ) ≤ (2 * ρ / ρ_c) ^ (m * (n - 1)) := fun z₀ ρ S hρ hS hmeet ↦ by
    let Km : Finset ({i : Fin n // i ≠ i₀} × Fin m → Fin N) :=
      Finset.univ.filter fun k ↦ (closedBall (gridPt k) ρ_c ∩ ball z₀ ρ).Nonempty
    have hS_sub : S ⊆ Km.image gridPt := fun z hz ↦ by
      rcases Finset.mem_image.mp (hS hz) with ⟨k, -, rfl⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmeet _ hz⟩, rfl⟩
    exact (by exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_image_le :
      (S.card : ℝ) ≤ Km.card).trans (cGridPt_meet_card_le q i₀ cShift w L_g hρc_pos z₀ hρ Km
        fun k hk ↦ (Finset.mem_filter.mp hk).2)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ctx.hn
  have hρc_le_δ : ρ_c ≤ δ := div_le_self hδ_pos.le (by linarith)
  have hnm_split : m * (n - 1) + m = n * m := by
    rw [show m * (n - 1) + m = m * (n - 1 + 1) by ring, Nat.sub_add_cancel ctx.hn, mul_comm]
  have h27_le : (2 / (7 * (n : ℝ))) ^ (m * (n - 1)) ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hN_rhoc_ub : (N : ℝ) ^ (m * (n - 1)) * ρ_c ^ (m * (n - 1)) ≤ δg ^ (m * (n - 1)) := by
    have h1 := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg N) hN_ub (m * (n - 1)))
      (pow_pos hρc_pos (m * (n - 1))).le
    have h2 : (2 * δg / (7 * n * ρ_c)) ^ (m * (n - 1)) * ρ_c ^ (m * (n - 1)) =
        (2 / (7 * (n : ℝ))) ^ (m * (n - 1)) * δg ^ (m * (n - 1)) := by
      rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hn_pos.ne', hρc_pos.ne']
    exact h1.trans (h2 ▸ mul_le_of_le_one_left (pow_pos hδg_pos _).le h27_le)
  have hlb : ctx.cGrid * δg ^ (n * m) ≤ (pts.card : ℝ) * ctx.f ρ_c := by
    rw [hpts_card, Nat.cast_pow, ctx.f_eq_pow_mul_g hρc_pos]
    have hg_lb : ctx.g δ / (2 * n) ^ m ≤ ctx.g ρ_c := by
      have h2n : 2 * (n : ℝ) * ρ_c = δ := by dsimp only [ρ_c]; field_simp [hn_pos.ne']
      have hanti : ctx.g δ / δ ^ m ≤ ctx.g ρ_c / ρ_c ^ m := by
        rw [ctx.g_div_pow_eq hδ_pos, ctx.g_div_pow_eq hρc_pos]
        exact ctx.hanti (mem_Ioi.mpr hρc_pos) (mem_Ioi.mpr hδ_pos) hρc_le_δ
      have hmul := mul_le_mul_of_nonneg_right hanti (pow_pos hδ_pos m).le
      rw [div_mul_cancel₀ _ (pow_pos hδ_pos m).ne', ← h2n, mul_pow, div_mul_eq_mul_div,
        ← mul_assoc, mul_div_cancel_right₀ _ (pow_pos hρc_pos m).ne', h2n] at hmul
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hNpow := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ δg / (7 * n * ρ_c)) hN_lb (m * (n - 1)))
      (pow_pos hρc_pos (m * (n - 1))).le
    rw [← mul_pow, show (δg / (7 * n * ρ_c)) * ρ_c = δg / (7 * n) by
      field_simp [hn_pos.ne', hρc_pos.ne'], div_pow] at hNpow
    rw [← mul_assoc]; refine ((show ctx.cGrid * δg ^ (n * m) =
        (δg ^ (m * (n - 1)) / (7 * n) ^ (m * (n - 1))) * (ctx.g δ / (2 * n) ^ m) by
      dsimp only [ConstrainedDivCtx.cGrid]; rw [← hnm_split, pow_add, hδg_pow]; ring) ▸
      mul_le_mul hNpow hg_lb (by positivity) (by positivity))
  have hub : (pts.card : ℝ) * ctx.f ρ_c ≤ δg ^ (n * m) := by
    rw [hpts_card, Nat.cast_pow, ctx.f_eq_pow_mul_g hρc_pos, ← mul_assoc, ← hnm_split,
      pow_add, hδg_pow]
    exact mul_le_mul hN_rhoc_ub (ctx.hg.monotoneOn (mem_Ioi.mpr hρc_pos) (mem_Ioi.mpr hδ_pos)
      hρc_le_δ) (ctx.hg.pos hρc_pos).le (pow_pos hδg_pos _).le
  have hvol : (pts.card : ℝ) * (6 * ρ_c) ^ (n * m) ≤
      ((6 : ℝ) ^ (n * m) / M_div) * δg ^ (n * m) := by
    have hM_pos : 0 < M_div := lt_of_lt_of_le (pow_pos (by norm_num) m) hM
    have hinv : δ ^ m / ctx.g δ ≤ M_div⁻¹ := by
      rw [← inv_div, ← one_div, ← one_div]; exact one_div_le_one_div_of_le hM_pos hdiv_ge
    have hρc_pow : ρ_c ^ (n * m) = ρ_c ^ (m * (n - 1)) * ρ_c ^ m := by
      rw [← hnm_split, pow_add]
    rw [hpts_card, Nat.cast_pow, mul_pow, hρc_pow]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hN_rhoc_ub
      (pow_le_pow_left₀ hρc_pos.le hρc_le_δ m) (pow_pos hρc_pos m).le (pow_pos hδg_pos _).le)
      (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ (n * m))
    have h2 : (6 : ℝ) ^ (n * m) * (δg ^ (m * (n - 1)) * δ ^ m) =
        (6 : ℝ) ^ (n * m) * δg ^ (n * m) * (δ ^ m / ctx.g δ) := by
      rw [show δg ^ (n * m) = δg ^ (m * (n - 1)) * ctx.g δ by rw [← hnm_split, pow_add, hδg_pow]]
      field_simp [hg_pos.ne']
    have h3 : (N : ℝ) ^ (m * (n - 1)) * ((6 : ℝ) ^ (n * m) * (ρ_c ^ (m * (n - 1)) * ρ_c ^ m)) =
        (6 : ℝ) ^ (n * m) * ((N : ℝ) ^ (m * (n - 1)) * ρ_c ^ (m * (n - 1)) * ρ_c ^ m) := by ring
    have h4 : ((6 : ℝ) ^ (n * m) / M_div) * δg ^ (n * m) =
        (6 : ℝ) ^ (n * m) * δg ^ (n * m) * M_div⁻¹ := by ring
    calc (N : ℝ) ^ (m * (n - 1)) * ((6 : ℝ) ^ (n * m) * (ρ_c ^ (m * (n - 1)) * ρ_c ^ m))
        = (6 : ℝ) ^ (n * m) * ((N : ℝ) ^ (m * (n - 1)) * ρ_c ^ (m * (n - 1)) * ρ_c ^ m) := h3
      _ ≤ (6 : ℝ) ^ (n * m) * (δg ^ (m * (n - 1)) * δ ^ m) := h1
      _ = (6 : ℝ) ^ (n * m) * δg ^ (n * m) * (δ ^ m / ctx.g δ) := h2
      _ ≤ (6 : ℝ) ^ (n * m) * δg ^ (n * m) * M_div⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((6 : ℝ) ^ (n * m) / M_div) * δg ^ (n * m) := h4.symm
  exact ⟨⟨q, w, δg, ρ_c, pts⟩, ⟨hq_min, hδg_pos, hρc_pos, hδg_le, hρc_le_δg, hU,
    Finset.card_pos.mp (hpts_card ▸ pow_pos (Nat.succ_pos _) _),
    hpts_disj, hpts_mem, hpts_meet, hub⟩, rfl, rfl, hlb, hvol⟩

private lemma single_round_step {n m : ℕ} (ctx : ConstrainedDivCtx n m)
    {c' : CMat n m} {r_L : ℝ} (hr_L : 0 < r_L) (hIcc : closedBall c' r_L ⊆ Icc 0 1)
    (Q_min : ℕ) {η_rad M_div : ℝ} (hη : 0 < η_rad) (hM : 7 ^ m ≤ M_div)
    {C_t : Set (CMat n m)} (hC_closed : IsClosed C_t)
    (hCt_vol : volume C_t ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m))) :
    ∃ Bt : Finset (ConstrainedVitaliBall n m),
      ((Bt : Set (ConstrainedVitaliBall n m)).PairwiseDisjoint
        fun b ↦ closedBall b.w (4 * b.δg)) ∧
      (∀ b ∈ Bt, IsConstrainedResonantBall ctx.f ctx.P ctx.Φ ctx.y ctx.r
        (ball c' (r_L / 8) \ C_t) Q_min η_rad b) ∧
      constrainedVitaliConst n m * r_L ^ (n * m) ≤
        ∑ b ∈ Bt, (b.pts.card : ℝ) * ctx.f b.ρc ∧
      ∑ b ∈ Bt, (b.pts.card : ℝ) * (6 * b.ρc) ^ (n * m) ≤
        (6 : ℝ) ^ (n * m) * (r_L / 4) ^ (n * m) / M_div := by
  classical
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast ctx.hn
  have hrT_nn : ∀ q, 0 ≤ ctx.rTrans q := fun q ↦ by
    dsimp only [ConstrainedDivCtx.rTrans]; split_ifs with h0; · exact le_rfl
    rcases Nat.eq_zero_or_pos q with rfl | hq; · simp
    exact (mul_pos (by exact_mod_cast hq) (Real.rpow_pos_of_pos
      (ctx.hg.pos (div_pos ((ctx.hr q).lt_of_ne' h0) (by exact_mod_cast hq))) _)).le
  have hpos_r : ∀ Q, 1 ≤ Q → 0 < ctx.rTrans Q → 0 < ctx.r Q := fun Q _ hT ↦
    (ctx.hr Q).lt_of_ne' fun h0 ↦ by simp [ConstrainedDivCtx.rTrans, h0] at hT
  obtain ⟨Q₀, -, hQ₀⟩ := ctx.exists_Q_thresholds (M_div := M_div) hη
  let U_t := ball c' (r_L / 8) \ C_t
  have hUIcc : U_t ⊆ Icc 0 1 := sdiff_subset.trans
    ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hIcc)
  have hU_vol : ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) ≤ volume U_t := by
    have hsplit := measure_inter_add_sdiff (μ := volume) (ball c' (r_L / 8))
      hC_closed.measurableSet
    have hB_vol : volume (ball c' (r_L / 8)) = ENNReal.ofReal ((r_L / 4) ^ (n * m)) := by
      rw [volume_ball_linFormMatrix _ (by positivity), show 2 * (r_L / 8) = r_L / 4 by ring]
    have hCt_le : volume (ball c' (r_L / 8) ∩ C_t) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) :=
      (measure_mono inter_subset_right).trans hCt_vol
    calc ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m))
        ≤ volume (ball c' (r_L / 8)) - ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) := by
          rw [hB_vol, ← ENNReal.ofReal_sub _ (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ volume (ball c' (r_L / 8)) - volume (ball c' (r_L / 8) ∩ C_t) :=
          tsub_le_tsub_left hCt_le _
      _ = volume U_t := by
          rw [← hsplit, add_comm,
            ENNReal.add_sub_cancel_right (hCt_le.trans_lt ENNReal.ofReal_lt_top).ne]
  have hV_lt : ENNReal.ofReal ((1 / 4 : ℝ) * (r_L / 4) ^ (n * m)) < volume U_t :=
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith [show (0 : ℝ) < (r_L / 4) ^ (n * m) by positivity])).trans_le hU_vol
  obtain ⟨G, hG_mem, hG_disj, hG_sum⟩ := exists_finset_linFormConstrainedVitali ctx.hn ctx.hm
    hrT_nn (δ_rad := ctx.δg) (fun Q hQ hT' ↦ by
      have hrp := hpos_r Q hQ hT'; have hQp : (0 : ℝ) < Q := by exact_mod_cast hQ
      simp [ConstrainedDivCtx.rTrans, hrp.ne', mul_div_cancel_left₀ _ hQp.ne'])
    ctx.hfull (isOpen_ball.sdiff hC_closed) hUIcc (Q_cut := max (max 1 Q_min) Q₀)
    ((le_max_left 1 Q_min).trans (le_max_left _ Q₀)) (R_ub := η_rad) hV_lt
    (fun Q hQ hT' ↦ (hQ₀ Q ((le_max_right _ Q₀).trans hQ)
      (hpos_r Q ((le_max_left 1 Q_min).trans ((le_max_left _ Q₀).trans hQ)) hT')).1)
    (fun ε hε ↦ by
      obtain ⟨Qε, hQε1, hQε⟩ := ctx.exists_Q_thresholds (M_div := M_div) hε
      exact ⟨Qε, fun Q hQ hT' ↦ (hQε Q hQ (hpos_r Q (hQε1.trans hQ) hT')).1⟩)
  have hbuild : ∀ idx ∈ G, ∃ b : ConstrainedVitaliBall n m,
      IsConstrainedResonantBall ctx.f ctx.P ctx.Φ ctx.y ctx.r U_t Q_min η_rad b ∧
      b.w = idx.2.2 ∧ b.δg = ctx.δg (linFormSupNorm idx.1) ∧
      ctx.cGrid * b.δg ^ (n * m) ≤ (b.pts.card : ℝ) * ctx.f b.ρc ∧
      (b.pts.card : ℝ) * (6 * b.ρc) ^ (n * m) ≤
        ((6 : ℝ) ^ (n * m) / M_div) * b.δg ^ (n * m) := fun idx hidx ↦ by
    obtain ⟨hqc, hrT, -, hP, hw_eq, hwU⟩ := hG_mem idx hidx
    have hq_min : max 1 Q_min ≤ linFormSupNorm idx.1 := (le_max_left _ Q₀).trans hqc
    have hrp := hpos_r _ ((le_max_left 1 Q_min).trans hq_min) hrT
    obtain ⟨h1, h2⟩ := hQ₀ _ ((le_max_right _ Q₀).trans hqc) hrp
    exact ctx.build_ball hM hq_min hrp h1 h2 hP hw_eq hwU hUIcc
  let mkBall (idx : LinFormVitaliIdx n m) : ConstrainedVitaliBall n m :=
    if h : idx ∈ G then Classical.choose (hbuild idx h) else ⟨0, 0, 0, 0, ∅⟩
  have hmk : ∀ idx ∈ G,
      IsConstrainedResonantBall ctx.f ctx.P ctx.Φ ctx.y ctx.r U_t Q_min η_rad (mkBall idx) ∧
      (mkBall idx).w = idx.2.2 ∧ (mkBall idx).δg = ctx.δg (linFormSupNorm idx.1) ∧
      ctx.cGrid * (mkBall idx).δg ^ (n * m) ≤ ((mkBall idx).pts.card : ℝ) * ctx.f (mkBall idx).ρc ∧
      ((mkBall idx).pts.card : ℝ) * (6 * (mkBall idx).ρc) ^ (n * m) ≤
        ((6 : ℝ) ^ (n * m) / M_div) * (mkBall idx).δg ^ (n * m) := fun idx hidx ↦ by
    simp only [mkBall, hidx, ↓reduceDIte]; exact Classical.choose_spec (hbuild idx hidx)
  have hmk_inj : Set.InjOn mkBall (G : Set (LinFormVitaliIdx n m)) := fun a ha b hb heq ↦ by
    by_contra hne
    have hma := hmk a ha; have hmb := hmk b hb; have hpos := (hG_mem a ha).2.2.1
    exact not_disjoint_iff.mpr ⟨a.2.2, mem_closedBall_self (by linarith), by
      rw [← hma.2.1, heq, hmb.2.1]
      exact mem_closedBall_self (by linarith [(hG_mem b hb).2.2.1])⟩ (hG_disj ha hb hne)
  let Bt : Finset (ConstrainedVitaliBall n m) := G.image mkBall
  have hpw_t : (Bt : Set (ConstrainedVitaliBall n m)).PairwiseDisjoint
      fun b ↦ closedBall b.w (4 * b.δg) := fun b₁ hb₁ b₂ hb₂ hne ↦ by
    rcases Finset.mem_image.mp hb₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨b, hb, rfl⟩
    have hma := hmk a ha; have hmb := hmk b hb
    dsimp only [Function.onFun]; rw [hma.2.1, hma.2.2.1, hmb.2.1, hmb.2.2.1]
    exact hG_disj ha hb (fun h ↦ hne (congrArg mkBall h))
  have hok_t : ∀ b ∈ Bt,
      IsConstrainedResonantBall ctx.f ctx.P ctx.Φ ctx.y ctx.r U_t Q_min η_rad b := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨idx, hidx, rfl⟩; exact (hmk idx hidx).1
  have hsum_δg : ctx.cRound * r_L ^ (n * m) ≤ ∑ b ∈ Bt, b.δg ^ (n * m) := by
    rw [Finset.sum_image hmk_inj,
      Finset.sum_congr rfl fun idx hidx ↦ by rw [(hmk idx hidx).2.2.1]]
    have hfac : (40 : ℝ) ^ (n * m) * ∑ idx ∈ G, ctx.δg (linFormSupNorm idx.1) ^ (n * m) =
        ∑ idx ∈ G, (40 * ctx.δg (linFormSupNorm idx.1)) ^ (n * m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]
    have hdiv := (div_le_iff₀' (by positivity)).mpr (hfac ▸ hG_sum)
    have hle : ctx.cRound * r_L ^ (n * m) =
        ((1 / 4 : ℝ) * (r_L / 4) ^ (n * m)) / (40 : ℝ) ^ (n * m) := by
      dsimp only [ConstrainedDivCtx.cRound]
      rw [div_pow, show (160 : ℝ) = 4 * 40 by norm_num, mul_pow]; ring
    linarith
  have hw_sum_t : constrainedVitaliConst n m * r_L ^ (n * m) ≤
      ∑ b ∈ Bt, (b.pts.card : ℝ) * ctx.f b.ρc := by
    have hlb_t : ∀ b ∈ Bt, ctx.cGrid * b.δg ^ (n * m) ≤ (b.pts.card : ℝ) * ctx.f b.ρc := by
      intro b hb; rcases Finset.mem_image.mp hb with ⟨idx, hidx, rfl⟩
      exact (hmk idx hidx).2.2.2.1
    calc constrainedVitaliConst n m * r_L ^ (n * m)
        = ctx.cGrid * (ctx.cRound * r_L ^ (n * m)) := by
          rw [constrainedVitaliConst_def]; dsimp only [cGrid, cRound]; ring
      _ ≤ ctx.cGrid * ∑ b ∈ Bt, b.δg ^ (n * m) :=
          mul_le_mul_of_nonneg_left hsum_δg (by dsimp only [cGrid]; positivity)
      _ = ∑ b ∈ Bt, ctx.cGrid * b.δg ^ (n * m) := Finset.mul_sum _ _ _
      _ ≤ ∑ b ∈ Bt, (b.pts.card : ℝ) * ctx.f b.ρc := Finset.sum_le_sum hlb_t
  have hvol_t : ∑ b ∈ Bt, (b.pts.card : ℝ) * (6 * b.ρc) ^ (n * m) ≤
      (6 : ℝ) ^ (n * m) * (r_L / 4) ^ (n * m) / M_div := by
    have hball_vol : volume (ball c' (r_L / 8)) ≤ ENNReal.ofReal ((r_L / 4) ^ (n * m)) := by
      rw [volume_ball_linFormMatrix _ (by positivity), show 2 * (r_L / 8) = r_L / 4 by ring]
    have hsum8 : ∑ idx ∈ G, (2 * (4 * ctx.δg (linFormSupNorm idx.1))) ^ (n * m) ≤
        (r_L / 4) ^ (n * m) := sum_pow_le_of_pairwiseDisjoint_closedBall
      (fun idx hi ↦ by linarith [(hG_mem idx hi).2.2.1]) hG_disj
      (fun idx hi ↦ (hG_mem idx hi).2.2.2.2.2.trans sdiff_subset) hball_vol (by positivity)
    have hsum1 : ∑ idx ∈ G, ctx.δg (linFormSupNorm idx.1) ^ (n * m) ≤ (r_L / 4) ^ (n * m) :=
      (Finset.sum_le_sum fun idx hi ↦ by
        rw [show 2 * (4 * ctx.δg (linFormSupNorm idx.1)) = 8 * ctx.δg (linFormSupNorm idx.1) by
          ring, mul_pow]
        exact le_mul_of_one_le_left (pow_nonneg (hG_mem idx hi).2.2.1.le _)
          (one_le_pow₀ (by norm_num))).trans hsum8
    rw [Finset.sum_image hmk_inj]
    calc ∑ idx ∈ G, ((mkBall idx).pts.card : ℝ) * (6 * (mkBall idx).ρc) ^ (n * m)
        ≤ ∑ idx ∈ G, ((6 : ℝ) ^ (n * m) / M_div) * ctx.δg (linFormSupNorm idx.1) ^ (n * m) :=
          Finset.sum_le_sum fun idx hidx ↦ (hmk idx hidx).2.2.1 ▸ (hmk idx hidx).2.2.2.2
      _ ≤ ((6 : ℝ) ^ (n * m) / M_div) * (r_L / 4) ^ (n * m) := by
          have hM_pos : 0 < M_div := lt_of_lt_of_le (pow_pos (by norm_num) m) hM
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum1 (by positivity)
      _ = (6 : ℝ) ^ (n * m) * (r_L / 4) ^ (n * m) / M_div := by ring
  exact ⟨Bt, hpw_t, hok_t, hw_sum_t, hvol_t⟩

private lemma multi_rounds {n m : ℕ} (ctx : ConstrainedDivCtx n m)
    {c' : CMat n m} {r_L : ℝ} (hr_L : 0 < r_L) (hIcc : closedBall c' r_L ⊆ Icc 0 1)
    (Q_min : ℕ) {η_rad : ℝ} (hη : 0 < η_rad) (T : ℕ) (hT : 1 ≤ T) :
    ∀ t ≤ T, ∃ rounds : ℕ → Finset (ConstrainedVitaliBall n m),
      IsConstrainedVitaliRoundFamily ctx.f ctx.P ctx.Φ ctx.y ctx.r c' r_L Q_min η_rad t rounds ∧
      volume (constrainedRoundExcl rounds t) ≤
        ENNReal.ofReal ((t : ℝ) / (2 * (T : ℝ)) * (r_L / 4) ^ (n * m)) := by
  classical
  let M_div : ℝ := max (7 ^ m) (2 * (T : ℝ) * (6 : ℝ) ^ (n * m))
  have hM : 7 ^ m ≤ M_div := le_max_left _ _
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  intro t; induction t with
  | zero =>
    refine fun _ ↦ ⟨fun _ ↦ ∅, ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩, ?_⟩
    simp [constrainedRoundExcl_def]
  | succ t ih =>
    intro ht; obtain ⟨prev, hprev_ok, hprev_vol⟩ := ih (Nat.le_of_succ_le ht)
    let C_t := constrainedRoundExcl prev t
    have hCt_half : volume C_t ≤ ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) :=
      hprev_vol.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((div_le_div_iff₀ (by positivity) (by positivity)).mpr <| by
          have : (t : ℝ) ≤ T := by exact_mod_cast Nat.le_of_succ_le ht
          linarith) (by positivity)))
    obtain ⟨Bt, hpw_t, hok_t, hw_sum_t, hvol_t⟩ := ctx.single_round_step hr_L hIcc Q_min hη hM
      (isClosed_constrainedRoundExcl prev t) hCt_half
    let cur (u : ℕ) : Finset (ConstrainedVitaliBall n m) := if u = t then Bt else prev u
    have hexcl_eq : ∀ u ≤ t, constrainedRoundExcl cur u = constrainedRoundExcl prev u :=
      fun u hu ↦ by
        ext x; simp only [mem_constrainedRoundExcl_iff]
        exact exists_congr fun k ↦ and_congr_right fun hk ↦ by
          simp [cur, Nat.ne_of_lt (lt_of_lt_of_le hk hu)]
    refine ⟨cur, ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · simpa [cur, Nat.ne_of_lt hlt] using hprev_ok.pairwise_disjoint u hlt
      · simpa [cur] using hpw_t
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · simpa [cur, Nat.ne_of_lt hlt, hexcl_eq u hlt.le] using hprev_ok.ball_resonant u hlt
      · simpa [cur, hexcl_eq u le_rfl] using hok_t
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
      · simpa [cur, Nat.ne_of_lt hlt] using hprev_ok.sum_weight_ge u hlt
      · simpa [cur] using hw_sum_t
    · have hcov_succ : constrainedRoundExcl cur (t + 1) =
          C_t ∪ ⋃ b ∈ Bt, ⋃ z ∈ b.pts, closedBall z (3 * b.ρc) := by
        ext x; simp only [mem_constrainedRoundExcl_iff, C_t, mem_union, mem_iUnion, exists_prop,
          Nat.lt_succ_iff_lt_or_eq]
        exact ⟨fun ⟨k, hk, b, hb, hz⟩ ↦ hk.elim
          (fun hlt ↦ Or.inl ⟨k, hlt, b, by simpa [cur, Nat.ne_of_lt hlt] using hb, hz⟩)
          (fun heq ↦ Or.inr ⟨b, by subst heq; simpa [cur] using hb, hz⟩),
          fun h ↦ h.elim
            (fun ⟨k, hlt, b, hb, hz⟩ ↦
              ⟨k, Or.inl hlt, b, by simpa [cur, Nat.ne_of_lt hlt] using hb, hz⟩)
            (fun ⟨b, hb, hz⟩ ↦ ⟨t, Or.inr rfl, b, by simpa [cur] using hb, hz⟩)⟩
      have hballs_vol : volume (⋃ b ∈ Bt, ⋃ z ∈ b.pts, closedBall z (3 * b.ρc)) ≤
          ENNReal.ofReal ((1 : ℝ) / (2 * (T : ℝ)) * (r_L / 4) ^ (n * m)) := by
        have h1 : ∀ b ∈ Bt, volume (⋃ z ∈ b.pts, closedBall z (3 * b.ρc)) ≤
            ENNReal.ofReal ((b.pts.card : ℝ) * (6 * b.ρc) ^ (n * m)) := fun b hb ↦ by
          refine (measure_biUnion_finset_le _ _).trans_eq ?_
          have hp : 0 ≤ 3 * b.ρc := mul_nonneg (by norm_num) (hok_t b hb).ρc_pos.le
          rw [Finset.sum_congr rfl fun z _ ↦ by
            rw [volume_closedBall_linFormMatrix z hp, show 2 * (3 * b.ρc) = 6 * b.ρc by ring],
            Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
        rw [← ENNReal.ofReal_sum_of_nonneg fun b hb ↦ by
          have := (hok_t b hb).ρc_pos; positivity]
        refine ENNReal.ofReal_le_ofReal (hvol_t.trans <|
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_max_right _ _)).trans_eq ?_)
        have h6 : (6 : ℝ) ^ (n * m) ≠ 0 := by positivity
        field_simp [h6, hT_pos.ne']
      calc volume (constrainedRoundExcl cur (t + 1))
          ≤ volume C_t + volume (⋃ b ∈ Bt, ⋃ z ∈ b.pts, closedBall z (3 * b.ρc)) :=
            by rw [hcov_succ]; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (((t + 1 : ℕ) : ℝ) / (2 * (T : ℝ)) * (r_L / 4) ^ (n * m)) := by
            refine (add_le_add hprev_vol hballs_vol).trans_eq ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; push_cast; ring

end ConstrainedDivCtx

/-- Existence of a `T`-round Vitali family of constrained resonant balls inside `ball c' (r_L / 8)`
whenever the transformed constrained linear-form `limsup` set has full Lebesgue measure `1` on
`[0, 1]^{nm}` and `t ↦ f(t) / t^{nm}` is antitone and diverges to `+∞` as `t → 0⁺`. -/
theorem exists_constrainedVitaliRoundFamily {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f g : ℝ → ℝ} (hf : IsDimensionFunction f) (hg : IsDimensionFunction g)
    (hg_eq : ∀ t : ℝ, 0 < t → g t = t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t)
    (hanti : AntitoneOn (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0))
    (hdiv : Filter.Tendsto (fun t : ℝ ↦ f t / t ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) Filter.atTop)
    {P : (Fin m → ℤ) → (Fin n → ℤ) → Prop} {Φ : Matrix (Fin m) (Fin m) ℝ} {y : Fin m → ℝ}
    {r : ℕ → ℝ} (hr : ∀ q : ℕ, 0 ≤ r q)
    (hr_tend : Filter.Tendsto (fun q : ℕ ↦ r q / (q : ℝ)) Filter.atTop (𝓝 0))
    (hfull : volume (linFormConstrainedLimsupSet n m P Φ y fun q ↦
      if r q = 0 then 0 else (q : ℝ) * (g (r q / q)) ^ ((1 : ℝ) / m)) = 1)
    {c' : Fin n × Fin m → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hIcc : Metric.closedBall c' r_L ⊆ Set.Icc 0 1) (Q_min : ℕ) {η_rad : ℝ} (hη : 0 < η_rad)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ rounds : ℕ → Finset (ConstrainedVitaliBall n m),
      IsConstrainedVitaliRoundFamily f P Φ y r c' r_L Q_min η_rad T rounds := by
  let ctx : ConstrainedDivCtx n m :=
    { hn, hm, f, g, hf, hg, hg_eq, hanti, hdiv, P, Φ, y, r, hr, hr_tend, hfull }
  obtain ⟨rounds, hrounds, -⟩ := ctx.multi_rounds hr_L hIcc Q_min hη T hT T le_rfl
  exact ⟨rounds, hrounds⟩

end ConstrainedPacking

/-! ### Concrete Evaluations and Sharpness Witnesses -/

section ConstrainedWitnesses

/-- Sharpness of strict positivity `0 < f x` for `x > 0` in
`MeasureTheory.measure_eq_one_of_forall_isOpen_measureReal_le`: on `ℝ` equipped with the
probability measure `μ = volume.restrict [0, 1]`, the constant zero function `f = 0` is monotone on
`[0, ∞)` and satisfies `f (μ.real U) ≤ μ.real (∅ ∩ U)` for every open set `U`, yet
`μ ∅ ≠ μ Set.univ`. -/
theorem not_measure_eq_univ_of_forall_isOpen_zero :
    let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
    MonotoneOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0) ∧
      (∀ U : Set ℝ, IsOpen U → (0 : ℝ) ≤ μ.real ((∅ : Set ℝ) ∩ U)) ∧
      μ (∅ : Set ℝ) ≠ μ Set.univ := by
  intro μ
  refine ⟨monotoneOn_const, fun U _ ↦ by simp, ?_⟩
  rw [measure_empty, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
    sub_zero, ENNReal.ofReal_one]
  exact zero_ne_one

/-- Concrete non-vacuity witness on a diagonal parity-constrained system: with `Φ = diag(2, ..., 2)`
and even-integer constraint `P p _ := ∀ j, Even (p j)`, the zero matrix `0 ∈ [0, 1]^{nm}` lies in
`linFormConstrainedResonantSet` at shift `y = 0` for every `q` and every positive radius `r > 0`. -/
theorem zero_mem_linFormConstrainedResonantSet_diagonal_even {n m : ℕ} (q : Fin n → ℤ)
    {r : ℝ} (hr : 0 < r) :
    (0 : Fin n × Fin m → ℝ) ∈ linFormConstrainedResonantSet n m
      (fun p _ ↦ ∀ j : Fin m, Even (p j)) (Matrix.diagonal fun _ : Fin m ↦ (2 : ℝ)) 0 q r := by
  rw [linFormConstrainedResonantSet_diagonal_eq]
  refine ⟨⟨le_rfl, fun _ ↦ zero_le_one⟩, 0, fun _ ↦ ⟨0, rfl⟩, fun j ↦ ?_⟩
  simpa [linFormMul_apply] using hr

/-- Concrete separation witness on the diagonal parity-constrained system: when `1 ≤ m`,
`Φ = diag(2, ..., 2)`, `P p _ := ∀ j, Even (p j)`, and the inhomogeneous shift is `y = (1, ..., 1)`,
the zero matrix `0` does not belong to `linFormConstrainedResonantSet` at `q = 0` and `r = 1 / 2`
because every integer vector `p` with even entries produces `|(2 * 2 * k) + 1| ≥ 1 > 1 / 2`. -/
theorem not_mem_linFormConstrainedResonantSet_diagonal_even_one {n m : ℕ} (hm : 1 ≤ m) :
    (0 : Fin n × Fin m → ℝ) ∉ linFormConstrainedResonantSet n m
      (fun p _ ↦ ∀ j : Fin m, Even (p j)) (Matrix.diagonal fun _ : Fin m ↦ (2 : ℝ))
      (fun _ : Fin m ↦ (1 : ℝ)) 0 (1 / 2) := by
  rw [linFormConstrainedResonantSet_diagonal_eq]
  rintro ⟨-, p, hp, hlt⟩
  let j₀ : Fin m := ⟨0, hm⟩
  obtain ⟨k, hk⟩ := hp j₀
  have hlt₀ := hlt j₀
  have hz : linFormMul (0 : Fin n → ℤ) (0 : Fin n × Fin m → ℝ) j₀ = 0 := by simp [linFormMul_apply]
  rw [hz, hk, Int.cast_add] at hlt₀
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt₀
  have hk_lt : 4 * k < (0 : ℤ) := by exact_mod_cast (by linarith : 4 * (k : ℝ) < 0)
  have hk_gt : (-2 : ℤ) < 4 * k := by exact_mod_cast (by linarith : (-2 : ℝ) < 4 * (k : ℝ))
  omega

end ConstrainedWitnesses

end MeasureTheory
