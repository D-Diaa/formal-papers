module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Hard-Margin Support Vector Machines in Real Hilbert Spaces

Coordinate-free, dimension-independent foundations for hard-margin Support Vector Machines (SVMs)
over arbitrary real Hilbert spaces `E` and constraint index types `ι` under standard Lean axioms:

1. **Half-space feasibility and geometry**: half-space feasibility predicate
   `Optimization.IsHardMarginFeasible` (`b i ≤ ⟪a i, p⟫_ℝ` for all `i`), feasible set
   `Optimization.hardMarginFeasibleSet`, strict positivity of norms under positive margin bounds,
   convexity (`Optimization.convex_hardMarginFeasibleSet`), and closedness
   (`Optimization.isClosed_hardMarginFeasibleSet`).
2. **Minimum-norm hard-margin SVM solution via Hilbert projection**: proof-irrelevant minimum-norm
   feasible vector `Optimization.hardMarginSolution`, existence and feasibility
   (`Optimization.hardMarginSolution_mem`, `Optimization.isHardMarginFeasible_hardMarginSolution`),
   minimum-norm optimality (`Optimization.norm_hardMarginSolution_le`), uniqueness
   (`Optimization.eq_hardMarginSolution_of_isMinOn`), variational inner-product inequality
   (`Optimization.norm_hardMarginSolution_sq_le_inner`), Hilbert Pythagorean inequality
   (`Optimization.norm_sq_add_norm_sub_sq_le`), and strict norm positivity under a positive
   margin bound (`Optimization.norm_hardMarginSolution_pos`).
3. **Strong-convexity directional margin drop and active constraints**: directional margin drop
   for unit directions separated from `‖p*‖⁻¹ • p*`
   (`Optimization.exists_inner_le_of_norm_unit_sub_ge` and its feasible/positive-margin
   specializations) and existence of an active positive-margin constraint on finite index sets
   (`Optimization.exists_eq_of_isHardMarginFeasible`).
4. **Constraint-tightening Lipschitz bounds**: convex-combination feasibility
   (`Optimization.isHardMarginFeasible_tighten`), norm upper bound
   (`Optimization.norm_hardMarginSolution_tighten_le`), and inverse-norm margin lower bounds
   (`Optimization.inv_norm_hardMarginSolution_tighten_ge`,
   `Optimization.inv_norm_hardMarginSolution_sub_tighten_le`).
5. **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses and sharpness counterexamples**: exact solution
   and Pythagorean equality on `EuclideanSpace ℝ (Fin 2)`, zero-solution collapse when `b = 0`,
   sharpness of zero-margin nonnegativity in directional margin drop, and failure of active
   constraint attainment on infinite index sets `ℕ`.

## Main declarations

- **Feasibility & geometry**: `Optimization.IsHardMarginFeasible`,
  `Optimization.isHardMarginFeasible_def`, `Optimization.isHardMarginFeasible_iff`,
  `Optimization.IsHardMarginFeasible.mono_right`,
  `Optimization.IsHardMarginFeasible.smul_of_nonneg`,
  `Optimization.ne_zero_of_isHardMarginFeasible`, `Optimization.norm_pos_of_isHardMarginFeasible`,
  `Optimization.hardMarginFeasibleSet`, `Optimization.hardMarginFeasibleSet_def`,
  `Optimization.mem_hardMarginFeasibleSet_iff`, `Optimization.hardMarginFeasibleSet_eq_iInter`,
  `Optimization.convex_hardMarginFeasibleSet`, `Optimization.isClosed_hardMarginFeasibleSet`.
- **Minimum-norm solution**: `Optimization.hardMarginSolution`,
  `Optimization.hardMarginSolution_def`, `Optimization.exists_hardMarginSolution`,
  `Optimization.hardMarginSolution_mem`, `Optimization.isHardMarginFeasible_hardMarginSolution`,
  `Optimization.isMinOn_norm_hardMarginSolution`, `Optimization.norm_hardMarginSolution_le`,
  `Optimization.norm_hardMarginSolution_mono`, `Optimization.norm_hardMarginSolution_pos`,
  `Optimization.hardMarginSolution_ne_zero`, `Optimization.norm_hardMarginSolution_sq_le_inner`,
  `Optimization.norm_sq_add_norm_sub_sq_le`, `Optimization.eq_hardMarginSolution_of_isMinOn`,
  `Optimization.hardMarginSolution_eq_zero_of_zero_mem`,
  `Optimization.norm_hardMarginSolution_eq_zero_of_zero_mem`.
- **Directional margin drop & active constraints**:
  `Optimization.exists_inner_le_of_norm_unit_sub_ge`,
  `Optimization.exists_inner_le_of_isHardMarginFeasible_of_norm_unit_sub_ge`,
  `Optimization.exists_inner_le_of_pos_of_norm_unit_sub_ge`,
  `Optimization.exists_eq_of_isHardMarginFeasible`.
- **Constraint-tightening bounds**: `Optimization.isHardMarginFeasible_tighten`,
  `Optimization.norm_hardMarginSolution_tighten_le`,
  `Optimization.inv_norm_hardMarginSolution_tighten_ge`,
  `Optimization.inv_norm_hardMarginSolution_sub_tighten_le`.
- **Witnesses & sharpness**: `Optimization.exists_hardMarginSolution_witness_fin2`,
  `Optimization.exists_hardMarginSolution_eq_zero_of_nonpos_fin2`,
  `Optimization.exists_not_inner_le_of_neg_zero_margin_fin2`,
  `Optimization.exists_not_active_constraint_nat`.
-/

public section

open Set
open scoped InnerProductSpace

namespace Optimization

/-! ### Half-Space Feasibility and Geometry -/

section FeasibleSet

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Feasibility predicate for hard-margin linear separation constraints `b i ≤ ⟪a i, p⟫_ℝ`. -/
def IsHardMarginFeasible (a : ι → E) (b : ι → ℝ) (p : E) : Prop :=
  ∀ i, b i ≤ ⟪a i, p⟫_ℝ

/-- Definitional unfolding of `Optimization.IsHardMarginFeasible`. -/
theorem isHardMarginFeasible_def (a : ι → E) (b : ι → ℝ) (p : E) :
    IsHardMarginFeasible a b p = (∀ i, b i ≤ ⟪a i, p⟫_ℝ) := by
  rfl

/-- Characterization of `Optimization.IsHardMarginFeasible`. -/
@[simp, grind =]
theorem isHardMarginFeasible_iff {a : ι → E} {b : ι → ℝ} {p : E} :
    IsHardMarginFeasible a b p ↔ ∀ i, b i ≤ ⟪a i, p⟫_ℝ := by
  rfl

/-- Antitonicity of hard-margin feasibility in the margin bound `b`. -/
theorem IsHardMarginFeasible.mono_right {a : ι → E} {b₁ b₂ : ι → ℝ} {p : E}
    (h : ∀ i, b₁ i ≤ b₂ i) (hp : IsHardMarginFeasible a b₂ p) :
    IsHardMarginFeasible a b₁ p :=
  fun i ↦ (h i).trans (hp i)

/-- Nonnegative scaling of hard-margin feasibility. -/
theorem IsHardMarginFeasible.smul_of_nonneg {a : ι → E} {b : ι → ℝ} {p : E} {c : ℝ}
    (hc : 0 ≤ c) (hp : IsHardMarginFeasible a b p) :
    IsHardMarginFeasible a (fun i ↦ c * b i) (c • p) := by
  intro i
  rw [inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hp i) hc

/-- Any feasible vector is nonzero whenever at least one margin bound `b i` is strictly positive.
-/
theorem ne_zero_of_isHardMarginFeasible {a : ι → E} {b : ι → ℝ} {p : E}
    (hp : IsHardMarginFeasible a b p) (hb : ∃ i, 0 < b i) :
    p ≠ 0 := by
  obtain ⟨i, hbi⟩ := hb
  intro hp0
  have hi := hp i
  rw [hp0, inner_zero_right] at hi
  linarith

/-- Any feasible vector has strictly positive norm whenever at least one margin bound `b i` is
strictly positive. -/
theorem norm_pos_of_isHardMarginFeasible {a : ι → E} {b : ι → ℝ} {p : E}
    (hp : IsHardMarginFeasible a b p) (hb : ∃ i, 0 < b i) :
    0 < ‖p‖ :=
  norm_pos_iff.mpr (ne_zero_of_isHardMarginFeasible hp hb)

/-- The hard-margin SVM feasible set `{p : E | IsHardMarginFeasible a b p}`. -/
def hardMarginFeasibleSet (a : ι → E) (b : ι → ℝ) : Set E :=
  {p | IsHardMarginFeasible a b p}

/-- Definitional unfolding of `Optimization.hardMarginFeasibleSet`. -/
theorem hardMarginFeasibleSet_def (a : ι → E) (b : ι → ℝ) :
    hardMarginFeasibleSet a b = {p | IsHardMarginFeasible a b p} := by
  rfl

/-- Membership characterization for `Optimization.hardMarginFeasibleSet`. -/
@[simp, grind =]
theorem mem_hardMarginFeasibleSet_iff {a : ι → E} {b : ι → ℝ} {p : E} :
    p ∈ hardMarginFeasibleSet a b ↔ IsHardMarginFeasible a b p := by
  rfl

/-- Intersection representation of `Optimization.hardMarginFeasibleSet` as an intersection of
closed half-spaces. -/
theorem hardMarginFeasibleSet_eq_iInter (a : ι → E) (b : ι → ℝ) :
    hardMarginFeasibleSet a b = ⋂ i : ι, (fun p : E ↦ ⟪a i, p⟫_ℝ) ⁻¹' Ici (b i) := by
  ext p
  simp [hardMarginFeasibleSet_def, IsHardMarginFeasible]

/-- Convexity of the hard-margin feasible set `hardMarginFeasibleSet a b`. -/
theorem convex_hardMarginFeasibleSet (a : ι → E) (b : ι → ℝ) :
    Convex ℝ (hardMarginFeasibleSet a b) := by
  intro p hp q hq u v hu hv huv i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hp_le : u * b i ≤ u * ⟪a i, p⟫_ℝ := mul_le_mul_of_nonneg_left (hp i) hu
  have hq_le : v * b i ≤ v * ⟪a i, q⟫_ℝ := mul_le_mul_of_nonneg_left (hq i) hv
  calc b i
      = (u + v) * b i := by rw [huv, one_mul]
    _ = u * b i + v * b i := add_mul u v (b i)
    _ ≤ u * ⟪a i, p⟫_ℝ + v * ⟪a i, q⟫_ℝ := add_le_add hp_le hq_le

/-- Closedness of the hard-margin feasible set `hardMarginFeasibleSet a b`. -/
theorem isClosed_hardMarginFeasibleSet (a : ι → E) (b : ι → ℝ) :
    IsClosed (hardMarginFeasibleSet a b) := by
  rw [hardMarginFeasibleSet_eq_iInter]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_const.inner continuous_id)

end FeasibleSet

/-! ### Minimum-Norm Hard-Margin Solution and Hilbert Projection Geometry -/

section HilbertSolution

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimum-norm feasible solution for the hard-margin SVM constraints `b i ≤ ⟪a i, p⟫_ℝ`,
selected via `Classical.epsilon` as the unique norm-minimizing element of
`hardMarginFeasibleSet a b` whenever it is nonempty. -/
noncomputable def hardMarginSolution (a : ι → E) (b : ι → ℝ) : E :=
  Classical.epsilon fun p : E ↦
    IsHardMarginFeasible a b p ∧ IsMinOn norm (hardMarginFeasibleSet a b) p

/-- Definitional unfolding of `Optimization.hardMarginSolution`. -/
theorem hardMarginSolution_def (a : ι → E) (b : ι → ℝ) :
    hardMarginSolution a b =
      Classical.epsilon fun p : E ↦
        IsHardMarginFeasible a b p ∧ IsMinOn norm (hardMarginFeasibleSet a b) p := by
  rfl

variable [CompleteSpace E]

/-- Existence of a minimum-norm element in `hardMarginFeasibleSet a b` whenever it is nonempty,
by the Hilbert projection theorem applied to `0`. -/
theorem exists_hardMarginSolution {a : ι → E} {b : ι → ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty) :
    ∃ p : E, IsHardMarginFeasible a b p ∧ IsMinOn norm (hardMarginFeasibleSet a b) p := by
  obtain ⟨v, hv, hinf⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_hardMarginFeasibleSet a b).isComplete (convex_hardMarginFeasibleSet a b) 0
  refine ⟨v, hv, fun q hq ↦ ?_⟩
  have hbdd : BddBelow (Set.range fun w : hardMarginFeasibleSet a b ↦ ‖(0 : E) - w‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  have hle : ⨅ w : hardMarginFeasibleSet a b, ‖(0 : E) - w‖ ≤ ‖(0 : E) - q‖ :=
    ciInf_le hbdd (⟨q, hq⟩ : hardMarginFeasibleSet a b)
  have hnorm_le : ‖v‖ ≤ ‖q‖ := by
    have h0 : ‖(0 : E) - v‖ ≤ ‖(0 : E) - q‖ := hinf.symm ▸ hle
    simpa only [zero_sub, norm_neg] using h0
  exact hnorm_le

/-- Membership of `hardMarginSolution a b` in `hardMarginFeasibleSet a b` when nonempty. -/
theorem hardMarginSolution_mem {a : ι → E} {b : ι → ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty) :
    hardMarginSolution a b ∈ hardMarginFeasibleSet a b :=
  (Classical.epsilon_spec (exists_hardMarginSolution hne)).1

/-- Feasibility of `hardMarginSolution a b` when `hardMarginFeasibleSet a b` is nonempty. -/
theorem isHardMarginFeasible_hardMarginSolution {a : ι → E} {b : ι → ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty) :
    IsHardMarginFeasible a b (hardMarginSolution a b) :=
  hardMarginSolution_mem hne

/-- Minimum-norm property `IsMinOn norm (hardMarginFeasibleSet a b) (hardMarginSolution a b)` when
`hardMarginFeasibleSet a b` is nonempty. -/
theorem isMinOn_norm_hardMarginSolution {a : ι → E} {b : ι → ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty) :
    IsMinOn norm (hardMarginFeasibleSet a b) (hardMarginSolution a b) :=
  (Classical.epsilon_spec (exists_hardMarginSolution hne)).2

/-- Minimum-norm inequality: `‖hardMarginSolution a b‖ ≤ ‖q‖` for every feasible `q`. -/
theorem norm_hardMarginSolution_le {a : ι → E} {b : ι → ℝ} {q : E}
    (hq : IsHardMarginFeasible a b q) :
    ‖hardMarginSolution a b‖ ≤ ‖q‖ :=
  isMinOn_norm_hardMarginSolution ⟨q, hq⟩ hq

/-- Monotonicity of `‖hardMarginSolution a b‖` in the margin bound `b`. -/
theorem norm_hardMarginSolution_mono {a : ι → E} {b₁ b₂ : ι → ℝ}
    (h : ∀ i, b₁ i ≤ b₂ i) (hne : (hardMarginFeasibleSet a b₂).Nonempty) :
    ‖hardMarginSolution a b₁‖ ≤ ‖hardMarginSolution a b₂‖ :=
  norm_hardMarginSolution_le ((isHardMarginFeasible_hardMarginSolution hne).mono_right h)

/-- Strict positivity of `‖hardMarginSolution a b‖` whenever `hardMarginFeasibleSet a b` is
nonempty and at least one margin bound `b i` is strictly positive. -/
theorem norm_hardMarginSolution_pos {a : ι → E} {b : ι → ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty) (hb : ∃ i, 0 < b i) :
    0 < ‖hardMarginSolution a b‖ :=
  norm_pos_of_isHardMarginFeasible (isHardMarginFeasible_hardMarginSolution hne) hb

/-- Nonzeroness of `hardMarginSolution a b` whenever `hardMarginFeasibleSet a b` is nonempty and
at least one margin bound `b i` is strictly positive. -/
theorem hardMarginSolution_ne_zero {a : ι → E} {b : ι → ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty) (hb : ∃ i, 0 < b i) :
    hardMarginSolution a b ≠ 0 :=
  ne_zero_of_isHardMarginFeasible (isHardMarginFeasible_hardMarginSolution hne) hb

/-- Variational inner-product inequality for `p* = hardMarginSolution a b`: for every feasible
`q`, `‖p*‖ ^ 2 ≤ ⟪p*, q⟫_ℝ`. -/
theorem norm_hardMarginSolution_sq_le_inner {a : ι → E} {b : ι → ℝ} {q : E}
    (hq : IsHardMarginFeasible a b q) :
    ‖hardMarginSolution a b‖ ^ 2 ≤ ⟪hardMarginSolution a b, q⟫_ℝ := by
  set p := hardMarginSolution a b
  have hp_mem : p ∈ hardMarginFeasibleSet a b := hardMarginSolution_mem ⟨q, hq⟩
  have hp_min : IsMinOn norm (hardMarginFeasibleSet a b) p :=
    isMinOn_norm_hardMarginSolution ⟨q, hq⟩
  have : Nonempty (hardMarginFeasibleSet a b) := ⟨⟨p, hp_mem⟩⟩
  have hbdd : BddBelow (Set.range fun w : hardMarginFeasibleSet a b ↦ ‖(0 : E) - w‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
  have hinf : ‖(0 : E) - p‖ = ⨅ w : hardMarginFeasibleSet a b, ‖(0 : E) - w‖ := by
    refine le_antisymm (le_ciInf fun w ↦ ?_) (ciInf_le hbdd ⟨p, hp_mem⟩)
    have hw : ‖p‖ ≤ ‖(w : E)‖ := hp_min w.2
    simpa only [zero_sub, norm_neg] using hw
  have hvi : ⟪(0 : E) - p, q - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_hardMarginFeasibleSet a b) hp_mem).mp hinf q hq
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hvi
  linarith

/-- Hilbert Pythagorean inequality for `p* = hardMarginSolution a b`: for every feasible `q`,
`‖p*‖ ^ 2 + ‖q - p*‖ ^ 2 ≤ ‖q‖ ^ 2`. -/
theorem norm_sq_add_norm_sub_sq_le {a : ι → E} {b : ι → ℝ} {q : E}
    (hq : IsHardMarginFeasible a b q) :
    ‖hardMarginSolution a b‖ ^ 2 + ‖q - hardMarginSolution a b‖ ^ 2 ≤ ‖q‖ ^ 2 := by
  have hinner := norm_hardMarginSolution_sq_le_inner hq
  have hcomm : ⟪q, hardMarginSolution a b⟫_ℝ = ⟪hardMarginSolution a b, q⟫_ℝ :=
    real_inner_comm _ _
  rw [norm_sub_sq_real, hcomm]
  linarith

/-- Uniqueness of the minimum-norm hard-margin feasible vector: any feasible `p` minimizing `norm`
over `hardMarginFeasibleSet a b` equals `hardMarginSolution a b`. -/
theorem eq_hardMarginSolution_of_isMinOn {a : ι → E} {b : ι → ℝ} {p : E}
    (hp : IsHardMarginFeasible a b p) (hmin : IsMinOn norm (hardMarginFeasibleSet a b) p) :
    p = hardMarginSolution a b := by
  have hpyth : ‖hardMarginSolution a b‖ ^ 2 + ‖p - hardMarginSolution a b‖ ^ 2 ≤ ‖p‖ ^ 2 :=
    norm_sq_add_norm_sub_sq_le hp
  have hnorm : ‖p‖ ≤ ‖hardMarginSolution a b‖ := hmin (hardMarginSolution_mem ⟨p, hp⟩)
  have hnorm_sq : ‖p‖ ^ 2 ≤ ‖hardMarginSolution a b‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg p) (norm_nonneg _)).mpr hnorm
  have hdiff_sq : ‖p - hardMarginSolution a b‖ ^ 2 ≤ 0 := by linarith
  have hdiff_zero : ‖p - hardMarginSolution a b‖ = 0 := by
    nlinarith [norm_nonneg (p - hardMarginSolution a b)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

/-- If `0` is feasible (in particular when `∀ i, b i ≤ 0`), then `hardMarginSolution a b = 0`. -/
theorem hardMarginSolution_eq_zero_of_zero_mem {a : ι → E} {b : ι → ℝ}
    (h0 : IsHardMarginFeasible a b 0) :
    hardMarginSolution a b = 0 := by
  refine (eq_hardMarginSolution_of_isMinOn h0 fun q _ ↦ ?_).symm
  simp

/-- If `0` is feasible (in particular when `∀ i, b i ≤ 0`), then
`‖hardMarginSolution a b‖ = 0`. -/
theorem norm_hardMarginSolution_eq_zero_of_zero_mem {a : ι → E} {b : ι → ℝ}
    (h0 : IsHardMarginFeasible a b 0) :
    ‖hardMarginSolution a b‖ = 0 := by
  rw [hardMarginSolution_eq_zero_of_zero_mem h0, norm_zero]

end HilbertSolution

/-! ### Strong-Convexity Directional Margin Drop and Active Constraints -/

section MarginDropAndActive

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strong-convexity directional margin drop: if `hardMarginFeasibleSet a b` is nonempty,
`∀ i, 0 ≤ b i`, `∃ i, 0 < b i`, `q ≠ 0` has nonnegative inner product on every zero-margin
constraint (`b i = 0 → 0 ≤ ⟪a i, q⟫_ℝ`), and `δ ≤ ‖(‖q‖⁻¹ • q) - (‖p*‖⁻¹ • p*)‖` with `0 < δ`,
then for `γ = min (1 / 2) (δ ^ 2 / 4)` we have `0 < γ`, `γ < 1`, and some positive-margin
constraint `i` (`0 < b i`) satisfies `⟪a i, ‖q‖⁻¹ • q⟫_ℝ ≤ (1 - γ) * (‖p*‖⁻¹ * b i)`. -/
theorem exists_inner_le_of_norm_unit_sub_ge
    {a : ι → E} {b : ι → ℝ} {q : E} {δ : ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty)
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (hb_pos : ∃ i, 0 < b i)
    (hq_nonneg : ∀ i, b i = 0 → 0 ≤ ⟪a i, q⟫_ℝ)
    (hq : q ≠ 0)
    (hδ_pos : 0 < δ)
    (hδ : δ ≤ ‖(‖q‖⁻¹ • q) - (‖hardMarginSolution a b‖⁻¹ • hardMarginSolution a b)‖) :
    let γ := min (1 / 2 : ℝ) (δ ^ 2 / 4)
    0 < γ ∧ γ < 1 ∧
      ∃ i, 0 < b i ∧
        ⟪a i, ‖q‖⁻¹ • q⟫_ℝ ≤ (1 - γ) * (‖hardMarginSolution a b‖⁻¹ * b i) := by
  intro γ
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_lt : γ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨hγ_pos, hγ_lt, ?_⟩
  by_contra! hcontra
  set p := hardMarginSolution a b
  set u := ‖q‖⁻¹ • q
  set u_star := ‖p‖⁻¹ • p
  have hp_pos : 0 < ‖p‖ := norm_hardMarginSolution_pos hne hb_pos
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  set c : ℝ := (1 - γ)⁻¹ * ‖p‖
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr h1γ_pos) hp_pos
  set w : E := c • u
  have hw_feas : IsHardMarginFeasible a b w := by
    intro i
    rw [inner_smul_right]
    rcases lt_or_eq_of_le (hb_nonneg i) with hbi | hbi
    · have hi := hcontra i hbi
      have hmul : c * ((1 - γ) * (‖p‖⁻¹ * b i)) < c * ⟪a i, u⟫_ℝ :=
        mul_lt_mul_of_pos_left hi hc_pos
      have hcancel : c * ((1 - γ) * (‖p‖⁻¹ * b i)) = b i := by
        simp only [c]
        field_simp [h1γ_pos.ne', hp_pos.ne']
      linarith
    · rw [← hbi]
      have hui : 0 ≤ ⟪a i, u⟫_ℝ := by
        rw [inner_smul_right]
        exact mul_nonneg (inv_nonneg.mpr hq_pos.le) (hq_nonneg i hbi.symm)
      exact mul_nonneg hc_pos.le hui
  have hpyth : ‖p‖ ^ 2 + ‖w - p‖ ^ 2 ≤ ‖w‖ ^ 2 := norm_sq_add_norm_sub_sq_le hw_feas
  rw [norm_sub_sq_real] at hpyth
  have hinner_wp : ‖p‖ ^ 2 ≤ ⟪w, p⟫_ℝ := by linarith
  have hp_eq : p = ‖p‖ • u_star := by
    simp only [u_star, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
  have hinner_eq : ⟪w, p⟫_ℝ = (1 - γ)⁻¹ * ‖p‖ ^ 2 * ⟪u, u_star⟫_ℝ := by
    conv_lhs => rw [hp_eq]
    rw [inner_smul_left, inner_smul_right]
    simp only [c, RCLike.conj_to_real]
    ring
  have huu : 1 - γ ≤ ⟪u, u_star⟫_ℝ := by
    rw [hinner_eq] at hinner_wp
    have hp2_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hp_pos
    have hscaled : (1 - γ) * (‖p‖ ^ 2)⁻¹ * ‖p‖ ^ 2 ≤
        (1 - γ) * (‖p‖ ^ 2)⁻¹ * ((1 - γ)⁻¹ * ‖p‖ ^ 2 * ⟪u, u_star⟫_ℝ) :=
      mul_le_mul_of_nonneg_left hinner_wp (mul_nonneg h1γ_pos.le (inv_nonneg.mpr hp2_pos.le))
    have lhs_eq : (1 - γ) * (‖p‖ ^ 2)⁻¹ * ‖p‖ ^ 2 = 1 - γ := by
      field_simp [hp2_pos.ne']
    have rhs_eq : (1 - γ) * (‖p‖ ^ 2)⁻¹ * ((1 - γ)⁻¹ * ‖p‖ ^ 2 * ⟪u, u_star⟫_ℝ) =
        ⟪u, u_star⟫_ℝ := by
      field_simp [h1γ_pos.ne', hp2_pos.ne']
    linarith
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le), inv_mul_cancel₀ hq_pos.ne']
  have hu_star_norm : ‖u_star‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  have hdiff_sq : ‖u - u_star‖ ^ 2 = 2 - 2 * ⟪u, u_star⟫_ℝ := by
    rw [norm_sub_sq_real, hu_norm, hu_star_norm]
    ring
  have hδ_sq : δ ^ 2 ≤ ‖u - u_star‖ ^ 2 := (sq_le_sq₀ hδ_pos.le (norm_nonneg _)).mpr hδ
  have hγ_le : γ ≤ δ ^ 2 / 4 := min_le_right _ _
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  linarith

/-- Specialization of `Optimization.exists_inner_le_of_norm_unit_sub_ge` when `q` itself is
hard-margin feasible (`IsHardMarginFeasible a b q`). -/
theorem exists_inner_le_of_isHardMarginFeasible_of_norm_unit_sub_ge
    {a : ι → E} {b : ι → ℝ} {q : E} {δ : ℝ}
    (hb_nonneg : ∀ i, 0 ≤ b i)
    (hb_pos : ∃ i, 0 < b i)
    (hq : IsHardMarginFeasible a b q)
    (hδ_pos : 0 < δ)
    (hδ : δ ≤ ‖(‖q‖⁻¹ • q) - (‖hardMarginSolution a b‖⁻¹ • hardMarginSolution a b)‖) :
    let γ := min (1 / 2 : ℝ) (δ ^ 2 / 4)
    0 < γ ∧ γ < 1 ∧
      ∃ i, 0 < b i ∧
        ⟪a i, ‖q‖⁻¹ • q⟫_ℝ ≤ (1 - γ) * (‖hardMarginSolution a b‖⁻¹ * b i) :=
  exists_inner_le_of_norm_unit_sub_ge ⟨q, hq⟩ hb_nonneg hb_pos
    (fun i _ ↦ (hb_nonneg i).trans (hq i)) (ne_zero_of_isHardMarginFeasible hq hb_pos) hδ_pos hδ

/-- Specialization of `Optimization.exists_inner_le_of_norm_unit_sub_ge` when all margin bounds
`b i` are strictly positive (`∀ i, 0 < b i`). -/
theorem exists_inner_le_of_pos_of_norm_unit_sub_ge [Nonempty ι]
    {a : ι → E} {b : ι → ℝ} {q : E} {δ : ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty)
    (hb_pos : ∀ i, 0 < b i)
    (hq : q ≠ 0)
    (hδ_pos : 0 < δ)
    (hδ : δ ≤ ‖(‖q‖⁻¹ • q) - (‖hardMarginSolution a b‖⁻¹ • hardMarginSolution a b)‖) :
    let γ := min (1 / 2 : ℝ) (δ ^ 2 / 4)
    0 < γ ∧ γ < 1 ∧
      ∃ i, 0 < b i ∧
        ⟪a i, ‖q‖⁻¹ • q⟫_ℝ ≤ (1 - γ) * (‖hardMarginSolution a b‖⁻¹ * b i) :=
  exists_inner_le_of_norm_unit_sub_ge hne (fun i ↦ (hb_pos i).le)
    ⟨Classical.arbitrary ι, hb_pos _⟩ (fun i hi ↦ absurd hi (hb_pos i).ne') hq hδ_pos hδ

/-- Active constraint theorem: on a finite index type `ι`, if `hardMarginFeasibleSet a b` is
nonempty and at least one margin bound `b i` is strictly positive, then
`p* = hardMarginSolution a b` achieves equality `⟪a i, p*⟫_ℝ = b i` on at least one index `i` with
`0 < b i`. -/
theorem exists_eq_of_isHardMarginFeasible [Finite ι]
    {a : ι → E} {b : ι → ℝ}
    (hne : (hardMarginFeasibleSet a b).Nonempty)
    (hb : ∃ i, 0 < b i) :
    ∃ i, 0 < b i ∧ ⟪a i, hardMarginSolution a b⟫_ℝ = b i := by
  classical
  let _ := Fintype.ofFinite ι
  set p := hardMarginSolution a b
  have hp_feas : IsHardMarginFeasible a b p := isHardMarginFeasible_hardMarginSolution hne
  have hp_pos : 0 < ‖p‖ := norm_hardMarginSolution_pos hne hb
  by_contra! hcontra
  let S : Finset ι := Finset.univ.filter fun i ↦ 0 < b i
  have hS : S.Nonempty := by
    obtain ⟨i, hbi⟩ := hb
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image S (fun i ↦ b i / ⟪a i, p⟫_ℝ) hS
  have hbi₀ : 0 < b i₀ := (Finset.mem_filter.mp hi₀).2
  have hlt₀ : b i₀ < ⟪a i₀, p⟫_ℝ := lt_of_le_of_ne (hp_feas i₀) (Ne.symm (hcontra i₀ hbi₀))
  have hratio_lt : b i₀ / ⟪a i₀, p⟫_ℝ < 1 := (div_lt_one (hbi₀.trans hlt₀)).mpr hlt₀
  set t : ℝ := max (1 / 2 : ℝ) (b i₀ / ⟪a i₀, p⟫_ℝ)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht_lt : t < 1 := max_lt (by norm_num) hratio_lt
  have htp_feas : IsHardMarginFeasible a b (t • p) := by
    intro i
    rw [inner_smul_right]
    by_cases hbi : 0 < b i
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩
      have hlt_i : b i < ⟪a i, p⟫_ℝ := lt_of_le_of_ne (hp_feas i) (Ne.symm (hcontra i hbi))
      have hip_pos : 0 < ⟪a i, p⟫_ℝ := hbi.trans hlt_i
      have hdiv_le : b i / ⟪a i, p⟫_ℝ ≤ t := (hmax i hiS).trans (le_max_right _ _)
      exact (div_le_iff₀ hip_pos).mp hdiv_le
    · have hbi_le : b i ≤ 0 := le_of_not_gt hbi
      have h1 : (1 - t) * b i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht_lt.le) hbi_le
      have h2 : t * b i ≤ t * ⟪a i, p⟫_ℝ := mul_le_mul_of_nonneg_left (hp_feas i) ht_pos.le
      linarith
  have hnorm_le : ‖p‖ ≤ ‖t • p‖ := norm_hardMarginSolution_le htp_feas
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hnorm_le
  nlinarith

end MarginDropAndActive

/-! ### Constraint-Tightening Lipschitz Bounds -/

section ConstraintTightening

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex-combination feasibility under constraint tightening: if `p₀` is feasible for margin `1`
on `S` and `0` outside `S`, and `p₁` is feasible for uniform margin `1`, then for `0 ≤ ε ≤ 1`,
`(1 - ε) • p₀ + ε • p₁` is feasible for margin `1` on `S` and `ε` outside `S`. -/
theorem isHardMarginFeasible_tighten [DecidableEq ι] (S : Finset ι) {a : ι → E} {p₀ p₁ : E}
    {ε : ℝ} (hp₀ : IsHardMarginFeasible a (fun i ↦ if i ∈ S then 1 else 0) p₀)
    (hp₁ : IsHardMarginFeasible a (fun _ ↦ 1) p₁) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    IsHardMarginFeasible a (fun i ↦ if i ∈ S then 1 else ε) ((1 - ε) • p₀ + ε • p₁) := by
  intro i
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := hp₁ i
  have h0 := hp₀ i
  dsimp only at h0 h1 ⊢
  split_ifs at h0 ⊢
  · nlinarith
  · nlinarith

/-- Norm upper bound under constraint tightening: for `0 ≤ ε ≤ 1`,
`‖hardMarginSolution a (fun i ↦ if i ∈ S then 1 else ε)‖ ≤ (1 - ε) * ‖p₀‖ + ε * ‖p₁‖`. -/
theorem norm_hardMarginSolution_tighten_le [CompleteSpace E] [DecidableEq ι] (S : Finset ι)
    {a : ι → E} {p₀ p₁ : E} {ε : ℝ}
    (hp₀ : IsHardMarginFeasible a (fun i ↦ if i ∈ S then 1 else 0) p₀)
    (hp₁ : IsHardMarginFeasible a (fun _ ↦ 1) p₁) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ‖hardMarginSolution a (fun i ↦ if i ∈ S then 1 else ε)‖ ≤
      (1 - ε) * ‖p₀‖ + ε * ‖p₁‖ := by
  have hfeas := isHardMarginFeasible_tighten S hp₀ hp₁ hε₀ hε₁
  calc ‖hardMarginSolution a (fun i ↦ if i ∈ S then 1 else ε)‖
      ≤ ‖(1 - ε) • p₀ + ε • p₁‖ := norm_hardMarginSolution_le hfeas
    _ ≤ ‖(1 - ε) • p₀‖ + ‖ε • p₁‖ := norm_add_le _ _
    _ = (1 - ε) * ‖p₀‖ + ε * ‖p₁‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hε₁),
          Real.norm_of_nonneg hε₀]

/-- Inverse-norm margin lower bound under constraint tightening: for `0 < ε ≤ 1` and `[Nonempty ι]`,
`((1 - ε) * ‖p₀‖ + ε * ‖p₁‖)⁻¹ ≤ ‖hardMarginSolution a (fun i ↦ if i ∈ S then 1 else ε)‖⁻¹`. -/
theorem inv_norm_hardMarginSolution_tighten_ge [CompleteSpace E] [Nonempty ι] [DecidableEq ι]
    (S : Finset ι) {a : ι → E} {p₀ p₁ : E} {ε : ℝ}
    (hp₀ : IsHardMarginFeasible a (fun i ↦ if i ∈ S then 1 else 0) p₀)
    (hp₁ : IsHardMarginFeasible a (fun _ ↦ 1) p₁) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ((1 - ε) * ‖p₀‖ + ε * ‖p₁‖)⁻¹ ≤
      ‖hardMarginSolution a (fun i ↦ if i ∈ S then 1 else ε)‖⁻¹ := by
  set bε : ι → ℝ := fun i ↦ if i ∈ S then 1 else ε
  have hfeas : (hardMarginFeasibleSet a bε).Nonempty :=
    ⟨(1 - ε) • p₀ + ε • p₁, isHardMarginFeasible_tighten S hp₀ hp₁ hε₀.le hε₁⟩
  have hb_pos : ∃ i, 0 < bε i := by
    refine ⟨Classical.arbitrary ι, ?_⟩
    dsimp only [bε]
    split_ifs
    · exact zero_lt_one
    · exact hε₀
  have hnorm_pos : 0 < ‖hardMarginSolution a bε‖ := norm_hardMarginSolution_pos hfeas hb_pos
  have hnorm_le := norm_hardMarginSolution_tighten_le S hp₀ hp₁ hε₀.le hε₁
  exact inv_anti₀ hnorm_pos hnorm_le

/-- Explicit `O(ε)` margin-drop Lipschitz bound between `S`-supported and `ε`-tightened hard-margin
solutions when `S.Nonempty` and the uniform-margin problem is feasible. -/
theorem inv_norm_hardMarginSolution_sub_tighten_le [CompleteSpace E] [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) {a : ι → E}
    (hne : (hardMarginFeasibleSet a (fun _ : ι ↦ (1 : ℝ))).Nonempty)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    let p₀ := hardMarginSolution a (fun i ↦ if i ∈ S then 1 else 0)
    let p₁ := hardMarginSolution a (fun _ ↦ 1)
    let pε := hardMarginSolution a (fun i ↦ if i ∈ S then 1 else ε)
    ‖p₀‖⁻¹ - ‖pε‖⁻¹ ≤ ε * (‖p₁‖ - ‖p₀‖) / ‖p₀‖ ^ 2 := by
  intro p₀ p₁ pε
  obtain ⟨i₀, hi₀⟩ := hS
  have : Nonempty ι := ⟨i₀⟩
  have hp₁ : IsHardMarginFeasible a (fun _ ↦ 1) p₁ := isHardMarginFeasible_hardMarginSolution hne
  have hp₀_feas : IsHardMarginFeasible a (fun i ↦ if i ∈ S then 1 else 0) p₁ := by
    intro i
    dsimp only
    split_ifs
    · exact hp₁ i
    · exact zero_le_one.trans (hp₁ i)
  have hp₀ : IsHardMarginFeasible a (fun i ↦ if i ∈ S then 1 else 0) p₀ :=
    isHardMarginFeasible_hardMarginSolution ⟨p₁, hp₀_feas⟩
  have hinv_ge : ((1 - ε) * ‖p₀‖ + ε * ‖p₁‖)⁻¹ ≤ ‖pε‖⁻¹ :=
    inv_norm_hardMarginSolution_tighten_ge S hp₀ hp₁ hε₀ hε₁
  have hp₀_pos : 0 < ‖p₀‖ := by
    refine norm_hardMarginSolution_pos ⟨p₁, hp₀_feas⟩ ⟨i₀, ?_⟩
    simp [hi₀]
  have hp₀_le_p₁ : ‖p₀‖ ≤ ‖p₁‖ := norm_hardMarginSolution_le hp₀_feas
  have hcomb_ge : ‖p₀‖ ≤ (1 - ε) * ‖p₀‖ + ε * ‖p₁‖ := by nlinarith
  have hcomb_pos : 0 < (1 - ε) * ‖p₀‖ + ε * ‖p₁‖ := hp₀_pos.trans_le hcomb_ge
  have hdiff_eq : ‖p₀‖⁻¹ - ((1 - ε) * ‖p₀‖ + ε * ‖p₁‖)⁻¹ =
      ε * (‖p₁‖ - ‖p₀‖) / (‖p₀‖ * ((1 - ε) * ‖p₀‖ + ε * ‖p₁‖)) := by
    rw [inv_sub_inv hp₀_pos.ne' hcomb_pos.ne']
    ring
  have hdenom_le : ‖p₀‖ ^ 2 ≤ ‖p₀‖ * ((1 - ε) * ‖p₀‖ + ε * ‖p₁‖) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left hcomb_ge hp₀_pos.le
  have hnum_nonneg : 0 ≤ ε * (‖p₁‖ - ‖p₀‖) :=
    mul_nonneg hε₀.le (sub_nonneg.mpr hp₀_le_p₁)
  have hdiv_le : ε * (‖p₁‖ - ‖p₀‖) / (‖p₀‖ * ((1 - ε) * ‖p₀‖ + ε * ‖p₁‖)) ≤
      ε * (‖p₁‖ - ‖p₀‖) / ‖p₀‖ ^ 2 :=
    div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hp₀_pos) hdenom_le
  linarith

end ConstraintTightening

/-! ### Concrete Euclidean Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness: for `a 0 = (1, 0)`, `a 1 = (1, 1)`, and
`b = (1, 1)`, the minimum-norm hard-margin solution is `p* = (1, 0)` with `‖p*‖ = 1`, both
constraints active, exact Pythagorean equality at `q = (1, 1)`, and directional margin drop. -/
theorem exists_hardMarginSolution_witness_fin2 :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1]]
    let b : Fin 2 → ℝ := ![1, 1]
    let p_star : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    hardMarginSolution a b = p_star ∧
      ‖hardMarginSolution a b‖ = 1 ∧
      (∀ i, ⟪a i, hardMarginSolution a b⟫_ℝ = b i) ∧
      ‖hardMarginSolution a b‖ ^ 2 + ‖q - hardMarginSolution a b‖ ^ 2 = ‖q‖ ^ 2 ∧
      let δ := ‖(‖q‖⁻¹ • q) - (‖hardMarginSolution a b‖⁻¹ • hardMarginSolution a b)‖
      let γ := min (1 / 2 : ℝ) (δ ^ 2 / 4)
      0 < δ ∧ 0 < γ ∧ γ < 1 ∧
        ∃ i, 0 < b i ∧ ⟪a i, ‖q‖⁻¹ • q⟫_ℝ ≤ (1 - γ) * (‖hardMarginSolution a b‖⁻¹ * b i) := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 0], !₂[1, 1]]
  let b : Fin 2 → ℝ := ![1, 1]
  let p_star : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hp_feas : IsHardMarginFeasible a b p_star := by
    intro i
    fin_cases i <;>
      simp only [a, b, p_star, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] <;>
      norm_num
  have hp_min : IsMinOn norm (hardMarginFeasibleSet a b) p_star := by
    intro w hw
    have hw0 := hw 0
    simp only [a, b, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at hw0
    have hnorm_p : ‖p_star‖ ^ 2 = 1 := by
      simp [p_star, EuclideanSpace.real_norm_sq_eq]
    have hnorm_w : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    have hsq_le : ‖p_star‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hnorm_p, hnorm_w]
      nlinarith [sq_nonneg (w 0 - 1), sq_nonneg (w 1)]
    exact (sq_le_sq₀ (norm_nonneg p_star) (norm_nonneg w)).mp hsq_le
  have hsol : hardMarginSolution a b = p_star :=
    (eq_hardMarginSolution_of_isMinOn hp_feas hp_min).symm
  have hnorm_sol : ‖hardMarginSolution a b‖ = 1 := by
    rw [hsol]
    have hsq : ‖p_star‖ ^ 2 = 1 := by simp [p_star, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg p_star]
  have hactive : ∀ i, ⟪a i, hardMarginSolution a b⟫_ℝ = b i := by
    intro i
    rw [hsol]
    fin_cases i <;>
      simp only [a, b, p_star, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] <;>
      norm_num
  have hpyth_eq : ‖hardMarginSolution a b‖ ^ 2 + ‖q - hardMarginSolution a b‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [hsol]
    have h1 : ‖p_star‖ ^ 2 = 1 := by simp [p_star, EuclideanSpace.real_norm_sq_eq]
    have h2 : ‖q - p_star‖ ^ 2 = 1 := by
      simp [q, p_star, EuclideanSpace.real_norm_sq_eq]
    have h3 : ‖q‖ ^ 2 = 2 := by
      simp only [q, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    linarith
  have hq_feas : IsHardMarginFeasible a b q := by
    intro i
    fin_cases i <;> dsimp <;>
      simp only [a, b, q, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] <;>
      norm_num
  have hδ_pos : 0 < ‖(‖q‖⁻¹ • q) - (‖hardMarginSolution a b‖⁻¹ • hardMarginSolution a b)‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rw [hsol] at h1
    simp only [PiLp.smul_apply, smul_eq_mul, q, p_star, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero] at h1
    have hq_inv_pos : 0 < ‖q‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr fun h ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [q] at h0)
    linarith
  have hdrop := exists_inner_le_of_isHardMarginFeasible_of_norm_unit_sub_ge
    (fun i ↦ by fin_cases i <;> norm_num [b]) ⟨0, by norm_num [b]⟩ hq_feas hδ_pos le_rfl
  exact ⟨hsol, hnorm_sol, hactive, hpyth_eq, hδ_pos, hdrop⟩

/-- Sharpness witness: when all margin bounds vanish (`b = 0`), `0` is feasible and
`hardMarginSolution a 0 = 0`, showing that `∃ i, 0 < b i` in `norm_hardMarginSolution_pos` is
sharp. -/
theorem exists_hardMarginSolution_eq_zero_of_nonpos_fin2 :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, -1]]
    let b : Fin 2 → ℝ := ![0, 0]
    (hardMarginFeasibleSet a b).Nonempty ∧
      hardMarginSolution a b = 0 ∧
      ‖hardMarginSolution a b‖ = 0 := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1], !₂[1, -1]]
  let b : Fin 2 → ℝ := ![0, 0]
  have h0 : IsHardMarginFeasible a b 0 := by
    intro i
    fin_cases i <;> simp [a, b]
  exact ⟨⟨0, h0⟩, hardMarginSolution_eq_zero_of_zero_mem h0,
    norm_hardMarginSolution_eq_zero_of_zero_mem h0⟩

/-- Sharpness witness: if `b 1 = 0` and `q ≠ 0` has `⟪a 1, q⟫_ℝ < 0` (violating nonnegativity on
zero-margin constraints in `exists_inner_le_of_norm_unit_sub_ge`), then `∃ i, 0 < b i` holds and
`0 < δ = ‖(‖q‖⁻¹ • q) - (‖p*‖⁻¹ • p*)‖`, yet no positive-margin constraint satisfies the directional
margin-drop inequality. -/
theorem exists_not_inner_le_of_neg_zero_margin_fin2 :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 10], !₂[1, -10]]
    let b : Fin 2 → ℝ := ![1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let p_star := hardMarginSolution a b
    let δ := ‖(‖q‖⁻¹ • q) - (‖p_star‖⁻¹ • p_star)‖
    let γ := min (1 / 2 : ℝ) (δ ^ 2 / 4)
    (hardMarginFeasibleSet a b).Nonempty ∧
      (∀ i, 0 ≤ b i) ∧
      (∃ i, 0 < b i) ∧
      q ≠ 0 ∧
      0 < δ ∧
      ¬ ∃ i, 0 < b i ∧ ⟪a i, ‖q‖⁻¹ • q⟫_ℝ ≤ (1 - γ) * (‖p_star‖⁻¹ * b i) := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 10], !₂[1, -10]]
  let b : Fin 2 → ℝ := ![1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 1 / 20]
  have hp₀_feas : IsHardMarginFeasible a b p₀ := by
    intro i
    fin_cases i <;>
      simp only [a, b, p₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] <;>
      norm_num
  have hp₀_min : IsMinOn norm (hardMarginFeasibleSet a b) p₀ := by
    intro w hw
    have hw0 := hw 0
    have hw1 := hw 1
    simp only [a, b, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial] at hw0 hw1
    have hnorm_p₀ : ‖p₀‖ ^ 2 = 101 / 400 := by
      simp only [p₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hnorm_w : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq]
    have hid : ‖w‖ ^ 2 - ‖p₀‖ ^ 2 =
        (w 0 - 1 / 2) ^ 2 + (w 1 - 1 / 20) ^ 2 +
          (101 / 200) * (w 0 + 10 * w 1 - 1) + (99 / 200) * (w 0 - 10 * w 1) := by
      rw [hnorm_w, hnorm_p₀]
      ring
    have hsq_le : ‖p₀‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg (w 0 - 1 / 2), sq_nonneg (w 1 - 1 / 20)]
    exact (sq_le_sq₀ (norm_nonneg p₀) (norm_nonneg w)).mp hsq_le
  have hsol : hardMarginSolution a b = p₀ :=
    (eq_hardMarginSolution_of_isMinOn hp₀_feas hp₀_min).symm
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hq0
    simp [q] at h0
  have hp₀_pos : 0 < ‖p₀‖ := norm_pos_of_isHardMarginFeasible hp₀_feas ⟨0, by norm_num [b]⟩
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hδ_pos : 0 < ‖(‖q‖⁻¹ • q) - (‖hardMarginSolution a b‖⁻¹ • hardMarginSolution a b)‖ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rw [hsol] at h0 h1
    simp only [PiLp.smul_apply, smul_eq_mul, q, p₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one] at h0 h1
    have hinv_ne : ‖p₀‖⁻¹ ≠ 0 := inv_ne_zero hp₀_pos.ne'
    have h20 : (1 / 2 : ℝ) = 1 / 20 := mul_left_cancel₀ hinv_ne (h0.symm.trans h1)
    norm_num at h20
  refine ⟨⟨p₀, hp₀_feas⟩, fun i ↦ by fin_cases i <;> norm_num [b], ⟨0, by norm_num [b]⟩,
    hq_ne, hδ_pos, ?_⟩
  rintro ⟨i, hbi, hle⟩
  fin_cases i
  · change ⟪a 0, ‖q‖⁻¹ • q⟫_ℝ ≤ _ at hle
    rw [hsol] at hle
    have hinner_q : ⟪a 0, ‖q‖⁻¹ • q⟫_ℝ = 11 * ‖q‖⁻¹ := by
      rw [inner_smul_right]
      simp only [a, q, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    have hq_sq : ‖q‖ ^ 2 = 2 := by
      simp only [q, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hq_lt : ‖q‖ < 2 := by nlinarith [norm_nonneg q]
    have hq_inv_gt : 1 / 2 < ‖q‖⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) hq_pos]
      exact hq_lt
    have hp₀_sq : ‖p₀‖ ^ 2 = 101 / 400 := by
      simp only [p₀, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hp₀_gt : 1 / 2 < ‖p₀‖ := by nlinarith [norm_nonneg p₀]
    have hp₀_inv_lt : ‖p₀‖⁻¹ < 2 := by
      have h : ‖p₀‖⁻¹ < (1 / 2 : ℝ)⁻¹ := by
        rw [inv_lt_inv₀ hp₀_pos (by norm_num)]
        exact hp₀_gt
      norm_num at h
      exact h
    have hδ_pos' : 0 < ‖(‖q‖⁻¹ • q) - (‖p₀‖⁻¹ • p₀)‖ := by simpa [hsol] using hδ_pos
    have hγ_pos : 0 < min (1 / 2 : ℝ) (‖(‖q‖⁻¹ • q) - (‖p₀‖⁻¹ • p₀)‖ ^ 2 / 4) :=
      lt_min (by norm_num) (div_pos (sq_pos_of_pos hδ_pos') (by norm_num))
    have hle' : 11 * ‖q‖⁻¹ ≤
        (1 - min (1 / 2 : ℝ) (‖(‖q‖⁻¹ • q) - (‖p₀‖⁻¹ • p₀)‖ ^ 2 / 4)) * ‖p₀‖⁻¹ := by
      simpa [b, hinner_q] using hle
    nlinarith [inv_pos.mpr hp₀_pos]
  · change 0 < b 1 at hbi
    simp [b] at hbi

/-- Sharpness witness: on the infinite index set `ℕ` with `a n = 1` and
`b n = 1 - 1 / (n + 2) > 0`, `hardMarginSolution a b = 1` yet no constraint attains equality,
showing that `[Finite ι]` in `exists_eq_of_isHardMarginFeasible` is sharp. -/
theorem exists_not_active_constraint_nat :
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    (hardMarginFeasibleSet a b).Nonempty ∧
      (∀ n, 0 < b n) ∧
      hardMarginSolution a b = 1 ∧
      ∀ n, ⟪a n, hardMarginSolution a b⟫_ℝ ≠ b n := by
  let a : ℕ → ℝ := fun _ ↦ 1
  let b : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    dsimp only [b]
    linarith
  have h1_feas : IsHardMarginFeasible a b (1 : ℝ) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
    simp only [a, b, real_inner_self_eq_norm_sq, norm_one, one_pow]
    linarith
  have h1_min : IsMinOn norm (hardMarginFeasibleSet a b) (1 : ℝ) := by
    intro p hp
    have hp_ge_one : (1 : ℝ) ≤ p := by
      by_contra! hlt
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hN2 : (N : ℝ) + 1 ≤ (N : ℝ) + 2 := by linarith
      have hdiv_le : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hN1 hN2
      have hpN := hp N
      simp only [a, b, RCLike.inner_apply, conj_trivial, mul_one] at hpN
      linarith
    have hnorm_le : ‖(1 : ℝ)‖ ≤ ‖p‖ := by
      rw [norm_one, Real.norm_of_nonneg (zero_le_one.trans hp_ge_one)]
      exact hp_ge_one
    exact hnorm_le
  have hsol : hardMarginSolution a b = 1 :=
    (eq_hardMarginSolution_of_isMinOn h1_feas h1_min).symm
  refine ⟨⟨1, h1_feas⟩, hb_pos, hsol, fun n ↦ ?_⟩
  rw [hsol]
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiv : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
  simp only [RCLike.inner_apply, conj_trivial, mul_one]
  linarith

end Witnesses

end Optimization
