module

public import PaperLib.Optimization.Robust.AdaptiveRobust.Defs

/-!
# Static Dominance and Exact Primal--Dual Robust Counterparts

Exact primal--dual reformulations and static-versus-adaptive comparisons for affinely adjustable
robust linear constraints over canonical uncertainty sets in `Set (p → ℝ)`:

1. **Static dominance, box collapse, and strict adaptive gain**: zero-recourse embedding of static
   decisions (`PaperLib.Optimization.exists_affine_dominates_static`), collapse of static
   feasibility under single-coordinate sensitivities on
   `PaperLib.Optimization.symmetricBudgetUncertaintySet` to the full box
   (`PaperLib.Optimization.isStaticConstraintFeasible_symmetricBudget_single_iff_box`,
   `PaperLib.Optimization.isStaticConstraintFeasible_symmetricBudget_single_iff_le`), and strict
   worst-case objective improvement of diagonal affine decision rules over every statically
   feasible vector on `Fin p`
   (`PaperLib.Optimization.strict_adaptive_improvement_symmetricBudget`).
2. **Bounded and semi-bounded box counterparts**: polyhedral dual feasibility
   (`PaperLib.Optimization.IsBoxDualFeasible`), weak and strong duality and primal attainment over
   `PaperLib.Optimization.boxUncertaintySet`
   (`PaperLib.Optimization.isAffineConstraintFeasible_boxUncertaintySet_iff`,
   `PaperLib.Optimization.isGreatest_dotProduct_boxUncertaintySet`), semi-bounded orthant
   specializations (`PaperLib.Optimization.isAffineConstraintFeasible_upperBoxUncertaintySet_iff`,
   `PaperLib.Optimization.isAffineConstraintFeasible_lowerBoxUncertaintySet_iff`), and the
   `ℓ_1`-norm counterpart for symmetric `ℓ_∞` boxes
   (`PaperLib.Optimization.isAffineConstraintFeasible_symmetricBox_iff`).
3. **Euclidean ball and positive-definite ellipsoid counterparts**: negative-radius vacuity,
   `ℓ_2` support-function attainment
   (`PaperLib.Optimization.isGreatest_dotProduct_l2BallUncertaintySet`), and exact second-order
   cone counterparts over `PaperLib.Optimization.l2BallUncertaintySet` and
   `PaperLib.Optimization.ellipsoidUncertaintySet`
   (`PaperLib.Optimization.isAffineConstraintFeasible_l2BallUncertaintySet_iff`,
   `PaperLib.Optimization.isAffineConstraintFeasible_ellipsoidUncertaintySet_iff`).
4. **Ball--box infimal-convolution counterpart**: weak and strong infimal-convolution duality via
   soft-thresholding clamping (`PaperLib.Optimization.exists_ballBox_primal_dual_eq`,
   `PaperLib.Optimization.isAffineConstraintFeasible_ballBoxUncertaintySet_iff`), collapse to the
   pure-ball counterpart when `0 ≤ ρ ≤ 1`
   (`PaperLib.Optimization.isAffineConstraintFeasible_ballBoxUncertaintySet_iff_l2Ball_rc`), and an
   explicit `Fin 2` strict-conservatism check at `ρ = 5 / 4`.
5. **Symmetric budget set counterpart**: exact `(ℓ_∞, ℓ_1)` infimal-convolution counterpart over
   `PaperLib.Optimization.symmetricBudgetUncertaintySet` proved via Bertsimas--Sim linear
   programming strong duality
   (`PaperLib.Optimization.isAffineConstraintFeasible_symmetricBudgetUncertaintySet_iff`) and its
   unit-box specialization
   (`PaperLib.Optimization.isAffineConstraintFeasible_unitSymmetricBudget_iff`).

## Main declarations

- **Static vs. adaptive comparison**: `PaperLib.Optimization.exists_affine_dominates_static`,
  `PaperLib.Optimization.isStaticConstraintFeasible_symmetricBudget_single_iff_box`,
  `PaperLib.Optimization.isStaticConstraintFeasible_symmetricBudget_single_iff_le`,
  `PaperLib.Optimization.strict_adaptive_improvement_symmetricBudget`.
- **Box and semi-bounded box counterparts**: `PaperLib.Optimization.IsBoxDualFeasible`,
  `PaperLib.Optimization.isBoxDualFeasible_def`, `PaperLib.Optimization.isBoxDualFeasible_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_boxUncertaintySet_of_dual`,
  `PaperLib.Optimization.isGreatest_dotProduct_boxUncertaintySet`,
  `PaperLib.Optimization.isAffineConstraintFeasible_boxUncertaintySet_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_upperBoxUncertaintySet_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_lowerBoxUncertaintySet_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_symmetricBox_iff`.
- **Ball and ellipsoid counterparts**:
  `PaperLib.Optimization.isAffineConstraintFeasible_l2BallUncertaintySet_of_neg`,
  `PaperLib.Optimization.isAffineConstraintFeasible_ellipsoidUncertaintySet_of_neg`,
  `PaperLib.Optimization.isGreatest_dotProduct_l2BallUncertaintySet`,
  `PaperLib.Optimization.isAffineConstraintFeasible_l2BallUncertaintySet_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_ellipsoidUncertaintySet_iff`.
- **Ball--box infimal-convolution counterpart**:
  `PaperLib.Optimization.isAffineConstraintFeasible_ballBoxUncertaintySet_of_dual`,
  `PaperLib.Optimization.exists_ballBox_primal_dual_eq`,
  `PaperLib.Optimization.isAffineConstraintFeasible_ballBoxUncertaintySet_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_ballBoxUncertaintySet_of_l2Ball_rc`,
  `PaperLib.Optimization.isAffineConstraintFeasible_ballBoxUncertaintySet_iff_l2Ball_rc`.
- **Symmetric budget counterpart**:
  `PaperLib.Optimization.isAffineConstraintFeasible_symmetricBudgetUncertaintySet_iff`,
  `PaperLib.Optimization.isAffineConstraintFeasible_unitSymmetricBudget_iff`.
-/

public section

open scoped Matrix MatrixOrder ENNReal

namespace PaperLib.Optimization

/-! ### Static dominance, single-coordinate box collapse, and strict adaptive gain -/

section StaticDominance

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Every statically robustly feasible vector `x : n → ℝ` embeds as the zero-recourse affine
decision rule `(z, V) = (x, 0)`, preserving robust constraint feasibility over `U` and achieving
deterministic worst-case linear objective `c ⬝ᵥ x` over any nonempty `U₀`. -/
theorem exists_affine_dominates_static {U U₀ : Set (p → ℝ)} {a c x : n → ℝ} {b : ℝ} {d : p → ℝ}
    (hU₀ : U₀.Nonempty) (hx : IsStaticConstraintFeasible U a b d x) :
    ∃ (z : n → ℝ) (V : Matrix n p ℝ),
      IsAffineConstraintFeasible U a b d z V ∧
        worstCaseLinearObjective U₀ c z V = c ⬝ᵥ x :=
  ⟨x, 0, isAffineConstraintFeasible_zero_matrix_iff.mpr hx,
    worstCaseLinearObjective_zero_matrix hU₀⟩

variable [DecidableEq p]

/-- Under a single-coordinate right-hand-side perturbation `Pi.single k γ` and `0 ≤ ρ ≤ Γ`, static
robust feasibility over `symmetricBudgetUncertaintySet ρ Γ` collapses to static robust feasibility
over the full symmetric box `[-ρ, ρ]^p`. -/
theorem isStaticConstraintFeasible_symmetricBudget_single_iff_box {ρ Γ : ℝ} (hρ : 0 ≤ ρ)
    (hρΓ : ρ ≤ Γ) {a : n → ℝ} {b γ : ℝ} {k : p} {x : n → ℝ} :
    IsStaticConstraintFeasible (symmetricBudgetUncertaintySet ρ Γ) a b (Pi.single k γ) x ↔
      IsStaticConstraintFeasible (boxUncertaintySet (fun _ : p ↦ -ρ) (fun _ ↦ ρ))
        a b (Pi.single k γ) x := by
  constructor
  · intro h
    rw [isStaticConstraintFeasible_iff] at h ⊢
    intro v hv
    have hv_abs : |v k| ≤ ρ := abs_le.mpr (mem_boxUncertaintySet_iff.mp hv k)
    let u : p → ℝ := Pi.single k (v k)
    have hu_mem : u ∈ symmetricBudgetUncertaintySet ρ Γ := by
      rw [mem_symmetricBudgetUncertaintySet_iff]
      refine ⟨?_, ?_⟩
      · rw [PiLp.norm_toLp, Pi.norm_single, Real.norm_eq_abs]; exact hv_abs
      · rw [PiLp.norm_eq_of_L1, Fintype.sum_eq_single k]
        · simpa only [u, Pi.single_eq_same, Real.norm_eq_abs] using hv_abs.trans hρΓ
        · intro j hj; simp [u, hj]
    simpa only [u, single_dotProduct, Pi.single_eq_same] using h u hu_mem
  · intro h
    refine h.mono_set fun u hu ↦ mem_boxUncertaintySet_iff.mpr fun j ↦ ?_
    have htop : ‖u‖ ≤ ρ := by
      simpa only [PiLp.norm_toLp] using (mem_symmetricBudgetUncertaintySet_iff.mp hu).1
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using
      (pi_norm_le_iff_of_nonneg hρ).mp htop j)

/-- Under `0 ≤ ρ ≤ Γ`, static robust feasibility for `(a, b, Pi.single k γ)` over
`symmetricBudgetUncertaintySet ρ Γ` is equivalent to `a ⬝ᵥ x + ρ * |γ| ≤ b`. -/
theorem isStaticConstraintFeasible_symmetricBudget_single_iff_le {ρ Γ : ℝ} (hρ : 0 ≤ ρ)
    (hρΓ : ρ ≤ Γ) {a : n → ℝ} {b γ : ℝ} {k : p} {x : n → ℝ} :
    IsStaticConstraintFeasible (symmetricBudgetUncertaintySet ρ Γ) a b (Pi.single k γ) x ↔
      a ⬝ᵥ x + ρ * |γ| ≤ b := by
  rw [isStaticConstraintFeasible_symmetricBudget_single_iff_box hρ hρΓ,
    isStaticConstraintFeasible_iff]
  constructor
  · intro h
    rcases le_total 0 γ with hγ | hγ
    · have hu : (fun _ : p ↦ -ρ) ∈ boxUncertaintySet (fun _ : p ↦ -ρ) (fun _ ↦ ρ) :=
        mem_boxUncertaintySet_iff.mpr fun _ ↦ ⟨le_rfl, by linarith⟩
      have h_eval := h (fun _ ↦ -ρ) hu
      rw [single_dotProduct] at h_eval; rw [abs_of_nonneg hγ]; linarith
    · have hu : (fun _ : p ↦ ρ) ∈ boxUncertaintySet (fun _ : p ↦ -ρ) (fun _ ↦ ρ) :=
        mem_boxUncertaintySet_iff.mpr fun _ ↦ ⟨by linarith, le_rfl⟩
      have h_eval := h (fun _ : p ↦ ρ) hu
      rw [single_dotProduct] at h_eval; rw [abs_of_nonpos hγ]; linarith
  · intro hle u hu
    have huk : |u k| ≤ ρ := abs_le.mpr (mem_boxUncertaintySet_iff.mp hu k)
    have hmul : |γ * u k| ≤ ρ * |γ| := by
      rw [abs_mul, mul_comm ρ]; exact mul_le_mul_of_nonneg_left huk (abs_nonneg γ)
    rw [single_dotProduct]; linarith [neg_abs_le (γ * u k)]

end StaticDominance

section StrictAdaptiveImprovement

/-- Over `Fin p` with `2 ≤ p`, `0 < ρ ≤ Γ < p * ρ`, and `ρ ≤ B`, every statically feasible
non-negative vector `x : Fin p → ℝ` for the coordinatewise constraints `x k ≤ B + u k` on
`symmetricBudgetUncertaintySet ρ Γ` has objective sum at most `p * B - p * ρ`, whereas the diagonal
affine decision rule `z = fun _ ↦ B`, `V = 1` is affinely feasible and non-negative on
`symmetricBudgetUncertaintySet ρ Γ` and attains strictly larger worst-case objective
`p * B - Γ > p * B - p * ρ`. -/
theorem strict_adaptive_improvement_symmetricBudget {p : ℕ} (hp : 2 ≤ p) {ρ Γ B : ℝ}
    (hρ : 0 < ρ) (hρΓ : ρ ≤ Γ) (hΓp : Γ < (p : ℝ) * ρ) (hρB : ρ ≤ B) :
    (∀ x : Fin p → ℝ,
      ((∀ k : Fin p, IsStaticConstraintFeasible (symmetricBudgetUncertaintySet ρ Γ)
          (Pi.single k 1) B (Pi.single k 1) x) ∧
        ∀ k : Fin p, 0 ≤ x k) →
      (fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ x ≤ (p : ℝ) * B - (p : ℝ) * ρ) ∧
    (let z : Fin p → ℝ := fun _ ↦ B
     let V : Matrix (Fin p) (Fin p) ℝ := 1
     (∀ k : Fin p, IsAffineConstraintFeasible (symmetricBudgetUncertaintySet ρ Γ)
       (Pi.single k 1) B (Pi.single k 1) z V) ∧
     IsAffineNonnegFeasible (symmetricBudgetUncertaintySet ρ Γ) z V ∧
     worstCaseLinearObjective (symmetricBudgetUncertaintySet ρ Γ) (fun _ ↦ 1) z V =
       (p : ℝ) * B - Γ ∧
     (p : ℝ) * B - (p : ℝ) * ρ < (p : ℝ) * B - Γ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
  have hΓ_nonneg : 0 ≤ Γ := hρ.le.trans hρΓ
  refine ⟨?_, ?_⟩
  · intro x hx
    have hcoord : ∀ k : Fin p, x k ≤ B - ρ := fun k ↦ by
      have hk := (isStaticConstraintFeasible_symmetricBudget_single_iff_le hρ.le hρΓ).mp (hx.1 k)
      rw [single_dotProduct, one_mul, abs_one, mul_one] at hk
      linarith
    calc (fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ x
        = ∑ k : Fin p, x k := by simp [dotProduct]
      _ ≤ ∑ _ : Fin p, (B - ρ) := Finset.sum_le_sum fun k _ ↦ hcoord k
      _ = (p : ℝ) * B - (p : ℝ) * ρ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · dsimp only
    refine ⟨fun k ↦ ?_, ?_, ?_, by linarith⟩
    · simp [isAffineConstraintFeasible_iff, single_dotProduct, affineDecisionRule_apply]
    · rw [isAffineNonnegFeasible_iff]
      intro u hu k
      have htop : ‖u‖ ≤ ρ := by
        simpa only [PiLp.norm_toLp] using (mem_symmetricBudgetUncertaintySet_iff.mp hu).1
      have huk : -ρ ≤ u k :=
        (abs_le.mp (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm u k).trans htop)).1
      rw [affineDecisionRule_apply, Matrix.one_mulVec]
      linarith
    · refine le_antisymm ?_ ?_
      · let uStar : Fin p → ℝ := fun _ ↦ -(Γ / (p : ℝ))
        have hdiv_nonneg : 0 ≤ Γ / (p : ℝ) := div_nonneg hΓ_nonneg hp_pos.le
        have hdiv_lt : Γ / (p : ℝ) < ρ := (div_lt_iff₀ hp_pos).mpr (by linarith)
        have huStar_mem : uStar ∈ symmetricBudgetUncertaintySet ρ Γ := by
          rw [mem_symmetricBudgetUncertaintySet_iff]
          refine ⟨?_, ?_⟩
          · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hρ.le]
            intro k
            simp only [uStar, Real.norm_eq_abs, abs_neg, abs_of_nonneg hdiv_nonneg]
            exact hdiv_lt.le
          · rw [PiLp.norm_eq_of_L1]
            simp only [uStar, Real.norm_eq_abs, abs_neg, abs_of_nonneg hdiv_nonneg,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_div_cancel₀ _ hp_pos.ne']
        have hbdd : BddBelow ((fun u ↦ (fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ
            affineDecisionRule (fun _ ↦ B) 1 u) '' symmetricBudgetUncertaintySet ρ Γ) :=
          bddBelow_image_dotProduct_affineDecisionRule
            (isCompact_symmetricBudgetUncertaintySet (p := Fin p) ρ Γ).isBounded _ _ _
        calc worstCaseLinearObjective (symmetricBudgetUncertaintySet ρ Γ) (fun _ ↦ 1)
              (fun _ ↦ B) 1
            ≤ (fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ affineDecisionRule (fun _ ↦ B) 1 uStar :=
              worstCaseLinearObjective_le_of_mem hbdd huStar_mem
          _ = (p : ℝ) * B - Γ := by
              simp only [dotProduct, one_mul, affineDecisionRule_apply, Matrix.one_mulVec, uStar,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [mul_add, mul_neg, mul_div_cancel₀ _ hp_pos.ne']
              ring
      · refine le_worstCaseLinearObjective
          (symmetricBudgetUncertaintySet_nonempty_iff.mpr ⟨hρ.le, hΓ_nonneg⟩) fun u hu ↦ ?_
        have h1 : ∑ k : Fin p, |u k| ≤ Γ := by
          simpa only [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using
            (mem_symmetricBudgetUncertaintySet_iff.mp hu).2
        have hsum_ge : -Γ ≤ ∑ k : Fin p, u k := by
          have hneg : -∑ k : Fin p, |u k| ≤ ∑ k : Fin p, u k := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun k _ ↦ neg_abs_le (u k)
          linarith
        have hval : (fun _ : Fin p ↦ (1 : ℝ)) ⬝ᵥ affineDecisionRule (fun _ ↦ B) 1 u =
            (p : ℝ) * B + ∑ k : Fin p, u k := by
          simp [dotProduct, affineDecisionRule_apply, Finset.sum_add_distrib]
        linarith

end StrictAdaptiveImprovement

/-! ### Bounded and semi-bounded box robust counterparts -/

section BoxSupport

variable {p : Type*} [Fintype p]

/-- Over a nonempty bounded box `boxUncertaintySet L U` (`∀ k, L k ≤ U k`), the maximum of `w ⬝ᵥ u`
is attained and equals `∑ k, (U k * max (w k) 0 - L k * max (-w k) 0)`. -/
theorem isGreatest_dotProduct_boxUncertaintySet {L U : p → ℝ} (hLU : ∀ k, L k ≤ U k)
    (w : p → ℝ) :
    IsGreatest ((fun u ↦ w ⬝ᵥ u) '' boxUncertaintySet L U)
      (∑ k : p, (U k * max (w k) 0 - L k * max (-w k) 0)) := by
  classical
  let uStar : p → ℝ := fun k ↦ if 0 ≤ w k then U k else L k
  have huStar : uStar ∈ boxUncertaintySet L U := by
    rw [mem_boxUncertaintySet_iff]
    intro k
    by_cases hw : 0 ≤ w k <;> simp [uStar, hw, hLU k]
  have hterm : ∀ k : p, w k * uStar k = U k * max (w k) 0 - L k * max (-w k) 0 := fun k ↦ by
    by_cases hw : 0 ≤ w k
    · have hnw : -w k ≤ 0 := neg_nonpos.mpr hw
      simp only [uStar, hw, ↓reduceIte, max_eq_left hw, max_eq_right hnw]
      ring
    · have hw' : w k ≤ 0 := le_of_not_ge hw
      have hnw : 0 ≤ -w k := neg_nonneg.mpr hw'
      simp only [uStar, hw, ↓reduceIte, max_eq_right hw', max_eq_left hnw]
      ring
  refine ⟨⟨uStar, huStar, ?_⟩, ?_⟩
  · exact Finset.sum_congr rfl fun k _ ↦ hterm k
  · rintro _ ⟨u, hu, rfl⟩
    have hbox := mem_boxUncertaintySet_iff.mp hu
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← hterm k]
    by_cases hw : 0 ≤ w k
    · simpa only [uStar, hw, ↓reduceIte] using mul_le_mul_of_nonneg_left (hbox k).2 hw
    · have hw' : w k ≤ 0 := le_of_not_ge hw
      simpa only [uStar, hw, ↓reduceIte] using mul_le_mul_of_nonpos_left (hbox k).1 hw'

end BoxSupport

section BoxCounterparts

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Polyhedral dual feasibility of multipliers `(α, β)` certifying affine robust constraint
feasibility of `(z, V)` for `(a, b, d)` over `boxUncertaintySet L U`. -/
def IsBoxDualFeasible (L U : p → ℝ) (a : n → ℝ) (b : ℝ) (d : p → ℝ) (z : n → ℝ)
    (V : Matrix n p ℝ) (α β : p → ℝ) : Prop :=
  (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧ β - α = Vᵀ *ᵥ a - d ∧ a ⬝ᵥ z + U ⬝ᵥ β - L ⬝ᵥ α ≤ b

lemma isBoxDualFeasible_def (L U : p → ℝ) (a : n → ℝ) (b : ℝ) (d : p → ℝ) (z : n → ℝ)
    (V : Matrix n p ℝ) (α β : p → ℝ) :
    IsBoxDualFeasible L U a b d z V α β =
      ((∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧ β - α = Vᵀ *ᵥ a - d ∧
        a ⬝ᵥ z + U ⬝ᵥ β - L ⬝ᵥ α ≤ b) := by rfl

@[grind =]
lemma isBoxDualFeasible_iff {L U : p → ℝ} {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ}
    {V : Matrix n p ℝ} {α β : p → ℝ} :
    IsBoxDualFeasible L U a b d z V α β ↔
      (∀ k, 0 ≤ α k) ∧ (∀ k, 0 ≤ β k) ∧ β - α = Vᵀ *ᵥ a - d ∧
        a ⬝ᵥ z + U ⬝ᵥ β - L ⬝ᵥ α ≤ b := by rfl

/-- Weak box duality: any pair `(α, β)` satisfying `IsBoxDualFeasible L U a b d z V α β` certifies
`IsAffineConstraintFeasible (boxUncertaintySet L U) a b d z V`. -/
theorem isAffineConstraintFeasible_boxUncertaintySet_of_dual {L U : p → ℝ} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {α β : p → ℝ}
    (h : IsBoxDualFeasible L U a b d z V α β) :
    IsAffineConstraintFeasible (boxUncertaintySet L U) a b d z V := by
  obtain ⟨hα, hβ, hdecomp, hbound⟩ := isBoxDualFeasible_iff.mp h
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  intro u hu
  have hbox := mem_boxUncertaintySet_iff.mp hu
  rw [← hdecomp]
  have hle : (β - α) ⬝ᵥ u ≤ U ⬝ᵥ β - L ⬝ᵥ α := by
    have hnonneg : 0 ≤ ∑ k : p, (β k * (U k - u k) + α k * (u k - L k)) :=
      Finset.sum_nonneg fun k _ ↦ add_nonneg
        (mul_nonneg (hβ k) (sub_nonneg.mpr (hbox k).2))
        (mul_nonneg (hα k) (sub_nonneg.mpr (hbox k).1))
    have hident : U ⬝ᵥ β - L ⬝ᵥ α - (β - α) ⬝ᵥ u =
        ∑ k : p, (β k * (U k - u k) + α k * (u k - L k)) := by
      simp only [dotProduct, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  linarith

/-- Exact primal--dual robust counterpart over a nonempty bounded box (`∀ k, L k ≤ U k`):
`(z, V)` is affinely robustly feasible over `boxUncertaintySet L U` if and only if there exist dual
multipliers `α, β : p → ℝ` satisfying `IsBoxDualFeasible L U a b d z V α β`. -/
theorem isAffineConstraintFeasible_boxUncertaintySet_iff {L U : p → ℝ} (hLU : ∀ k, L k ≤ U k)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (boxUncertaintySet L U) a b d z V ↔
      ∃ α β : p → ℝ, IsBoxDualFeasible L U a b d z V α β := by
  constructor
  · intro h
    let w : p → ℝ := Vᵀ *ᵥ a - d
    let α : p → ℝ := fun k ↦ max (-w k) 0
    let β : p → ℝ := fun k ↦ max (w k) 0
    obtain ⟨uStar, huStar, huEq⟩ := (isGreatest_dotProduct_boxUncertaintySet hLU w).1
    refine ⟨α, β, isBoxDualFeasible_iff.mpr ⟨fun k ↦ le_max_right _ _, fun k ↦ le_max_right _ _,
      funext fun k ↦ ?_, ?_⟩⟩
    · change max (w k) 0 - max (-w k) 0 = w k
      rcases le_total 0 (w k) with hw | hw
      · simp [max_eq_left hw, max_eq_right (neg_nonpos.mpr hw)]
      · simp [max_eq_right hw, max_eq_left (neg_nonneg.mpr hw)]
    · have hfeas := isAffineConstraintFeasible_iff_dotProduct_le.mp h uStar huStar
      have hsum : U ⬝ᵥ β - L ⬝ᵥ α = w ⬝ᵥ uStar := by
        dsimp only at huEq
        simpa only [dotProduct, α, β, Finset.sum_sub_distrib] using huEq.symm
      linarith
  · rintro ⟨α, β, hdual⟩
    exact isAffineConstraintFeasible_boxUncertaintySet_of_dual hdual

/-- Exact primal--dual robust counterpart over the upper-bounded box `upperBoxUncertaintySet U`. -/
theorem isAffineConstraintFeasible_upperBoxUncertaintySet_iff {U : p → ℝ} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (upperBoxUncertaintySet U) a b d z V ↔
      ∃ β : p → ℝ, (∀ k, 0 ≤ β k) ∧ β = Vᵀ *ᵥ a - d ∧ a ⬝ᵥ z + U ⬝ᵥ β ≤ b := by
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  constructor
  · intro h
    let w : p → ℝ := Vᵀ *ᵥ a - d
    have hU : a ⬝ᵥ z + U ⬝ᵥ w ≤ b := by
      rw [dotProduct_comm U w]
      exact h U (mem_upperBoxUncertaintySet_iff.mpr fun _ ↦ le_rfl)
    refine ⟨w, fun k₀ ↦ ?_, rfl, hU⟩
    by_contra! hw
    classical
    let t : ℝ := max 0 ((b - a ⬝ᵥ z - w ⬝ᵥ U) / (-w k₀)) + 1
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_gt : (b - a ⬝ᵥ z - w ⬝ᵥ U) / (-w k₀) < t :=
      (le_max_right 0 _).trans_lt (lt_add_one _)
    let e₀ : p → ℝ := Pi.single k₀ 1
    let u : p → ℝ := U - t • e₀
    have hu_mem : u ∈ upperBoxUncertaintySet U := by
      rw [mem_upperBoxUncertaintySet_iff]
      intro k
      have hk_nonneg : 0 ≤ t * e₀ k := by
        by_cases hk : k = k₀ <;> simp [e₀, hk, ht_nonneg]
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h_eval := h u hu_mem
    have hdot : w ⬝ᵥ u = w ⬝ᵥ U + t * (-w k₀) := by
      simp only [u, e₀, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
      ring
    have hmul : b - a ⬝ᵥ z - w ⬝ᵥ U < t * (-w k₀) :=
      (div_lt_iff₀ (neg_pos.mpr hw)).mp ht_gt
    linarith
  · rintro ⟨β, hβ, hβ_eq, hbound⟩ u hu
    have hbox := mem_upperBoxUncertaintySet_iff.mp hu
    rw [← hβ_eq]
    have hle : β ⬝ᵥ u ≤ U ⬝ᵥ β := by
      simp only [dotProduct]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_comm (U k)]
      exact mul_le_mul_of_nonneg_left (hbox k) (hβ k)
    linarith

/-- Exact primal--dual robust counterpart over the lower-bounded box `lowerBoxUncertaintySet L`. -/
theorem isAffineConstraintFeasible_lowerBoxUncertaintySet_iff {L : p → ℝ} {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (lowerBoxUncertaintySet L) a b d z V ↔
      ∃ α : p → ℝ, (∀ k, 0 ≤ α k) ∧ -α = Vᵀ *ᵥ a - d ∧ a ⬝ᵥ z - L ⬝ᵥ α ≤ b := by
  have hneg : IsAffineConstraintFeasible (lowerBoxUncertaintySet L) a b d z V ↔
      IsAffineConstraintFeasible (upperBoxUncertaintySet (-L)) a b (-d) z (-V) := by
    simp only [isAffineConstraintFeasible_iff_dotProduct_le, Matrix.transpose_neg,
      Matrix.neg_mulVec, sub_neg_eq_add]
    refine ⟨fun h v hv ↦ ?_, fun h u hu ↦ ?_⟩
    · have hu : -v ∈ lowerBoxUncertaintySet L := mem_lowerBoxUncertaintySet_iff.mpr fun k ↦ by
        have hvk := mem_upperBoxUncertaintySet_iff.mp hv k
        simp only [Pi.neg_apply] at hvk ⊢; linarith
      have hdot : (-(Vᵀ *ᵥ a) + d) ⬝ᵥ v = (Vᵀ *ᵥ a - d) ⬝ᵥ (-v) := by
        simp only [dotProduct_neg, add_dotProduct, neg_dotProduct, sub_dotProduct]; ring
      linarith [h (-v) hu]
    · have hv : -u ∈ upperBoxUncertaintySet (-L) := mem_upperBoxUncertaintySet_iff.mpr fun k ↦ by
        have huk := mem_lowerBoxUncertaintySet_iff.mp hu k
        simp only [Pi.neg_apply]; linarith
      have hdot : (-(Vᵀ *ᵥ a) + d) ⬝ᵥ (-u) = (Vᵀ *ᵥ a - d) ⬝ᵥ u := by
        simp only [dotProduct_neg, add_dotProduct, neg_dotProduct, sub_dotProduct]; ring
      linarith [h (-u) hv]
  rw [hneg, isAffineConstraintFeasible_upperBoxUncertaintySet_iff]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
  simp only [Matrix.transpose_neg, Matrix.neg_mulVec, sub_neg_eq_add, neg_dotProduct]
  refine ⟨fun ⟨hα, hb⟩ ↦ ⟨?_, by linarith [hb]⟩, fun ⟨hα, hb⟩ ↦ ⟨?_, by linarith [hb]⟩⟩
  · ext k; have hk := congrFun hα k
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] at hk ⊢; linarith
  · ext k; have hk := congrFun hα k
    simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply] at hk ⊢; linarith

/-- Symmetric `ℓ_∞`-box robust counterpart: for `0 ≤ ρ`, affine robust feasibility over
`[-ρ, ρ]^p` is equivalent to `a ⬝ᵥ z + ρ * ‖WithLp.toLp 1 (Vᵀ *ᵥ a - d)‖ ≤ b`. -/
theorem isAffineConstraintFeasible_symmetricBox_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {a : n → ℝ} {b : ℝ}
    {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (boxUncertaintySet (fun _ : p ↦ -ρ) (fun _ ↦ ρ)) a b d z V ↔
      a ⬝ᵥ z + ρ * ‖WithLp.toLp 1 (Vᵀ *ᵥ a - d)‖ ≤ b := by
  let w : p → ℝ := Vᵀ *ᵥ a - d
  have hLU : ∀ _ : p, -ρ ≤ ρ := fun _ ↦ by linarith
  have hmax := isGreatest_dotProduct_boxUncertaintySet hLU w
  have hval : (∑ k : p, (ρ * max (w k) 0 - (-ρ) * max (-w k) 0)) =
      ρ * ‖WithLp.toLp 1 w‖ := by
    have habs : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x ↦ by
      rcases le_total 0 x with hx | hx
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), abs_of_nonneg hx]
      · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), abs_of_nonpos hx]
    calc ∑ k : p, (ρ * max (w k) 0 - (-ρ) * max (-w k) 0)
        = ∑ k : p, ρ * (max (w k) 0 + max (-w k) 0) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ρ * ∑ k : p, |w k| := by simp only [habs, ← Finset.mul_sum]
      _ = ρ * ‖WithLp.toLp 1 w‖ := by simp only [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  rw [hval] at hmax
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  constructor
  · intro h
    obtain ⟨uStar, huStar, huEq⟩ := hmax.1
    linarith [h uStar huStar]
  · intro hle u hu
    linarith [hmax.2 ⟨u, hu, rfl⟩]

end BoxCounterparts

/-! ### Euclidean ball and positive-definite ellipsoid counterparts -/

section LpNormHelpers

variable {p : Type*} [Fintype p]

private lemma dotProduct_self_eq_norm_l2_sq (v : p → ℝ) :
    v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma dotProduct_le_norm_l2_mul (w u : p → ℝ) :
    w ⬝ᵥ u ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 u‖ := by
  calc w ⬝ᵥ u
      = ∑ k : p, w k * u k := rfl
    _ ≤ ∑ k : p, ‖w k‖ * ‖u k‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simpa only [Real.norm_eq_abs, ← abs_mul] using le_abs_self (w k * u k)
    _ ≤ Real.sqrt (∑ k : p, ‖w k‖ ^ 2) * Real.sqrt (∑ k : p, ‖u k‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖w k‖) (fun k ↦ ‖u k‖)
    _ = ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 u‖ := by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]

private lemma dotProduct_le_norm_top_mul_norm_l1 (v u : p → ℝ) :
    v ⬝ᵥ u ≤ ‖WithLp.toLp ⊤ v‖ * ‖WithLp.toLp 1 u‖ := by
  calc v ⬝ᵥ u
      = ∑ k : p, v k * u k := rfl
    _ ≤ ∑ k : p, ‖v‖ * ‖u k‖ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hk : ‖v k‖ ≤ ‖v‖ := norm_le_pi_norm v k
        calc v k * u k ≤ |v k * u k| := le_abs_self _
          _ = ‖v k‖ * ‖u k‖ := by simp only [Real.norm_eq_abs, abs_mul]
          _ ≤ ‖v‖ * ‖u k‖ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ = ‖WithLp.toLp ⊤ v‖ * ‖WithLp.toLp 1 u‖ := by
        rw [← Finset.mul_sum, PiLp.norm_toLp, PiLp.norm_eq_of_L1]

/-- Over a nonempty Euclidean `ℓ_2` ball (`0 ≤ ρ`), the maximum of `w ⬝ᵥ u` is attained and equals
`ρ * ‖WithLp.toLp 2 w‖`. -/
theorem isGreatest_dotProduct_l2BallUncertaintySet {ρ : ℝ} (hρ : 0 ≤ ρ) (w : p → ℝ) :
    IsGreatest ((fun u ↦ w ⬝ᵥ u) '' l2BallUncertaintySet ρ) (ρ * ‖WithLp.toLp 2 w‖) := by
  refine ⟨?_, ?_⟩
  · by_cases hw : ‖WithLp.toLp 2 w‖ = 0
    · refine ⟨0, ?_, by simp [hw]⟩
      rw [mem_l2BallUncertaintySet_iff]
      simp [hρ]
    · let c : ℝ := ρ / ‖WithLp.toLp 2 w‖
      have hc_nonneg : 0 ≤ c := div_nonneg hρ (norm_nonneg _)
      refine ⟨c • w, ?_, ?_⟩
      · rw [mem_l2BallUncertaintySet_iff]
        have hnorm : ‖c • WithLp.toLp 2 w‖ = ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
          exact div_mul_cancel₀ ρ hw
        exact hnorm.le
      · dsimp only
        rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_l2_sq]
        dsimp only [c]
        rw [sq, ← mul_assoc, div_mul_cancel₀ ρ hw]
  · rintro _ ⟨u, hu, rfl⟩
    have hu_norm : ‖WithLp.toLp 2 u‖ ≤ ρ := mem_l2BallUncertaintySet_iff.mp hu
    calc w ⬝ᵥ u
        ≤ ‖WithLp.toLp 2 w‖ * ‖WithLp.toLp 2 u‖ := dotProduct_le_norm_l2_mul w u
      _ ≤ ‖WithLp.toLp 2 w‖ * ρ := mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
      _ = ρ * ‖WithLp.toLp 2 w‖ := mul_comm _ _

end LpNormHelpers

section BallAndEllipsoidCounterparts

variable {n p : Type*} [Fintype n] [Fintype p]

/-- For negative radius `ρ < 0`, `l2BallUncertaintySet ρ` is empty and affine robust feasibility
holds vacuously. -/
theorem isAffineConstraintFeasible_l2BallUncertaintySet_of_neg {ρ : ℝ} (hρ : ρ < 0)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (l2BallUncertaintySet ρ) a b d z V := by
  rw [l2BallUncertaintySet_eq_empty_of_neg hρ]
  exact isAffineConstraintFeasible_empty a b d z V

/-- Exact second-order cone counterpart over `l2BallUncertaintySet ρ` for `0 ≤ ρ`. -/
theorem isAffineConstraintFeasible_l2BallUncertaintySet_iff {ρ : ℝ} (hρ : 0 ≤ ρ) {a : n → ℝ}
    {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (l2BallUncertaintySet ρ) a b d z V ↔
      a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b := by
  have hmax := isGreatest_dotProduct_l2BallUncertaintySet hρ (Vᵀ *ᵥ a - d)
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  constructor
  · intro h
    obtain ⟨uStar, huStar, huEq⟩ := hmax.1
    dsimp only at huEq
    linarith [h uStar huStar]
  · intro hle u hu
    linarith [hmax.2 ⟨u, hu, rfl⟩]

variable [DecidableEq p]

/-- For negative radius `ρ < 0`, `ellipsoidUncertaintySet μ S ρ` is empty and affine robust
feasibility holds vacuously. -/
theorem isAffineConstraintFeasible_ellipsoidUncertaintySet_of_neg {μ : p → ℝ} {S : Matrix p p ℝ}
    {ρ : ℝ} (hρ : ρ < 0) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (ellipsoidUncertaintySet μ S ρ) a b d z V := by
  rw [ellipsoidUncertaintySet_eq_empty_of_neg hρ]
  exact isAffineConstraintFeasible_empty a b d z V

/-- Exact second-order cone counterpart over `ellipsoidUncertaintySet μ S ρ` for positive-definite
`S` and `0 ≤ ρ`. -/
theorem isAffineConstraintFeasible_ellipsoidUncertaintySet_iff {μ : p → ℝ} {S : Matrix p p ℝ}
    (hS : S.PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ}
    {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (ellipsoidUncertaintySet μ S ρ) a b d z V ↔
      a ⬝ᵥ z + (Vᵀ *ᵥ a - d) ⬝ᵥ μ +
        ρ * ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ (Vᵀ *ᵥ a - d))‖ ≤ b := by
  let w : p → ℝ := Vᵀ *ᵥ a - d
  have hsymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa using (CFC.sqrt_nonneg S).isHermitian.eq
  have hmax := isGreatest_dotProduct_l2BallUncertaintySet hρ (CFC.sqrt S *ᵥ w)
  have hshift : ∀ ξ : p → ℝ, w ⬝ᵥ (μ + CFC.sqrt S *ᵥ ξ) =
      w ⬝ᵥ μ + (CFC.sqrt S *ᵥ w) ⬝ᵥ ξ := fun ξ ↦ by
    rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm]
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  constructor
  · intro h
    obtain ⟨ξStar, hξStar, hξEq⟩ := hmax.1
    dsimp only at hξEq
    have huStar : μ + CFC.sqrt S *ᵥ ξStar ∈ ellipsoidUncertaintySet μ S ρ :=
      (mem_ellipsoidUncertaintySet_iff_exists_l2Ball hS).mpr ⟨ξStar, hξStar, rfl⟩
    have hfeas := h (μ + CFC.sqrt S *ᵥ ξStar) huStar
    rw [hshift ξStar, hξEq] at hfeas
    dsimp only [w] at hfeas
    linarith
  · intro hle u hu
    obtain ⟨ξ, hξ, rfl⟩ := (mem_ellipsoidUncertaintySet_iff_exists_l2Ball hS).mp hu
    have hξ_le := hmax.2 ⟨ξ, hξ, rfl⟩
    dsimp only at hξ_le
    rw [hshift ξ]
    linarith

end BallAndEllipsoidCounterparts

/-! ### Soft-thresholding clamping and ball--box infimal-convolution counterpart -/

section ClampingHelpers

private def clampScalar (t x : ℝ) : ℝ := max (-t) (min t x)

private lemma clampScalar_of_lt_neg {t x : ℝ} (ht : 0 ≤ t) (hx : x < -t) :
    clampScalar t x = -t := by
  rw [clampScalar, min_eq_right (by linarith), max_eq_left hx.le]

private lemma clampScalar_of_mem_Icc {t x : ℝ} (hx₁ : -t ≤ x) (hx₂ : x ≤ t) :
    clampScalar t x = x := by
  rw [clampScalar, min_eq_right hx₂, max_eq_right hx₁]

private lemma clampScalar_of_gt {t x : ℝ} (ht : 0 ≤ t) (hx : t < x) :
    clampScalar t x = t := by
  rw [clampScalar, min_eq_left hx.le, max_eq_right (by linarith)]

private lemma abs_clampScalar_eq_min {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |clampScalar t x| = min t |x| := by
  rcases lt_or_ge x (-t) with hx | hx
  · rw [clampScalar_of_lt_neg ht hx, abs_neg, abs_of_nonneg ht, abs_of_neg (by linarith),
      min_eq_left (by linarith)]
  · rcases le_or_gt x t with hxt | hxt
    · rw [clampScalar_of_mem_Icc hx hxt, min_eq_right (abs_le.mpr ⟨hx, hxt⟩)]
    · rw [clampScalar_of_gt ht hxt, abs_of_nonneg ht, abs_of_pos (by linarith), min_eq_left hxt.le]

private lemma abs_sub_clampScalar_eq_max {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |x - clampScalar t x| = max (|x| - t) 0 := by
  rcases lt_or_ge x (-t) with hx | hx
  · rw [clampScalar_of_lt_neg ht hx, sub_neg_eq_add, abs_of_neg (by linarith),
      abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_or_gt x t with hxt | hxt
    · rw [clampScalar_of_mem_Icc hx hxt, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨hx, hxt⟩))]
    · have hdiff : 0 < x - t := sub_pos.mpr hxt
      rw [clampScalar_of_gt ht hxt, abs_of_pos hdiff, abs_of_pos (by linarith),
        max_eq_left hdiff.le]

private lemma sub_clampScalar_mul_div {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (x - clampScalar t x) * (clampScalar t x / t) = |x - clampScalar t x| := by
  rcases lt_or_ge x (-t) with hx | hx
  · rw [clampScalar_of_lt_neg ht.le hx, sub_neg_eq_add, neg_div, div_self ht.ne',
      abs_of_neg (by linarith)]; ring
  · rcases le_or_gt x t with hxt | hxt
    · rw [clampScalar_of_mem_Icc hx hxt, sub_self, zero_mul, abs_zero]
    · rw [clampScalar_of_gt ht.le hxt, div_self ht.ne', mul_one, abs_of_pos (sub_pos.mpr hxt)]

end ClampingHelpers

section BallBoxPrimalDual

variable {p : Type*} [Fintype p]

private lemma dotProduct_le_ballBox_dual {ρ : ℝ} (hρ : 0 ≤ ρ) {u : p → ℝ}
    (hu : u ∈ ballBoxUncertaintySet ρ) (w y : p → ℝ) :
    w ⬝ᵥ u ≤ ρ * ‖WithLp.toLp 2 (w - y)‖ + ‖WithLp.toLp 1 y‖ := by
  obtain ⟨hu₂, hu_top⟩ := mem_ballBoxUncertaintySet_iff.mp hu
  have h1 : (w - y) ⬝ᵥ u ≤ ρ * ‖WithLp.toLp 2 (w - y)‖ :=
    (isGreatest_dotProduct_l2BallUncertaintySet hρ (w - y)).2 ⟨u, hu₂, rfl⟩
  have h2 : y ⬝ᵥ u ≤ ‖WithLp.toLp 1 y‖ := by
    calc y ⬝ᵥ u = u ⬝ᵥ y := dotProduct_comm y u
      _ ≤ ‖WithLp.toLp ⊤ u‖ * ‖WithLp.toLp 1 y‖ := dotProduct_le_norm_top_mul_norm_l1 u y
      _ ≤ 1 * ‖WithLp.toLp 1 y‖ := mul_le_mul_of_nonneg_right hu_top (norm_nonneg _)
      _ = ‖WithLp.toLp 1 y‖ := one_mul _
  have hsplit : w ⬝ᵥ u = (w - y) ⬝ᵥ u + y ⬝ᵥ u := by
    rw [sub_dotProduct, sub_add_cancel]
  linarith

private lemma exists_ballBox_primal_dual_eq_of_sqrt_card_le {ρ : ℝ} (w : p → ℝ)
    (hcard : ∀ S : Finset p, (∀ k, k ∈ S ↔ w k ≠ 0) → Real.sqrt (S.card : ℝ) ≤ ρ) :
    ∃ uStar ∈ ballBoxUncertaintySet ρ, ∃ yStar : p → ℝ,
      w ⬝ᵥ uStar = ρ * ‖WithLp.toLp 2 (w - yStar)‖ + ‖WithLp.toLp 1 yStar‖ := by
  classical
  let S : Finset p := Finset.univ.filter fun k ↦ w k ≠ 0
  let s : p → ℝ := fun k ↦ if 0 < w k then 1 else if w k < 0 then -1 else 0
  have hs_top : ‖WithLp.toLp ⊤ s‖ ≤ 1 := by
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    rcases lt_trichotomy (w k) 0 with hlt | heq | hgt
    · simp [s, not_lt.mpr hlt.le, hlt]
    · simp [s, heq]
    · simp [s, hgt]
  have hs_l2 : ‖WithLp.toLp 2 s‖ = Real.sqrt (S.card : ℝ) := by
    rw [PiLp.norm_eq_of_L2]
    congr 1
    have hsq : ∀ k : p, ‖s k‖ ^ 2 = if k ∈ S then (1 : ℝ) else 0 := fun k ↦ by
      rcases lt_trichotomy (w k) 0 with hlt | heq | hgt
      · simp [s, S, not_lt.mpr hlt.le, hlt, hlt.ne]
      · simp [s, S, heq]
      · simp [s, S, hgt, hgt.ne']
    simp only [hsq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hws : w ⬝ᵥ s = ‖WithLp.toLp 1 w‖ := by
    rw [dotProduct, PiLp.norm_eq_of_L1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (w k) 0 with hlt | heq | hgt
    · simp [s, not_lt.mpr hlt.le, hlt, Real.norm_eq_abs, abs_of_neg hlt]
    · simp [s, heq]
    · simp [s, hgt, Real.norm_eq_abs, abs_of_pos hgt]
  have hS_iff : ∀ k, k ∈ S ↔ w k ≠ 0 := fun k ↦ by simp [S]
  refine ⟨s, mem_ballBoxUncertaintySet_iff.mpr ⟨hs_l2.le.trans (hcard S hS_iff), hs_top⟩, w, ?_⟩
  simp [hws]

/-- Strong primal--dual infimal-convolution attainment for `ballBoxUncertaintySet ρ`: for `0 ≤ ρ`
and any sensitivity vector `w : p → ℝ`, there exist `uStar ∈ ballBoxUncertaintySet ρ` and
`yStar : p → ℝ` attaining zero duality gap
`w ⬝ᵥ uStar = ρ * ‖WithLp.toLp 2 (w - yStar)‖ + ‖WithLp.toLp 1 yStar‖`. -/
theorem exists_ballBox_primal_dual_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (w : p → ℝ) :
    ∃ uStar ∈ ballBoxUncertaintySet ρ, ∃ yStar : p → ℝ,
      w ⬝ᵥ uStar = ρ * ‖WithLp.toLp 2 (w - yStar)‖ + ‖WithLp.toLp 1 yStar‖ := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · refine ⟨0, ?_, 0, by simp⟩
    rw [mem_ballBoxUncertaintySet_iff]
    simp
  classical
  let S : Finset p := Finset.univ.filter fun k ↦ w k ≠ 0
  by_cases hcard : Real.sqrt (S.card : ℝ) ≤ ρ
  · refine exists_ballBox_primal_dual_eq_of_sqrt_card_le w fun S' hS' ↦ ?_
    have hEq : S' = S := by ext k; simp [S, hS' k]
    rwa [hEq]
  · push Not at hcard
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmpty
      rw [hEmpty, Finset.card_empty, Nat.cast_zero, Real.sqrt_zero] at hcard
      linarith
    let zVec : ℝ → p → ℝ := fun t k ↦ clampScalar t (w k)
    let φ : ℝ → ℝ := fun t ↦ ‖WithLp.toLp 2 (zVec t)‖ - ρ * t
    have hφ_cont : Continuous φ := by
      have hz_cont : Continuous zVec :=
        continuous_pi fun k ↦ continuous_neg.max (continuous_id.min continuous_const)
      exact (continuous_norm.comp ((PiLp.continuous_toLp 2 fun _ : p ↦ ℝ).comp hz_cont)).sub
        (continuous_const.mul continuous_id)
    let t₀ : ℝ := S.inf' hS_ne fun k ↦ |w k|
    have ht₀_pos : 0 < t₀ :=
      (Finset.lt_inf'_iff hS_ne).mpr fun k hk ↦ abs_pos.mpr (Finset.mem_filter.mp hk).2
    have hzt₀ : ‖WithLp.toLp 2 (zVec t₀)‖ = Real.sqrt (S.card : ℝ) * t₀ := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : (∑ k : p, ‖zVec t₀ k‖ ^ 2) = (S.card : ℝ) * t₀ ^ 2 := by
        have hterm : ∀ k : p, ‖zVec t₀ k‖ ^ 2 = if k ∈ S then t₀ ^ 2 else 0 := fun k ↦ by
          rw [Real.norm_eq_abs, abs_clampScalar_eq_min ht₀_pos.le (w k)]
          by_cases hk : k ∈ S
          · have ht₀_le : t₀ ≤ |w k| := Finset.inf'_le (fun j ↦ |w j|) hk
            simp only [hk, ↓reduceIte, min_eq_left ht₀_le]
          · have hw0 : w k = 0 := by
              simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hk
            simp only [hk, ↓reduceIte, hw0, abs_zero, min_eq_right ht₀_pos.le, sq, zero_mul]
        simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq ht₀_pos.le]
    have hφt₀ : 0 < φ t₀ := by
      dsimp only [φ]; rw [hzt₀]; nlinarith [sub_pos.mpr hcard]
    let T : ℝ := ‖WithLp.toLp 2 w‖ / ρ + t₀
    have ht₀T : t₀ ≤ T := by
      dsimp only [T]; linarith [div_nonneg (norm_nonneg (WithLp.toLp 2 w)) hρ_pos.le]
    have hzT_le : ‖WithLp.toLp 2 (zVec T)‖ ≤ ‖WithLp.toLp 2 w‖ := by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [sq_le_sq, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, abs_abs,
        abs_clampScalar_eq_min (ht₀_pos.le.trans ht₀T) (w k)]
      exact min_le_right T |w k|
    have hφT : φ T < 0 := by
      have hρT : ρ * T = ‖WithLp.toLp 2 w‖ + ρ * t₀ := by
        dsimp only [T]; rw [mul_add, mul_div_cancel₀ _ hρ_pos.ne']
      dsimp only [φ]; nlinarith
    obtain ⟨tStar, htStar_mem, hφ_zero⟩ :=
      intermediate_value_Icc' ht₀T hφ_cont.continuousOn ⟨hφT.le, hφt₀.le⟩
    have htStar_pos : 0 < tStar := ht₀_pos.trans_le htStar_mem.1
    have hnorm_zStar : ‖WithLp.toLp 2 (zVec tStar)‖ = ρ * tStar := sub_eq_zero.mp hφ_zero
    let uStar : p → ℝ := fun k ↦ zVec tStar k / tStar
    let yStar : p → ℝ := w - zVec tStar
    have huStar_eq : uStar = tStar⁻¹ • zVec tStar := funext fun k ↦ by simp [uStar, div_eq_inv_mul]
    have huStar_l2 : ‖WithLp.toLp 2 uStar‖ ≤ ρ := by
      rw [huStar_eq]
      change ‖tStar⁻¹ • WithLp.toLp 2 (zVec tStar)‖ ≤ ρ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htStar_pos), hnorm_zStar,
        mul_comm ρ tStar, inv_mul_cancel_left₀ htStar_pos.ne']
    have huStar_top : ‖WithLp.toLp ⊤ uStar‖ ≤ 1 := by
      rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      simp only [uStar, Real.norm_eq_abs, abs_div, abs_of_pos htStar_pos, zVec]
      rw [abs_clampScalar_eq_min htStar_pos.le (w k), div_le_one htStar_pos]
      exact min_le_left tStar |w k|
    have hsub_yStar : w - yStar = zVec tStar := sub_sub_cancel w (zVec tStar)
    have hpart1 : (w - yStar) ⬝ᵥ uStar = ρ * ‖WithLp.toLp 2 (w - yStar)‖ := by
      rw [hsub_yStar, huStar_eq, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_l2_sq,
        hnorm_zStar]
      field_simp [htStar_pos.ne']
    have hpart2 : yStar ⬝ᵥ uStar = ‖WithLp.toLp 1 yStar‖ := by
      rw [dotProduct, PiLp.norm_eq_of_L1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [yStar, uStar, zVec, Pi.sub_apply, Real.norm_eq_abs]
      exact sub_clampScalar_mul_div htStar_pos (w k)
    refine ⟨uStar, mem_ballBoxUncertaintySet_iff.mpr ⟨huStar_l2, huStar_top⟩, yStar, ?_⟩
    calc w ⬝ᵥ uStar
        = (w - yStar) ⬝ᵥ uStar + yStar ⬝ᵥ uStar := by rw [sub_dotProduct, sub_add_cancel]
      _ = ρ * ‖WithLp.toLp 2 (w - yStar)‖ + ‖WithLp.toLp 1 yStar‖ := by rw [hpart1, hpart2]

end BallBoxPrimalDual

section BallBoxCounterparts

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Weak infimal-convolution duality for `ballBoxUncertaintySet ρ`: for `0 ≤ ρ`, if `y : p → ℝ`
satisfies `a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b`, then `(z, V)`
is affinely robustly feasible over `ballBoxUncertaintySet ρ`. -/
theorem isAffineConstraintFeasible_ballBoxUncertaintySet_of_dual {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} {y : p → ℝ}
    (hy : a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b) :
    IsAffineConstraintFeasible (ballBoxUncertaintySet ρ) a b d z V := by
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  intro u hu
  linarith [dotProduct_le_ballBox_dual hρ hu (Vᵀ *ᵥ a - d) y]

/-- Exact infimal-convolution robust counterpart for `ballBoxUncertaintySet ρ` (`0 ≤ ρ`). -/
theorem isAffineConstraintFeasible_ballBoxUncertaintySet_iff {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (ballBoxUncertaintySet ρ) a b d z V ↔
      ∃ y : p → ℝ,
        a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b := by
  constructor
  · intro h
    obtain ⟨uStar, huStar, yStar, hEq⟩ := exists_ballBox_primal_dual_eq hρ (Vᵀ *ᵥ a - d)
    have hfeas := isAffineConstraintFeasible_iff_dotProduct_le.mp h uStar huStar
    exact ⟨yStar, by linarith⟩
  · rintro ⟨y, hy⟩
    exact isAffineConstraintFeasible_ballBoxUncertaintySet_of_dual hρ hy

/-- For any `0 ≤ ρ`, satisfying the pure-ball second-order cone counterpart
`a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b` implies affine robust feasibility over
`ballBoxUncertaintySet ρ`. -/
theorem isAffineConstraintFeasible_ballBoxUncertaintySet_of_l2Ball_rc {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ}
    (h : a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b) :
    IsAffineConstraintFeasible (ballBoxUncertaintySet ρ) a b d z V := by
  refine isAffineConstraintFeasible_ballBoxUncertaintySet_of_dual hρ (y := 0) ?_
  simpa using h

/-- When `0 ≤ ρ ≤ 1`, affine robust feasibility over `ballBoxUncertaintySet ρ` collapses to the
pure-ball counterpart `a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b`. -/
theorem isAffineConstraintFeasible_ballBoxUncertaintySet_iff_l2Ball_rc {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (ballBoxUncertaintySet ρ) a b d z V ↔
      a ⬝ᵥ z + ρ * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ b := by
  rw [ballBoxUncertaintySet_eq_l2BallUncertaintySet hρ₁,
    isAffineConstraintFeasible_l2BallUncertaintySet_iff hρ₀]

end BallBoxCounterparts

section BallBoxWitness

/-- Explicit `Fin 2` witness at radius `ρ = 5 / 4` showing that the pure-ball counterpart is
strictly conservative relative to the exact infimal-convolution counterpart over
`ballBoxUncertaintySet (5 / 4)`. -/
private theorem fin2_ballBox_strict_conservatism_witness :
    let z : Fin 1 → ℝ := 0
    let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ ↦ ![(1 : ℝ), 0]
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let d : Fin 2 → ℝ := 0
    let y : Fin 2 → ℝ := ![(1 : ℝ), 0]
    a ⬝ᵥ z + (5 / 4 : ℝ) * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ 1 ∧
      IsAffineConstraintFeasible (ballBoxUncertaintySet (5 / 4)) a 1 d z V ∧
      ¬ (a ⬝ᵥ z + (5 / 4 : ℝ) * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - d)‖ ≤ 1) := by
  dsimp only
  let V : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ ↦ ![(1 : ℝ), 0]
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let y : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hw : Vᵀ *ᵥ a - (0 : Fin 2 → ℝ) = y := by
    ext k; fin_cases k <;> simp [V, a, y, Matrix.mulVec, dotProduct]
  have hy_l1 : ‖WithLp.toLp 1 y‖ = 1 := by rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp [y]
  have hy_l2 : ‖WithLp.toLp 2 y‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [y]
  have hdual : a ⬝ᵥ (0 : Fin 1 → ℝ) +
      (5 / 4 : ℝ) * ‖WithLp.toLp 2 (Vᵀ *ᵥ a - 0 - y)‖ + ‖WithLp.toLp 1 y‖ ≤ 1 := by
    rw [hw, sub_self, dotProduct_zero, hy_l1]; simp
  refine ⟨hdual, isAffineConstraintFeasible_ballBoxUncertaintySet_of_dual (by norm_num) hdual, ?_⟩
  rw [hw, dotProduct_zero, hy_l2]; norm_num

end BallBoxWitness

/-! ### Exact robust counterpart for symmetric budget sets -/

section SymmetricBudgetCounterpart

variable {n p : Type*} [Fintype n] [Fintype p]

/-- Exact `(ℓ_∞, ℓ_1)` infimal-convolution robust counterpart over
`symmetricBudgetUncertaintySet ρ Γ` for `0 ≤ ρ` and `0 ≤ Γ`. -/
theorem isAffineConstraintFeasible_symmetricBudgetUncertaintySet_iff {ρ Γ : ℝ} (hρ : 0 ≤ ρ)
    (hΓ : 0 ≤ Γ) {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (symmetricBudgetUncertaintySet ρ Γ) a b d z V ↔
      ∃ y : p → ℝ,
        a ⬝ᵥ z + Γ * ‖WithLp.toLp ⊤ (Vᵀ *ᵥ a - d - y)‖ + ρ * ‖WithLp.toLp 1 y‖ ≤ b := by
  let w : p → ℝ := Vᵀ *ᵥ a - d
  rw [isAffineConstraintFeasible_iff_dotProduct_le]
  constructor
  · intro h
    rcases eq_or_lt_of_le hρ with rfl | hρ_pos
    · have h0_mem : (0 : p → ℝ) ∈ symmetricBudgetUncertaintySet 0 Γ := by
        rw [mem_symmetricBudgetUncertaintySet_iff]; simp [hΓ]
      exact ⟨w, by simpa [w] using h 0 h0_mem⟩
    · classical
      let Γ' : ℝ := Γ / ρ
      obtain ⟨δStar, hδStar_ext, πStar, qStar, hdual, hEq⟩ :=
        PaperLib.Optimization.exists_extremePoint_and_bertsimasSimDual_eq
          (div_nonneg hΓ hρ_pos.le) (fun k ↦ |w k|)
      obtain ⟨hπ_nonneg, hq_nonneg, hw_le⟩ :=
        PaperLib.Optimization.isBertsimasSimDualFeasible_iff.mp hdual
      obtain ⟨hδ_box, hδ_sum⟩ :=
        PaperLib.Optimization.mem_budgetPolytope_iff.mp (extremePoints_subset hδStar_ext)
      let uStar : p → ℝ := fun k ↦ if 0 ≤ w k then ρ * δStar k else -(ρ * δStar k)
      have huStar_abs : ∀ k : p, |uStar k| = ρ * δStar k := fun k ↦ by
        have hnonneg : 0 ≤ ρ * δStar k := mul_nonneg hρ_pos.le (hδ_box k).1
        by_cases hw_k : 0 ≤ w k <;> simp [uStar, hw_k, abs_of_nonneg hnonneg]
      have huStar_mem : uStar ∈ symmetricBudgetUncertaintySet ρ Γ := by
        rw [mem_symmetricBudgetUncertaintySet_iff]
        refine ⟨?_, ?_⟩
        · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hρ_pos.le]
          exact fun k ↦ by
            rw [Real.norm_eq_abs, huStar_abs k]
            exact mul_le_of_le_one_right hρ_pos.le (hδ_box k).2
        · rw [PiLp.norm_eq_of_L1]
          calc ∑ k : p, ‖uStar k‖
              = ∑ k : p, ρ * δStar k :=
                Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, huStar_abs k]
            _ = ρ * ∑ k : p, δStar k := (Finset.mul_sum _ _ _).symm
            _ ≤ ρ * Γ' := mul_le_mul_of_nonneg_left hδ_sum hρ_pos.le
            _ = Γ := mul_div_cancel₀ Γ hρ_pos.ne'
      have hdot_uStar : w ⬝ᵥ uStar = Γ * πStar + ρ * ∑ k : p, qStar k := by
        have hterm : ∀ k : p, w k * uStar k = ρ * (|w k| * δStar k) := fun k ↦ by
          by_cases hw_k : 0 ≤ w k
          · simp only [uStar, hw_k, ↓reduceIte, abs_of_nonneg hw_k]; ring
          · simp only [uStar, hw_k, ↓reduceIte, abs_of_nonpos (le_of_not_ge hw_k)]; ring
        calc w ⬝ᵥ uStar
            = ∑ k : p, ρ * (|w k| * δStar k) := Finset.sum_congr rfl fun k _ ↦ hterm k
          _ = ρ * ∑ k : p, |w k| * δStar k := (Finset.mul_sum _ _ _).symm
          _ = ρ * (Γ' * πStar + ∑ k : p, qStar k) := by rw [hEq]
          _ = Γ * πStar + ρ * ∑ k : p, qStar k := by
              dsimp only [Γ']; rw [mul_add, ← mul_assoc, mul_div_cancel₀ Γ hρ_pos.ne']
      let yStar : p → ℝ := fun k ↦ w k - clampScalar πStar (w k)
      have htop_le : ‖WithLp.toLp ⊤ (w - yStar)‖ ≤ πStar := by
        rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg hπ_nonneg]
        intro k
        simp only [yStar, Pi.sub_apply, sub_sub_cancel, Real.norm_eq_abs,
          abs_clampScalar_eq_min hπ_nonneg (w k)]
        exact min_le_left πStar |w k|
      have hl1_le : ‖WithLp.toLp 1 yStar‖ ≤ ∑ k : p, qStar k := by
        rw [PiLp.norm_eq_of_L1]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [yStar, Real.norm_eq_abs, abs_sub_clampScalar_eq_max hπ_nonneg (w k)]
        exact max_le_iff.mpr ⟨by linarith [hw_le k], hq_nonneg k⟩
      refine ⟨yStar, ?_⟩
      linarith [h uStar huStar_mem, mul_le_mul_of_nonneg_left htop_le hΓ,
        mul_le_mul_of_nonneg_left hl1_le hρ_pos.le]
  · rintro ⟨y, hy⟩ u hu
    obtain ⟨hu_top, hu_l1⟩ := mem_symmetricBudgetUncertaintySet_iff.mp hu
    have h1 : (w - y) ⬝ᵥ u ≤ Γ * ‖WithLp.toLp ⊤ (w - y)‖ := by
      calc (w - y) ⬝ᵥ u
          ≤ ‖WithLp.toLp ⊤ (w - y)‖ * ‖WithLp.toLp 1 u‖ :=
            dotProduct_le_norm_top_mul_norm_l1 (w - y) u
        _ ≤ ‖WithLp.toLp ⊤ (w - y)‖ * Γ := mul_le_mul_of_nonneg_left hu_l1 (norm_nonneg _)
        _ = Γ * ‖WithLp.toLp ⊤ (w - y)‖ := mul_comm _ _
    have h2 : y ⬝ᵥ u ≤ ρ * ‖WithLp.toLp 1 y‖ := by
      calc y ⬝ᵥ u = u ⬝ᵥ y := dotProduct_comm y u
        _ ≤ ‖WithLp.toLp ⊤ u‖ * ‖WithLp.toLp 1 y‖ := dotProduct_le_norm_top_mul_norm_l1 u y
        _ ≤ ρ * ‖WithLp.toLp 1 y‖ := mul_le_mul_of_nonneg_right hu_top (norm_nonneg _)
    have hsplit : w ⬝ᵥ u = (w - y) ⬝ᵥ u + y ⬝ᵥ u := by rw [sub_dotProduct w y u, sub_add_cancel]
    linarith

/-- Unit-box specialization (`ρ = 1`) of the symmetric budget robust counterpart (`0 ≤ Γ`). -/
theorem isAffineConstraintFeasible_unitSymmetricBudget_iff {Γ : ℝ} (hΓ : 0 ≤ Γ)
    {a : n → ℝ} {b : ℝ} {d : p → ℝ} {z : n → ℝ} {V : Matrix n p ℝ} :
    IsAffineConstraintFeasible (symmetricBudgetUncertaintySet 1 Γ) a b d z V ↔
      ∃ y : p → ℝ,
        a ⬝ᵥ z + Γ * ‖WithLp.toLp ⊤ (Vᵀ *ᵥ a - d - y)‖ + ‖WithLp.toLp 1 y‖ ≤ b := by
  simpa only [one_mul] using
    isAffineConstraintFeasible_symmetricBudgetUncertaintySet_iff zero_le_one hΓ (a := a) (b := b)
      (d := d) (z := z) (V := V)

end SymmetricBudgetCounterpart

end PaperLib.Optimization
