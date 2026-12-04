module

public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.LinearProgramming.StrongDuality

/-!
# Pareto-Optimal Benders Cuts, Zero-Support Strengthening, and Extreme-Point Attainment

Reusable optimization infrastructure over `ℝ` for Benders cut selection, polyhedral subproblem
attainment, and column-generation Lagrangian lower bounding:

1. **Linear-objective and extreme-point attainment on line-free half-space polyhedra**: equivalence
   between transposed standard-form LP dual feasibility/optimality and linear maximization over
   `Matrix.halfspacePolyhedron`, unconditional attainment under nonemptiness and boundedness above
   via `Matrix.farkas_affine` and strong LP duality, active-constraint purification to an extreme
   point on line-free polyhedra, and supremum/epigraph-infimum identities over extreme points.
2. **Magnanti–Wong (1981) Pareto-optimal Benders cuts and Cesàro core-point updates**: strict
   pointwise-and-strict dominance of cuts (`CutDominates`), Pareto-optimal cuts
   (`IsParetoOptimalCut`), algebraic relative-interior core points (`IsCorePoint`) with symmetric
   and finite uniform-barycenter constructors, the Magnanti–Wong core-point maximization theorem
   over full and tight affine cut families, and convex-hull-preserving Cesàro core-point averaging
   (`cesaroCoreUpdate`, `cesaroCoreSeq`).
3. **Zero-support (open–close) Benders cut strengthening**: invariance at a reference point off its
   active support (`zeroSupportEval_eq`), global cut tightening under nonnegative coefficients
   (`zeroSupportCut_le`, `zeroSupportCut_lt`), and strict `CutDominates` certification
   (`cutDominates_zeroSupport`).
4. **Desrosiers–Lübbecke column-generation pricing and Lagrangian lower bounds**: shifted block
   dual multipliers (`cgDualShift`), reduced-cost Lagrangian lower bounds
   (`cgLagrangianLowerBound`), dual feasibility of shifted multipliers, weak-duality master lower
   bounds, and zero-reduced-cost dual optimality (`cgPricingOptimality`).
5. **Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` and `Fin 1 → ℝ`**: a two-dimensional
   degenerate Benders subproblem on `[0, 1]^2` where the Magnanti–Wong cut strictly dominates an
   alternative optimal cut, a two-dimensional zero-support strengthening witness, and a
   line-containing polyhedron showing sharpness of line-freeness for extreme-point attainment.

## Main declarations

- **Polyhedral LP & extreme-point attainment**:
  `isDualFeasible_transpose_iff_mem_halfspacePolyhedron`,
  `isDualOptimal_transpose_iff_isMaxOn_halfspacePolyhedron`,
  `exists_isMaxOn_halfspacePolyhedron_of_bddAbove`,
  `exists_mem_extremePoints_halfspacePolyhedron_isMaxOn`,
  `exists_mem_extremePoints_halfspacePolyhedron_isMaxOn_of_bddAbove`,
  `sSup_halfspacePolyhedron_eq_sSup_extremePoints`,
  `sInf_epigraph_extremePoints_eq_sSup_halfspacePolyhedron`.
- **Pareto-optimal cuts & core points**: `CutDominates`, `cutDominates_def`, `cutDominates_iff`,
  `CutDominates.le`, `CutDominates.exists_lt`, `cutDominates_irrefl`, `CutDominates.asymm`,
  `CutDominates.trans`, `IsParetoOptimalCut`, `isParetoOptimalCut_def`, `isParetoOptimalCut_iff`,
  `IsParetoOptimalCut.mem`, `IsParetoOptimalCut.isBendersCut`,
  `IsParetoOptimalCut.not_cutDominates`, `IsCorePoint`, `isCorePoint_def`, `isCorePoint_iff`,
  `isCorePoint_of_sub_mem`, `isCorePoint_uniformBarycenter`, `lt_at_isCorePoint_of_cutDominates`,
  `isParetoOptimalCut_of_isCorePoint_max`, `isParetoOptimalCut_of_isCorePoint_tight_max`,
  `isParetoOptimalCut_dotProduct_of_isCorePoint_tight_max`.
- **Cesàro core-point updates**: `cesaroCoreUpdate`, `cesaroCoreUpdate_def`,
  `cesaroCoreUpdate_apply`, `cesaroCoreUpdate_zero`, `cesaroCoreUpdate_one`,
  `cesaroCoreUpdate_of_one_lt`, `cesaroCoreUpdate_mem_convexHull_of_mem`,
  `cesaroCoreUpdate_mem_convexHull`, `cesaroCoreSeq`, `cesaroCoreSeq_zero`, `cesaroCoreSeq_succ`,
  `cesaroCoreSeq_eq_barycenter`, `cesaroCoreSeq_mem_convexHull`.
- **Zero-support cut strengthening**: `zeroSupportEval_eq`, `zeroSupportCut_le`,
  `zeroSupportCut_lt`, `cutDominates_zeroSupport`.
- **Column-generation pricing & Lagrangian bounds**: `cgDualShift`, `cgDualShift_def`,
  `cgDualShift_apply`, `cgDualShift_le_penalty`, `cgDualShift_le_minReducedObj`,
  `cgLagrangianLowerBound`, `cgLagrangianLowerBound_def`, `cgLagrangianLowerBound_apply`,
  `cgLagrangianLowerBound_eq_min`, `cgLagrangianLowerBound_le_dualShift_obj`,
  `cgDualShift_dualFeasible`, `cgPricingOptimality`, `cgDualShift_le_primalObj`,
  `cgLagrangianLowerBound_le_primalObj`, `cgLagrangianLowerBound_le_sInf_primalObj`.
- **Non-vacuity & sharpness witnesses**:
  `exists_nontrivial_paretoOptimalCut_strictly_dominates`,
  `exists_nontrivial_zeroSupportCut_strict_improvement`,
  `exists_halfspacePolyhedron_not_lineFree_empty_extremePoints`.
-/

public section

open scoped Matrix

namespace Optimization

open PaperLib.Optimization (IsBendersCut)

/-! ### 1. Linear-objective and extreme-point attainment on line-free half-space polyhedra -/

section HalfspacePolyhedronAttainment

section DualBridge
variable {m n : Type*} [Fintype n]

/-- Dual feasibility for the transposed standard-form matrix `Aᵀ` with right-hand side `b` is
equivalent to membership in the half-space polyhedron `A.halfspacePolyhedron b`. -/
theorem isDualFeasible_transpose_iff_mem_halfspacePolyhedron
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    LinearProgramming.IsDualFeasible Aᵀ b x ↔ x ∈ A.halfspacePolyhedron b := by
  rw [LinearProgramming.isDualFeasible_iff, Matrix.transpose_transpose,
    Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]

/-- Dual optimality for `(Aᵀ, c, b)` is equivalent to membership in `A.halfspacePolyhedron b`
together with `IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x`. -/
theorem isDualOptimal_transpose_iff_isMaxOn_halfspacePolyhedron
    (A : Matrix m n ℝ) (b : m → ℝ) (c x : n → ℝ) :
    LinearProgramming.IsDualOptimal Aᵀ c b x ↔
      x ∈ A.halfspacePolyhedron b ∧ IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x := by
  rw [LinearProgramming.isDualOptimal_iff, isDualFeasible_transpose_iff_mem_halfspacePolyhedron,
    isMaxOn_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x' ↦ ?_
  rw [isDualFeasible_transpose_iff_mem_halfspacePolyhedron]

end DualBridge

variable {m n : Type*} [Finite m] [Fintype n]

/-- Every nonempty finite-dimensional half-space polyhedron `A.halfspacePolyhedron b` on which a
linear objective `c ⬝ᵥ ·` is bounded above attains its maximum on `A.halfspacePolyhedron b`. -/
theorem exists_isMaxOn_halfspacePolyhedron_of_bddAbove {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hNe : (A.halfspacePolyhedron b).Nonempty)
    (hBdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    ∃ x ∈ A.halfspacePolyhedron b, IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x := by
  let _ := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hNe; obtain ⟨δ, hδ⟩ := hBdd
  have hEx : ∃ x : n → ℝ, A *ᵥ x ≤ b := ⟨x₀, Matrix.mem_halfspacePolyhedron_iff.mp hx₀⟩
  obtain ⟨u, huNonneg, hAu, -⟩ := (A.farkas_affine hEx c δ).mp fun x hx ↦
    hδ ⟨x, Matrix.mem_halfspacePolyhedron_iff.mpr hx, rfl⟩
  have hPrimal : LinearProgramming.IsPrimalFeasible Aᵀ c u :=
    LinearProgramming.isPrimalFeasible_iff.mpr ⟨hAu, huNonneg⟩
  have hDual : LinearProgramming.IsDualFeasible Aᵀ b x₀ :=
    (isDualFeasible_transpose_iff_mem_halfspacePolyhedron A b x₀).mpr hx₀
  obtain ⟨_, xStar, -, hxOpt, -⟩ :=
    LinearProgramming.exists_isPrimalOptimal_and_isDualOptimal_of_feasible ⟨u, hPrimal⟩ ⟨x₀, hDual⟩
  obtain ⟨hxMem, hxMax⟩ :=
    (isDualOptimal_transpose_iff_isMaxOn_halfspacePolyhedron A b c xStar).mp hxOpt
  exact ⟨xStar, hxMem, hxMax⟩

/-- Active-constraint purification step: from a non-extreme maximizer `x` of `c ⬝ᵥ ·` on a
line-free half-space polyhedron `A.halfspacePolyhedron b`, construct a feasible maximizer `x'`
with `c ⬝ᵥ x' = c ⬝ᵥ x` and strictly more active constraints. -/
private lemma exists_step_strictSuperset_active_of_not_extreme
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} (hLineFree : ∀ d : n → ℝ, A *ᵥ d = 0 → d = 0)
    (hx : x ∈ A.halfspacePolyhedron b) (hMax : IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x)
    (hNotExt : x ∉ Set.extremePoints ℝ (A.halfspacePolyhedron b)) :
    ∃ x' ∈ A.halfspacePolyhedron b, c ⬝ᵥ x' = c ⬝ᵥ x ∧
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x' ∧
      ({i : m | (A *ᵥ x) i = b i} : Set m) ⊂ {i : m | (A *ᵥ x') i = b i} := by
  classical
  let _ := Fintype.ofFinite m
  have hNotKer : ¬ ∀ w : n → ℝ, (∀ i : m, (A *ᵥ x) i = b i → (A *ᵥ w) i = 0) → w = 0 :=
    fun hKer ↦ hNotExt (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mpr ⟨hx, hKer⟩)
  push Not at hNotKer; obtain ⟨w, hwAct, hwNe⟩ := hNotKer
  have hAwNe : A *ᵥ w ≠ 0 := fun hAw ↦ hwNe (hLineFree w hAw)
  have hExDir : ∃ d : n → ℝ, (∀ i : m, (A *ᵥ x) i = b i → (A *ᵥ d) i = 0) ∧
      0 ≤ c ⬝ᵥ d ∧ ∃ i : m, 0 < (A *ᵥ d) i := by
    by_cases hcw : c ⬝ᵥ w = 0
    · have hExRow : ∃ i : m, (A *ᵥ w) i ≠ 0 := by
        by_contra hAllZero; push Not at hAllZero; exact hAwNe (funext hAllZero)
      obtain ⟨i₀, hi₀⟩ := hExRow
      rcases lt_or_gt_of_ne hi₀ with hNeg | hPos
      · refine ⟨-w, fun i hi ↦ by rw [Matrix.mulVec_neg, Pi.neg_apply, hwAct i hi, neg_zero],
          by rw [dotProduct_neg, hcw, neg_zero], i₀, ?_⟩
        rw [Matrix.mulVec_neg, Pi.neg_apply]; linarith
      · exact ⟨w, hwAct, hcw.ge, i₀, hPos⟩
    · let d : n → ℝ := if 0 < c ⬝ᵥ w then w else -w
      have hdAct : ∀ i : m, (A *ᵥ x) i = b i → (A *ᵥ d) i = 0 := fun i hi ↦ by
        dsimp only [d]; split_ifs
        · exact hwAct i hi
        · rw [Matrix.mulVec_neg, Pi.neg_apply, hwAct i hi, neg_zero]
      have hcdPos : 0 < c ⬝ᵥ d := by
        dsimp only [d]; split_ifs with hPos
        · exact hPos
        · have hLt : c ⬝ᵥ w < 0 := lt_of_le_of_ne (not_lt.mp hPos) hcw
          rw [dotProduct_neg]; linarith
      refine ⟨d, hdAct, hcdPos.le, ?_⟩
      by_contra hNoPos; push Not at hNoPos
      have hFeasStep : x + d ∈ A.halfspacePolyhedron b := by
        rw [Matrix.mem_halfspacePolyhedron_iff] at hx ⊢
        intro i; rw [Matrix.mulVec_add, Pi.add_apply]; linarith [hx i, hNoPos i]
      have hLe : c ⬝ᵥ (x + d) ≤ c ⬝ᵥ x := isMaxOn_iff.mp hMax (x + d) hFeasStep
      rw [dotProduct_add] at hLe; linarith
  obtain ⟨d, hdAct, hcdNonneg, iPos, hiPos⟩ := hExDir
  let posRows : Finset m := Finset.univ.filter fun i : m ↦ 0 < (A *ᵥ d) i
  have hPosNe : posRows.Nonempty := ⟨iPos, Finset.mem_filter.mpr ⟨Finset.mem_univ iPos, hiPos⟩⟩
  obtain ⟨iStar, hiStarMem, hiStarMin⟩ :=
    Finset.exists_min_image posRows (fun i : m ↦ (b i - (A *ᵥ x) i) / (A *ᵥ d) i) hPosNe
  have hiStarPos : 0 < (A *ᵥ d) iStar := (Finset.mem_filter.mp hiStarMem).2
  have hxLe : A *ᵥ x ≤ b := Matrix.mem_halfspacePolyhedron_iff.mp hx
  have hiStarNotAct : (A *ᵥ x) iStar ≠ b iStar := fun hEq ↦ hiStarPos.ne' (hdAct iStar hEq)
  let tStar : ℝ := (b iStar - (A *ᵥ x) iStar) / (A *ᵥ d) iStar
  have htStarPos : 0 < tStar :=
    div_pos (sub_pos.mpr (lt_of_le_of_ne (hxLe iStar) hiStarNotAct)) hiStarPos
  let x' : n → ℝ := x + tStar • d
  have hx'Mem : x' ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff]; intro i
    have hVal : (A *ᵥ x') i = (A *ᵥ x) i + tStar * (A *ᵥ d) i := by
      simp [x', Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hVal]
    rcases le_or_gt ((A *ᵥ d) i) 0 with hNonpos | hPos
    · linarith [hxLe i, mul_nonpos_of_nonneg_of_nonpos htStarPos.le hNonpos]
    · have hiMem : i ∈ posRows := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPos⟩
      linarith [(le_div_iff₀ hPos).mp (hiStarMin i hiMem)]
  have hcx'Eq : c ⬝ᵥ x' = c ⬝ᵥ x := by
    refine le_antisymm (isMaxOn_iff.mp hMax x' hx'Mem) ?_
    have hExpand : c ⬝ᵥ x' = c ⬝ᵥ x + tStar * (c ⬝ᵥ d) := by
      simp [x', dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hExpand]; nlinarith [mul_nonneg htStarPos.le hcdNonneg]
  have hx'Max : IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x' :=
    isMaxOn_iff.mpr fun z hz ↦ (isMaxOn_iff.mp hMax z hz).trans_eq hcx'Eq.symm
  refine ⟨x', hx'Mem, hcx'Eq, hx'Max,
    Set.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun hEqSet ↦ ?_⟩⟩
  · change (A *ᵥ x) i = b i at hi; change (A *ᵥ x') i = b i
    have hVal : (A *ᵥ x') i = (A *ᵥ x) i + tStar * (A *ᵥ d) i := by
      simp [x', Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hVal, hi, hdAct i hi, mul_zero, add_zero]
  · have hiStarAct' : iStar ∈ ({i : m | (A *ᵥ x') i = b i} : Set m) := by
      change (A *ᵥ x') iStar = b iStar
      have hVal : (A *ᵥ x') iStar = (A *ᵥ x) iStar + tStar * (A *ᵥ d) iStar := by
        simp [x', Matrix.mulVec_add, Matrix.mulVec_smul]
      rw [hVal, div_mul_cancel₀ _ hiStarPos.ne']; ring
    rw [← hEqSet] at hiStarAct'; exact hiStarNotAct hiStarAct'

/-- On any line-free half-space polyhedron `A.halfspacePolyhedron b` (`A *ᵥ d = 0 → d = 0`), every
maximizer `x` of a linear objective `c ⬝ᵥ ·` can be purified to an extreme point `v` attaining the
same maximum value `c ⬝ᵥ v = c ⬝ᵥ x`. -/
theorem exists_mem_extremePoints_halfspacePolyhedron_isMaxOn
    {A : Matrix m n ℝ} {b : m → ℝ} {c x : n → ℝ} (hLineFree : ∀ d : n → ℝ, A *ᵥ d = 0 → d = 0)
    (hx : x ∈ A.halfspacePolyhedron b) (hMax : IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x) :
    ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      c ⬝ᵥ v = c ⬝ᵥ x ∧ IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) v := by
  classical
  let _ := Fintype.ofFinite m
  let actFin : (n → ℝ) → Finset m := fun z ↦ Finset.univ.filter fun i : m ↦ (A *ᵥ z) i = b i
  let slackCard : (n → ℝ) → ℕ := fun z ↦ Fintype.card m - (actFin z).card
  have hCardLtOfSSub : ∀ {z z' : n → ℝ},
      ({i : m | (A *ᵥ z) i = b i} : Set m) ⊂ {i : m | (A *ᵥ z') i = b i} →
      (actFin z).card < (actFin z').card := fun {z z'} hSSub ↦ by
    obtain ⟨hSub, hNe⟩ := Set.ssubset_iff_subset_ne.mp hSSub
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun hEq ↦ hNe ?_⟩)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSub (Finset.mem_filter.mp hi).2⟩
    · ext i; change (A *ᵥ z) i = b i ↔ (A *ᵥ z') i = b i
      have hMemIff : i ∈ actFin z ↔ i ∈ actFin z' := by rw [hEq]
      simpa [actFin] using hMemIff
  suffices ∀ k : ℕ, ∀ z : n → ℝ, slackCard z ≤ k → z ∈ A.halfspacePolyhedron b →
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) z →
      ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
        c ⬝ᵥ v = c ⬝ᵥ z ∧ IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) v from
    this (slackCard x) x le_rfl hx hMax
  intro k; induction k with
  | zero =>
    intro z hSlack hz hzMax
    by_cases hzExt : z ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)
    · exact ⟨z, hzExt, rfl, hzMax⟩
    · obtain ⟨z', -, -, -, hSSub⟩ :=
        exists_step_strictSuperset_active_of_not_extreme hLineFree hz hzMax hzExt
      have := hCardLtOfSSub hSSub
      have := Finset.card_le_univ (actFin z')
      have : Fintype.card m - (actFin z).card = 0 := Nat.eq_zero_of_le_zero hSlack
      omega
  | succ k ih =>
    intro z hSlack hz hzMax
    by_cases hzExt : z ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)
    · exact ⟨z, hzExt, rfl, hzMax⟩
    · obtain ⟨z', hz'Mem, hcz', hz'Max, hSSub⟩ :=
        exists_step_strictSuperset_active_of_not_extreme hLineFree hz hzMax hzExt
      have := hCardLtOfSSub hSSub; have := Finset.card_le_univ (actFin z')
      obtain ⟨v, hvExt, hcv, hvMax⟩ := ih z' (by dsimp only [slackCard] at hSlack ⊢; omega)
        hz'Mem hz'Max
      exact ⟨v, hvExt, hcv.trans hcz', hvMax⟩

/-- Every nonempty line-free half-space polyhedron on which `c ⬝ᵥ ·` is bounded above attains its
supremum at an extreme point. -/
theorem exists_mem_extremePoints_halfspacePolyhedron_isMaxOn_of_bddAbove
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} (hLineFree : ∀ d : n → ℝ, A *ᵥ d = 0 → d = 0)
    (hNe : (A.halfspacePolyhedron b).Nonempty)
    (hBdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) v ∧
      c ⬝ᵥ v = sSup ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) := by
  obtain ⟨x, hx, hMax⟩ := exists_isMaxOn_halfspacePolyhedron_of_bddAbove hNe hBdd
  obtain ⟨v, hvExt, -, hvMax⟩ :=
    exists_mem_extremePoints_halfspacePolyhedron_isMaxOn hLineFree hx hMax
  have hGreatest : IsGreatest ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) (c ⬝ᵥ v) :=
    ⟨⟨v, hvExt.1, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact isMaxOn_iff.mp hvMax z hz⟩
  exact ⟨v, hvExt, hvMax, hGreatest.csSup_eq.symm⟩

/-- On a nonempty line-free half-space polyhedron where `c ⬝ᵥ ·` is bounded above, the supremum of
`c ⬝ᵥ ·` over the polyhedron coincides with its supremum over the extreme points. -/
theorem sSup_halfspacePolyhedron_eq_sSup_extremePoints
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} (hLineFree : ∀ d : n → ℝ, A *ᵥ d = 0 → d = 0)
    (hNe : (A.halfspacePolyhedron b).Nonempty)
    (hBdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    sSup ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) =
      sSup ((c ⬝ᵥ ·) '' Set.extremePoints ℝ (A.halfspacePolyhedron b)) := by
  obtain ⟨v, hvExt, hvMax, hvSup⟩ :=
    exists_mem_extremePoints_halfspacePolyhedron_isMaxOn_of_bddAbove hLineFree hNe hBdd
  have hExtGreatest :
      IsGreatest ((c ⬝ᵥ ·) '' Set.extremePoints ℝ (A.halfspacePolyhedron b)) (c ⬝ᵥ v) :=
    ⟨⟨v, hvExt, rfl⟩, by rintro _ ⟨w, hwExt, rfl⟩; exact isMaxOn_iff.mp hvMax w hwExt.1⟩
  rw [← hvSup, hExtGreatest.csSup_eq]

/-- Epigraph master-cut reformulation on a nonempty line-free half-space polyhedron where `c ⬝ᵥ ·`
is bounded above: the least upper bound `η` dominating `c ⬝ᵥ v` across all extreme points `v`
equals the polyhedral supremum `sSup ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)`. -/
theorem sInf_epigraph_extremePoints_eq_sSup_halfspacePolyhedron
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} (hLineFree : ∀ d : n → ℝ, A *ᵥ d = 0 → d = 0)
    (hNe : (A.halfspacePolyhedron b).Nonempty)
    (hBdd : BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b)) :
    sInf {η : ℝ | ∀ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b), c ⬝ᵥ v ≤ η} =
      sSup ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) := by
  obtain ⟨vStar, hvExt, hvMax, hvSup⟩ :=
    exists_mem_extremePoints_halfspacePolyhedron_isMaxOn_of_bddAbove hLineFree hNe hBdd
  have hLeast : IsLeast {η : ℝ | ∀ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b), c ⬝ᵥ v ≤ η}
      (c ⬝ᵥ vStar) := ⟨fun v hv ↦ isMaxOn_iff.mp hvMax v hv.1, fun η hη ↦ hη vStar hvExt⟩
  rw [← hvSup, hLeast.csInf_eq]

end HalfspacePolyhedronAttainment

/-! ### 2. Magnanti–Wong Pareto-optimal Benders cuts and Cesàro core-point updates -/

section ParetoCutsAndCorePoints

section DominanceDefs
variable {X : Type*}

/-- On a master domain `P : Set X`, a cut `cut₂` *dominates* `cut₁` (`CutDominates P cut₁ cut₂`)
if `cut₁ x ≤ cut₂ x` for all `x ∈ P` and `cut₁ x < cut₂ x` for at least one `x ∈ P`. -/
@[expose]
def CutDominates (P : Set X) (cut₁ cut₂ : X → ℝ) : Prop :=
  (∀ x ∈ P, cut₁ x ≤ cut₂ x) ∧ ∃ x ∈ P, cut₁ x < cut₂ x

lemma cutDominates_def (P : Set X) (cut₁ cut₂ : X → ℝ) :
    CutDominates P cut₁ cut₂ = ((∀ x ∈ P, cut₁ x ≤ cut₂ x) ∧ ∃ x ∈ P, cut₁ x < cut₂ x) := rfl

lemma cutDominates_iff {P : Set X} {cut₁ cut₂ : X → ℝ} :
    CutDominates P cut₁ cut₂ ↔ (∀ x ∈ P, cut₁ x ≤ cut₂ x) ∧ ∃ x ∈ P, cut₁ x < cut₂ x := Iff.rfl

/-- Pointwise inequality extracted from `CutDominates P cut₁ cut₂`. -/
theorem CutDominates.le {P : Set X} {cut₁ cut₂ : X → ℝ}
    (h : CutDominates P cut₁ cut₂) {x : X} (hx : x ∈ P) : cut₁ x ≤ cut₂ x := h.1 x hx

/-- Strict pointwise separation witness extracted from `CutDominates P cut₁ cut₂`. -/
theorem CutDominates.exists_lt {P : Set X} {cut₁ cut₂ : X → ℝ}
    (h : CutDominates P cut₁ cut₂) : ∃ x ∈ P, cut₁ x < cut₂ x := h.2

/-- Cut dominance is irreflexive on any domain `P`. -/
theorem cutDominates_irrefl (P : Set X) (cut : X → ℝ) : ¬ CutDominates P cut cut := by
  rintro ⟨-, x, -, hlt⟩; exact lt_irrefl (cut x) hlt

/-- Cut dominance is asymmetric on any domain `P`. -/
theorem CutDominates.asymm {P : Set X} {cut₁ cut₂ : X → ℝ}
    (h : CutDominates P cut₁ cut₂) : ¬ CutDominates P cut₂ cut₁ := by
  rintro ⟨_, x, hx, hLt⟩; exact not_lt_of_ge (h.le hx) hLt

/-- Cut dominance is transitive on any domain `P`. -/
theorem CutDominates.trans {P : Set X} {cut₁ cut₂ cut₃ : X → ℝ}
    (h₁₂ : CutDominates P cut₁ cut₂) (h₂₃ : CutDominates P cut₂ cut₃) :
    CutDominates P cut₁ cut₃ := by
  obtain ⟨x, hx, hLt⟩ := h₁₂.exists_lt
  exact ⟨fun z hz ↦ (h₁₂.le hz).trans (h₂₃.le hz), x, hx, hLt.trans_le (h₂₃.le hx)⟩

/-- A cut `cut` is *Pareto-optimal* for recourse `v` on `P` within a candidate family
`F : Set (X → ℝ)` if `cut ∈ F`, `cut` is a valid Benders cut for `v` on `P`, and no valid Benders
cut `cut' ∈ F` dominates `cut` on `P`. -/
@[expose]
def IsParetoOptimalCut (P : Set X) (v : X → ℝ) (F : Set (X → ℝ)) (cut : X → ℝ) : Prop :=
  cut ∈ F ∧ IsBendersCut P v cut ∧ ¬ ∃ cut' ∈ F, IsBendersCut P v cut' ∧ CutDominates P cut cut'

lemma isParetoOptimalCut_def (P : Set X) (v : X → ℝ) (F : Set (X → ℝ)) (cut : X → ℝ) :
    IsParetoOptimalCut P v F cut = (cut ∈ F ∧ IsBendersCut P v cut ∧
      ¬ ∃ cut' ∈ F, IsBendersCut P v cut' ∧ CutDominates P cut cut') := rfl

lemma isParetoOptimalCut_iff {P : Set X} {v : X → ℝ} {F : Set (X → ℝ)}
    {cut : X → ℝ} : IsParetoOptimalCut P v F cut ↔ cut ∈ F ∧ IsBendersCut P v cut ∧
      ¬ ∃ cut' ∈ F, IsBendersCut P v cut' ∧ CutDominates P cut cut' := Iff.rfl

/-- Membership in the candidate family `F` for a Pareto-optimal cut. -/
theorem IsParetoOptimalCut.mem {P : Set X} {v : X → ℝ} {F : Set (X → ℝ)} {cut : X → ℝ}
    (h : IsParetoOptimalCut P v F cut) : cut ∈ F := h.1

/-- Benders cut validity for a Pareto-optimal cut. -/
theorem IsParetoOptimalCut.isBendersCut {P : Set X} {v : X → ℝ} {F : Set (X → ℝ)} {cut : X → ℝ}
    (h : IsParetoOptimalCut P v F cut) : IsBendersCut P v cut := h.2.1

/-- No valid Benders cut in `F` dominates a Pareto-optimal cut on `P`. -/
theorem IsParetoOptimalCut.not_cutDominates {P : Set X} {v : X → ℝ} {F : Set (X → ℝ)}
    {cut cut' : X → ℝ} (h : IsParetoOptimalCut P v F cut) (hMem : cut' ∈ F)
    (hValid : IsBendersCut P v cut') : ¬ CutDominates P cut cut' :=
  fun hDom ↦ h.2.2 ⟨cut', hMem, hValid, hDom⟩

end DominanceDefs

section MagnantiWong
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Algebraic relative-interior core point of `P : Set E` (Magnanti–Wong 1981): `x₀` belongs to
`convexHull ℝ P`, and for every `x ∈ P` distinct from `x₀`, the segment from `x` through `x₀`
extends into `convexHull ℝ P` via `x₀ = t • x + (1 - t) • y` with `y ∈ convexHull ℝ P` and
`t ∈ (0, 1)`. -/
@[expose]
def IsCorePoint (P : Set E) (x₀ : E) : Prop :=
  x₀ ∈ convexHull ℝ P ∧
    ∀ x ∈ P, x ≠ x₀ → ∃ y ∈ convexHull ℝ P, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x₀ = t • x + (1 - t) • y

lemma isCorePoint_def (P : Set E) (x₀ : E) :
    IsCorePoint P x₀ = (x₀ ∈ convexHull ℝ P ∧
      ∀ x ∈ P, x ≠ x₀ → ∃ y ∈ convexHull ℝ P, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x₀ = t • x + (1 - t) • y) :=
  rfl

lemma isCorePoint_iff {P : Set E} {x₀ : E} :
    IsCorePoint P x₀ ↔ x₀ ∈ convexHull ℝ P ∧
      ∀ x ∈ P, x ≠ x₀ → ∃ y ∈ convexHull ℝ P, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x₀ = t • x + (1 - t) • y :=
  Iff.rfl

/-- Any point `x₀ ∈ convexHull ℝ P` whose reflection `2 • x₀ - x` belongs to `convexHull ℝ P` for
all `x ∈ P` with `x ≠ x₀` is a core point of `P` (with midpoint weight `t = 1 / 2`). -/
theorem isCorePoint_of_sub_mem {P : Set E} {x₀ : E} (hx₀ : x₀ ∈ convexHull ℝ P)
    (hSymm : ∀ x ∈ P, x ≠ x₀ → (2 : ℝ) • x₀ - x ∈ convexHull ℝ P) : IsCorePoint P x₀ := by
  refine ⟨hx₀, fun x hx hne ↦ ⟨(2 : ℝ) • x₀ - x, hSymm x hx hne, 1 / 2, by norm_num, by norm_num,
    ?_⟩⟩
  calc x₀ = (1 / 2 : ℝ) • ((2 : ℝ) • x₀) := by rw [smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • (x + ((2 : ℝ) • x₀ - x)) := by rw [add_sub_cancel]
    _ = (1 / 2 : ℝ) • x + (1 - 1 / 2 : ℝ) • ((2 : ℝ) • x₀ - x) := by rw [smul_add]; norm_num

/-- For any nonempty finite subset `s : Finset E`, its uniform barycenter
`(s.card : ℝ)⁻¹ • ∑ z ∈ s, z` is an algebraic core point of `(s : Set E)`. -/
theorem isCorePoint_uniformBarycenter {s : Finset E} (hs : s.Nonempty) :
    IsCorePoint (s : Set E) ((s.card : ℝ)⁻¹ • ∑ z ∈ s, z) := by
  classical
  let x₀ : E := (s.card : ℝ)⁻¹ • ∑ z ∈ s, z
  have hCardPosR : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hx₀Mem : x₀ ∈ convexHull ℝ (s : Set E) := by
    rw [show x₀ = ∑ z ∈ s, (s.card : ℝ)⁻¹ • z from Finset.smul_sum]
    refine (convex_convexHull ℝ (s : Set E)).sum_mem (fun _ _ ↦ inv_nonneg.mpr hCardPosR.le) ?_
      (fun z hz ↦ subset_convexHull ℝ (s : Set E) (Finset.mem_coe.mpr hz))
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hCardPosR.ne']
  refine ⟨hx₀Mem, fun x hx hne ↦ ?_⟩
  have hxFin : x ∈ s := Finset.mem_coe.mp hx
  have hTwoLe : 2 ≤ s.card := by
    by_contra hLt; have hPos : 0 < s.card := hs.card_pos; have hOne : s.card = 1 := by omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hOne
    exact hne ((Finset.mem_singleton.mp hxFin).trans (by simp))
  let s' : Finset E := s.erase x
  have hs'Card : s'.card + 1 = s.card := Finset.card_erase_add_one hxFin
  have hs'Pos : 0 < s'.card := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hs'Card; omega
  have hs'PosR : (0 : ℝ) < s'.card := Nat.cast_pos.mpr hs'Pos
  let y : E := (s'.card : ℝ)⁻¹ • ∑ z ∈ s', z
  have hyMem : y ∈ convexHull ℝ (s : Set E) := by
    rw [show y = ∑ z ∈ s', (s'.card : ℝ)⁻¹ • z from Finset.smul_sum]
    refine (convex_convexHull ℝ (s : Set E)).sum_mem
      (fun _ _ ↦ inv_nonneg.mpr hs'PosR.le) ?_
      (fun z hz ↦ subset_convexHull ℝ (s : Set E)
        (Finset.mem_coe.mpr (Finset.mem_of_mem_erase hz)))
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs'PosR.ne']
  let t : ℝ := (s.card : ℝ)⁻¹
  have hOneSub : (1 - t) * (s'.card : ℝ)⁻¹ = (s.card : ℝ)⁻¹ := by
    have hCast : (s.card : ℝ) = (s'.card : ℝ) + 1 := by exact_mod_cast hs'Card.symm
    dsimp only [t]; field_simp [hCardPosR.ne', hs'PosR.ne']; linarith
  refine ⟨y, hyMem, t, inv_pos.mpr hCardPosR, inv_lt_one_of_one_lt₀ (by exact_mod_cast hTwoLe), ?_⟩
  calc
    x₀ = (s.card : ℝ)⁻¹ • (x + ∑ z ∈ s', z) := by
      dsimp only [x₀, s']
      rw [← Finset.add_sum_erase s (fun z ↦ z) hxFin]
    _ = t • x + (s.card : ℝ)⁻¹ • ∑ z ∈ s', z := by rw [smul_add]
    _ = t • x + (1 - t) • y := by dsimp only [y]; rw [smul_smul, hOneSub]

/-- Strict core-point separation for affine cuts: if `x₀` is a core point of `P`, `cut₁` and `cut₂`
are affine functionals on `E`, and `CutDominates P cut₁ cut₂`, then `cut₁ x₀ < cut₂ x₀`. -/
theorem lt_at_isCorePoint_of_cutDominates {P : Set E} {x₀ : E} {cut₁ cut₂ : E → ℝ}
    (hCore : IsCorePoint P x₀)
    (hAff₁ : ∃ (L₁ : E →ₗ[ℝ] ℝ) (a₁ : ℝ), ∀ x, cut₁ x = L₁ x + a₁)
    (hAff₂ : ∃ (L₂ : E →ₗ[ℝ] ℝ) (a₂ : ℝ), ∀ x, cut₂ x = L₂ x + a₂)
    (hDom : CutDominates P cut₁ cut₂) :
    cut₁ x₀ < cut₂ x₀ := by
  obtain ⟨L₁, a₁, hCut₁⟩ := hAff₁
  obtain ⟨L₂, a₂, hCut₂⟩ := hAff₂
  let g : E → ℝ := fun x ↦ (L₂ - L₁) x + (a₂ - a₁)
  have hgEq : ∀ x, g x = cut₂ x - cut₁ x := fun x ↦ by
    simp only [g, hCut₁ x, hCut₂ x, LinearMap.sub_apply]; ring
  have hgCombo : ∀ (u v : E) (a b : ℝ), a + b = 1 →
      g (a • u + b • v) = a * g u + b * g v := fun u v a b hab ↦ by
    have hb : b = 1 - a := by linarith
    subst hb
    simp only [g, map_add, map_smul, smul_eq_mul]; ring
  have hNonnegConv : convexHull ℝ P ⊆ {z : E | 0 ≤ g z} := by
    refine convexHull_min (fun x hx ↦ ?_) (fun u hu v hv a b ha hb hab ↦ ?_)
    · change 0 ≤ g x; rw [hgEq x]; exact sub_nonneg.mpr (hDom.le hx)
    · change 0 ≤ g (a • u + b • v); rw [hgCombo u v a b hab]
      exact add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv)
  obtain ⟨x₁, hx₁, hLt₁⟩ := hDom.exists_lt
  have hgPos₁ : 0 < g x₁ := by rw [hgEq x₁]; exact sub_pos.mpr hLt₁
  by_cases hEq : x₁ = x₀
  · rw [← sub_pos, ← hgEq x₀, ← hEq]; exact hgPos₁
  · obtain ⟨y, hyMem, t, htPos, htLtOne, hx₀Eq⟩ := hCore.2 x₁ hx₁ hEq
    have hgyNonneg : 0 ≤ g y := hNonnegConv hyMem
    have hgx₀Pos : 0 < g x₀ := by
      rw [hx₀Eq, hgCombo x₁ y t (1 - t) (add_sub_cancel t 1)]
      linarith [mul_pos htPos hgPos₁, mul_nonneg (sub_nonneg.mpr htLtOne.le) hgyNonneg]
    rw [← sub_pos, ← hgEq x₀]; exact hgx₀Pos

/-- **Magnanti–Wong Pareto-optimality from core-point maximization**: if `x₀` is a core point of
`P`, every cut in `F` is affine on `E`, and `cutStar ∈ F` is a valid Benders cut maximizing
`cut ↦ cut x₀` over all valid Benders cuts in `F`, then `cutStar` is Pareto-optimal in `F`. -/
theorem isParetoOptimalCut_of_isCorePoint_max {P : Set E} {v : E → ℝ} {F : Set (E → ℝ)}
    {x₀ : E} {cutStar : E → ℝ} (hCore : IsCorePoint P x₀)
    (hAff : ∀ cut ∈ F, ∃ (L : E →ₗ[ℝ] ℝ) (a : ℝ), ∀ x, cut x = L x + a)
    (hMem : cutStar ∈ F) (hValid : IsBendersCut P v cutStar)
    (hMax : ∀ cut ∈ F, IsBendersCut P v cut → cut x₀ ≤ cutStar x₀) :
    IsParetoOptimalCut P v F cutStar := by
  refine ⟨hMem, hValid, fun ⟨cut', hMem', hValid', hDom⟩ ↦ not_lt_of_ge (hMax cut' hMem' hValid')
    (lt_at_isCorePoint_of_cutDominates hCore (hAff cutStar hMem) (hAff cut' hMem') hDom)⟩

/-- **Magnanti–Wong Theorem (tight-subfamily core-point maximization)**: let `x₀` be a core point
of `P`, `xBar ∈ P`, and `F : Set (E → ℝ)` a family of affine cuts. If `cutStar ∈ F` is a valid
Benders cut for `v` on `P` that is tight at `xBar` (`cutStar xBar = v xBar`) and maximizes
`cut ↦ cut x₀` among valid cuts in `F` that are tight at `xBar`, then `cutStar` is Pareto-optimal
across the entire family `F`. -/
theorem isParetoOptimalCut_of_isCorePoint_tight_max {P : Set E} {v : E → ℝ} {F : Set (E → ℝ)}
    {x₀ xBar : E} {cutStar : E → ℝ} (hCore : IsCorePoint P x₀) (hxBar : xBar ∈ P)
    (hAff : ∀ cut ∈ F, ∃ (L : E →ₗ[ℝ] ℝ) (a : ℝ), ∀ x, cut x = L x + a)
    (hMem : cutStar ∈ F) (hValid : IsBendersCut P v cutStar) (hTight : cutStar xBar = v xBar)
    (hMax : ∀ cut ∈ F, IsBendersCut P v cut → cut xBar = v xBar → cut x₀ ≤ cutStar x₀) :
    IsParetoOptimalCut P v F cutStar := by
  refine ⟨hMem, hValid, fun ⟨cut', hMem', hValid', hDom⟩ ↦ ?_⟩
  have hTight' : cut' xBar = v xBar := le_antisymm (hValid' xBar hxBar) (hTight ▸ hDom.le hxBar)
  exact not_lt_of_ge (hMax cut' hMem' hValid' hTight')
    (lt_at_isCorePoint_of_cutDominates hCore (hAff cutStar hMem) (hAff cut' hMem') hDom)

/-- Dual-parameterized specialization of the Magnanti–Wong theorem for linear Benders subproblems
with affine right-hand side `x ↦ h + B x`: maximizing `(h + B x₀) ⬝ᵥ y + c₀` over dual multipliers
`y ∈ Y` that are tight at `xBar ∈ P` yields a Pareto-optimal Benders cut over the full dual family
`{(fun x ↦ (h + B x) ⬝ᵥ y + c₀) | y ∈ Y}`. -/
theorem isParetoOptimalCut_dotProduct_of_isCorePoint_tight_max
    {m : Type*} [Fintype m] {P : Set E} {v : E → ℝ} {Y : Set (m → ℝ)}
    (B : E →ₗ[ℝ] (m → ℝ)) (h : m → ℝ) (c₀ : ℝ) {x₀ xBar : E} {yStar : m → ℝ}
    (hCore : IsCorePoint P x₀) (hxBar : xBar ∈ P) (hyMem : yStar ∈ Y)
    (hValid : ∀ y ∈ Y, IsBendersCut P v (fun x ↦ (h + B x) ⬝ᵥ y + c₀))
    (hTight : (h + B xBar) ⬝ᵥ yStar + c₀ = v xBar)
    (hMax : ∀ y ∈ Y, (h + B xBar) ⬝ᵥ y + c₀ = v xBar →
      (h + B x₀) ⬝ᵥ y + c₀ ≤ (h + B x₀) ⬝ᵥ yStar + c₀) :
    IsParetoOptimalCut P v ((fun y x ↦ (h + B x) ⬝ᵥ y + c₀) '' Y)
      (fun x ↦ (h + B x) ⬝ᵥ yStar + c₀) := by
  refine isParetoOptimalCut_of_isCorePoint_tight_max hCore hxBar ?_
    ⟨yStar, hyMem, rfl⟩ (hValid yStar hyMem) hTight ?_
  · rintro _ ⟨y, -, rfl⟩
    let L : E →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ B x ⬝ᵥ y
        map_add' := fun x₁ x₂ ↦ by rw [map_add, add_dotProduct]
        map_smul' := fun r x ↦ by simp [smul_dotProduct] }
    refine ⟨L, h ⬝ᵥ y + c₀, fun x ↦ ?_⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, add_dotProduct]; ring
  · rintro _ ⟨y, hy, rfl⟩ _ hTightY; exact hMax y hy hTightY

end MagnantiWong

section CesaroCoreUpdate
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Iterative Cesàro core-point update (Papadakos / Magnanti–Wong running average): initializes at
`xBar` for `i ≤ 1` and updates via `(((i : ℝ) - 1) / i) • xHat + (1 / i) • xBar` for `i > 1`. -/
@[expose]
noncomputable def cesaroCoreUpdate (i : ℕ) (xHat xBar : E) : E :=
  if i ≤ 1 then xBar else (((i : ℝ) - 1) / (i : ℝ)) • xHat + (1 / (i : ℝ)) • xBar

lemma cesaroCoreUpdate_def (i : ℕ) (xHat xBar : E) :
    cesaroCoreUpdate i xHat xBar =
      if i ≤ 1 then xBar else (((i : ℝ) - 1) / (i : ℝ)) • xHat + (1 / (i : ℝ)) • xBar := rfl

@[simp, grind =] lemma cesaroCoreUpdate_apply (i : ℕ) (xHat xBar : E) :
    cesaroCoreUpdate i xHat xBar =
      if i ≤ 1 then xBar else (((i : ℝ) - 1) / (i : ℝ)) • xHat + (1 / (i : ℝ)) • xBar := rfl

/-- At step `0`, `cesaroCoreUpdate` initializes to `xBar`. -/
theorem cesaroCoreUpdate_zero (xHat xBar : E) : cesaroCoreUpdate 0 xHat xBar = xBar := by
  simp [cesaroCoreUpdate_apply]

/-- At step `1`, `cesaroCoreUpdate` initializes to `xBar`. -/
theorem cesaroCoreUpdate_one (xHat xBar : E) : cesaroCoreUpdate 1 xHat xBar = xBar := by
  simp [cesaroCoreUpdate_apply]

/-- For `1 < i`, `cesaroCoreUpdate i xHat xBar` equals `(i : ℝ)⁻¹ • (((i : ℝ) - 1) • xHat + xBar)`.
-/
theorem cesaroCoreUpdate_of_one_lt {i : ℕ} (hi : 1 < i) (xHat xBar : E) :
    cesaroCoreUpdate i xHat xBar = (i : ℝ)⁻¹ • (((i : ℝ) - 1) • xHat + xBar) := by
  have hNotLe : ¬ (i ≤ 1) := not_le.mpr hi
  simp only [cesaroCoreUpdate_apply, hNotLe, ↓reduceIte, smul_add, smul_smul, div_eq_inv_mul,
    mul_one]

/-- `cesaroCoreUpdate` preserves membership in `convexHull ℝ P` whenever `xHat ∈ convexHull ℝ P`
and `xBar ∈ convexHull ℝ P`. -/
theorem cesaroCoreUpdate_mem_convexHull_of_mem {P : Set E} (i : ℕ) {xHat xBar : E}
    (hxHat : xHat ∈ convexHull ℝ P) (hxBar : xBar ∈ convexHull ℝ P) :
    cesaroCoreUpdate i xHat xBar ∈ convexHull ℝ P := by
  rw [cesaroCoreUpdate_apply]
  split_ifs with hLe
  · exact hxBar
  · have hiPos : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hSubNonneg : 0 ≤ (i : ℝ) - 1 := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
      linarith
    exact (convex_convexHull ℝ P) hxHat hxBar
      (div_nonneg hSubNonneg hiPos.le) (div_nonneg zero_le_one hiPos.le)
      (by field_simp [hiPos.ne']; ring)

/-- `cesaroCoreUpdate` preserves `convexHull ℝ P` whenever `xHat ∈ convexHull ℝ P` and
`xBar ∈ P`. -/
theorem cesaroCoreUpdate_mem_convexHull {P : Set E} (i : ℕ) {xHat xBar : E}
    (hxHat : xHat ∈ convexHull ℝ P) (hxBar : xBar ∈ P) :
    cesaroCoreUpdate i xHat xBar ∈ convexHull ℝ P :=
  cesaroCoreUpdate_mem_convexHull_of_mem i hxHat (subset_convexHull ℝ P hxBar)

/-- Iterated Cesàro core-point sequence generated from an iterate stream `xSeq : ℕ → E`, starting
at `0` for `n = 0` and applying `cesaroCoreUpdate (n + 1)` at step `n + 1`. -/
@[expose]
noncomputable def cesaroCoreSeq (xSeq : ℕ → E) : ℕ → E
  | 0 => 0
  | n + 1 => cesaroCoreUpdate (n + 1) (cesaroCoreSeq xSeq n) (xSeq n)

@[simp, grind =] lemma cesaroCoreSeq_zero (xSeq : ℕ → E) : cesaroCoreSeq xSeq 0 = 0 := rfl

@[simp, grind =] lemma cesaroCoreSeq_succ (xSeq : ℕ → E) (n : ℕ) :
    cesaroCoreSeq xSeq (n + 1) = cesaroCoreUpdate (n + 1) (cesaroCoreSeq xSeq n) (xSeq n) := rfl

/-- Telescoping barycenter identity: for every `n ≥ 1`, iterating `cesaroCoreUpdate` from `1` to
`n` produces the exact uniform Cesàro average `(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, xSeq k`. -/
theorem cesaroCoreSeq_eq_barycenter (xSeq : ℕ → E) {n : ℕ} (hn : 1 ≤ n) :
    cesaroCoreSeq xSeq n = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, xSeq k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction m with
  | zero => simp [cesaroCoreUpdate_apply]
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hm1Ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cesaroCoreSeq_succ, ih hm1, cesaroCoreUpdate_of_one_lt (by omega), smul_smul]
    have hSub : (((m + 2 : ℕ) : ℝ) - 1) * ((m + 1 : ℕ) : ℝ)⁻¹ = 1 := by
      have hCast : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hCast, mul_inv_cancel₀ hm1Ne]
    rw [hSub, one_smul, ← Finset.sum_range_succ]

/-- For every `n ≥ 1`, if the first `n` iterates `xSeq 0, ..., xSeq (n - 1)` lie in `P`, then
`cesaroCoreSeq xSeq n` belongs to `convexHull ℝ P`. -/
theorem cesaroCoreSeq_mem_convexHull {P : Set E} {xSeq : ℕ → E} {n : ℕ}
    (hn : 1 ≤ n) (hMem : ∀ k < n, xSeq k ∈ P) :
    cesaroCoreSeq xSeq n ∈ convexHull ℝ P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction m with
  | zero =>
    rw [cesaroCoreSeq_succ, cesaroCoreUpdate_one]
    exact subset_convexHull ℝ P (hMem 0 Nat.zero_lt_one)
  | succ m ih =>
    rw [cesaroCoreSeq_succ]
    exact cesaroCoreUpdate_mem_convexHull (m + 2)
      (ih (Nat.succ_le_succ (Nat.zero_le m)) fun k hk ↦ hMem k (Nat.lt_succ_of_lt hk))
      (hMem (m + 1) (Nat.lt_succ_self (m + 1)))

end CesaroCoreUpdate

end ParetoCutsAndCorePoints

/-! ### 3. Zero-support (open–close) Benders cut strengthening -/

section ZeroSupportStrengthening
variable {m : Type*} [Fintype m]

/-- Zero-support (open–close) evaluation invariance: modifying a dual multiplier from `yStar` to
`y'` only outside an open support `S : Set m` where `bBar` vanishes preserves `bBar ⬝ᵥ y + c₀`. -/
theorem zeroSupportEval_eq {S : Set m} {bBar yStar y' : m → ℝ} (c₀ : ℝ)
    (hOn : ∀ i ∈ S, y' i = yStar i) (hOff : ∀ i ∉ S, bBar i = 0) :
    bBar ⬝ᵥ y' + c₀ = bBar ⬝ᵥ yStar + c₀ := by
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · rw [hOn i hi]
  · rw [hOff i hi, zero_mul, zero_mul]

/-- Zero-support (open–close) cut tightening: if `y'` agrees with `yStar` on `S`, satisfies
`yStar i ≤ y' i` outside `S`, and `bVec` is coordinatewise nonnegative, then
`bVec ⬝ᵥ yStar + c₀ ≤ bVec ⬝ᵥ y' + c₀`. -/
theorem zeroSupportCut_le {S : Set m} {bVec yStar y' : m → ℝ} (c₀ : ℝ)
    (hOn : ∀ i ∈ S, y' i = yStar i) (hOff : ∀ i ∉ S, yStar i ≤ y' i)
    (hNonneg : ∀ i, 0 ≤ bVec i) : bVec ⬝ᵥ yStar + c₀ ≤ bVec ⬝ᵥ y' + c₀ := by
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  by_cases hi : i ∈ S
  · rw [hOn i hi]
  · exact mul_le_mul_of_nonneg_left (hOff i hi) (hNonneg i)

/-- Strict zero-support cut tightening at any point where some inactive coordinate `i ∉ S` has
`0 < bVec i` and `yStar i < y' i`. -/
theorem zeroSupportCut_lt {S : Set m} {bVec yStar y' : m → ℝ} (c₀ : ℝ)
    (hOn : ∀ i ∈ S, y' i = yStar i) (hOff : ∀ i ∉ S, yStar i ≤ y' i)
    (hNonneg : ∀ i, 0 ≤ bVec i) (hStrict : ∃ i ∉ S, 0 < bVec i ∧ yStar i < y' i) :
    bVec ⬝ᵥ yStar + c₀ < bVec ⬝ᵥ y' + c₀ := by
  obtain ⟨i₀, hi₀NotMem, hbPos, hyLt⟩ := hStrict
  refine add_lt_add_of_lt_of_le
    (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hyLt hbPos⟩)
    le_rfl
  by_cases hi : i ∈ S
  · rw [hOn i hi]
  · exact mul_le_mul_of_nonneg_left (hOff i hi) (hNonneg i)

/-- Across any master domain `P : Set X` where `b x` is coordinatewise nonnegative, raising dual
multipliers outside `S` yields `CutDominates P` whenever some `x ∈ P` activates an improved
coordinate `i ∉ S`. -/
theorem cutDominates_zeroSupport {X : Type*} {P : Set X} {S : Set m} {b : X → m → ℝ} (c₀ : ℝ)
    {yStar y' : m → ℝ} (hOn : ∀ i ∈ S, y' i = yStar i) (hOff : ∀ i ∉ S, yStar i ≤ y' i)
    (hNonneg : ∀ x ∈ P, ∀ i, 0 ≤ b x i)
    (hStrict : ∃ x ∈ P, ∃ i ∉ S, 0 < b x i ∧ yStar i < y' i) :
    CutDominates P (fun x ↦ b x ⬝ᵥ yStar + c₀) (fun x ↦ b x ⬝ᵥ y' + c₀) := by
  obtain ⟨x₁, hx₁, hEx⟩ := hStrict
  exact ⟨fun x hx ↦ zeroSupportCut_le c₀ hOn hOff (hNonneg x hx),
    x₁, hx₁, zeroSupportCut_lt c₀ hOn hOff (hNonneg x₁ hx₁) hEx⟩

end ZeroSupportStrengthening

/-! ### 4. Desrosiers–Lübbecke column-generation pricing and Lagrangian lower bounds -/

section ColumnGenerationLagrangian

section DualShiftDefs
variable {R : Type*}

/-- Shifted block dual multiplier `r ↦ min (f r) (minReducedObj r)` capping each block pricing
minimum by its unserved-demand penalty `f r`. -/
@[expose]
def cgDualShift (f minReducedObj : R → ℝ) (r : R) : ℝ := min (f r) (minReducedObj r)

lemma cgDualShift_def (f minReducedObj : R → ℝ) (r : R) :
    cgDualShift f minReducedObj r = min (f r) (minReducedObj r) := rfl

@[simp, grind =] lemma cgDualShift_apply (f minReducedObj : R → ℝ) (r : R) :
    cgDualShift f minReducedObj r = min (f r) (minReducedObj r) := rfl

/-- `cgDualShift f minReducedObj r` never exceeds the unserved penalty `f r`. -/
theorem cgDualShift_le_penalty (f minReducedObj : R → ℝ) (r : R) :
    cgDualShift f minReducedObj r ≤ f r := min_le_left (f r) (minReducedObj r)

/-- `cgDualShift f minReducedObj r` never exceeds the block pricing minimum `minReducedObj r`. -/
theorem cgDualShift_le_minReducedObj (f minReducedObj : R → ℝ) (r : R) :
    cgDualShift f minReducedObj r ≤ minReducedObj r := min_le_right (f r) (minReducedObj r)

end DualShiftDefs

section DualShiftFeasible
variable {m R : Type*} [Fintype m]

/-- Dual feasibility of `(lam, cgDualShift f minReducedObj)` across an arbitrary column pool
`PCol : R → Type*` whenever `minReducedObj r` lower-bounds the modified column costs in block `r`.
-/
theorem cgDualShift_dualFeasible {PCol : R → Type*} {cost : ∀ r, PCol r → ℝ}
    {usage : ∀ r, PCol r → m → ℝ} {lam : m → ℝ} {f minReducedObj : R → ℝ}
    (hPrice : ∀ r (p : PCol r), minReducedObj r ≤ cost r p - ∑ a : m, usage r p a * lam a) :
    (∀ r (p : PCol r),
        (∑ a : m, usage r p a * lam a) + cgDualShift f minReducedObj r ≤ cost r p) ∧
      ∀ r, cgDualShift f minReducedObj r ≤ f r :=
  ⟨fun r p ↦ by linarith [cgDualShift_le_minReducedObj f minReducedObj r, hPrice r p],
    cgDualShift_le_penalty f minReducedObj⟩

end DualShiftFeasible

variable {m R : Type*} [Fintype m] [Fintype R]

/-- Desrosiers–Lübbecke column-generation Lagrangian lower bound
`(cap ⬝ᵥ lam + ∑ r, g r * mu r) + ∑ r, g r * min 0 (minReducedObj r - mu r)`. -/
@[expose]
def cgLagrangianLowerBound (cap lam : m → ℝ) (g mu minReducedObj : R → ℝ) : ℝ :=
  (cap ⬝ᵥ lam + ∑ r : R, g r * mu r) + ∑ r : R, g r * min 0 (minReducedObj r - mu r)

lemma cgLagrangianLowerBound_def (cap lam : m → ℝ) (g mu minReducedObj : R → ℝ) :
    cgLagrangianLowerBound cap lam g mu minReducedObj =
      (cap ⬝ᵥ lam + ∑ r : R, g r * mu r) + ∑ r : R, g r * min 0 (minReducedObj r - mu r) := rfl

@[simp, grind =] lemma cgLagrangianLowerBound_apply (cap lam : m → ℝ)
    (g mu minReducedObj : R → ℝ) : cgLagrangianLowerBound cap lam g mu minReducedObj =
      (cap ⬝ᵥ lam + ∑ r : R, g r * mu r) + ∑ r : R, g r * min 0 (minReducedObj r - mu r) := rfl

/-- Exact simplification `cgLagrangianLowerBound cap lam g mu minReducedObj =
cap ⬝ᵥ lam + ∑ r, g r * min (mu r) (minReducedObj r)`. -/
theorem cgLagrangianLowerBound_eq_min (cap lam : m → ℝ) (g mu minReducedObj : R → ℝ) :
    cgLagrangianLowerBound cap lam g mu minReducedObj =
      cap ⬝ᵥ lam + ∑ r : R, g r * min (mu r) (minReducedObj r) := by
  rw [cgLagrangianLowerBound_apply, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [← mul_add]; congr 1
  rcases le_total 0 (minReducedObj r - mu r) with hNonneg | hNonpos
  · rw [min_eq_left hNonneg, add_zero, min_eq_left (sub_nonneg.mp hNonneg)]
  · rw [min_eq_right hNonpos, min_eq_right (sub_nonpos.mp hNonpos)]; ring

/-- Whenever demands `g` are nonnegative and `mu ≤ f`, the additive reduced-cost Lagrangian bound
is at most the dual-shift objective `cap ⬝ᵥ lam + ∑ r, g r * cgDualShift f minReducedObj r`. -/
theorem cgLagrangianLowerBound_le_dualShift_obj {cap lam : m → ℝ} {g f mu minReducedObj : R → ℝ}
    (hg : ∀ r, 0 ≤ g r) (hmu : ∀ r, mu r ≤ f r) :
    cgLagrangianLowerBound cap lam g mu minReducedObj ≤
      cap ⬝ᵥ lam + ∑ r : R, g r * cgDualShift f minReducedObj r := by
  rw [cgLagrangianLowerBound_eq_min]
  refine add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ ?_); rw [cgDualShift_apply]
  exact mul_le_mul_of_nonneg_left (min_le_min_right (minReducedObj r) (hmu r)) (hg r)

/-- Column-generation pricing optimality: when every block has nonnegative minimum reduced cost
`0 ≤ minReducedObj r - mu r` and `mu r ≤ f r`, `(lam, mu)` is dual feasible for the entire column
pool and `cgLagrangianLowerBound` equals the exact dual objective `cap ⬝ᵥ lam + ∑ r, g r * mu r`. -/
theorem cgPricingOptimality {PCol : R → Type*} {cost : ∀ r, PCol r → ℝ}
    {usage : ∀ r, PCol r → m → ℝ} {cap lam : m → ℝ} {g f mu minReducedObj : R → ℝ}
    (hPrice : ∀ r (p : PCol r), minReducedObj r ≤ cost r p - ∑ a : m, usage r p a * lam a)
    (hRedNonneg : ∀ r, 0 ≤ minReducedObj r - mu r) (hmu : ∀ r, mu r ≤ f r) :
    (∀ r (p : PCol r), (∑ a : m, usage r p a * lam a) + mu r ≤ cost r p) ∧ (∀ r, mu r ≤ f r) ∧
      cgLagrangianLowerBound cap lam g mu minReducedObj = cap ⬝ᵥ lam + ∑ r : R, g r * mu r := by
  refine ⟨fun r p ↦ by linarith [hPrice r p, hRedNonneg r], hmu, ?_⟩
  rw [cgLagrangianLowerBound_apply, show ∑ r : R, g r * min 0 (minReducedObj r - mu r) = 0 from
    Finset.sum_eq_zero fun r _ ↦ by rw [min_eq_left (hRedNonneg r), mul_zero], add_zero]

/-- Master weak-duality bound for `(lam, cgDualShift f minReducedObj)` against any primal feasible
column-and-slack solution `(z, u)` of a capacity-constrained column-generation master LP
(`∑ r, ∑ p, usage r p a * z r p ≤ cap a` with `lam ≤ 0`, and `(∑ p, z r p) + u r = g r`). -/
theorem cgDualShift_le_primalObj {PCol : R → Type*} [∀ r, Fintype (PCol r)]
    {cost : ∀ r, PCol r → ℝ} {usage : ∀ r, PCol r → m → ℝ}
    {cap lam : m → ℝ} {g f minReducedObj : R → ℝ} {z : ∀ r, PCol r → ℝ} {u : R → ℝ}
    (hPrice : ∀ r (p : PCol r), minReducedObj r ≤ cost r p - ∑ a : m, usage r p a * lam a)
    (hLam : ∀ a, lam a ≤ 0) (hz : ∀ r p, 0 ≤ z r p) (hu : ∀ r, 0 ≤ u r)
    (hCap : ∀ a, (∑ r : R, ∑ p : PCol r, usage r p a * z r p) ≤ cap a)
    (hDem : ∀ r, (∑ p : PCol r, z r p) + u r = g r) :
    cap ⬝ᵥ lam + ∑ r : R, g r * cgDualShift f minReducedObj r ≤
      (∑ r : R, ∑ p : PCol r, cost r p * z r p) + ∑ r : R, f r * u r := by
  obtain ⟨hColDual, hSlackDual⟩ := cgDualShift_dualFeasible (f := f) hPrice
  have hCapTerm : cap ⬝ᵥ lam ≤ ∑ a : m, (∑ r : R, ∑ p : PCol r, usage r p a * z r p) * lam a :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonpos_right (hCap a) (hLam a)
  have hSwap : (∑ a : m, (∑ r : R, ∑ p : PCol r, usage r p a * z r p) * lam a) =
      ∑ r : R, ∑ p : PCol r, (∑ a : m, usage r p a * lam a) * z r p := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hDemTerm : (∑ r : R, g r * cgDualShift f minReducedObj r) =
      (∑ r : R, ∑ p : PCol r, cgDualShift f minReducedObj r * z r p) +
        ∑ r : R, cgDualShift f minReducedObj r * u r := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hDem r, ← Finset.mul_sum]; ring
  have hColBound : (∑ r : R, ∑ p : PCol r,
        ((∑ a : m, usage r p a * lam a) + cgDualShift f minReducedObj r) * z r p) ≤
      ∑ r : R, ∑ p : PCol r, cost r p * z r p :=
    Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_right (hColDual r p) (hz r p)
  have hSlackBound : (∑ r : R, cgDualShift f minReducedObj r * u r) ≤ ∑ r : R, f r * u r :=
    Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hSlackDual r) (hu r)
  have hCombineCols : (∑ r : R, ∑ p : PCol r, (∑ a : m, usage r p a * lam a) * z r p) +
        (∑ r : R, ∑ p : PCol r, cgDualShift f minReducedObj r * z r p) =
      ∑ r : R, ∑ p : PCol r,
        ((∑ a : m, usage r p a * lam a) + cgDualShift f minReducedObj r) * z r p := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ (add_mul _ _ _).symm
  linarith

/-- Desrosiers–Lübbecke Lagrangian lower bound against any primal feasible `(z, u)` when `0 ≤ g`,
`mu ≤ f`, and `lam ≤ 0`. -/
theorem cgLagrangianLowerBound_le_primalObj {PCol : R → Type*} [∀ r, Fintype (PCol r)]
    {cost : ∀ r, PCol r → ℝ} {usage : ∀ r, PCol r → m → ℝ}
    {cap lam : m → ℝ} {g f mu minReducedObj : R → ℝ} {z : ∀ r, PCol r → ℝ} {u : R → ℝ}
    (hPrice : ∀ r (p : PCol r), minReducedObj r ≤ cost r p - ∑ a : m, usage r p a * lam a)
    (hg : ∀ r, 0 ≤ g r) (hmu : ∀ r, mu r ≤ f r) (hLam : ∀ a, lam a ≤ 0)
    (hz : ∀ r p, 0 ≤ z r p) (hu : ∀ r, 0 ≤ u r)
    (hCap : ∀ a, (∑ r : R, ∑ p : PCol r, usage r p a * z r p) ≤ cap a)
    (hDem : ∀ r, (∑ p : PCol r, z r p) + u r = g r) :
    cgLagrangianLowerBound cap lam g mu minReducedObj ≤
      (∑ r : R, ∑ p : PCol r, cost r p * z r p) + ∑ r : R, f r * u r :=
  (cgLagrangianLowerBound_le_dualShift_obj hg hmu).trans
    (cgDualShift_le_primalObj hPrice hLam hz hu hCap hDem)

/-- Infimal master-LP lower bound: when capacities `0 ≤ cap` and demands `0 ≤ g` are nonnegative
(guaranteeing primal feasibility via pure unserved slack `(z = 0, u = g)`), `mu ≤ f`, and
`lam ≤ 0`, `cgLagrangianLowerBound` underestimates the infimum of the master primal objective over
all primal feasible `(z, u)`. -/
theorem cgLagrangianLowerBound_le_sInf_primalObj {PCol : R → Type*} [∀ r, Fintype (PCol r)]
    {cost : ∀ r, PCol r → ℝ} {usage : ∀ r, PCol r → m → ℝ}
    {cap lam : m → ℝ} {g f mu minReducedObj : R → ℝ}
    (hCapNonneg : ∀ a, 0 ≤ cap a) (hg : ∀ r, 0 ≤ g r)
    (hPrice : ∀ r (p : PCol r), minReducedObj r ≤ cost r p - ∑ a : m, usage r p a * lam a)
    (hmu : ∀ r, mu r ≤ f r) (hLam : ∀ a, lam a ≤ 0) :
    cgLagrangianLowerBound cap lam g mu minReducedObj ≤
      sInf {val : ℝ | ∃ (z : ∀ r, PCol r → ℝ) (u : R → ℝ),
        (∀ r p, 0 ≤ z r p) ∧ (∀ r, 0 ≤ u r) ∧
        (∀ a, (∑ r : R, ∑ p : PCol r, usage r p a * z r p) ≤ cap a) ∧
        (∀ r, (∑ p : PCol r, z r p) + u r = g r) ∧
        val = (∑ r : R, ∑ p : PCol r, cost r p * z r p) + ∑ r : R, f r * u r} := by
  refine le_csInf ⟨(∑ r : R, ∑ p : PCol r, cost r p * 0) + ∑ r : R, f r * g r,
    fun _ _ ↦ 0, g, fun _ _ ↦ le_rfl, hg, fun a ↦ by simp [hCapNonneg a], fun _ ↦ by simp, rfl⟩ ?_
  rintro _ ⟨z, u, hz, hu, hCap, hDem, rfl⟩
  exact cgLagrangianLowerBound_le_primalObj hPrice hg hmu hLam hz hu hCap hDem

end ColumnGenerationLagrangian

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete two-variable Benders subproblem witness on `P = [0, 1]^2`: for recourse
`v x = x 0 + (1 - x 1)` generated by the dual family
`F = {(fun x ↦ x 0 * y 0 + (1 - x 1) * y 1) | y ∈ [0, 1]^2}`, at `xBar = ![0, 1]` both
`yAlt = ![1, 0]` and `yMW = ![1, 1]` are optimal dual solutions, `x₀ = ![1 / 2, 1 / 2]` satisfies
`IsCorePoint P x₀`, and the Magnanti–Wong cut at `yMW` is Pareto-optimal in `F` and strictly
dominates the alternative optimal cut at `yAlt`. -/
theorem exists_nontrivial_paretoOptimalCut_strictly_dominates :
    let P : Set (Fin 2 → ℝ) := {x | IsUnitIntervalVec x}
    let Y : Set (Fin 2 → ℝ) := {y | IsUnitIntervalVec y}
    let cutOf : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun y x ↦ x 0 * y 0 + (1 - x 1) * y 1
    let F : Set ((Fin 2 → ℝ) → ℝ) := cutOf '' Y
    let v : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + (1 - x 1)
    let xBar : Fin 2 → ℝ := ![0, 1]
    let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let yAlt : Fin 2 → ℝ := ![1, 0]
    let yMW : Fin 2 → ℝ := ![1, 1]
    xBar ∈ P ∧ yAlt ∈ Y ∧ yMW ∈ Y ∧ IsCorePoint P x₀ ∧
      cutOf yAlt xBar = v xBar ∧ cutOf yMW xBar = v xBar ∧
      IsParetoOptimalCut P v F (cutOf yMW) ∧
      CutDominates P (cutOf yAlt) (cutOf yMW) ∧
      ¬ IsParetoOptimalCut P v F (cutOf yAlt) := by
  intro P Y cutOf F v xBar x₀ yAlt yMW
  have hxBar : xBar ∈ P := fun i ↦ by fin_cases i <;> norm_num [xBar]
  have hx₀ : x₀ ∈ P := fun i ↦ by fin_cases i <;> norm_num [x₀]
  have hyAlt : yAlt ∈ Y := fun i ↦ by fin_cases i <;> norm_num [yAlt]
  have hyMW : yMW ∈ Y := fun i ↦ by fin_cases i <;> norm_num [yMW]
  have hCore : IsCorePoint P x₀ := by
    refine isCorePoint_of_sub_mem (subset_convexHull ℝ P hx₀) fun x hx _ ↦
      subset_convexHull ℝ P fun i ↦ ?_
    fin_cases i
    · have hx0 := hx 0; change 0 ≤ 2 * x₀ 0 - x 0 ∧ 2 * x₀ 0 - x 0 ≤ 1
      have hx₀0 : x₀ 0 = 1 / 2 := rfl; rw [hx₀0]; constructor <;> linarith [hx0.1, hx0.2]
    · have hx1 := hx 1; change 0 ≤ 2 * x₀ 1 - x 1 ∧ 2 * x₀ 1 - x 1 ≤ 1
      have hx₀1 : x₀ 1 = 1 / 2 := rfl; rw [hx₀1]; constructor <;> linarith [hx1.1, hx1.2]
  have hValid : ∀ y ∈ Y, IsBendersCut P v (cutOf y) := fun y hy x hx ↦ by
    have hx0 := (hx 0).1; have hx1 := sub_nonneg.mpr (hx 1).2
    have hy0 := (hy 0).2; have hy1 := (hy 1).2
    dsimp only [cutOf, v]; nlinarith
  have hTightAlt : cutOf yAlt xBar = v xBar := by norm_num [cutOf, v, yAlt, xBar]
  have hTightMW : cutOf yMW xBar = v xBar := by norm_num [cutOf, v, yMW, xBar]
  have hAff : ∀ cut ∈ F, ∃ (L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (a : ℝ), ∀ x, cut x = L x + a := by
    rintro _ ⟨y, -, rfl⟩
    refine ⟨y 0 • LinearMap.proj 0 - y 1 • LinearMap.proj 1, y 1, fun x ↦ ?_⟩
    simp only [cutOf, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.coe_proj, smul_eq_mul]
    ring
  have hParetoMW : IsParetoOptimalCut P v F (cutOf yMW) := by
    refine isParetoOptimalCut_of_isCorePoint_tight_max hCore hxBar hAff
      ⟨yMW, hyMW, rfl⟩ (hValid yMW hyMW) hTightMW ?_
    rintro _ ⟨y, hy, rfl⟩ _ _
    have hy0 := (hy 0).2; have hy1 := (hy 1).2
    dsimp only [cutOf, x₀, yMW]; norm_num; linarith
  have hDom : CutDominates P (cutOf yAlt) (cutOf yMW) := by
    refine ⟨fun x hx ↦ ?_, x₀, hx₀, by norm_num [cutOf, x₀, yAlt, yMW]⟩
    have hx1 := (hx 1).2; change x 0 * 1 + (1 - x 1) * 0 ≤ x 0 * 1 + (1 - x 1) * 1; linarith
  have hNotParetoAlt : ¬ IsParetoOptimalCut P v F (cutOf yAlt) :=
    fun hP ↦ hP.not_cutDominates ⟨yMW, hyMW, rfl⟩ (hValid yMW hyMW) hDom
  exact ⟨hxBar, hyAlt, hyMW, hCore, hTightAlt, hTightMW, hParetoMW, hDom, hNotParetoAlt⟩

/-- Concrete two-dimensional zero-support (open–close) strengthening witness on `Fin 2 → ℝ`:
preserving the active support `S = {0}` at `xBar = ![1, 0]` while lifting `y 1` from `0` to `3`
maintains equality at `xBar` and produces strict `CutDominates` improvement on `[0, 1]^2`. -/
theorem exists_nontrivial_zeroSupportCut_strict_improvement :
    let P : Set (Fin 2 → ℝ) := {x | IsUnitIntervalVec x}
    let S : Set (Fin 2) := {0}
    let xBar : Fin 2 → ℝ := ![1, 0]
    let yStar : Fin 2 → ℝ := ![2, 0]
    let y' : Fin 2 → ℝ := ![2, 3]
    xBar ∈ P ∧ (∀ i ∈ S, y' i = yStar i) ∧ (∀ i ∉ S, xBar i = 0) ∧
      xBar ⬝ᵥ y' + 0 = xBar ⬝ᵥ yStar + 0 ∧
      CutDominates P (fun x ↦ x ⬝ᵥ yStar + 0) (fun x ↦ x ⬝ᵥ y' + 0) := by
  intro P S xBar yStar y'
  have hxBar : xBar ∈ P := fun i ↦ by fin_cases i <;> norm_num [xBar]
  have hOn : ∀ i ∈ S, y' i = yStar i := fun i hi ↦ by have hi0 : i = 0 := hi; subst hi0; rfl
  have hOffZero : ∀ i ∉ S, xBar i = 0 := fun i hi ↦ by
    fin_cases i
    · exact False.elim (hi rfl)
    · rfl
  have hOffLe : ∀ i ∉ S, yStar i ≤ y' i := fun i hi ↦ by
    fin_cases i
    · exact False.elim (hi rfl)
    · norm_num [yStar, y']
  exact ⟨hxBar, hOn, hOffZero, zeroSupportEval_eq 0 hOn hOffZero,
    cutDominates_zeroSupport (b := id) 0 hOn hOffLe (fun x hx i ↦ (hx i).1)
      ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, 1, by simp [S], by norm_num,
        by norm_num [yStar, y']⟩⟩

/-- Sharpness witness for `exists_mem_extremePoints_halfspacePolyhedron_isMaxOn`: for `A = 0` on
`Fin 1 → ℝ` (which contains a full line and violates `A *ᵥ d = 0 → d = 0`), the polyhedron
`A.halfspacePolyhedron 0 = Set.univ` is nonempty and attains its maximum for `c = 0`, yet its
extreme-point set is empty. -/
theorem exists_halfspacePolyhedron_not_lineFree_empty_extremePoints :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b c x : Fin 1 → ℝ),
      ¬ (∀ d : Fin 1 → ℝ, A *ᵥ d = 0 → d = 0) ∧ x ∈ A.halfspacePolyhedron b ∧
      IsMaxOn (c ⬝ᵥ ·) (A.halfspacePolyhedron b) x ∧
      BddAbove ((c ⬝ᵥ ·) '' A.halfspacePolyhedron b) ∧
      Set.extremePoints ℝ (A.halfspacePolyhedron b) = ∅ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : Fin 1 → ℝ := 0
  let c : Fin 1 → ℝ := 0
  have hNotLF : ¬ (∀ d : Fin 1 → ℝ, A *ᵥ d = 0 → d = 0) := fun hLF ↦ by
    have h1 := congrFun (hLF (fun _ ↦ 1) (Matrix.zero_mulVec _)) 0; norm_num at h1
  have hExtEmpty : Set.extremePoints ℝ (A.halfspacePolyhedron b) = ∅ := by
    ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hvExt
    have hKer := (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hvExt).2
    have h1 := congrFun (hKer (fun _ ↦ 1) fun _ _ ↦ by simp [A]) 0; norm_num at h1
  exact ⟨A, b, c, 0, hNotLF, by simp [A, b], fun _ _ ↦ by simp [c],
    ⟨0, by rintro _ ⟨_, -, rfl⟩; simp [c]⟩, hExtEmpty⟩

end Witnesses

end Optimization
