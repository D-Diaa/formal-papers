module

public import PaperLib.Optimization.Benders.IntegerLShaped
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Line-Free Polyhedral Vertices and Benders Optimality Cuts

Optimization infrastructure over `ℝ` establishing extreme-point existence and linear objective
attainment on unbounded line-free halfspace polyhedra, together with exact finite Benders
optimality-cut equivalence for parameterized inequality-form linear programs:

1. **Line-free halfspace polyhedra**: `Optimization.IsLineFreePolyhedron`, active constraint
   sets `Optimization.activeConstraints`, coordinate-wise sufficiency criteria, and
   active-constraint-maximization existence of extreme points
   (`Optimization.exists_mem_extremePoints_of_isLineFree`).
2. **Exposed-face vertex attainment**: attainment of any attained linear objective maximum on a
   line-free halfspace polyhedron at an extreme point
   (`Optimization.exists_mem_extremePoints_isMaxOn_of_isLineFree`).
3. **Benders vertex-cut equivalence**: strong LP duality combined with line-free polyhedral
   vertex attainment, showing that the recourse value of a feasible bounded-below inequality LP
   is attained at a vertex of any line-free dual polyhedron
   (`Optimization.benders_vertex_attainment`) and characterizing the epigraph `recourseVal ≤ η` by
   the finite family of vertex Benders cuts (`Optimization.benders_vertex_cut_iff`).
4. **Non-vacuity and sharpness witnesses**: existence of a line-free polyhedron on `Fin 2 → ℝ`
   with extreme-point attainment (witnessed by the unbounded nonnegative orthant), and of a
   non-line-free halfspace with empty extreme-point set.

## Main declarations

- `Optimization.IsLineFreePolyhedron`, `Optimization.isLineFreePolyhedron_def`,
  `Optimization.isLineFreePolyhedron_iff`, `Optimization.isLineFreePolyhedron_of_coord`,
  `Optimization.activeConstraints`, `Optimization.activeConstraints_def`,
  `Optimization.mem_activeConstraints_iff`, `Optimization.exists_mem_extremePoints_of_isLineFree`,
  `Optimization.exists_mem_extremePoints_isMaxOn_of_isLineFree`.
- `Optimization.benders_vertex_attainment`, `Optimization.benders_vertex_cut_iff`.
- `Optimization.exists_nontrivial_unbounded_lineFree_vertex_attainment`,
  `Optimization.exists_non_lineFree_empty_extremePoints`.
-/

public section

open scoped Matrix

namespace Optimization

/-! ### 1. Line-free halfspace polyhedra and extreme points -/

section LineFreePolyhedra

variable {m n : Type*}

/-- A halfspace polyhedron `{x : n → ℝ | A *ᵥ x ≤ b}` is **line-free** (pointed) if its
recession cone contains no nonzero line, i.e., `A *ᵥ d ≤ 0` and `A *ᵥ (-d) ≤ 0` imply `d = 0`.
Note that this depends only on `A` (equivalently, `Function.Injective A.mulVec`); `_b` is
retained to match the halfspace-polyhedron parameterization `(A, b)`. -/
@[expose] def IsLineFreePolyhedron [Fintype n] (A : Matrix m n ℝ) (_b : m → ℝ) : Prop :=
  ∀ d : n → ℝ, A *ᵥ d ≤ 0 → A *ᵥ (-d) ≤ 0 → d = 0

lemma isLineFreePolyhedron_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsLineFreePolyhedron A b = (∀ d : n → ℝ, A *ᵥ d ≤ 0 → A *ᵥ (-d) ≤ 0 → d = 0) := rfl

lemma isLineFreePolyhedron_iff [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) :
    IsLineFreePolyhedron A b ↔ ∀ d : n → ℝ, A *ᵥ d ≤ 0 → A *ᵥ (-d) ≤ 0 → d = 0 := .rfl

/-- Coordinatewise criterion for `IsLineFreePolyhedron`: if `A *ᵥ d ≤ 0` and `A *ᵥ (-d) ≤ 0` force
each coordinate `d j = 0`, then the halfspace polyhedron is line-free. -/
theorem isLineFreePolyhedron_of_coord [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
    (h : ∀ j : n, ∀ d : n → ℝ, A *ᵥ d ≤ 0 → A *ᵥ (-d) ≤ 0 → d j = 0) :
    IsLineFreePolyhedron A b :=
  fun d hd1 hd2 ↦ funext fun j ↦ h j d hd1 hd2

/-- The finite set of active inequality indices `{i : m | (A *ᵥ x) i = b i}` at `x`. -/
@[expose] noncomputable def activeConstraints [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : Finset m :=
  Finset.univ.filter fun i ↦ (A *ᵥ x) i = b i

lemma activeConstraints_def [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    activeConstraints A b x =
      @Finset.filter m (fun i ↦ (A *ᵥ x) i = b i) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_activeConstraints_iff [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) :
    i ∈ activeConstraints A b x ↔ (A *ᵥ x) i = b i := by
  classical
  simp [activeConstraints]

private lemma exists_strictly_more_active_of_not_le [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} (hx : x ∈ A.halfspacePolyhedron b)
    (d : n → ℝ) (hd0 : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ d) i = 0)
    (hnot : ¬ A *ᵥ d ≤ 0) :
    ∃ x' ∈ A.halfspacePolyhedron b,
      (activeConstraints A b x).card < (activeConstraints A b x').card := by
  classical
  rw [Matrix.mem_halfspacePolyhedron_iff] at hx
  have hex : ∃ i₀ : m, 0 < (A *ᵥ d) i₀ := by
    by_contra hall
    push Not at hall
    exact hnot hall
  let posSet : Finset m := Finset.univ.filter fun i ↦ 0 < (A *ᵥ d) i
  have hposNe : posSet.Nonempty := by
    rcases hex with ⟨i₀, hi₀⟩
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let ratio : m → ℝ := fun i ↦ (b i - (A *ᵥ x) i) / (A *ᵥ d) i
  obtain ⟨i₁, hi₁Mem, hi₁Min⟩ := posSet.exists_min_image ratio hposNe
  have hi₁Pos : 0 < (A *ᵥ d) i₁ := (Finset.mem_filter.mp hi₁Mem).2
  have hi₁Ne : (A *ᵥ x) i₁ ≠ b i₁ := fun heq ↦ by linarith [hd0 i₁ heq]
  have hi₁Lt : (A *ᵥ x) i₁ < b i₁ := lt_of_le_of_ne (hx i₁) hi₁Ne
  set t : ℝ := ratio i₁
  have htPos : 0 < t := div_pos (sub_pos.mpr hi₁Lt) hi₁Pos
  let x' : n → ℝ := x + t • d
  have hx'Mul : ∀ i : m, (A *ᵥ x') i = (A *ᵥ x) i + t * (A *ᵥ d) i := fun i ↦ by
    simp [x', Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx'Mem : x' ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    rw [hx'Mul i]
    by_cases hdi : 0 < (A *ᵥ d) i
    · have hiMem : i ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
      have htle : t ≤ ratio i := hi₁Min i hiMem
      have hmul : t * (A *ᵥ d) i ≤ b i - (A *ᵥ x) i := (le_div_iff₀ hdi).mp htle
      linarith
    · push Not at hdi
      have hmul : t * (A *ᵥ d) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htPos.le hdi
      linarith [hx i]
  have hsub : activeConstraints A b x ⊆ activeConstraints A b x' := by
    intro i hi
    rw [mem_activeConstraints_iff] at hi ⊢
    rw [hx'Mul i, hi, hd0 i hi, mul_zero, add_zero]
  have hi₁In : i₁ ∈ activeConstraints A b x' := by
    rw [mem_activeConstraints_iff, hx'Mul i₁]
    have hdiv : t * (A *ᵥ d) i₁ = b i₁ - (A *ᵥ x) i₁ :=
      div_mul_cancel₀ _ hi₁Pos.ne'
    linarith
  have hi₁NotIn : i₁ ∉ activeConstraints A b x := by
    rw [mem_activeConstraints_iff]
    exact hi₁Ne
  have hssub : activeConstraints A b x ⊂ activeConstraints A b x' :=
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨i₁, hi₁In, hi₁NotIn⟩
  exact ⟨x', hx'Mem, Finset.card_lt_card hssub⟩

/-- Every nonempty line-free halfspace polyhedron in `n → ℝ` possesses at least one extreme
point. -/
theorem exists_mem_extremePoints_of_isLineFree [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} (hLine : IsLineFreePolyhedron A b)
    (hne : (A.halfspacePolyhedron b).Nonempty) :
    (Set.extremePoints ℝ (A.halfspacePolyhedron b)).Nonempty := by
  classical
  let _ := Fintype.ofFinite m
  let counts : Finset ℕ := (Finset.range (Fintype.card m + 1)).filter
    fun k ↦ ∃ x ∈ A.halfspacePolyhedron b, (activeConstraints A b x).card = k
  have hcountsNe : counts.Nonempty := by
    rcases hne with ⟨x₀, hx₀⟩
    refine ⟨(activeConstraints A b x₀).card, Finset.mem_filter.mpr ⟨?_, x₀, hx₀, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  obtain ⟨kMax, hkMaxMem, hkMax⟩ := counts.exists_max_image id hcountsNe
  obtain ⟨xStar, hxStarMem, _⟩ := (Finset.mem_filter.mp hkMaxMem).2
  refine ⟨xStar, (Matrix.mem_extremePoints_halfspacePolyhedron_iff).mpr ⟨hxStarMem, ?_⟩⟩
  intro d hd0
  by_contra hdNe
  have hnotBoth : ¬ (A *ᵥ d ≤ 0 ∧ A *ᵥ (-d) ≤ 0) :=
    fun ⟨h1, h2⟩ ↦ hdNe (hLine d h1 h2)
  have hStep : ∃ x' ∈ A.halfspacePolyhedron b,
      (activeConstraints A b xStar).card < (activeConstraints A b x').card := by
    by_cases h1 : A *ᵥ d ≤ 0
    · have h2 : ¬ A *ᵥ (-d) ≤ 0 := fun h2 ↦ hnotBoth ⟨h1, h2⟩
      have hdNeg0 : ∀ i, (A *ᵥ xStar) i = b i → (A *ᵥ (-d)) i = 0 := fun i hi ↦ by
        simp [Matrix.mulVec_neg, hd0 i hi]
      exact exists_strictly_more_active_of_not_le hxStarMem (-d) hdNeg0 h2
    · exact exists_strictly_more_active_of_not_le hxStarMem d hd0 h1
  obtain ⟨x', hx'Mem, hx'Lt⟩ := hStep
  have hx'Count : (activeConstraints A b x').card ∈ counts :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), x', hx'Mem, rfl⟩
  have hle : (activeConstraints A b x').card ≤ kMax := hkMax _ hx'Count
  omega

/-! ### 2. Exposed-face extreme-point attainment -/

/-- If a linear functional `y ↦ c ⬝ᵥ y` attains a maximum over a line-free halfspace polyhedron
`A.halfspacePolyhedron b` at some feasible point `yStar`, then it attains the same maximum at an
extreme point `v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b)`. -/
theorem exists_mem_extremePoints_isMaxOn_of_isLineFree [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} (hLine : IsLineFreePolyhedron A b)
    {yStar : n → ℝ} (hyMem : yStar ∈ A.halfspacePolyhedron b)
    (hyMax : IsMaxOn (fun y ↦ c ⬝ᵥ y) (A.halfspacePolyhedron b) yStar) :
    ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
      c ⬝ᵥ v = c ⬝ᵥ yStar ∧ IsMaxOn (fun y ↦ c ⬝ᵥ y) (A.halfspacePolyhedron b) v := by
  let A' : Matrix (m ⊕ Unit) n ℝ := Matrix.of fun r j ↦
    match r with
    | .inl i => A i j
    | .inr () => -c j
  let b' : m ⊕ Unit → ℝ := Sum.elim b (fun _ ↦ -(c ⬝ᵥ yStar))
  have hA'Mul : ∀ y : n → ℝ, A' *ᵥ y ≤ b' ↔
      y ∈ A.halfspacePolyhedron b ∧ c ⬝ᵥ yStar ≤ c ⬝ᵥ y := fun y ↦ by
    change (∀ r, (A' *ᵥ y) r ≤ b' r) ↔ _
    rw [Sum.forall, Matrix.mem_halfspacePolyhedron_iff]
    refine and_congr (forall_congr' fun i ↦ ?_) (Unique.forall_iff.trans ?_)
    · simp [A', b', Matrix.mulVec, dotProduct]
    · simp only [A', b', Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
        neg_mul, Finset.sum_neg_distrib]
      exact neg_le_neg_iff
  have hLine' : IsLineFreePolyhedron A' b' := by
    intro d hd1 hd2
    have hd1' : A *ᵥ d ≤ 0 := fun i ↦ by
      have hi := hd1 (.inl i)
      simpa [A', Matrix.mulVec, dotProduct] using hi
    have hd2' : A *ᵥ (-d) ≤ 0 := fun i ↦ by
      have hi := hd2 (.inl i)
      simpa [A', Matrix.mulVec, dotProduct] using hi
    exact hLine d hd1' hd2'
  have hne' : (A'.halfspacePolyhedron b').Nonempty :=
    ⟨yStar, (Matrix.mem_halfspacePolyhedron_iff).mpr ((hA'Mul yStar).mpr ⟨hyMem, le_rfl⟩)⟩
  obtain ⟨v, hvExt'⟩ := exists_mem_extremePoints_of_isLineFree hLine' hne'
  rw [mem_extremePoints_iff_left] at hvExt'
  obtain ⟨hvMem', hvExtreme'⟩ := hvExt'
  obtain ⟨hvMem, hvGe⟩ := (hA'Mul v).mp ((Matrix.mem_halfspacePolyhedron_iff).mp hvMem')
  have hvLe : c ⬝ᵥ v ≤ c ⬝ᵥ yStar := hyMax hvMem
  have hvEq : c ⬝ᵥ v = c ⬝ᵥ yStar := le_antisymm hvLe hvGe
  have hvMax : IsMaxOn (fun y ↦ c ⬝ᵥ y) (A.halfspacePolyhedron b) v :=
    fun y hy ↦ (hyMax hy).trans_eq hvEq.symm
  refine ⟨v, ?_, hvEq, hvMax⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨hvMem, fun y₁ hy₁ y₂ hy₂ hopen ↦ ?_⟩
  rcases hopen with ⟨a, b₀, ha, hb₀, hab, hcomb⟩
  have hle₁ : c ⬝ᵥ y₁ ≤ c ⬝ᵥ yStar := hyMax hy₁
  have hle₂ : c ⬝ᵥ y₂ ≤ c ⬝ᵥ yStar := hyMax hy₂
  have hdot : a * (c ⬝ᵥ y₁) + b₀ * (c ⬝ᵥ y₂) = c ⬝ᵥ yStar := by
    calc a * (c ⬝ᵥ y₁) + b₀ * (c ⬝ᵥ y₂)
        = c ⬝ᵥ (a • y₁ + b₀ • y₂) := by
          simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
      _ = c ⬝ᵥ v := by rw [hcomb]
      _ = c ⬝ᵥ yStar := hvEq
  have hsum_zero : a * (c ⬝ᵥ yStar - c ⬝ᵥ y₁) + b₀ * (c ⬝ᵥ yStar - c ⬝ᵥ y₂) = 0 := by
    linear_combination -hdot + (c ⬝ᵥ yStar) * hab
  have hterm₁ : 0 ≤ a * (c ⬝ᵥ yStar - c ⬝ᵥ y₁) := mul_nonneg ha.le (sub_nonneg.mpr hle₁)
  have hterm₂ : 0 ≤ b₀ * (c ⬝ᵥ yStar - c ⬝ᵥ y₂) := mul_nonneg hb₀.le (sub_nonneg.mpr hle₂)
  have hzero₁ : a * (c ⬝ᵥ yStar - c ⬝ᵥ y₁) = 0 := by linarith
  have hzero₂ : b₀ * (c ⬝ᵥ yStar - c ⬝ᵥ y₂) = 0 := by linarith
  have hge₁ : c ⬝ᵥ yStar ≤ c ⬝ᵥ y₁ := by
    rcases mul_eq_zero.mp hzero₁ with ha0 | hsub1
    · linarith
    · linarith
  have hge₂ : c ⬝ᵥ yStar ≤ c ⬝ᵥ y₂ := by
    rcases mul_eq_zero.mp hzero₂ with hb0 | hsub2
    · linarith
    · linarith
  have hy₁' : y₁ ∈ A'.halfspacePolyhedron b' :=
    (Matrix.mem_halfspacePolyhedron_iff).mpr ((hA'Mul y₁).mpr ⟨hy₁, hge₁⟩)
  have hy₂' : y₂ ∈ A'.halfspacePolyhedron b' :=
    (Matrix.mem_halfspacePolyhedron_iff).mpr ((hA'Mul y₂).mpr ⟨hy₂, hge₂⟩)
  exact hvExtreme' y₁ hy₁' y₂ hy₂' ⟨a, b₀, ha, hb₀, hab, hcomb⟩

/-! ### 3. Benders vertex attainment and optimality-cut equivalence -/

/-- **Benders dual vertex attainment**: if an inequality LP `min {c ⬝ᵥ u | M *ᵥ u ≥ h, u ≥ 0}` is
primal feasible and bounded below, and its nonnegative dual feasible set maps into a line-free
halfspace polyhedron `D = A_D.halfspacePolyhedron b_D` preserving objective values, then the LP
optimal value is attained at an extreme point `v ∈ Set.extremePoints ℝ D`. -/
theorem benders_vertex_attainment {m n mD nD : Type*}
    [Fintype m] [Fintype n] [Finite mD] [Fintype nD]
    {M : Matrix m n ℝ} {h : m → ℝ} {c : n → ℝ}
    {A_D : Matrix mD nD ℝ} {b_D : mD → ℝ}
    (hLine : IsLineFreePolyhedron A_D b_D)
    (toD : (m → ℝ) → (nD → ℝ)) (ofD : (nD → ℝ) → (m → ℝ))
    (obj : (nD → ℝ) → ℝ) (hObjLin : ∃ w : nD → ℝ, ∀ d, obj d = w ⬝ᵥ d)
    (htoD_mem : ∀ y, LinearProgramming.IsIneqDualFeasible M c y →
      toD y ∈ A_D.halfspacePolyhedron b_D)
    (htoD_obj : ∀ y, LinearProgramming.IsIneqDualFeasible M c y → obj (toD y) = h ⬝ᵥ y)
    (hofD_mem : ∀ d, d ∈ A_D.halfspacePolyhedron b_D →
      LinearProgramming.IsIneqDualFeasible M c (ofD d))
    (hofD_obj : ∀ d, d ∈ A_D.halfspacePolyhedron b_D → obj d ≤ h ⬝ᵥ ofD d)
    (hP : ∃ u, LinearProgramming.IsIneqPrimalFeasible M h u)
    (hBdd : BddBelow ((c ⬝ᵥ ·) '' {u | LinearProgramming.IsIneqPrimalFeasible M h u})) :
    ∃ v ∈ Set.extremePoints ℝ (A_D.halfspacePolyhedron b_D),
      obj v = sInf ((c ⬝ᵥ ·) '' {u | LinearProgramming.IsIneqPrimalFeasible M h u}) ∧
      ∀ d ∈ A_D.halfspacePolyhedron b_D, obj d ≤ obj v := by
  obtain ⟨uStar, yStar, huStar, hyStar, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hBdd
  have hsInf : sInf ((c ⬝ᵥ ·) '' {u | LinearProgramming.IsIneqPrimalFeasible M h u}) =
      c ⬝ᵥ uStar :=
    huStar.dotProduct_eq_sInf.symm
  rcases hObjLin with ⟨w, hw⟩
  have hyStarD : toD yStar ∈ A_D.halfspacePolyhedron b_D :=
    htoD_mem yStar hyStar.isIneqDualFeasible
  have hmaxD : IsMaxOn (fun d ↦ w ⬝ᵥ d) (A_D.halfspacePolyhedron b_D) (toD yStar) := by
    intro d hd
    change w ⬝ᵥ d ≤ w ⬝ᵥ toD yStar
    rw [← hw d, ← hw (toD yStar), htoD_obj yStar hyStar.isIneqDualFeasible]
    exact (hofD_obj d hd).trans (hyStar.dotProduct_le (hofD_mem d hd))
  obtain ⟨v, hvExt, hvEq, hvMax⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isLineFree hLine hyStarD hmaxD
  refine ⟨v, hvExt, ?_, ?_⟩
  · rw [hw v, hvEq, ← hw (toD yStar), htoD_obj yStar hyStar.isIneqDualFeasible, ← hEq, hsInf]
  · intro d hd
    rw [hw d, hw v]
    exact hvMax hd

/-- **Benders vertex optimality-cut equivalence**: under the hypotheses of
`Optimization.benders_vertex_attainment`, for every `η : ℝ`, the recourse epigraph constraint
`sInf ((c ⬝ᵥ ·) '' {u | IsIneqPrimalFeasible M h u}) ≤ η` holds if and only if
`obj v ≤ η` for every extreme point `v ∈ Set.extremePoints ℝ (A_D.halfspacePolyhedron b_D)`. -/
theorem benders_vertex_cut_iff {m n mD nD : Type*}
    [Fintype m] [Fintype n] [Finite mD] [Fintype nD]
    {M : Matrix m n ℝ} {h : m → ℝ} {c : n → ℝ}
    {A_D : Matrix mD nD ℝ} {b_D : mD → ℝ}
    (hLine : IsLineFreePolyhedron A_D b_D)
    (toD : (m → ℝ) → (nD → ℝ)) (ofD : (nD → ℝ) → (m → ℝ))
    (obj : (nD → ℝ) → ℝ) (hObjLin : ∃ w : nD → ℝ, ∀ d, obj d = w ⬝ᵥ d)
    (htoD_mem : ∀ y, LinearProgramming.IsIneqDualFeasible M c y →
      toD y ∈ A_D.halfspacePolyhedron b_D)
    (htoD_obj : ∀ y, LinearProgramming.IsIneqDualFeasible M c y → obj (toD y) = h ⬝ᵥ y)
    (hofD_mem : ∀ d, d ∈ A_D.halfspacePolyhedron b_D →
      LinearProgramming.IsIneqDualFeasible M c (ofD d))
    (hofD_obj : ∀ d, d ∈ A_D.halfspacePolyhedron b_D → obj d ≤ h ⬝ᵥ ofD d)
    (hP : ∃ u, LinearProgramming.IsIneqPrimalFeasible M h u)
    (hBdd : BddBelow ((c ⬝ᵥ ·) '' {u | LinearProgramming.IsIneqPrimalFeasible M h u}))
    (η : ℝ) :
    sInf ((c ⬝ᵥ ·) '' {u | LinearProgramming.IsIneqPrimalFeasible M h u}) ≤ η ↔
      ∀ v ∈ Set.extremePoints ℝ (A_D.halfspacePolyhedron b_D), obj v ≤ η := by
  obtain ⟨vStar, hvStarExt, hvStarEq, hvStarMax⟩ :=
    benders_vertex_attainment hLine toD ofD obj hObjLin
      htoD_mem htoD_obj hofD_mem hofD_obj hP hBdd
  refine ⟨fun hLe v hvExt ↦ ?_, fun hAll ↦ ?_⟩
  · have hvMem : v ∈ A_D.halfspacePolyhedron b_D :=
      (Matrix.mem_extremePoints_halfspacePolyhedron_iff.mp hvExt).1
    exact (hvStarMax v hvMem).trans (hvStarEq.trans_le hLe)
  · exact hvStarEq ▸ hAll vStar hvStarExt

end LineFreePolyhedra

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2 → ℝ`: there exist a line-free halfspace polyhedron
`A.halfspacePolyhedron b` and a linear objective attaining its maximum at an extreme point
(witnessed by the unbounded nonnegative orthant `{x | 0 ≤ x 0 ∧ 0 ≤ x 1}` and
`y ↦ (-1, -2) ⬝ᵥ y`). -/
theorem exists_nontrivial_unbounded_lineFree_vertex_attainment :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b c yStar : Fin 2 → ℝ),
      IsLineFreePolyhedron A b ∧
      yStar ∈ A.halfspacePolyhedron b ∧
      IsMaxOn (fun y ↦ c ⬝ᵥ y) (A.halfspacePolyhedron b) yStar ∧
      ∃ v ∈ Set.extremePoints ℝ (A.halfspacePolyhedron b),
        c ⬝ᵥ v = c ⬝ᵥ yStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (-1 : ℝ) else 0
  let b : Fin 2 → ℝ := ![0, 0]
  let c : Fin 2 → ℝ := ![-1, -2]
  let yStar : Fin 2 → ℝ := ![0, 0]
  have hMul : ∀ x : Fin 2 → ℝ, A *ᵥ x = -x := fun x ↦ by
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
  have hLine : IsLineFreePolyhedron A b := by
    intro d hd1 hd2
    rw [hMul] at hd1 hd2
    ext i
    have h1 : -d i ≤ 0 := hd1 i
    have h2 : d i ≤ 0 := by simpa only [Pi.neg_apply, neg_neg, Pi.zero_apply] using hd2 i
    rw [Pi.zero_apply]
    linarith
  have hyMem : yStar ∈ A.halfspacePolyhedron b := by
    rw [Matrix.mem_halfspacePolyhedron_iff, hMul]
    intro i
    fin_cases i <;> norm_num [yStar, b]
  have hyMax : IsMaxOn (fun y ↦ c ⬝ᵥ y) (A.halfspacePolyhedron b) yStar := by
    intro y hy
    rw [Matrix.mem_halfspacePolyhedron_iff, hMul] at hy
    have h0 : 0 ≤ y 0 := by have := hy 0; norm_num [b] at this; exact this
    have h1 : 0 ≤ y 1 := by have := hy 1; norm_num [b] at this; exact this
    simp [c, yStar, dotProduct, Fin.sum_univ_two]
    linarith
  obtain ⟨v, hvExt, hvEq, _⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isLineFree hLine hyMem hyMax
  exact ⟨A, b, c, yStar, hLine, hyMem, hyMax, v, hvExt, hvEq⟩

/-- Sharpness witness on `Fin 2 → ℝ`: when `IsLineFreePolyhedron` fails (e.g., for the halfspace
`{x : Fin 2 → ℝ | x 0 ≤ 1}` containing the line `{0} × ℝ`), the extreme-point set is empty. -/
theorem exists_non_lineFree_empty_extremePoints :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ),
      ¬ IsLineFreePolyhedron A b ∧
      (A.halfspacePolyhedron b).Nonempty ∧
      Set.extremePoints ℝ (A.halfspacePolyhedron b) = ∅ := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let b : Fin 1 → ℝ := ![1]
  have hMul : ∀ x : Fin 2 → ℝ, (A *ᵥ x) 0 = x 0 := fun x ↦ by
    simp [A, Matrix.mulVec, dotProduct]
  have hNotLine : ¬ IsLineFreePolyhedron A b := by
    intro hLine
    let d : Fin 2 → ℝ := ![0, 1]
    have hd1 : A *ᵥ d ≤ 0 := fun i ↦ by fin_cases i; simp [hMul, d]
    have hd2 : A *ᵥ (-d) ≤ 0 := fun i ↦ by fin_cases i; simp [hMul, d]
    have hd0 := congrFun (hLine d hd1 hd2) 1
    norm_num [d] at hd0
  have hne : (A.halfspacePolyhedron b).Nonempty := by
    refine ⟨![0, 0], (Matrix.mem_halfspacePolyhedron_iff).mpr fun i ↦ ?_⟩
    fin_cases i
    simp [hMul, b]
  have hempty : Set.extremePoints ℝ (A.halfspacePolyhedron b) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨_, hxExt⟩ := (Matrix.mem_extremePoints_halfspacePolyhedron_iff).mp hx
    let d : Fin 2 → ℝ := ![0, 1]
    have hd0 : d = 0 := hxExt d fun i _ ↦ by fin_cases i; simp [hMul, d]
    have h1 := congrFun hd0 1
    norm_num [d] at h1
  exact ⟨A, b, hNotLine, hne, hempty⟩

end Witnesses

end Optimization
