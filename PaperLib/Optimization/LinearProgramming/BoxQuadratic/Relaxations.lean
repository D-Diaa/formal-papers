module

public import Mathlib.Topology.Instances.Matrix
public import PaperLib.Optimization.LinearProgramming.BoxQuadratic.Defs

/-!
# RLT and SDP-RLT Relaxations and Induced Convex Underestimators

This module develops the Reformulation–Linearization Technique (`RLT`) and Semidefinite–RLT
(`SDP-RLT`) convex relaxations of box-constrained quadratic programs over a finite index type `ι`:

1. **Lifted quadratic objective and feasible sets**: `PaperLib.Optimization.liftedQuadObj`,
   `PaperLib.Optimization.liftedBoxSet` ($\mathcal{F}$), `PaperLib.Optimization.rltFeasibleSet`
   ($\mathcal{F}_R$, both in McCormick bound form and matrix-inequality form), and
   `PaperLib.Optimization.sdpRltFeasibleSet` ($\mathcal{F}_{RS}$), together with inclusions,
   convexity, compactness, and the unit-arrow Schur complement equivalence
   `PaperLib.Optimization.posSemidef_unitArrowMatrix_iff`.
2. **Relaxation optimal values and induced convex underestimators**: `PaperLib.Optimization.rltVal`
   ($\ell^*_R$), `PaperLib.Optimization.sdpRltVal` ($\ell^*_{RS}$), parametrized fiber slices
   `PaperLib.Optimization.rltSlice` and `PaperLib.Optimization.sdpRltSlice`, induced convex
   underestimators `PaperLib.Optimization.rltUnderest` ($\ell_R$) and
   `PaperLib.Optimization.sdpRltUnderest` ($\ell_{RS}$), convexity, continuity, reduced
   formulations, and the piecewise-linear closed form
   `PaperLib.Optimization.rltUnderest_eq_closed_form` /
   `PaperLib.Optimization.rltUnderest_eq_filter_sum`.

## Main definitions

- `PaperLib.Optimization.liftedBoxSet`, `PaperLib.Optimization.rltFeasibleSet`,
  `PaperLib.Optimization.sdpRltFeasibleSet`, `PaperLib.Optimization.unitArrowMatrix`.
- `PaperLib.Optimization.rltSlice`, `PaperLib.Optimization.sdpRltSlice`,
  `PaperLib.Optimization.liftedQuadObj`.
- `PaperLib.Optimization.rltVal`, `PaperLib.Optimization.sdpRltVal`,
  `PaperLib.Optimization.rltUnderest`, `PaperLib.Optimization.sdpRltUnderest`.

## Main results

- `PaperLib.Optimization.mem_rltFeasibleSet_iff_matrix_ineq`,
  `PaperLib.Optimization.convex_rltFeasibleSet`, `PaperLib.Optimization.convex_sdpRltFeasibleSet`,
  `PaperLib.Optimization.isCompact_rltFeasibleSet`,
  `PaperLib.Optimization.isCompact_sdpRltFeasibleSet`,
  `PaperLib.Optimization.posSemidef_unitArrowMatrix_iff`.
- `PaperLib.Optimization.rltVal_le_sdpRltVal`, `PaperLib.Optimization.sdpRltVal_le_boxQuadVal`,
  `PaperLib.Optimization.convexOn_rltUnderest`, `PaperLib.Optimization.convexOn_sdpRltUnderest`.
- `PaperLib.Optimization.rltVal_eq_sInf_rltUnderest`,
  `PaperLib.Optimization.sdpRltVal_eq_sInf_sdpRltUnderest`,
  `PaperLib.Optimization.rltUnderest_eq_closed_form`,
  `PaperLib.Optimization.rltUnderest_eq_filter_sum`,
  `PaperLib.Optimization.continuousOn_rltUnderest`,
  `PaperLib.Optimization.exists_isMinOn_rltUnderest`,
  `PaperLib.Optimization.exists_isMinOn_sdpRltUnderest`.

## References

- K. M. Anstreicher, *Semidefinite programming versus the reformulation-linearization technique
  for nonconvex quadratically constrained quadratic programming*, J. Global Optim. (2009),
  DOI: 10.1007/s10898-008-9372-0.
- S. Burer and A. N. Letchford, *On nonconvex quadratic programming with box constraints*,
  SIAM J. Optim. (2009), DOI: 10.1137/080729529.
- G. P. McCormick, *Computability of global solutions to factorable nonconvex programs: Part I —
  Convex underestimating problems*, Math. Program. (1976), DOI: 10.1007/bf01580665.
- H. D. Sherali and W. P. Adams, *A Reformulation-Linearization Technique for Solving Discrete and
  Continuous Nonconvex Problems*, Springer (1999), DOI: 10.1007/978-1-4757-4388-3.
- H. Wolkowicz, R. Saigal, and L. Vandenberghe, *Handbook of Semidefinite Programming*,
  Springer (2000), DOI: 10.1007/978-1-4615-4381-7.
-/

public section

open Matrix Set
open scoped BigOperators Topology

namespace PaperLib.Optimization

/-! ### Lifted Objective, RLT/SDP-RLT Feasible Sets, and Schur Complement -/

section LiftedFeasibleSets

variable {ι : Type*}

/-- Lifted rank-one box set $\mathcal{F} = \{(x, X) \in [0, 1]^\iota \times \mathcal{S}^\iota :
X = x x^\top\}$. -/
@[expose] def liftedBoxSet (ι : Type*) : Set ((ι → ℝ) × Matrix ι ι ℝ) :=
  {p | p.1 ∈ unitHypercube ι ∧ p.2.IsSymm ∧ ∀ i j, p.2 i j = p.1 i * p.1 j}

/-- Definitional equality for `PaperLib.Optimization.liftedBoxSet`. -/
lemma liftedBoxSet_def (ι : Type*) :
    liftedBoxSet ι = {p : (ι → ℝ) × Matrix ι ι ℝ |
      p.1 ∈ unitHypercube ι ∧ p.2.IsSymm ∧ ∀ i j, p.2 i j = p.1 i * p.1 j} := rfl

/-- Membership in `PaperLib.Optimization.liftedBoxSet ι`. -/
@[grind =] lemma mem_liftedBoxSet_iff {x : ι → ℝ} {X : Matrix ι ι ℝ} :
    (x, X) ∈ liftedBoxSet ι ↔ x ∈ unitHypercube ι ∧ X.IsSymm ∧ ∀ i j, X i j = x i * x j := .rfl

/-- RLT McCormick feasible set $\mathcal{F}_R = \{(x, X) \in [0, 1]^\iota \times \mathcal{S}^\iota
: \max(x_i + x_j - 1, 0) \le X_{ij} \le \min(x_i, x_j)\}$. -/
@[expose] def rltFeasibleSet (ι : Type*) : Set ((ι → ℝ) × Matrix ι ι ℝ) :=
  {p | p.1 ∈ unitHypercube ι ∧ p.2.IsSymm ∧
    ∀ i j, max (p.1 i + p.1 j - 1) 0 ≤ p.2 i j ∧ p.2 i j ≤ min (p.1 i) (p.1 j)}

/-- Definitional equality for `PaperLib.Optimization.rltFeasibleSet`. -/
lemma rltFeasibleSet_def (ι : Type*) :
    rltFeasibleSet ι = {p : (ι → ℝ) × Matrix ι ι ℝ |
      p.1 ∈ unitHypercube ι ∧ p.2.IsSymm ∧
        ∀ i j, max (p.1 i + p.1 j - 1) 0 ≤ p.2 i j ∧ p.2 i j ≤ min (p.1 i) (p.1 j)} := rfl

/-- Membership in `PaperLib.Optimization.rltFeasibleSet ι`. -/
@[grind =] lemma mem_rltFeasibleSet_iff {x : ι → ℝ} {X : Matrix ι ι ℝ} :
    (x, X) ∈ rltFeasibleSet ι ↔
      x ∈ unitHypercube ι ∧ X.IsSymm ∧
        ∀ i j, max (x i + x j - 1) 0 ≤ X i j ∧ X i j ≤ min (x i) (x j) := .rfl

/-- SDP-RLT feasible set $\mathcal{F}_{RS} = \{(x, X) \in \mathcal{F}_R :
X - x x^\top \succeq 0\}$. -/
@[expose] def sdpRltFeasibleSet (ι : Type*) : Set ((ι → ℝ) × Matrix ι ι ℝ) :=
  {p | p ∈ rltFeasibleSet ι ∧ (p.2 - Matrix.vecMulVec p.1 p.1).PosSemidef}

/-- Definitional equality for `PaperLib.Optimization.sdpRltFeasibleSet`. -/
lemma sdpRltFeasibleSet_def (ι : Type*) :
    sdpRltFeasibleSet ι = {p : (ι → ℝ) × Matrix ι ι ℝ |
      p ∈ rltFeasibleSet ι ∧ (p.2 - Matrix.vecMulVec p.1 p.1).PosSemidef} := rfl

/-- Membership in `PaperLib.Optimization.sdpRltFeasibleSet ι`. -/
@[simp, grind =] lemma mem_sdpRltFeasibleSet_iff {x : ι → ℝ} {X : Matrix ι ι ℝ} :
    (x, X) ∈ sdpRltFeasibleSet ι ↔
      (x, X) ∈ rltFeasibleSet ι ∧ (X - Matrix.vecMulVec x x).PosSemidef := .rfl

/-- Equivalent entrywise linear-inequality description of
`PaperLib.Optimization.rltFeasibleSet ι`: `0 ≤ x ≤ e`, `Xᵀ = X`,
`X - x eᵀ - e xᵀ + e eᵀ ≥ 0`, `-X + e xᵀ ≥ 0`, and `X ≥ 0`. -/
theorem mem_rltFeasibleSet_iff_matrix_ineq {x : ι → ℝ} {X : Matrix ι ι ℝ} :
    (x, X) ∈ rltFeasibleSet ι ↔
      x ∈ unitHypercube ι ∧ X.IsSymm ∧
        (∀ i j, 0 ≤ X i j - x i - x j + 1) ∧
        (∀ i j, 0 ≤ x j - X i j) ∧
        (∀ i j, 0 ≤ X i j) := by
  rw [mem_rltFeasibleSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hsymm ↦ ⟨fun h ↦ ?_, fun ⟨h1, h2, h3⟩ i j ↦ ?_⟩
  · refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · linarith [(max_le_iff.mp (h i j).1).1]
    · linarith [(h i j).2, min_le_right (x i) (x j)]
    · exact (le_max_right (x i + x j - 1) 0).trans (h i j).1
  · refine ⟨max_le (by linarith [h1 i j]) (h3 i j), le_min ?_ (by linarith [h2 i j])⟩
    have hij : X i j = X j i := hsymm.apply j i
    linarith [h2 j i]

/-- Every rank-one pair `(x, x xᵀ)` with `x ∈ unitHypercube ι` belongs to `sdpRltFeasibleSet ι`. -/
theorem liftedBoxSet_subset_sdpRltFeasibleSet (ι : Type*) :
    liftedBoxSet ι ⊆ sdpRltFeasibleSet ι := by
  rintro ⟨x, X⟩ hp
  rw [mem_liftedBoxSet_iff] at hp
  obtain ⟨hx, hsymm, hprod⟩ := hp
  rw [mem_sdpRltFeasibleSet_iff, mem_rltFeasibleSet_iff]
  refine ⟨⟨hx, hsymm, fun i j ↦ ?_⟩, ?_⟩
  · rw [hprod i j]
    obtain ⟨hxi0, hxi1⟩ := hx i
    obtain ⟨hxj0, hxj1⟩ := hx j
    exact ⟨max_le (by nlinarith) (by nlinarith), le_min (by nlinarith) (by nlinarith)⟩
  · have hsub : X - Matrix.vecMulVec x x = 0 := by
      ext i j
      simp [Matrix.vecMulVec_apply, hprod i j]
    rw [hsub]
    exact Matrix.PosSemidef.zero

/-- Every SDP-RLT feasible pair is RLT feasible. -/
theorem sdpRltFeasibleSet_subset_rltFeasibleSet (ι : Type*) :
    sdpRltFeasibleSet ι ⊆ rltFeasibleSet ι :=
  fun _ hp ↦ hp.1

/-- Every rank-one pair `(x, x xᵀ)` with `x ∈ unitHypercube ι` belongs to `rltFeasibleSet ι`. -/
theorem liftedBoxSet_subset_rltFeasibleSet (ι : Type*) :
    liftedBoxSet ι ⊆ rltFeasibleSet ι :=
  (liftedBoxSet_subset_sdpRltFeasibleSet ι).trans (sdpRltFeasibleSet_subset_rltFeasibleSet ι)

/-- The RLT feasible set `PaperLib.Optimization.rltFeasibleSet ι` is convex. -/
theorem convex_rltFeasibleSet (ι : Type*) : Convex ℝ (rltFeasibleSet ι) := by
  rintro ⟨x₁, X₁⟩ ⟨hx₁, hs₁, hb₁⟩ ⟨x₂, X₂⟩ ⟨hx₂, hs₂, hb₂⟩ a b ha hb hab
  refine ⟨convex_unitHypercube ι hx₁ hx₂ ha hb hab, (hs₁.smul a).add (hs₂.smul b), fun i j ↦ ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · have h1 : x₁ i + x₁ j - 1 ≤ X₁ i j := (le_max_left _ _).trans (hb₁ i j).1
    have h2 : x₂ i + x₂ j - 1 ≤ X₂ i j := (le_max_left _ _).trans (hb₂ i j).1
    nlinarith
  · have h1 : 0 ≤ X₁ i j := (le_max_right _ _).trans (hb₁ i j).1
    have h2 : 0 ≤ X₂ i j := (le_max_right _ _).trans (hb₂ i j).1
    nlinarith
  · have h1 : X₁ i j ≤ x₁ i := (hb₁ i j).2.trans (min_le_left _ _)
    have h2 : X₂ i j ≤ x₂ i := (hb₂ i j).2.trans (min_le_left _ _)
    nlinarith
  · have h1 : X₁ i j ≤ x₁ j := (hb₁ i j).2.trans (min_le_right _ _)
    have h2 : X₂ i j ≤ x₂ j := (hb₂ i j).2.trans (min_le_right _ _)
    nlinarith

/-- The SDP-RLT feasible set `PaperLib.Optimization.sdpRltFeasibleSet ι` is convex. -/
theorem convex_sdpRltFeasibleSet (ι : Type*) : Convex ℝ (sdpRltFeasibleSet ι) := by
  classical
  rintro ⟨x₁, X₁⟩ ⟨hr₁, hp₁⟩ ⟨x₂, X₂⟩ ⟨hr₂, hp₂⟩ a b ha hb hab
  refine ⟨convex_rltFeasibleSet ι hr₁ hr₂ ha hb hab, ?_⟩
  have hs : ((a • X₁ + b • X₂) - Matrix.vecMulVec (a • x₁ + b • x₂) (a • x₁ + b • x₂)).IsSymm :=
    ((hr₁.2.1.smul a).add (hr₂.2.1.smul b)).sub (by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm])
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hs, fun y ↦ ?_⟩
  have hquad_id : ∀ (x : ι → ℝ) (X : Matrix ι ι ℝ),
      (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (X - Matrix.vecMulVec x x) i j * yj) =
        (∑ i ∈ y.support, ∑ j ∈ y.support, y i * X i j * y j) -
          (∑ i ∈ y.support, x i * y i) ^ 2 := by
    intro x X
    simp only [Finsupp.sum, star_trivial, Matrix.sub_apply, Matrix.vecMulVec_apply]
    have hterm : ∀ i j : ι, y i * (X i j - x i * x j) * y j =
        y i * X i j * y j - (x i * y i) * (x j * y j) := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, sq, Finset.sum_mul, Finset.mul_sum]
  have hq₁ := hp₁.2 y
  have hq₂ := hp₂.2 y
  rw [hquad_id] at hq₁ hq₂
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  rw [hquad_id]
  have hlinX : (∑ i ∈ y.support, ∑ j ∈ y.support, y i * (a • X₁ + b • X₂) i j * y j) =
      a * (∑ i ∈ y.support, ∑ j ∈ y.support, y i * X₁ i j * y j) +
        b * (∑ i ∈ y.support, ∑ j ∈ y.support, y i * X₂ i j * y j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ i j : ι, y i * (a * X₁ i j + b * X₂ i j) * y j =
        a * (y i * X₁ i j * y j) + b * (y i * X₂ i j * y j) := fun i j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlinx : (∑ i ∈ y.support, (a • x₁ + b • x₂) i * y i) =
      a * (∑ i ∈ y.support, x₁ i * y i) + b * (∑ i ∈ y.support, x₂ i * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hlinX, hlinx]
  set L₁ := ∑ i ∈ y.support, x₁ i * y i
  set L₂ := ∑ i ∈ y.support, x₂ i * y i
  have hsq : a * L₁ ^ 2 + b * L₂ ^ 2 - (a * L₁ + b * L₂) ^ 2 = a * b * (L₁ - L₂) ^ 2 := by
    calc a * L₁ ^ 2 + b * L₂ ^ 2 - (a * L₁ + b * L₂) ^ 2
        = a * (a + b) * L₁ ^ 2 + b * (a + b) * L₂ ^ 2 - (a * L₁ + b * L₂) ^ 2 := by
            rw [hab, mul_one, mul_one]
      _ = a * b * (L₁ - L₂) ^ 2 := by ring
  have hdiff_nn : 0 ≤ a * b * (L₁ - L₂) ^ 2 := by positivity
  nlinarith

/-- For any index type `ι`, `PaperLib.Optimization.rltFeasibleSet ι` is compact by Tychonoff's
theorem. -/
theorem isCompact_rltFeasibleSet {ι : Type*} : IsCompact (rltFeasibleSet ι) := by
  let boxMat : Set (Matrix ι ι ℝ) := {X | ∀ i j, 0 ≤ X i j ∧ X i j ≤ 1}
  have hboxMat_eq : boxMat =
      Set.univ.pi (fun _ : ι ↦ Set.univ.pi (fun _ : ι ↦ Set.Icc (0 : ℝ) 1)) := by
    ext X
    exact ⟨fun h i _ j _ ↦ h i j, fun h i j ↦ h i trivial j trivial⟩
  have hboxMat_compact : IsCompact boxMat := by
    rw [hboxMat_eq]
    exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : rltFeasibleSet ι ⊆ unitHypercube ι ×ˢ boxMat := by
    rintro ⟨x, X⟩ ⟨hx, _, hb⟩
    refine ⟨hx, fun i j ↦ ?_⟩
    exact ⟨(le_max_right _ _).trans (hb i j).1,
      (hb i j).2.trans ((min_le_left _ _).trans (hx i).2)⟩
  have hentry : ∀ i j : ι, Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ p.2 i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  have hxcont : ∀ i : ι, Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ p.1 i) :=
    fun i ↦ (continuous_apply i).comp continuous_fst
  have hclosed : IsClosed (rltFeasibleSet ι) := by
    rw [show rltFeasibleSet ι =
        (unitHypercube ι ×ˢ Set.univ) ∩
        (⋂ (i : ι) (j : ι), {p : (ι → ℝ) × Matrix ι ι ℝ | p.2 i j = p.2 j i}) ∩
        (⋂ (i : ι) (j : ι), {p : (ι → ℝ) × Matrix ι ι ℝ |
          max (p.1 i + p.1 j - 1) 0 ≤ p.2 i j}) ∩
        (⋂ (i : ι) (j : ι), {p : (ι → ℝ) × Matrix ι ι ℝ |
          p.2 i j ≤ min (p.1 i) (p.1 j)}) by
      ext ⟨x, X⟩
      simp only [mem_rltFeasibleSet_iff, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hs, hb⟩ ↦ ⟨⟨⟨hx, fun i j ↦ hs.apply j i⟩, fun i j ↦ (hb i j).1⟩,
        fun i j ↦ (hb i j).2⟩, fun ⟨⟨⟨hx, hs⟩, hlo⟩, hhi⟩ ↦
        ⟨hx, Matrix.ext fun i j ↦ hs j i, fun i j ↦ ⟨hlo i j, hhi i j⟩⟩⟩]
    refine (((isClosed_unitHypercube ι).prod isClosed_univ).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq (hentry i j) (hentry j i))).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (((hxcont i).add (hxcont j)).sub continuous_const |>.max continuous_const)
          (hentry i j)) |>.inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le (hentry i j) ((hxcont i).min (hxcont j)))
  exact (isCompact_unitHypercube.prod hboxMat_compact).of_isClosed_subset hclosed hsub

/-- For any index type `ι`, `PaperLib.Optimization.sdpRltFeasibleSet ι` is compact. -/
theorem isCompact_sdpRltFeasibleSet {ι : Type*} : IsCompact (sdpRltFeasibleSet ι) := by
  have hcont : Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ p.2 - Matrix.vecMulVec p.1 p.1) := by
    refine continuous_snd.sub (continuous_matrix fun i j ↦ ?_)
    exact ((continuous_apply i).comp continuous_fst).mul ((continuous_apply j).comp continuous_fst)
  have hpsd_closed : IsClosed {A : Matrix ι ι ℝ | A.PosSemidef} := by
    have heq : {A : Matrix ι ι ℝ | A.PosSemidef} =
        (⋂ (i : ι) (j : ι), {A : Matrix ι ι ℝ | A j i = A i j}) ∩
        (⋂ y : ι →₀ ℝ, {A : Matrix ι ι ℝ |
          0 ≤ ∑ i ∈ y.support, ∑ j ∈ y.support, y i * A i j * y j}) := by
      ext A
      simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · intro hA
        refine ⟨fun i j ↦ hA.isHermitian.apply i j, fun y ↦ ?_⟩
        simpa only [Finsupp.sum, star_trivial] using hA.2 y
      · rintro ⟨hsymm, hnn⟩
        refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ hsymm i j), fun y ↦ ?_⟩
        simpa only [Finsupp.sum, star_trivial] using hnn y
    have hentry : ∀ i j : ι, Continuous fun A : Matrix ι ι ℝ ↦ A i j :=
      fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hentry j i) (hentry i j)).inter ?_
    refine isClosed_iInter fun y ↦ isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_const.mul (hentry i j)).mul continuous_const
  exact isCompact_rltFeasibleSet.inter_right (hpsd_closed.preimage hcont)

/-- Unit-arrow block matrix $\begin{bmatrix} 1 & x^\top \\ x & X \end{bmatrix}$ on `Unit ⊕ ι`. -/
@[expose] def unitArrowMatrix (x : ι → ℝ) (X : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit x)
    (Matrix.replicateRow Unit x)ᵀ X

/-- Definitional formula for `PaperLib.Optimization.unitArrowMatrix`. -/
lemma unitArrowMatrix_def (x : ι → ℝ) (X : Matrix ι ι ℝ) :
    unitArrowMatrix x X =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.replicateRow Unit x)
        (Matrix.replicateRow Unit x)ᵀ X := rfl

/-- Top-left `(inl (), inl ())` entry of `PaperLib.Optimization.unitArrowMatrix x X` is `1`. -/
@[simp, grind =] lemma unitArrowMatrix_inl_inl (x : ι → ℝ) (X : Matrix ι ι ℝ) (a b : Unit) :
    unitArrowMatrix x X (Sum.inl a) (Sum.inl b) = 1 := by
  rw [Subsingleton.elim a (), Subsingleton.elim b ()]; simp [unitArrowMatrix_def]

/-- Top-right `(inl (), inr j)` entry of `PaperLib.Optimization.unitArrowMatrix x X` is `x j`. -/
@[simp, grind =] lemma unitArrowMatrix_inl_inr (x : ι → ℝ) (X : Matrix ι ι ℝ) (a : Unit) (j : ι) :
    unitArrowMatrix x X (Sum.inl a) (Sum.inr j) = x j := by simp [unitArrowMatrix_def]

/-- Bottom-left `(inr i, inl ())` entry of `PaperLib.Optimization.unitArrowMatrix x X` is `x i`. -/
@[simp, grind =] lemma unitArrowMatrix_inr_inl (x : ι → ℝ) (X : Matrix ι ι ℝ) (i : ι) (b : Unit) :
    unitArrowMatrix x X (Sum.inr i) (Sum.inl b) = x i := by simp [unitArrowMatrix_def]

/-- Bottom-right `(inr i, inr j)` entry of `PaperLib.Optimization.unitArrowMatrix x X` is
`X i j`. -/
@[simp, grind =] lemma unitArrowMatrix_inr_inr (x : ι → ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    unitArrowMatrix x X (Sum.inr i) (Sum.inr j) = X i j := by simp [unitArrowMatrix_def]

/-- Symmetry of `PaperLib.Optimization.unitArrowMatrix x X` is equivalent to symmetry of `X`. -/
@[simp] theorem isSymm_unitArrowMatrix_iff {x : ι → ℝ} {X : Matrix ι ι ℝ} :
    (unitArrowMatrix x X).IsSymm ↔ X.IsSymm := by
  rw [unitArrowMatrix_def, Matrix.isSymm_fromBlocks_iff]
  simp [Matrix.isSymm_one]

/-- **Schur complement characterization**: for any finite index type `ι`, `X - x xᵀ succeq 0` if
and only if `unitArrowMatrix x X succeq 0`. -/
theorem posSemidef_unitArrowMatrix_iff [Finite ι] {x : ι → ℝ} {X : Matrix ι ι ℝ} :
    (unitArrowMatrix x X).PosSemidef ↔ (X - Matrix.vecMulVec x x).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsymm_vec : (Matrix.vecMulVec x x).IsSymm := by
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  have hquad : ∀ (a : ℝ) (y : ι → ℝ),
      star (Sum.elim (fun _ : Unit ↦ a) y) ⬝ᵥ
          (unitArrowMatrix x X *ᵥ Sum.elim (fun _ : Unit ↦ a) y) =
        (a + x ⬝ᵥ y) ^ 2 + star y ⬝ᵥ ((X - Matrix.vecMulVec x x) *ᵥ y) := by
    intro a y
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, unitArrowMatrix_inl_inl, unitArrowMatrix_inl_inr,
      unitArrowMatrix_inr_inl, unitArrowMatrix_inr_inr, Matrix.sub_apply, Matrix.vecMulVec_apply]
    have hmul : ∀ i : ι,
        y i * (x i * a + ∑ j : ι, X i j * y j) =
          a * (y i * x i) + y i * ∑ j : ι, X i j * y j := fun i ↦ by ring
    have hsub : ∀ i : ι,
        y i * ∑ j : ι, (X i j - x i * x j) * y j =
          y i * ∑ j : ι, X i j * y j - (x i * y i) * ∑ j : ι, x j * y j := fun i ↦ by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, mul_assoc, ← Finset.mul_sum]
      ring
    simp_rw [hmul, hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    have hcomm : ∑ i : ι, y i * x i = ∑ i : ι, x i * y i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  constructor
  · rintro ⟨hH, hnn⟩
    have hX : X.IsSymm := isSymm_unitArrowMatrix_iff.mp (Matrix.isHermitian_iff_isSymm.mp hH)
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hX.sub hsymm_vec), fun y ↦ ?_⟩
    have h := hnn (Sum.elim (fun _ : Unit ↦ -(x ⬝ᵥ y)) y)
    rw [hquad] at h
    simpa using h
  · rintro ⟨hH, hnn⟩
    have hXsub : (X - Matrix.vecMulVec x x).IsSymm := Matrix.isHermitian_iff_isSymm.mp hH
    have hX : X.IsSymm := by
      have := hXsub.add hsymm_vec
      simpa using this
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_unitArrowMatrix_iff.mpr hX), fun v ↦ ?_⟩
    have hv : v = Sum.elim (fun _ : Unit ↦ v (Sum.inl ())) (fun i ↦ v (Sum.inr i)) := by
      ext (⟨⟩ | i) <;> rfl
    rw [hv, hquad]
    exact add_nonneg (sq_nonneg _) (hnn _)

/-- Parametrized RLT fiber $\mathcal{F}_R(\hat x) = \{(x, X) \in \mathcal{F}_R : x = \hat x\}$. -/
@[expose] def rltSlice (x : ι → ℝ) : Set ((ι → ℝ) × Matrix ι ι ℝ) :=
  {p ∈ rltFeasibleSet ι | p.1 = x}

/-- Parametrized SDP-RLT fiber
$\mathcal{F}_{RS}(\hat x) = \{(x, X) \in \mathcal{F}_{RS} : x = \hat x\}$. -/
@[expose] def sdpRltSlice (x : ι → ℝ) : Set ((ι → ℝ) × Matrix ι ι ℝ) :=
  {p ∈ sdpRltFeasibleSet ι | p.1 = x}

/-- Definitional equality for `PaperLib.Optimization.rltSlice`. -/
lemma rltSlice_def (x : ι → ℝ) :
    rltSlice x = {p ∈ rltFeasibleSet ι | p.1 = x} := rfl

/-- Definitional equality for `PaperLib.Optimization.sdpRltSlice`. -/
lemma sdpRltSlice_def (x : ι → ℝ) :
    sdpRltSlice x = {p ∈ sdpRltFeasibleSet ι | p.1 = x} := rfl

/-- Membership in `PaperLib.Optimization.rltSlice x`. -/
@[simp, grind =] lemma mem_rltSlice_iff {x y : ι → ℝ} {X : Matrix ι ι ℝ} :
    (y, X) ∈ rltSlice x ↔ (y, X) ∈ rltFeasibleSet ι ∧ y = x := .rfl

/-- Membership in `PaperLib.Optimization.sdpRltSlice x`. -/
@[simp, grind =] lemma mem_sdpRltSlice_iff {x y : ι → ℝ} {X : Matrix ι ι ℝ} :
    (y, X) ∈ sdpRltSlice x ↔ (y, X) ∈ sdpRltFeasibleSet ι ∧ y = x := .rfl

/-- Every `PaperLib.Optimization.sdpRltSlice x` is a subset of
`PaperLib.Optimization.rltSlice x`. -/
theorem sdpRltSlice_subset_rltSlice (x : ι → ℝ) : sdpRltSlice x ⊆ rltSlice x :=
  fun _ hp ↦ ⟨hp.1.1, hp.2⟩

/-- Rank-one point `(x, x xᵀ)` lies in `PaperLib.Optimization.sdpRltSlice x` when
`x ∈ unitHypercube ι`. -/
theorem vecMulVec_mem_sdpRltSlice {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    (x, Matrix.vecMulVec x x) ∈ sdpRltSlice x :=
  ⟨liftedBoxSet_subset_sdpRltFeasibleSet ι
    ⟨hx, by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun _ _ ↦ rfl⟩, rfl⟩

/-- Rank-one point `(x, x xᵀ)` lies in `PaperLib.Optimization.rltSlice x` when
`x ∈ unitHypercube ι`. -/
theorem vecMulVec_mem_rltSlice {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    (x, Matrix.vecMulVec x x) ∈ rltSlice x :=
  sdpRltSlice_subset_rltSlice x (vecMulVec_mem_sdpRltSlice hx)

/-- Union of `PaperLib.Optimization.rltSlice x` over `x ∈ unitHypercube ι` equals
`PaperLib.Optimization.rltFeasibleSet ι`. -/
theorem iUnion_rltSlice_eq (ι : Type*) :
    (⋃ x ∈ unitHypercube ι, rltSlice x) = rltFeasibleSet ι := by
  ext ⟨y, X⟩
  simp only [mem_iUnion, mem_rltSlice_iff]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨y, h.1, h, rfl⟩⟩

/-- Union of `PaperLib.Optimization.sdpRltSlice x` over `x ∈ unitHypercube ι` equals
`PaperLib.Optimization.sdpRltFeasibleSet ι`. -/
theorem iUnion_sdpRltSlice_eq (ι : Type*) :
    (⋃ x ∈ unitHypercube ι, sdpRltSlice x) = sdpRltFeasibleSet ι := by
  ext ⟨y, X⟩
  simp only [mem_iUnion, mem_sdpRltSlice_iff]
  exact ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨y, h.1.1, h, rfl⟩⟩

/-- Every fiber `PaperLib.Optimization.rltSlice x` is compact. -/
theorem isCompact_rltSlice (x : ι → ℝ) : IsCompact (rltSlice x) :=
  isCompact_rltFeasibleSet.inter_right (isClosed_singleton.preimage continuous_fst)

/-- Every fiber `PaperLib.Optimization.sdpRltSlice x` is compact. -/
theorem isCompact_sdpRltSlice (x : ι → ℝ) : IsCompact (sdpRltSlice x) :=
  isCompact_sdpRltFeasibleSet.inter_right (isClosed_singleton.preimage continuous_fst)

end LiftedFeasibleSets

/-! ### Relaxation Values, Slices, and Convex Underestimators -/

section RelaxationUnderestimators

variable {ι : Type*} [Fintype ι]

/-- Lifted linear objective $\frac{1}{2} \langle Q, X \rangle + c^\top x$. -/
@[expose] noncomputable def liftedQuadObj (Q : Matrix ι ι ℝ) (c x : ι → ℝ) (X : Matrix ι ι ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Qᵀ * X).trace + c ⬝ᵥ x

/-- Definitional formula for `PaperLib.Optimization.liftedQuadObj`. -/
lemma liftedQuadObj_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) (X : Matrix ι ι ℝ) :
    liftedQuadObj Q c x X = (1 / 2 : ℝ) * (Qᵀ * X).trace + c ⬝ᵥ x := rfl

/-- Entrywise double-sum formula for `PaperLib.Optimization.liftedQuadObj`. -/
theorem liftedQuadObj_eq_sum (Q : Matrix ι ι ℝ) (c x : ι → ℝ) (X : Matrix ι ι ℝ) :
    liftedQuadObj Q c x X =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Q i j * X i j + c ⬝ᵥ x := by
  rw [liftedQuadObj_def]
  congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- When `Q` is symmetric, `(Qᵀ * X).trace = (Q * X).trace` in
`PaperLib.Optimization.liftedQuadObj`. -/
theorem liftedQuadObj_eq_trace_mul_of_isSymm {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (c x : ι → ℝ) (X : Matrix ι ι ℝ) :
    liftedQuadObj Q c x X = (1 / 2 : ℝ) * (Q * X).trace + c ⬝ᵥ x := by
  rw [liftedQuadObj_def, hQ.eq]

/-- Evaluating `PaperLib.Optimization.liftedQuadObj` on rank-one `Matrix.vecMulVec x x` recovers
`PaperLib.Optimization.boxQuadObj Q c x`. -/
@[simp, grind =] theorem liftedQuadObj_vecMulVec_self (Q : Matrix ι ι ℝ) (c x : ι → ℝ) :
    liftedQuadObj Q c x (Matrix.vecMulVec x x) = boxQuadObj Q c x := by
  rw [liftedQuadObj_eq_sum, boxQuadObj_def]
  congr 2
  simp only [Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Continuity of `PaperLib.Optimization.liftedQuadObj Q c` on `(ι → ℝ) × Matrix ι ι ℝ`. -/
theorem continuous_liftedQuadObj (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    Continuous (fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) := by
  simp only [funext fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj_eq_sum Q c p.1 p.2]
  refine (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)))).add ?_
  exact continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_fst)

/-- Optimal value $\ell^*_R$ of the RLT relaxation `(R)`. -/
@[expose] noncomputable def rltVal (Q : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' rltFeasibleSet ι)

/-- Definitional formula for `PaperLib.Optimization.rltVal`. -/
lemma rltVal_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    rltVal Q c =
      sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' rltFeasibleSet ι) := rfl

/-- Optimal value $\ell^*_{RS}$ of the SDP-RLT relaxation `(RS)`. -/
@[expose] noncomputable def sdpRltVal (Q : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' sdpRltFeasibleSet ι)

/-- Definitional formula for `PaperLib.Optimization.sdpRltVal`. -/
lemma sdpRltVal_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    sdpRltVal Q c =
      sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦
        liftedQuadObj Q c p.1 p.2) '' sdpRltFeasibleSet ι) :=
  rfl

private lemma zero_mem_liftedBoxSet (ι : Type*) :
    ((0 : ι → ℝ), (0 : Matrix ι ι ℝ)) ∈ liftedBoxSet ι :=
  ⟨zero_mem_unitHypercube ι, Matrix.isSymm_zero, fun _ _ ↦ by simp⟩

/-- The RLT relaxation `(R)` attains its minimum on `PaperLib.Optimization.rltFeasibleSet ι`. -/
theorem exists_isMinOn_rltFeasibleSet (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    ∃ p ∈ rltFeasibleSet ι,
      IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2) (rltFeasibleSet ι) p :=
  isCompact_rltFeasibleSet.exists_isMinOn
    ⟨(0, 0), liftedBoxSet_subset_rltFeasibleSet ι (zero_mem_liftedBoxSet ι)⟩
    (continuous_liftedQuadObj Q c).continuousOn

/-- The SDP-RLT relaxation `(RS)` attains its minimum on
`PaperLib.Optimization.sdpRltFeasibleSet ι`. -/
theorem exists_isMinOn_sdpRltFeasibleSet (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    ∃ p ∈ sdpRltFeasibleSet ι,
      IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2)
        (sdpRltFeasibleSet ι) p :=
  isCompact_sdpRltFeasibleSet.exists_isMinOn
    ⟨(0, 0), liftedBoxSet_subset_sdpRltFeasibleSet ι (zero_mem_liftedBoxSet ι)⟩
    (continuous_liftedQuadObj Q c).continuousOn

/-- For every `(x, X) ∈ PaperLib.Optimization.rltFeasibleSet ι`,
`rltVal Q c ≤ liftedQuadObj Q c x X`. -/
theorem rltVal_le_of_mem {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ rltFeasibleSet ι) :
    rltVal Q c ≤ liftedQuadObj Q c x X :=
  csInf_le (isCompact_rltFeasibleSet.image (continuous_liftedQuadObj Q c)).bddBelow
    ⟨(x, X), hp, rfl⟩

/-- For every `(x, X) ∈ PaperLib.Optimization.sdpRltFeasibleSet ι`,
`sdpRltVal Q c ≤ liftedQuadObj Q c x X`. -/
theorem sdpRltVal_le_of_mem {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ sdpRltFeasibleSet ι) :
    sdpRltVal Q c ≤ liftedQuadObj Q c x X :=
  csInf_le (isCompact_sdpRltFeasibleSet.image (continuous_liftedQuadObj Q c)).bddBelow
    ⟨(x, X), hp, rfl⟩

/-- Characterization of RLT optimality in terms of `PaperLib.Optimization.rltVal`. -/
theorem isMinOn_rltFeasibleSet_iff_eq_rltVal {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ rltFeasibleSet ι) :
    IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2)
        (rltFeasibleSet ι) (x, X) ↔
      liftedQuadObj Q c x X = rltVal Q c := by
  refine ⟨fun hmin ↦ le_antisymm ?_ (rltVal_le_of_mem hp),
    fun heq _ hq ↦ by dsimp only; rw [heq]; exact rltVal_le_of_mem hq⟩
  exact le_csInf ((Set.Nonempty.image _
    ⟨(0, 0), liftedBoxSet_subset_rltFeasibleSet ι (zero_mem_liftedBoxSet ι)⟩))
    (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)

/-- Characterization of SDP-RLT optimality in terms of `PaperLib.Optimization.sdpRltVal`. -/
theorem isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal {Q : Matrix ι ι ℝ} {c x : ι → ℝ}
    {X : Matrix ι ι ℝ} (hp : (x, X) ∈ sdpRltFeasibleSet ι) :
    IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2)
        (sdpRltFeasibleSet ι) (x, X) ↔
      liftedQuadObj Q c x X = sdpRltVal Q c := by
  refine ⟨fun hmin ↦ le_antisymm ?_ (sdpRltVal_le_of_mem hp),
    fun heq _ hq ↦ by dsimp only; rw [heq]; exact sdpRltVal_le_of_mem hq⟩
  exact le_csInf ((Set.Nonempty.image _
    ⟨(0, 0), liftedBoxSet_subset_sdpRltFeasibleSet ι (zero_mem_liftedBoxSet ι)⟩))
    (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)

/-- Relaxation ordering $\ell^*_R \le \ell^*_{RS}$. -/
theorem rltVal_le_sdpRltVal (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    rltVal Q c ≤ sdpRltVal Q c := by
  obtain ⟨⟨x, X⟩, hp, hmin⟩ := exists_isMinOn_sdpRltFeasibleSet Q c
  rw [← (isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hp).mp hmin]
  exact rltVal_le_of_mem (sdpRltFeasibleSet_subset_rltFeasibleSet ι hp)

/-- Relaxation ordering $\ell^*_{RS} \le \ell^*$. -/
theorem sdpRltVal_le_boxQuadVal (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    sdpRltVal Q c ≤ boxQuadVal Q c := by
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_boxQuadObj_unitHypercube Q c
  rw [← (isMinOn_boxQuadObj_iff_eq_boxQuadVal hx).mp hmin, ← liftedQuadObj_vecMulVec_self]
  exact sdpRltVal_le_of_mem (liftedBoxSet_subset_sdpRltFeasibleSet ι
    ⟨hx, by ext i j; simp [Matrix.vecMulVec_apply, mul_comm], fun _ _ ↦ rfl⟩)

/-- RLT convex underestimator $\ell_R(x) = \min_{(y, X) \in \mathcal{F}_R(x)}
\left(\frac{1}{2} \langle Q, X \rangle + c^\top y\right)$. -/
@[expose] noncomputable def rltUnderest (Q : Matrix ι ι ℝ) (c x : ι → ℝ) : ℝ :=
  sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' rltSlice x)

/-- SDP-RLT convex underestimator $\ell_{RS}(x) = \min_{(y, X) \in \mathcal{F}_{RS}(x)}
\left(\frac{1}{2} \langle Q, X \rangle + c^\top y\right)$. -/
@[expose] noncomputable def sdpRltUnderest (Q : Matrix ι ι ℝ) (c x : ι → ℝ) : ℝ :=
  sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' sdpRltSlice x)

/-- Definitional formula for `PaperLib.Optimization.rltUnderest`. -/
lemma rltUnderest_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) :
    rltUnderest Q c x =
      sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' rltSlice x) := rfl

/-- Definitional formula for `PaperLib.Optimization.sdpRltUnderest`. -/
lemma sdpRltUnderest_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) :
    sdpRltUnderest Q c x =
      sInf ((fun p : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c p.1 p.2) '' sdpRltSlice x) := rfl

/-- Attainment of `PaperLib.Optimization.rltUnderest Q c x` on
`PaperLib.Optimization.rltSlice x` for `x ∈ unitHypercube ι`. -/
theorem exists_isMinOn_rltSlice (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    ∃ p ∈ rltSlice x,
      IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2) (rltSlice x) p :=
  (isCompact_rltSlice x).exists_isMinOn ⟨(x, Matrix.vecMulVec x x), vecMulVec_mem_rltSlice hx⟩
    (continuous_liftedQuadObj Q c).continuousOn

/-- Attainment of `PaperLib.Optimization.sdpRltUnderest Q c x` on
`PaperLib.Optimization.sdpRltSlice x` for `x ∈ unitHypercube ι`. -/
theorem exists_isMinOn_sdpRltSlice (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    ∃ p ∈ sdpRltSlice x,
      IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2) (sdpRltSlice x) p :=
  (isCompact_sdpRltSlice x).exists_isMinOn ⟨(x, Matrix.vecMulVec x x), vecMulVec_mem_sdpRltSlice hx⟩
    (continuous_liftedQuadObj Q c).continuousOn

/-- Upper bound `rltUnderest Q c x ≤ liftedQuadObj Q c x X` for `(x, X) ∈ rltSlice x`. -/
theorem rltUnderest_le_of_mem {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ rltSlice x) :
    rltUnderest Q c x ≤ liftedQuadObj Q c x X :=
  csInf_le ((isCompact_rltSlice x).image (continuous_liftedQuadObj Q c)).bddBelow
    ⟨(x, X), hp, rfl⟩

/-- Upper bound `sdpRltUnderest Q c x ≤ liftedQuadObj Q c x X` for `(x, X) ∈ sdpRltSlice x`. -/
theorem sdpRltUnderest_le_of_mem {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ sdpRltSlice x) :
    sdpRltUnderest Q c x ≤ liftedQuadObj Q c x X :=
  csInf_le ((isCompact_sdpRltSlice x).image (continuous_liftedQuadObj Q c)).bddBelow
    ⟨(x, X), hp, rfl⟩

/-- Characterization of fiber minimizers for `PaperLib.Optimization.rltUnderest`. -/
theorem isMinOn_rltSlice_iff_eq {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ rltSlice x) :
    IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2) (rltSlice x) (x, X) ↔
      liftedQuadObj Q c x X = rltUnderest Q c x := by
  refine ⟨fun hmin ↦ le_antisymm ?_ (rltUnderest_le_of_mem hp), ?_⟩
  · exact le_csInf ⟨_, ⟨(x, X), hp, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)
  · rintro heq ⟨y, Y⟩ hq
    obtain rfl := hq.2; dsimp only; rw [heq]; exact rltUnderest_le_of_mem hq

/-- Characterization of fiber minimizers for `PaperLib.Optimization.sdpRltUnderest`. -/
theorem isMinOn_sdpRltSlice_iff_eq {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ sdpRltSlice x) :
    IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2)
        (sdpRltSlice x) (x, X) ↔
      liftedQuadObj Q c x X = sdpRltUnderest Q c x := by
  refine ⟨fun hmin ↦ le_antisymm ?_ (sdpRltUnderest_le_of_mem hp), ?_⟩
  · exact le_csInf ⟨_, ⟨(x, X), hp, rfl⟩⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hmin hq)
  · rintro heq ⟨y, Y⟩ hq
    obtain rfl := hq.2; dsimp only; rw [heq]; exact sdpRltUnderest_le_of_mem hq

/-- Pointwise underestimator chain $\ell_R(x) \le \ell_{RS}(x)$ for all $x \in [0, 1]^\iota$. -/
theorem rltUnderest_le_sdpRltUnderest (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    rltUnderest Q c x ≤ sdpRltUnderest Q c x := by
  obtain ⟨⟨y, X⟩, hp, hmin⟩ := exists_isMinOn_sdpRltSlice Q c hx
  obtain ⟨hmem, rfl⟩ := hp
  rw [← (isMinOn_sdpRltSlice_iff_eq ⟨hmem, rfl⟩).mp hmin]
  exact rltUnderest_le_of_mem ⟨hmem.1, rfl⟩

/-- Pointwise underestimator upper bound $\ell_{RS}(x) \le q(x)$ for all $x \in [0, 1]^\iota$. -/
theorem sdpRltUnderest_le_boxQuadObj (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    sdpRltUnderest Q c x ≤ boxQuadObj Q c x := by
  rw [← liftedQuadObj_vecMulVec_self]
  exact sdpRltUnderest_le_of_mem (vecMulVec_mem_sdpRltSlice hx)

/-- Pointwise RLT underestimator upper bound $\ell_R(x) \le q(x)$ for all $x \in [0, 1]^\iota$. -/
theorem rltUnderest_le_boxQuadObj (Q : Matrix ι ι ℝ) (c : ι → ℝ) {x : ι → ℝ}
    (hx : x ∈ unitHypercube ι) :
    rltUnderest Q c x ≤ boxQuadObj Q c x :=
  (rltUnderest_le_sdpRltUnderest Q c hx).trans (sdpRltUnderest_le_boxQuadObj Q c hx)

private lemma liftedQuadObj_combo_eq (Q : Matrix ι ι ℝ) (c y₁ y₂ : ι → ℝ) (X₁ X₂ : Matrix ι ι ℝ)
    (a b : ℝ) :
    liftedQuadObj Q c (a • y₁ + b • y₂) (a • X₁ + b • X₂) =
      a * liftedQuadObj Q c y₁ X₁ + b * liftedQuadObj Q c y₂ X₂ := by
  simp only [liftedQuadObj_eq_sum, dotProduct_add, dotProduct_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ i j : ι, Q i j * (a * X₁ i j + b * X₂ i j) =
      a * (Q i j * X₁ i j) + b * (Q i j * X₂ i j) := fun i j ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Convexity of `PaperLib.Optimization.rltUnderest Q c` on
`PaperLib.Optimization.unitHypercube ι`. -/
theorem convexOn_rltUnderest (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConvexOn ℝ (unitHypercube ι) (rltUnderest Q c) := by
  refine ⟨convex_unitHypercube ι, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨⟨y₁, X₁⟩, ⟨hmem₁, hy₁⟩, hmin₁⟩ := exists_isMinOn_rltSlice Q c hx₁
  obtain ⟨⟨y₂, X₂⟩, ⟨hmem₂, hy₂⟩, hmin₂⟩ := exists_isMinOn_rltSlice Q c hx₂
  simp only at hy₁ hy₂ ⊢; subst hy₁ hy₂
  have hle := rltUnderest_le_of_mem (Q := Q) (c := c)
    ⟨convex_rltFeasibleSet ι hmem₁ hmem₂ ha hb hab, rfl⟩
  simp only [Prod.smul_fst, Prod.smul_snd] at hle
  rw [liftedQuadObj_combo_eq, (isMinOn_rltSlice_iff_eq ⟨hmem₁, rfl⟩).mp hmin₁,
    (isMinOn_rltSlice_iff_eq ⟨hmem₂, rfl⟩).mp hmin₂] at hle
  exact hle

/-- Convexity of `PaperLib.Optimization.sdpRltUnderest Q c` on
`PaperLib.Optimization.unitHypercube ι`. -/
theorem convexOn_sdpRltUnderest (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    ConvexOn ℝ (unitHypercube ι) (sdpRltUnderest Q c) := by
  refine ⟨convex_unitHypercube ι, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨⟨y₁, X₁⟩, ⟨hmem₁, hy₁⟩, hmin₁⟩ := exists_isMinOn_sdpRltSlice Q c hx₁
  obtain ⟨⟨y₂, X₂⟩, ⟨hmem₂, hy₂⟩, hmin₂⟩ := exists_isMinOn_sdpRltSlice Q c hx₂
  simp only at hy₁ hy₂ ⊢; subst hy₁ hy₂
  have hle := sdpRltUnderest_le_of_mem (Q := Q) (c := c)
    ⟨convex_sdpRltFeasibleSet ι hmem₁ hmem₂ ha hb hab, rfl⟩
  simp only [Prod.smul_fst, Prod.smul_snd] at hle
  rw [liftedQuadObj_combo_eq, (isMinOn_sdpRltSlice_iff_eq ⟨hmem₁, rfl⟩).mp hmin₁,
    (isMinOn_sdpRltSlice_iff_eq ⟨hmem₂, rfl⟩).mp hmin₂] at hle
  exact hle

/-- Lower-bound characterization for `PaperLib.Optimization.rltUnderest Q c` on
`PaperLib.Optimization.unitHypercube ι`. -/
theorem rltVal_le_rltUnderest {Q : Matrix ι ι ℝ} {c x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    rltVal Q c ≤ rltUnderest Q c x := by
  obtain ⟨⟨y, X⟩, ⟨hmem, rfl⟩, hmin⟩ := exists_isMinOn_rltSlice Q c hx
  rw [← (isMinOn_rltSlice_iff_eq ⟨hmem, rfl⟩).mp hmin]; exact rltVal_le_of_mem hmem

/-- Lower-bound characterization for `PaperLib.Optimization.sdpRltUnderest Q c` on
`PaperLib.Optimization.unitHypercube ι`. -/
theorem sdpRltVal_le_sdpRltUnderest {Q : Matrix ι ι ℝ} {c x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    sdpRltVal Q c ≤ sdpRltUnderest Q c x := by
  obtain ⟨⟨y, X⟩, ⟨hmem, rfl⟩, hmin⟩ := exists_isMinOn_sdpRltSlice Q c hx
  rw [← (isMinOn_sdpRltSlice_iff_eq ⟨hmem, rfl⟩).mp hmin]; exact sdpRltVal_le_of_mem hmem

/-- Reduced formulation `(R1)`: $\ell^*_R = \inf_{x \in [0, 1]^\iota} \ell_R(x)$. -/
theorem rltVal_eq_sInf_rltUnderest (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    rltVal Q c = sInf (rltUnderest Q c '' unitHypercube ι) := by
  refine le_antisymm (le_csInf ((unitHypercube_nonempty ι).image _)
    (by rintro _ ⟨x, hx, rfl⟩; exact rltVal_le_rltUnderest hx)) ?_
  obtain ⟨⟨x, X⟩, hp, hmin⟩ := exists_isMinOn_rltFeasibleSet Q c
  rw [← (isMinOn_rltFeasibleSet_iff_eq_rltVal hp).mp hmin]
  have hbdd : BddBelow (rltUnderest Q c '' unitHypercube ι) :=
    ⟨rltVal Q c, by rintro _ ⟨y, hy, rfl⟩; exact rltVal_le_rltUnderest hy⟩
  exact (csInf_le hbdd ⟨x, hp.1, rfl⟩).trans (rltUnderest_le_of_mem ⟨hp, rfl⟩)

/-- Reduced formulation `(RS1)`: $\ell^*_{RS} = \inf_{x \in [0, 1]^\iota} \ell_{RS}(x)$. -/
theorem sdpRltVal_eq_sInf_sdpRltUnderest (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    sdpRltVal Q c = sInf (sdpRltUnderest Q c '' unitHypercube ι) := by
  refine le_antisymm (le_csInf ((unitHypercube_nonempty ι).image _)
    (by rintro _ ⟨x, hx, rfl⟩; exact sdpRltVal_le_sdpRltUnderest hx)) ?_
  obtain ⟨⟨x, X⟩, hp, hmin⟩ := exists_isMinOn_sdpRltFeasibleSet Q c
  rw [← (isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hp).mp hmin]
  have hbdd : BddBelow (sdpRltUnderest Q c '' unitHypercube ι) :=
    ⟨sdpRltVal Q c, by rintro _ ⟨y, hy, rfl⟩; exact sdpRltVal_le_sdpRltUnderest hy⟩
  exact (csInf_le hbdd ⟨x, hp.1.1, rfl⟩).trans (sdpRltUnderest_le_of_mem ⟨hp, rfl⟩)

/-- Reduced RLT optimality equivalence: `x ∈ unitHypercube ι` minimizes `rltUnderest Q c` on
`unitHypercube ι` iff `rltUnderest Q c x = rltVal Q c`. -/
theorem isMinOn_rltUnderest_iff_eq {Q : Matrix ι ι ℝ} {c x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    IsMinOn (rltUnderest Q c) (unitHypercube ι) x ↔ rltUnderest Q c x = rltVal Q c :=
  ⟨fun hmin ↦ le_antisymm (rltVal_eq_sInf_rltUnderest Q c ▸
      le_csInf ((unitHypercube_nonempty ι).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
      (rltVal_le_rltUnderest hx),
    fun heq _ hy ↦ by dsimp only; rw [heq]; exact rltVal_le_rltUnderest hy⟩

/-- Reduced SDP-RLT optimality equivalence: `x ∈ unitHypercube ι` minimizes `sdpRltUnderest Q c` on
`unitHypercube ι` iff `sdpRltUnderest Q c x = sdpRltVal Q c`. -/
theorem isMinOn_sdpRltUnderest_iff_eq {Q : Matrix ι ι ℝ} {c x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    IsMinOn (sdpRltUnderest Q c) (unitHypercube ι) x ↔ sdpRltUnderest Q c x = sdpRltVal Q c :=
  ⟨fun hmin ↦ le_antisymm (sdpRltVal_eq_sInf_sdpRltUnderest Q c ▸
      le_csInf ((unitHypercube_nonempty ι).image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
      (sdpRltVal_le_sdpRltUnderest hx),
    fun heq _ hy ↦ by dsimp only; rw [heq]; exact sdpRltVal_le_sdpRltUnderest hy⟩

/-- Closed-form piecewise-linear formula for `PaperLib.Optimization.rltUnderest Q c` on
`PaperLib.Optimization.unitHypercube ι` when `Q` is symmetric. -/
theorem rltUnderest_eq_closed_form {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    rltUnderest Q c x =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (if 0 < Q i j then Q i j * max 0 (x i + x j - 1)
         else if Q i j < 0 then Q i j * min (x i) (x j) else 0) + c ⬝ᵥ x := by
  let Xstar : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ if Q i j < 0 then min (x i) (x j) else max 0 (x i + x j - 1)
  have hmc : ∀ i j, max (x i + x j - 1) 0 ≤ min (x i) (x j) := fun i j ↦
    max_le (le_min (by linarith [(hx j).2]) (by linarith [(hx i).2]))
      (le_min (hx i).1 (hx j).1)
  have hmem : (x, Xstar) ∈ rltSlice x := by
    refine ⟨⟨hx, ?_, fun i j ↦ ?_⟩, rfl⟩
    · ext i j
      simp only [Matrix.transpose_apply, Xstar, Matrix.of_apply, hQ.apply j i, min_comm, add_comm]
    · dsimp [Xstar]
      split_ifs
      · exact ⟨hmc i j, le_rfl⟩
      · rw [max_comm]; exact ⟨le_rfl, (max_comm (x i + x j - 1) 0) ▸ hmc i j⟩
  have hobj_star : liftedQuadObj Q c x Xstar =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        (if 0 < Q i j then Q i j * max 0 (x i + x j - 1)
         else if Q i j < 0 then Q i j * min (x i) (x j) else 0) + c ⬝ᵥ x := by
    rw [liftedQuadObj_eq_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [Xstar]
    rcases lt_trichotomy (Q i j) 0 with hlt | heq | hgt
    · simp [hlt, hlt.not_gt]
    · simp [heq]
    · simp [hgt, hgt.not_gt]
  rw [← hobj_star, eq_comm, ← isMinOn_rltSlice_iff_eq hmem]
  rintro ⟨y, X⟩ ⟨hfeas, rfl⟩
  simp only at hfeas ⊢
  change liftedQuadObj Q c y Xstar ≤ liftedQuadObj Q c y X
  rw [liftedQuadObj_eq_sum, liftedQuadObj_eq_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  dsimp only [Xstar]
  rw [Matrix.of_apply]
  rcases lt_trichotomy (Q i j) 0 with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    exact mul_le_mul_of_nonpos_left (hfeas.2.2 i j).2 hlt.le
  · simp [heq]
  · rw [ite_eq_right hgt.not_gt]
    exact mul_le_mul_of_nonneg_left (max_comm (y i + y j - 1) 0 ▸ (hfeas.2.2 i j).1) hgt.le

/-- Filtered double-sum form of `PaperLib.Optimization.rltUnderest_eq_closed_form`. -/
theorem rltUnderest_eq_filter_sum {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ)
    {x : ι → ℝ} (hx : x ∈ unitHypercube ι) :
    rltUnderest Q c x =
      (1 / 2 : ℝ) *
        ((∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ 0 < Q p.1 p.2),
            Q p.1 p.2 * max 0 (x p.1 + x p.2 - 1)) +
         (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ Q p.1 p.2 < 0),
            Q p.1 p.2 * min (x p.1) (x p.2))) + c ⬝ᵥ x := by
  classical
  rw [rltUnderest_eq_closed_form hQ c hx]
  congr 2
  rw [← Fintype.sum_prod_type', Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases lt_trichotomy (Q p.1 p.2) 0 with hlt | heq | hgt
  · simp [hlt, hlt.not_gt]
  · simp [heq]
  · simp [hgt, hgt.not_gt]

/-- Continuity of `PaperLib.Optimization.rltUnderest Q c` on
`PaperLib.Optimization.unitHypercube ι` for symmetric `Q`. -/
theorem continuousOn_rltUnderest {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ) :
    ContinuousOn (rltUnderest Q c) (unitHypercube ι) := by
  let f : (ι → ℝ) → ℝ := fun x ↦
    (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
      (if 0 < Q i j then Q i j * max 0 (x i + x j - 1)
       else if Q i j < 0 then Q i j * min (x i) (x j) else 0) + c ⬝ᵥ x
  have hf_cont : Continuous f := by
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ ?_)).add
      (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))
    split_ifs
    · exact continuous_const.mul
        (continuous_const.max
          (((continuous_apply i).add (continuous_apply j)).sub continuous_const))
    · exact continuous_const.mul ((continuous_apply i).min (continuous_apply j))
    · exact continuous_const
  exact hf_cont.continuousOn.congr fun x hx ↦ rltUnderest_eq_closed_form hQ c hx

/-- Attainment of the reduced RLT formulation `(R1)` on `PaperLib.Optimization.unitHypercube ι`
for symmetric `Q`. -/
theorem exists_isMinOn_rltUnderest {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ) :
    ∃ x ∈ unitHypercube ι, IsMinOn (rltUnderest Q c) (unitHypercube ι) x :=
  isCompact_unitHypercube.exists_isMinOn (unitHypercube_nonempty ι) (continuousOn_rltUnderest hQ c)

/-- Attainment of the reduced SDP-RLT formulation `(RS1)` on
`PaperLib.Optimization.unitHypercube ι`. -/
theorem exists_isMinOn_sdpRltUnderest (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    ∃ x ∈ unitHypercube ι, IsMinOn (sdpRltUnderest Q c) (unitHypercube ι) x := by
  obtain ⟨⟨x, X⟩, hp, hmin⟩ := exists_isMinOn_sdpRltFeasibleSet Q c
  refine ⟨x, hp.1.1, (isMinOn_sdpRltUnderest_iff_eq hp.1.1).mpr ?_⟩
  exact le_antisymm
    ((sdpRltUnderest_le_of_mem ⟨hp, rfl⟩).trans_eq
      ((isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hp).mp hmin))
    (sdpRltVal_le_sdpRltUnderest hp.1.1)

end RelaxationUnderestimators

end PaperLib.Optimization
