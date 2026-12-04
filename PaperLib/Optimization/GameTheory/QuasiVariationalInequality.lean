module

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Analysis.LocallyConvex.AbsConvex

/-!
# Quasi-Variational Inequalities in Real Banach Spaces

This module formalizes set-valued quasi-variational inequality problems $QVI(T, K)$ and their
variational inequality specialization $VI(T, C)$ on real Banach spaces $X$ with weak$^*$ dual
operators $T : X \to \mathcal{P}(X^*)$, establishing the Castellani--Giuli existence theorem via
the Fan--Glicksberg fixed-point theorem.

## Main declarations

- `GameTheory.IsQuasiVariationalInequalitySol`, `GameTheory.IsVariationalInequalitySolBanach`:
  solution predicates for set-valued quasi-variational and variational inequalities in Banach
  spaces.
- `GameTheory.qviArgmin`: the parametric linear-functional argmin correspondence
  $(x, x^*) \mapsto \mathrm{Argmin}_{y \in K(x)} \langle x^*, y \rangle$.
- `GameTheory.exists_isQuasiVariationalInequalitySol`,
  `GameTheory.exists_isQuasiVariationalInequalitySol_of_upperHemicontinuousOn`,
  `GameTheory.exists_isVariationalInequalitySolBanach`: existence of solutions to $QVI(T, K)$ and
  $VI(T, C)$ in real Banach spaces.
-/

public section

namespace GameTheory

open Filter Topology

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A point $\bar{x} \in X$ solves the set-valued quasi-variational inequality $QVI(T, K)$ if
$\bar{x} \in K(\bar{x})$ and there exists $\bar{x}^* \in T(\bar{x})$ such that
$\langle \bar{x}^*, y - \bar{x} \rangle \ge 0$ for all $y \in K(\bar{x})$. -/
@[expose]
def IsQuasiVariationalInequalitySol (T : X → Set (WeakDual ℝ X)) (K : X → Set X)
    (xBar : X) : Prop :=
  xBar ∈ K xBar ∧ ∃ xStar ∈ T xBar, ∀ y ∈ K xBar, 0 ≤ xStar (y - xBar)

/-- Definitional unfolding of `IsQuasiVariationalInequalitySol`. -/
lemma isQuasiVariationalInequalitySol_def (T : X → Set (WeakDual ℝ X)) (K : X → Set X)
    (xBar : X) :
    IsQuasiVariationalInequalitySol T K xBar ↔
      xBar ∈ K xBar ∧ ∃ xStar ∈ T xBar, ∀ y ∈ K xBar, 0 ≤ xStar (y - xBar) :=
  Iff.rfl

/-- Characterization of `IsQuasiVariationalInequalitySol`. -/
lemma isQuasiVariationalInequalitySol_iff {T : X → Set (WeakDual ℝ X)} {K : X → Set X}
    {xBar : X} :
    IsQuasiVariationalInequalitySol T K xBar ↔
      xBar ∈ K xBar ∧ ∃ xStar ∈ T xBar, ∀ y ∈ K xBar, 0 ≤ xStar (y - xBar) :=
  Iff.rfl

/-- A solution $\bar{x}$ of $QVI(T, K)$ belongs to $K(\bar{x})$. -/
lemma IsQuasiVariationalInequalitySol.mem {T : X → Set (WeakDual ℝ X)} {K : X → Set X}
    {xBar : X} (h : IsQuasiVariationalInequalitySol T K xBar) : xBar ∈ K xBar :=
  h.1

/-- A solution $\bar{x}$ of $QVI(T, K)$ admits a supporting dual functional
$\bar{x}^* \in T(\bar{x})$ with $\langle \bar{x}^*, y - \bar{x} \rangle \ge 0$ on
$K(\bar{x})$. -/
lemma IsQuasiVariationalInequalitySol.exists_dual_le {T : X → Set (WeakDual ℝ X)}
    {K : X → Set X} {xBar : X} (h : IsQuasiVariationalInequalitySol T K xBar) :
    ∃ xStar ∈ T xBar, ∀ y ∈ K xBar, 0 ≤ xStar (y - xBar) :=
  h.2

/-- A point $\bar{x} \in X$ solves the set-valued variational inequality $VI(T, C)$ if
$\bar{x} \in C$ and there exists $\bar{x}^* \in T(\bar{x})$ such that
$\langle \bar{x}^*, y - \bar{x} \rangle \ge 0$ for all $y \in C$. -/
@[expose]
def IsVariationalInequalitySolBanach (T : X → Set (WeakDual ℝ X)) (C : Set X)
    (xBar : X) : Prop :=
  xBar ∈ C ∧ ∃ xStar ∈ T xBar, ∀ y ∈ C, 0 ≤ xStar (y - xBar)

/-- Definitional unfolding of `IsVariationalInequalitySolBanach`. -/
lemma isVariationalInequalitySolBanach_def (T : X → Set (WeakDual ℝ X)) (C : Set X)
    (xBar : X) :
    IsVariationalInequalitySolBanach T C xBar ↔
      xBar ∈ C ∧ ∃ xStar ∈ T xBar, ∀ y ∈ C, 0 ≤ xStar (y - xBar) :=
  Iff.rfl

/-- Characterization of `IsVariationalInequalitySolBanach`. -/
lemma isVariationalInequalitySolBanach_iff {T : X → Set (WeakDual ℝ X)} {C : Set X}
    {xBar : X} :
    IsVariationalInequalitySolBanach T C xBar ↔
      xBar ∈ C ∧ ∃ xStar ∈ T xBar, ∀ y ∈ C, 0 ≤ xStar (y - xBar) :=
  Iff.rfl

/-- $VI(T, C)$ coincides with $QVI(T, K)$ for the constant constraint map $K(x) = C$. -/
lemma isVariationalInequalitySolBanach_iff_qvi {T : X → Set (WeakDual ℝ X)} {C : Set X}
    {xBar : X} :
    IsVariationalInequalitySolBanach T C xBar ↔
      IsQuasiVariationalInequalitySol T (fun _ ↦ C) xBar :=
  Iff.rfl

/-- Parametric argmin correspondence
$(x, x^*) \mapsto \{y \in K(x) \mid \forall z \in K(x),\ \langle x^*, y \rangle \le
\langle x^*, z \rangle\}$. -/
@[expose]
def qviArgmin (K : X → Set X) (x : X) (xStar : WeakDual ℝ X) : Set X :=
  {y ∈ K x | ∀ z ∈ K x, xStar y ≤ xStar z}

/-- Definitional unfolding of `qviArgmin`. -/
lemma qviArgmin_def (K : X → Set X) (x : X) (xStar : WeakDual ℝ X) :
    qviArgmin K x xStar = {y ∈ K x | ∀ z ∈ K x, xStar y ≤ xStar z} :=
  rfl

/-- Membership characterization for `qviArgmin`. -/
lemma mem_qviArgmin_iff {K : X → Set X} {x y : X} {xStar : WeakDual ℝ X} :
    y ∈ qviArgmin K x xStar ↔ y ∈ K x ∧ ∀ z ∈ K x, xStar y ≤ xStar z :=
  Iff.rfl

/-- Every element of `qviArgmin K x xStar` belongs to `K x`. -/
lemma qviArgmin_subset (K : X → Set X) (x : X) (xStar : WeakDual ℝ X) :
    qviArgmin K x xStar ⊆ K x :=
  fun _ hy ↦ hy.1

/-- Whenever $K(x)$ is nonempty and compact, `qviArgmin K x xStar` is nonempty. -/
lemma nonempty_qviArgmin {K : X → Set X} {x : X} (hne : (K x).Nonempty)
    (hcpt : IsCompact (K x)) (xStar : WeakDual ℝ X) :
    (qviArgmin K x xStar).Nonempty := by
  have hcont : ContinuousOn (fun y : X ↦ xStar y) (K x) :=
    (WeakDual.toStrongDual xStar).continuous.continuousOn
  obtain ⟨y₀, hy₀, hmin⟩ := hcpt.exists_isMinOn hne hcont
  exact ⟨y₀, hy₀, fun z hz ↦ hmin hz⟩

/-- Whenever $K(x)$ is convex, `qviArgmin K x xStar` is convex. -/
lemma convex_qviArgmin {K : X → Set X} {x : X} (hconv : Convex ℝ (K x))
    (xStar : WeakDual ℝ X) :
    Convex ℝ (qviArgmin K x xStar) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  refine ⟨hconv hy₁.1 hy₂.1 ha hb hab, fun z hz ↦ ?_⟩
  have hlin : xStar (a • y₁ + b • y₂) = a * xStar y₁ + b * xStar y₂ := by
    simp [map_add, map_smul, smul_eq_mul]
  have h1 : a * xStar y₁ ≤ a * xStar z := mul_le_mul_of_nonneg_left (hy₁.2 z hz) ha
  have h2 : b * xStar y₂ ≤ b * xStar z := mul_le_mul_of_nonneg_left (hy₂.2 z hz) hb
  have h3 : a * xStar z + b * xStar z = xStar z := by
    linear_combination hab * xStar z
  linarith

end Definitions

section Existence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Closed-graph property of the Fan--Glicksberg product correspondence
$(x, x^*) \mapsto \mathrm{qviArgmin}_K(x, x^*) \times T(x)$ on $M \times B_R^*$. -/
lemma hasClosedGraphOn_qvi_fixed_point_map {C M : Set X} {K : X → Set X}
    {T : X → Set (WeakDual ℝ X)} {R : ℝ} (hR : 0 ≤ R) (hMC : M ⊆ C)
    (hK_closed : HasClosedGraphOn C K) (hK_lhc : LowerHemicontinuousOn K C)
    (hT_closed :
      IsClosed {p : C × (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R) |
        (p.2 : WeakDual ℝ X) ∈ T (p.1 : X)}) :
    HasClosedGraphOn
      (M ×ˢ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R))
      (fun p ↦ qviArgmin K p.1 p.2 ×ˢ T p.1) := by
  let B : Set (WeakDual ℝ X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R
  let Ω : Set (X × WeakDual ℝ X) := M ×ˢ B
  apply HasClosedGraphOn.of_isClosed_correspondenceSubspaceGraph
  let S₁ : Set (Ω × Ω) :=
    {q : Ω × Ω | (q.2 : X × WeakDual ℝ X).1 ∈ K (q.1 : X × WeakDual ℝ X).1}
  let S₂ : Set (Ω × Ω) :=
    {q : Ω × Ω | (q.2 : X × WeakDual ℝ X).2 ∈ T (q.1 : X × WeakDual ℝ X).1}
  let S₃ : Set (Ω × Ω) :=
    {q : Ω × Ω | ∀ z ∈ K (q.1 : X × WeakDual ℝ X).1,
      (q.1 : X × WeakDual ℝ X).2 (q.2 : X × WeakDual ℝ X).1 ≤
        (q.1 : X × WeakDual ℝ X).2 z}
  have heq : correspondenceSubspaceGraph Ω (fun p ↦ qviArgmin K p.1 p.2 ×ˢ T p.1) =
      (S₁ ∩ S₂) ∩ S₃ := by
    ext q
    simp only [mem_correspondenceSubspaceGraph_iff, Set.mem_prod, mem_qviArgmin_iff,
      Set.mem_inter_iff, Set.mem_ofPred_eq, S₁, S₂, S₃]
    tauto
  rw [heq]
  have hS₁ : IsClosed S₁ := by
    let projK : Ω × Ω → C × C := fun q ↦
      (⟨(q.1 : X × WeakDual ℝ X).1, hMC q.1.2.1⟩, ⟨(q.2 : X × WeakDual ℝ X).1, hMC q.2.2.1⟩)
    have hcont : Continuous projK :=
      ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).subtype_mk _ |>.prodMk
        (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).subtype_mk _)
    exact hK_closed.isClosed_correspondenceSubspaceGraph.preimage hcont
  have hS₂ : IsClosed S₂ := by
    let projT : Ω × Ω → C × B := fun q ↦
      (⟨(q.1 : X × WeakDual ℝ X).1, hMC q.1.2.1⟩, ⟨(q.2 : X × WeakDual ℝ X).2, q.2.2.2⟩)
    have hcont : Continuous projT :=
      ((continuous_fst.comp continuous_subtype_val).comp continuous_fst).subtype_mk _ |>.prodMk
        (((continuous_snd.comp continuous_subtype_val).comp continuous_snd).subtype_mk _)
    exact hT_closed.preimage hcont
  have hS₃ : IsClosed S₃ := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro q₀ hq₀
    simp only [S₃, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hq₀
    rcases hq₀ with ⟨z₀, hz₀K, hlt⟩
    let x₀ : X := (q₀.1 : X × WeakDual ℝ X).1
    let xStar₀ : WeakDual ℝ X := (q₀.1 : X × WeakDual ℝ X).2
    let y₀ : X := (q₀.2 : X × WeakDual ℝ X).1
    let δ : ℝ := (xStar₀ y₀ - xStar₀ z₀) / 4
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    let r : ℝ := δ / (R + 1)
    have hR1 : 0 < R + 1 := by linarith
    have hr : 0 < r := div_pos hδ hR1
    have hlhc₀ : ∀ᶠ x in 𝓝[C] x₀, (K x ∩ Metric.ball z₀ r).Nonempty :=
      lowerHemicontinuousWithinAt_iff.mp (hK_lhc x₀ (hMC q₀.1.2.1))
        (Metric.ball z₀ r) Metric.isOpen_ball ⟨z₀, hz₀K, Metric.mem_ball_self hr⟩
    rcases mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hlhc₀) with
      ⟨U_x, hU_x_sub, hU_x_open, hx₀U⟩
    let V₁ : Set (Ω × Ω) :=
      {q | (q.1 : X × WeakDual ℝ X).1 ∈ U_x}
    let V₂ : Set (Ω × Ω) :=
      {q | (q.2 : X × WeakDual ℝ X).1 ∈ Metric.ball y₀ r}
    let V₃ : Set (Ω × Ω) :=
      {q | (q.1 : X × WeakDual ℝ X).2 y₀ ∈ Metric.ball (xStar₀ y₀) δ}
    let V₄ : Set (Ω × Ω) :=
      {q | (q.1 : X × WeakDual ℝ X).2 z₀ ∈ Metric.ball (xStar₀ z₀) δ}
    refine ⟨((V₁ ∩ V₂) ∩ V₃) ∩ V₄, ?_, ?_, ?_⟩
    · intro q hq
      rcases hq with ⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩
      simp only [S₃, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
      obtain ⟨z, hzK, hzBall⟩ := hU_x_sub hq1 (hMC q.1.2.1)
      refine ⟨z, hzK, ?_⟩
      have hnorm : ‖WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2‖ ≤ R := by
        have hmem : WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2 ∈
            Metric.closedBall (0 : StrongDual ℝ X) R := q.1.2.2
        simpa [dist_zero_right] using Metric.mem_closedBall.mp hmem
      have hhy : ‖(q.2 : X × WeakDual ℝ X).1 - y₀‖ ≤ r := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp hq2).le
      have hhz : ‖z - z₀‖ ≤ r := by
        rw [← dist_eq_norm]
        exact (Metric.mem_ball.mp hzBall).le
      have hdiff_y :
          |(q.1 : X × WeakDual ℝ X).2 (q.2 : X × WeakDual ℝ X).1 -
            (q.1 : X × WeakDual ℝ X).2 y₀| ≤ δ := by
        have heq_sub :
            (q.1 : X × WeakDual ℝ X).2 (q.2 : X × WeakDual ℝ X).1 -
              (q.1 : X × WeakDual ℝ X).2 y₀ =
              (WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2)
                ((q.2 : X × WeakDual ℝ X).1 - y₀) := by
          simp [map_sub]
        rw [heq_sub, ← Real.norm_eq_abs]
        calc
          ‖(WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2)
              ((q.2 : X × WeakDual ℝ X).1 - y₀)‖
            ≤ ‖WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2‖ *
                ‖(q.2 : X × WeakDual ℝ X).1 - y₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ R * r := mul_le_mul hnorm hhy (norm_nonneg _) hR
          _ ≤ (R + 1) * (δ / (R + 1)) := by
              have hle : R * r ≤ (R + 1) * r :=
                mul_le_mul_of_nonneg_right (by linarith) hr.le
              simpa [r] using hle
          _ = δ := mul_div_cancel₀ δ hR1.ne'
      have hdiff_z :
          |(q.1 : X × WeakDual ℝ X).2 z - (q.1 : X × WeakDual ℝ X).2 z₀| ≤ δ := by
        have heq_sub :
            (q.1 : X × WeakDual ℝ X).2 z - (q.1 : X × WeakDual ℝ X).2 z₀ =
              (WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2) (z - z₀) := by
          simp [map_sub]
        rw [heq_sub, ← Real.norm_eq_abs]
        calc
          ‖(WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2) (z - z₀)‖
            ≤ ‖WeakDual.toStrongDual (q.1 : X × WeakDual ℝ X).2‖ * ‖z - z₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ R * r := mul_le_mul hnorm hhz (norm_nonneg _) hR
          _ ≤ (R + 1) * (δ / (R + 1)) := by
              have hle : R * r ≤ (R + 1) * r :=
                mul_le_mul_of_nonneg_right (by linarith) hr.le
              simpa [r] using hle
          _ = δ := mul_div_cancel₀ δ hR1.ne'
      have hy₀_lt : |(q.1 : X × WeakDual ℝ X).2 y₀ - xStar₀ y₀| < δ := by
        simpa [Real.dist_eq] using Metric.mem_ball.mp hq3
      have hz₀_lt : |(q.1 : X × WeakDual ℝ X).2 z₀ - xStar₀ z₀| < δ := by
        simpa [Real.dist_eq] using Metric.mem_ball.mp hq4
      have h1 := (abs_le.mp hdiff_y).1
      have h2 := (abs_lt.mp hy₀_lt).1
      have h3 := (abs_le.mp hdiff_z).2
      have h4 := (abs_lt.mp hz₀_lt).2
      dsimp [δ] at h1 h2 h3 h4 ⊢
      linarith
    · have ho1 : IsOpen V₁ :=
        hU_x_open.preimage ((continuous_fst.comp continuous_subtype_val).comp continuous_fst)
      have ho2 : IsOpen V₂ :=
        Metric.isOpen_ball.preimage
          ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)
      have ho3 : IsOpen V₃ :=
        Metric.isOpen_ball.preimage
          ((WeakDual.eval_continuous y₀).comp
            ((continuous_snd.comp continuous_subtype_val).comp continuous_fst))
      have ho4 : IsOpen V₄ :=
        Metric.isOpen_ball.preimage
          ((WeakDual.eval_continuous z₀).comp
            ((continuous_snd.comp continuous_subtype_val).comp continuous_fst))
      exact ((ho1.inter ho2).inter ho3).inter ho4
    · exact ⟨⟨⟨hx₀U, Metric.mem_ball_self hr⟩, Metric.mem_ball_self hδ⟩,
        Metric.mem_ball_self hδ⟩
  exact (hS₁.inter hS₂).inter hS₃

/-- **Castellani--Giuli QVI existence theorem** (J. Optim. Theory Appl. 200 (2024), Theorem 3.3):
let $X$ be a real Banach space and $C \subseteq X$ be nonempty, closed, and convex. Suppose
$K : X \to \mathcal{P}(X)$ has nonempty convex values contained in $C$, closed graph on $C$,
lower hemicontinuity on $C$, and relatively compact image $\bigcup_{x \in C} K(x)$, and suppose
$T : X \to \mathcal{P}(X^*)$ has nonempty convex values contained in a norm-bounded dual ball
$B_R^*$ with norm-weak$^*$ closed graph on $C \times B_R^*$. Then $QVI(T, K)$ admits a solution
$\bar{x} \in C$. -/
theorem exists_isQuasiVariationalInequalitySol {C : Set X} {K : X → Set X}
    {T : X → Set (WeakDual ℝ X)} {R : ℝ} (hR : 0 ≤ R) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hK_ne : ∀ x ∈ C, (K x).Nonempty) (hK_conv : ∀ x ∈ C, Convex ℝ (K x))
    (hK_sub : ∀ x ∈ C, K x ⊆ C) (hK_closed : HasClosedGraphOn C K)
    (hK_lhc : LowerHemicontinuousOn K C)
    (hK_relcpt : IsCompact (closure (⋃ x ∈ C, K x)))
    (hT_ne : ∀ x ∈ C, (T x).Nonempty) (hT_conv : ∀ x ∈ C, Convex ℝ (T x))
    (hT_sub : ∀ x ∈ C, T x ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R)
    (hT_closed :
      IsClosed {p : C × (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R) |
        (p.2 : WeakDual ℝ X) ∈ T (p.1 : X)}) :
    ∃ xBar ∈ C, IsQuasiVariationalInequalitySol T K xBar := by
  let S : Set X := ⋃ x ∈ C, K x
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hC_ne
    obtain ⟨y₀, hy₀⟩ := hK_ne x₀ hx₀
    exact ⟨y₀, Set.mem_biUnion hx₀ hy₀⟩
  have hS_sub : S ⊆ C := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
    exact hK_sub x hx hyx
  have hS_tb : TotallyBounded S := hK_relcpt.totallyBounded.subset subset_closure
  let M : Set X := closure (convexHull ℝ S)
  have hM_ne : M.Nonempty := hS_ne.convexHull.closure
  have hM_conv : Convex ℝ M := (convex_convexHull ℝ S).closure
  have hM_sub : M ⊆ C := hC_closed.closure_subset_iff.mpr (convexHull_min hS_sub hC_conv)
  have hM_sub_abs : M ⊆ closedAbsConvexHull ℝ S := by
    rw [closedAbsConvexHull_eq_closure_absConvexHull, ← convexHull_union_neg_eq_absConvexHull]
    exact closure_mono (convexHull_mono Set.subset_union_left)
  have hM_cpt : IsCompact M :=
    (isCompact_closedAbsConvexHull_of_totallyBounded hS_tb).of_isClosed_subset
      isClosed_closure hM_sub_abs
  let B : Set (WeakDual ℝ X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R
  have hB_ne : B.Nonempty := ⟨0, by simp [B, hR]⟩
  have hB_conv : Convex ℝ B :=
    (convex_closedBall (0 : StrongDual ℝ X) R).linear_preimage WeakDual.toStrongDual.toLinearMap
  have hB_cpt : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R
  let Ω : Set (X × WeakDual ℝ X) := M ×ˢ B
  let Φ : X × WeakDual ℝ X → Set (X × WeakDual ℝ X) :=
    fun p ↦ qviArgmin K p.1 p.2 ×ˢ T p.1
  have hΦ_ne : ∀ p ∈ Ω, (Φ p).Nonempty := by
    rintro ⟨x, xStar⟩ ⟨hxM, _⟩
    have hxC : x ∈ C := hM_sub hxM
    have hKx_cpt : IsCompact (K x) :=
      hM_cpt.of_isClosed_subset (hK_closed.isClosed_apply hC_closed hK_sub hxC)
        (fun y hy ↦ subset_closure (subset_convexHull ℝ S (Set.mem_biUnion hxC hy)))
    exact (nonempty_qviArgmin (hK_ne x hxC) hKx_cpt xStar).prod (hT_ne x hxC)
  have hΦ_conv : ∀ p ∈ Ω, Convex ℝ (Φ p) := by
    rintro ⟨x, xStar⟩ ⟨hxM, _⟩
    exact (convex_qviArgmin (hK_conv x (hM_sub hxM)) xStar).prod (hT_conv x (hM_sub hxM))
  have hΦ_sub : ∀ p ∈ Ω, Φ p ⊆ Ω := by
    rintro ⟨x, xStar⟩ ⟨hxM, _⟩ ⟨y, yStar⟩ ⟨hy, hyStar⟩
    refine ⟨?_, hT_sub x (hM_sub hxM) hyStar⟩
    exact subset_closure (subset_convexHull ℝ S
      (Set.mem_biUnion (hM_sub hxM) (qviArgmin_subset K x xStar hy)))
  have : LocallyConvexSpace ℝ (WeakDual ℝ X) := WeakBilin.locallyConvexSpace
  obtain ⟨⟨xBar, xStarBar⟩, hfix⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace
    (hM_ne.prod hB_ne) (hM_cpt.prod hB_cpt) (hM_conv.prod hB_conv)
    (hasClosedGraphOn_qvi_fixed_point_map hR hM_sub hK_closed hK_lhc hT_closed)
    hΦ_ne hΦ_conv hΦ_sub
  rcases hfix.mem_apply with ⟨hy_min, hxStar_mem⟩
  rw [mem_qviArgmin_iff] at hy_min
  refine ⟨xBar, hM_sub hfix.mem.1, hy_min.1, xStarBar, hxStar_mem, fun y hy ↦ ?_⟩
  have hsub : xStarBar (y - xBar) = xStarBar y - xStarBar xBar := map_sub _ _ _
  linarith [hy_min.2 y hy]

/-- Upper-hemicontinuous variant of `exists_isQuasiVariationalInequalitySol`: when $T$ is
norm-weak$^*$ upper hemicontinuous on $C$ with nonempty closed convex values contained in
$B_R^*$, $QVI(T, K)$ admits a solution $\bar{x} \in C$. -/
theorem exists_isQuasiVariationalInequalitySol_of_upperHemicontinuousOn {C : Set X}
    {K : X → Set X} {T : X → Set (WeakDual ℝ X)} {R : ℝ} (hR : 0 ≤ R) (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hK_ne : ∀ x ∈ C, (K x).Nonempty) (hK_conv : ∀ x ∈ C, Convex ℝ (K x))
    (hK_sub : ∀ x ∈ C, K x ⊆ C) (hK_closed : HasClosedGraphOn C K)
    (hK_lhc : LowerHemicontinuousOn K C)
    (hK_relcpt : IsCompact (closure (⋃ x ∈ C, K x)))
    (hT_ne : ∀ x ∈ C, (T x).Nonempty) (hT_conv : ∀ x ∈ C, Convex ℝ (T x))
    (hT_isClosed : ∀ x ∈ C, IsClosed (T x))
    (hT_uhc : UpperHemicontinuousOn T C)
    (hT_sub : ∀ x ∈ C, T x ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) :
    ∃ xBar ∈ C, IsQuasiVariationalInequalitySol T K xBar := by
  have hT_cpt : ∀ x ∈ C, IsCompact (T x) := fun x hx ↦
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ X) R).of_isClosed_subset
      (hT_isClosed x hx) (hT_sub x hx)
  exact exists_isQuasiVariationalInequalitySol hR hC_ne hC_closed hC_conv hK_ne hK_conv
    hK_sub hK_closed hK_lhc hK_relcpt hT_ne hT_conv hT_sub
    (isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact hT_uhc hT_cpt)

/-- Existence of a solution to the set-valued variational inequality $VI(T, C)$ on a nonempty
compact convex subset $C$ of a real Banach space $X$. -/
theorem exists_isVariationalInequalitySolBanach {C : Set X} {T : X → Set (WeakDual ℝ X)}
    {R : ℝ} (hR : 0 ≤ R) (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    (hT_ne : ∀ x ∈ C, (T x).Nonempty) (hT_conv : ∀ x ∈ C, Convex ℝ (T x))
    (hT_sub : ∀ x ∈ C, T x ⊆ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R)
    (hT_closed :
      IsClosed {p : C × (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) R) |
        (p.2 : WeakDual ℝ X) ∈ T (p.1 : X)}) :
    ∃ xBar ∈ C, IsVariationalInequalitySolBanach T C xBar := by
  let K : X → Set X := fun _ ↦ C
  have hK_closed : HasClosedGraphOn C K := by
    apply HasClosedGraphOn.of_isClosed_correspondenceSubspaceGraph
    have heq : correspondenceSubspaceGraph C K = Set.univ := by
      ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
      exact iff_of_true hy trivial
    rw [heq]
    exact isClosed_univ
  have hK_lhc : LowerHemicontinuousOn K C := by
    rw [lowerHemicontinuousOn_iff]
    intro x hx u ⟨huo, hne⟩
    exact Filter.Eventually.of_forall fun _ ↦ ⟨huo, hne⟩
  have hS_sub : (⋃ x ∈ C, K x) ⊆ C := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨_, _, hyC⟩
    exact hyC
  have hK_relcpt : IsCompact (closure (⋃ x ∈ C, K x)) :=
    hC_cpt.of_isClosed_subset isClosed_closure (hC_cpt.isClosed.closure_subset_iff.mpr hS_sub)
  obtain ⟨xBar, hxBarC, hsol⟩ := exists_isQuasiVariationalInequalitySol hR hC_ne hC_cpt.isClosed
    hC_conv (fun _ _ ↦ hC_ne) (fun _ _ ↦ hC_conv) (fun _ _ ↦ Set.Subset.rfl) hK_closed hK_lhc
    hK_relcpt hT_ne hT_conv hT_sub hT_closed
  exact ⟨xBar, hxBarC, isVariationalInequalitySolBanach_iff_qvi.mpr hsol⟩

end Existence

end GameTheory
