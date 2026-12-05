module

public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.LocallyConvex.Separation
public import PaperLib.Analysis.Normed.L1Predual.FourBall

@[expose] public section

namespace PaperLib.Analysis.Normed.L1Predual.CompactExtension

open scoped Topology ENNReal
open Metric Set Filter

universe u

/-!
# Compact Operator Extension Property and Finite-Dimensional Almost-Isometric Extensions

This module develops the compact-operator extension theory for real Banach spaces:

1. **Ball intersection properties**: the almost $(n, 2)$-ball intersection property, its
   equivalence with the open-ball intersection property and with the dual Hahn-Banach
   inequality, and its equivalence with the exact $(n, 2)$-ball intersection property in
   finite-dimensional spaces.
2. **Finite-dimensional $\ell_\infty^n$-subspace approximation**: spaces in which every
   finite-dimensional subspace lies inside a finite-dimensional $(1 + \varepsilon)$-isomorphic
   copy of $\ell_\infty^n$ satisfy the compact operator extension property into $X$ (via
   finite-rank $(1 + \delta)$-projections and a norm-convergent telescoping series) as well as
   the almost $(n, 2)$-ball intersection property for all $n$.
3. **Finite-dimensional extension vs. ball intersection**: a real normed space has the
   $(1 + \varepsilon)$-extension property for operators from finite-dimensional subspaces into
   $X$ if and only if it has the almost $(n, 2)$-ball intersection property for every $n$.
4. **Metric compact operator extension from $X$**: every space with the finite-dimensional
   extension property into $X$ admits a norm-preserving compact extension for every compact
   operator from $X$ into any Banach space $W$, constructed via local complementation, a
   Banach-Alaoglu dual extension operator, and a Gantmacher compactness argument.
-/

/-! ### Section 1: Almost Ball Intersection Property and Characterizations -/

/-- A pseudometric space `X` has the *almost `(n, 2)`-ball intersection property* if whenever `n`
closed balls with nonnegative radii intersect pairwise, inflating each radius by any `ε > 0`
yields a nonempty total intersection. -/
def HasAlmostBallIntersectionProperty (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Prop :=
  ∀ (x : Fin n → X) (r : Fin n → ℝ),
    (∀ i, 0 ≤ r i) →
    (∀ i j, (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty) →
    ∀ ε : ℝ, 0 < ε → (⋂ i : Fin n, closedBall (x i) (r i + ε)).Nonempty

/-- The almost `4.2`-ball intersection property. -/
def HasAlmostFourBallIntersectionProperty (X : Type*) [PseudoMetricSpace X] : Prop :=
  HasAlmostBallIntersectionProperty X 4

/-- A pseudometric space `X` has the *open `(n, 2)`-ball intersection property* if every `n`
pairwise intersecting open balls of positive radii have nonempty total intersection. -/
def HasOpenBallIntersectionProperty (X : Type*) [PseudoMetricSpace X] (n : ℕ) : Prop :=
  ∀ (x : Fin n → X) (r : Fin n → ℝ),
    (∀ i, 0 < r i) →
    (∀ i j, (ball (x i) (r i) ∩ ball (x j) (r j)).Nonempty) →
    (⋂ i : Fin n, ball (x i) (r i)).Nonempty

/-- In a real normed space, two closed balls of nonnegative radii intersect iff the distance
between their centers is at most the sum of their radii. -/
lemma pairwise_closedBall_nonempty_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (closedBall x r ∩ closedBall y s).Nonempty ↔ ‖x - y‖ ≤ r + s := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [mem_closedBall, dist_eq_norm] at hzx hzy
    calc ‖x - y‖ = ‖(x - z) + (z - y)‖ := by abel_nf
      _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
      _ = ‖z - x‖ + ‖z - y‖ := by rw [norm_sub_rev]
      _ ≤ r + s := add_le_add hzx hzy
  · intro h
    by_cases h0 : r + s = 0
    · refine ⟨x, ?_, ?_⟩
      · rw [mem_closedBall, dist_self]
        exact hr
      · rw [mem_closedBall, dist_eq_norm]
        linarith
    · have hpos : 0 < r + s := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have h1 : s / (r + s) + r / (r + s) = 1 := by
        rw [← add_div, add_comm, div_self h0]
      refine ⟨(s / (r + s)) • x + (r / (r + s)) • y, ?_, ?_⟩
      · have hzx : (s / (r + s)) • x + (r / (r + s)) • y - x = (r / (r + s)) • (y - x) := by
          have hx : x = (s / (r + s)) • x + (r / (r + s)) • x := by
            rw [← add_smul, h1, one_smul]
          conv_lhs => rhs; rw [hx]
          rw [smul_sub]
          abel
        rw [mem_closedBall, dist_eq_norm, hzx, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr hpos.le), norm_sub_rev]
        calc r / (r + s) * ‖x - y‖
            ≤ r / (r + s) * (r + s) := mul_le_mul_of_nonneg_left h (div_nonneg hr hpos.le)
          _ = r := div_mul_cancel₀ r h0
      · have hzy : (s / (r + s)) • x + (r / (r + s)) • y - y = (s / (r + s)) • (x - y) := by
          have hy : y = (s / (r + s)) • y + (r / (r + s)) • y := by
            rw [← add_smul, h1, one_smul]
          conv_lhs => rhs; rw [hy]
          rw [smul_sub]
          abel
        rw [mem_closedBall, dist_eq_norm, hzy, norm_smul,
          Real.norm_of_nonneg (div_nonneg hs hpos.le)]
        calc s / (r + s) * ‖x - y‖
            ≤ s / (r + s) * (r + s) := mul_le_mul_of_nonneg_left h (div_nonneg hs hpos.le)
          _ = s := div_mul_cancel₀ s h0

/-- In a real normed space, two open balls of positive radii intersect iff the distance between
their centers is strictly less than the sum of their radii. -/
lemma pairwise_ball_nonempty_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (ball x r ∩ ball y s).Nonempty ↔ ‖x - y‖ < r + s := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [mem_ball] at hzx hzy
    rw [← dist_eq_norm]
    calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ = dist z x + dist z y := by rw [dist_comm x z]
      _ < r + s := add_lt_add hzx hzy
  · intro h
    have hrs : 0 < r + s := add_pos hr hs
    have h1 : s / (r + s) + r / (r + s) = 1 := by field_simp; ring
    have hzx : ((s / (r + s)) • x + (r / (r + s)) • y) - x = (r / (r + s)) • (y - x) := by
      calc ((s / (r + s)) • x + (r / (r + s)) • y) - x
          = (s / (r + s)) • x + (r / (r + s)) • y - (s / (r + s) + r / (r + s)) • x := by
            rw [h1, one_smul]
        _ = (r / (r + s)) • (y - x) := by rw [add_smul, smul_sub]; abel
    have hzy : ((s / (r + s)) • x + (r / (r + s)) • y) - y = (s / (r + s)) • (x - y) := by
      calc ((s / (r + s)) • x + (r / (r + s)) • y) - y
          = (s / (r + s)) • x + (r / (r + s)) • y - (s / (r + s) + r / (r + s)) • y := by
            rw [h1, one_smul]
        _ = (s / (r + s)) • (x - y) := by rw [add_smul, smul_sub]; abel
    refine ⟨(s / (r + s)) • x + (r / (r + s)) • y, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hzx, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hrs.le),
        norm_sub_rev]
      calc (r / (r + s)) * ‖x - y‖ < (r / (r + s)) * (r + s) :=
            mul_lt_mul_of_pos_left h (div_pos hr hrs)
        _ = r := div_mul_cancel₀ r hrs.ne'
    · rw [mem_ball, dist_eq_norm, hzy, norm_smul, Real.norm_of_nonneg (div_nonneg hs.le hrs.le)]
      calc (s / (r + s)) * ‖x - y‖ < (s / (r + s)) * (r + s) :=
            mul_lt_mul_of_pos_left h (div_pos hs hrs)
        _ = s := div_mul_cancel₀ s hrs.ne'

/-- The exact `(n, 2)`-ball intersection property implies the almost `(n, 2)`-ball intersection
property. -/
lemma hasAlmostBallIntersectionProperty_of_exact {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (hX : HasBallIntersectionProperty X n) :
    HasAlmostBallIntersectionProperty X n := by
  intro x r hr hpair ε hε
  obtain ⟨z, hz⟩ := hX x r hr (fun i j _ ↦ hpair i j)
  refine ⟨z, mem_iInter.2 fun i ↦ ?_⟩
  have hzi : dist z (x i) ≤ r i := mem_closedBall.1 (mem_iInter.1 hz i)
  exact mem_closedBall.2 (by linarith)

/-- The exact `4.2`-ball intersection property implies the almost `4.2`-ball intersection
property. -/
lemma hasAlmostFourBallIntersectionProperty_of_exact {X : Type*} [PseudoMetricSpace X]
    (hX : HasFourBallIntersectionProperty X) :
    HasAlmostFourBallIntersectionProperty X :=
  hasAlmostBallIntersectionProperty_of_exact
    ((hasBallIntersectionProperty_four_iff X).2 hX)

/-- Norm formulation of the almost `(n, 2)`-ball intersection property in a real normed space. -/
lemma hasAlmostBallIntersectionProperty_iff_norm {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} :
    HasAlmostBallIntersectionProperty X n ↔
      ∀ (x : Fin n → X) (r : Fin n → ℝ),
        (∀ i, 0 ≤ r i) →
        (∀ i j, ‖x i - x j‖ ≤ r i + r j) →
        ∀ ε : ℝ, 0 < ε → ∃ z : X, ∀ i, ‖z - x i‖ ≤ r i + ε := by
  constructor
  · intro h x r hr hpair ε hε
    obtain ⟨z, hz⟩ := h x r hr
      (fun i j ↦ (pairwise_closedBall_nonempty_iff (hr i) (hr j)).2 (hpair i j)) ε hε
    refine ⟨z, fun i ↦ ?_⟩
    simpa [mem_closedBall, dist_eq_norm] using mem_iInter.1 hz i
  · intro h x r hr hpair ε hε
    obtain ⟨z, hz⟩ := h x r hr
      (fun i j ↦ (pairwise_closedBall_nonempty_iff (hr i) (hr j)).1 (hpair i j)) ε hε
    refine ⟨z, mem_iInter.2 fun i ↦ ?_⟩
    simpa [mem_closedBall, dist_eq_norm] using hz i

/-- In a real normed space, the almost `(n, 2)`-ball intersection property is equivalent to the
open `(n, 2)`-ball intersection property. -/
theorem hasAlmostBallIntersectionProperty_iff_openBall {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} :
    HasAlmostBallIntersectionProperty X n ↔ HasOpenBallIntersectionProperty X n := by
  constructor
  · intro hX x r hr hpair
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, mem_iInter.2 fun i ↦ Fin.elim0 i⟩
    · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hnorm : ∀ i j, ‖x i - x j‖ < r i + r j := fun i j ↦
        (pairwise_ball_nonempty_iff (hr i) (hr j)).1 (hpair i j)
      let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
      let δ₂ : ℝ := Finset.univ.inf' Finset.univ_nonempty
        (fun p : Fin n × Fin n ↦ r p.1 + r p.2 - ‖x p.1 - x p.2‖)
      have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hr i
      have hδ₂ : 0 < δ₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun p _ ↦
        sub_pos.2 (hnorm p.1 p.2)
      let δ : ℝ := min δ₁ (δ₂ / 2)
      have hδ : 0 < δ := lt_min hδ₁ (half_pos hδ₂)
      have hδ_le_r : ∀ i, δ ≤ r i := fun i ↦
        (min_le_left _ _).trans (Finset.inf'_le r (Finset.mem_univ i))
      have hδ_le_gap : ∀ i j, 2 * δ ≤ r i + r j - ‖x i - x j‖ := fun i j ↦ by
        have h1 : δ ≤ δ₂ / 2 := min_le_right _ _
        have h2 : δ₂ ≤ r i + r j - ‖x i - x j‖ :=
          Finset.inf'_le (fun p : Fin n × Fin n ↦ r p.1 + r p.2 - ‖x p.1 - x p.2‖)
            (Finset.mem_univ (i, j))
        linarith
      obtain ⟨z, hz⟩ := (hasAlmostBallIntersectionProperty_iff_norm.1 hX)
        x (fun i ↦ r i - δ)
        (fun i ↦ sub_nonneg.2 (hδ_le_r i))
        (fun i j ↦ by linarith [hδ_le_gap i j])
        (δ / 2) (half_pos hδ)
      refine ⟨z, mem_iInter.2 fun i ↦ mem_ball.2 ?_⟩
      rw [dist_eq_norm]
      linarith [hz i]
  · intro hX
    refine hasAlmostBallIntersectionProperty_iff_norm.2 fun x r hr hpair ε hε ↦ ?_
    have hr' : ∀ i, 0 < r i + ε := fun i ↦ by linarith [hr i]
    have hpair' : ∀ i j, (ball (x i) (r i + ε) ∩ ball (x j) (r j + ε)).Nonempty := fun i j ↦
      (pairwise_ball_nonempty_iff (hr' i) (hr' j)).2 (by linarith [hpair i j])
    obtain ⟨z, hz⟩ := hX x (fun i ↦ r i + ε) hr' hpair'
    refine ⟨z, fun i ↦ ?_⟩
    have hzi : dist z (x i) < r i + ε := mem_ball.1 (mem_iInter.1 hz i)
    rw [dist_eq_norm] at hzi
    exact le_of_lt hzi

/-- In a finite-dimensional real normed space, the exact and almost `(n, 2)`-ball intersection
properties coincide. -/
theorem hasBallIntersectionProperty_iff_almost_of_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {n : ℕ} :
    HasBallIntersectionProperty X n ↔ HasAlmostBallIntersectionProperty X n := by
  refine ⟨hasAlmostBallIntersectionProperty_of_exact, fun hX x r hr hpair ↦ ?_⟩
  cases n with
  | zero => exact ⟨0, by simp⟩
  | succ n =>
    have hpair' : ∀ i j, (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty := by
      intro i j
      by_cases hij : i = j
      · subst hij
        exact ⟨x i, mem_closedBall_self (hr i), mem_closedBall_self (hr i)⟩
      · exact hpair i j hij
    choose z hz using fun k : ℕ ↦
      hX x r hr hpair' (1 / ((k : ℝ) + 1)) (by positivity)
    have hz0 : ∀ k : ℕ, z k ∈ closedBall (x 0) (r 0 + 1) := fun k ↦ by
      have hk : dist (z k) (x 0) ≤ r 0 + 1 / ((k : ℝ) + 1) :=
        mem_closedBall.1 (mem_iInter.1 (hz k) 0)
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      exact mem_closedBall.2 (by linarith)
    obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (x 0) (r 0 + 1)).tendsto_subseq hz0
    refine ⟨a, mem_iInter.2 fun i ↦ mem_closedBall.2 ?_⟩
    have hdist : Tendsto (fun k ↦ dist (z (φ k)) (x i)) atTop (𝓝 (dist a (x i))) :=
      hlim.dist tendsto_const_nhds
    have hrlim : Tendsto (fun k ↦ r i + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (r i)) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := r i)).add (h0.comp hφ.tendsto_atTop)
    exact le_of_tendsto_of_tendsto hdist hrlim
      (Eventually.of_forall fun k ↦ mem_closedBall.1 (mem_iInter.1 (hz (φ k)) i))

/-- In a finite-dimensional real normed space, the exact and almost `4.2`-ball intersection
properties coincide. -/
theorem hasFourBallIntersectionProperty_iff_almost_of_finiteDimensional {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    HasFourBallIntersectionProperty X ↔ HasAlmostFourBallIntersectionProperty X := by
  rw [← hasBallIntersectionProperty_four_iff X]
  exact hasBallIntersectionProperty_iff_almost_of_finiteDimensional

/-- Forward direction of the dual characterization of the almost `(n, 2)`-ball intersection
property. -/
lemma dual_ineq_of_hasAlmostBallIntersectionProperty {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (hX : HasAlmostBallIntersectionProperty X n)
    (x : Fin n → X) (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hpair : ∀ i j, ‖x i - x j‖ ≤ r i + r j)
    (f : Fin n → StrongDual ℝ X) (hsum : ∑ i, f i = 0) :
    ∑ i, f i (x i) ≤ ∑ i, r i * ‖f i‖ := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set S : ℝ := ∑ i, ‖f i‖
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set ε : ℝ := δ / (S + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨z, hz⟩ := hasAlmostBallIntersectionProperty_iff_norm.1 hX x r hr hpair ε hε
  have hfz : ∑ i, f i z = 0 := by
    rw [← sum_apply, hsum, zero_apply]
  have hrew : ∑ i, f i (x i) = ∑ i, f i (x i - z) := by
    calc ∑ i, f i (x i) = ∑ i, f i (x i) - ∑ i, f i z := by rw [hfz, sub_zero]
    _ = ∑ i, (f i (x i) - f i z) := by rw [Finset.sum_sub_distrib]
    _ = ∑ i, f i (x i - z) := by simp only [map_sub]
  have hbound : ∀ i, f i (x i - z) ≤ r i * ‖f i‖ + ε * ‖f i‖ := fun i ↦ by
    calc f i (x i - z) ≤ ‖f i (x i - z)‖ := Real.le_norm_self _
    _ ≤ ‖f i‖ * ‖x i - z‖ := (f i).le_opNorm _
    _ = ‖f i‖ * ‖z - x i‖ := by rw [norm_sub_rev]
    _ ≤ ‖f i‖ * (r i + ε) := mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
    _ = r i * ‖f i‖ + ε * ‖f i‖ := by ring
  have hεS : ε * S ≤ δ := by
    calc ε * S ≤ ε * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    _ = δ := div_mul_cancel₀ δ (by linarith)
  calc ∑ i, f i (x i) = ∑ i, f i (x i - z) := hrew
  _ ≤ ∑ i, (r i * ‖f i‖ + ε * ‖f i‖) := Finset.sum_le_sum fun i _ ↦ hbound i
  _ = (∑ i, r i * ‖f i‖) + ε * S := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  _ ≤ (∑ i, r i * ‖f i‖) + δ := by linarith

/-- Converse direction of the dual characterization of the almost `(n, 2)`-ball intersection
property, via Hahn-Banach separation in `Fin n → X`. -/
lemma hasAlmostBallIntersectionProperty_of_dual_ineq {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    (h : ∀ (x : Fin n → X) (r : Fin n → ℝ), (∀ i, 0 ≤ r i) →
      (∀ i j, ‖x i - x j‖ ≤ r i + r j) →
      ∀ (f : Fin n → StrongDual ℝ X), ∑ i, f i = 0 →
        ∑ i, f i (x i) ≤ ∑ i, r i * ‖f i‖) :
    HasAlmostBallIntersectionProperty X n := by
  rw [hasAlmostBallIntersectionProperty_iff_norm]
  intro x r hr hpair ε hε
  by_contra hno
  push Not at hno
  let s : Set (Fin n → X) := Set.univ.pi fun i => ball (0 : X) (r i + ε)
  let t : Set (Fin n → X) := {y | ∃ z : X, y = fun i => z - x i}
  have hs_conv : Convex ℝ s := convex_pi fun i _ => convex_ball (0 : X) (r i + ε)
  have hs_open : IsOpen s := isOpen_set_pi Set.finite_univ fun i _ => isOpen_ball
  have ht_conv : Convex ℝ t := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ a b _ _ hab
    refine ⟨a • z₁ + b • z₂, ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
    calc
      a • z₁ - a • x i + (b • z₂ - b • x i)
          = a • z₁ + b • z₂ - (a + b) • x i := by rw [add_smul]; abel
      _ = a • z₁ + b • z₂ - x i := by rw [hab, one_smul]
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro y hy ⟨z, rfl⟩
    obtain ⟨i, hi⟩ := hno z
    have hyi : ‖z - x i‖ < r i + ε := by
      simpa [s, mem_ball_zero_iff] using hy i (Set.mem_univ i)
    linarith
  obtain ⟨F, u, hFs, hFt⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  have h0_mem : (0 : Fin n → X) ∈ s := fun i _ => by
    simp only [Pi.zero_apply, mem_ball_zero_iff, norm_zero]
    linarith [hr i]
  have hu_pos : 0 < u := by
    simpa only [map_zero] using hFs 0 h0_mem
  let g : Fin n → StrongDual ℝ X := fun i =>
    -(F.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n => X) i))
  have hF_eq : ∀ y : Fin n → X, F y = -∑ i, g i (y i) := by
    intro y
    have hsum_single : ∑ i, Pi.single i (y i) = y := Finset.univ_sum_single y
    calc
      F y = F (∑ i, Pi.single i (y i)) := by rw [hsum_single]
      _ = ∑ i, F (Pi.single i (y i)) := map_sum F _ _
      _ = -∑ i, g i (y i) := by
        simp only [g, neg_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.single_apply, Finset.sum_neg_distrib, neg_neg]
  have hsum : ∑ i, g i = 0 := by
    ext z
    simp only [zero_apply]
    have hbound : ∀ w : X, (∑ i, g i) w ≤ (∑ i, g i (x i)) - u := by
      intro w
      have hw : u ≤ F (fun i => w - x i) := hFt (fun i => w - x i) ⟨w, rfl⟩
      rw [hF_eq] at hw
      simp only [map_sub, Finset.sum_sub_distrib, neg_sub] at hw
      simp only [FunLike.coe_sum, Finset.sum_apply]
      linarith
    by_contra hne
    set c : ℝ := ((∑ i, g i (x i)) - u + 1) / (∑ i, g i) z
    have hc := hbound (c • z)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hc
    linarith
  have hu_le : u ≤ ∑ i, g i (x i) := by
    have h0t : u ≤ F (fun i => (0 : X) - x i) := hFt (fun i => (0 : X) - x i) ⟨0, rfl⟩
    rw [hF_eq] at h0t
    simpa only [zero_sub, map_neg, Finset.sum_neg_distrib, neg_neg] using h0t
  have hle_u : ∑ i, (r i + ε) * ‖g i‖ ≤ u := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hu_pos.le
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hex : ∀ i : Fin n, ∃ v : X, ‖v‖ < 1 ∧
          (r i + ε) * ‖g i‖ - δ / n < (r i + ε) * g i v := by
        intro i
        have hri : 0 < r i + ε := by linarith [hr i]
        have hη : 0 < δ / ((n : ℝ) * (r i + ε)) := by positivity
        by_cases hgi : ‖g i‖ = 0
        · refine ⟨0, by simp, ?_⟩
          rw [hgi, mul_zero, map_zero, mul_zero]
          have : 0 < δ / (n : ℝ) := by positivity
          linarith
        · have hgi_pos : 0 < ‖g i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgi)
          set c : ℝ := max 0 (‖g i‖ - δ / ((n : ℝ) * (r i + ε)))
          have hc_nonneg : 0 ≤ c := le_max_left _ _
          have hc_lt : c < ‖g i‖ := max_lt hgi_pos (by linarith)
          have hnot : ¬(‖g i‖ ≤ c) := not_le.2 hc_lt
          have hex_w : ∃ w : X, c * ‖w‖ < ‖g i w‖ := by
            by_contra hall
            push Not at hall
            exact hnot (ContinuousLinearMap.opNorm_le_bound (g i) hc_nonneg hall)
          obtain ⟨w, hw⟩ := hex_w
          have hw_pos : 0 < ‖w‖ := by
            by_contra hle
            have hw0 : w = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 hle) (norm_nonneg _))
            simp [hw0] at hw
          let w' : X := (if 0 ≤ g i w then (1 : ℝ) else -1) • (‖w‖⁻¹ • w)
          have hw'_norm : ‖w'‖ = 1 := by
            simp only [w', norm_smul, Real.norm_eq_abs, norm_inv]
            split_ifs <;> simp [inv_mul_cancel₀ hw_pos.ne']
          have hw'_val : c < g i w' := by
            have h1 : g i w' = ‖g i w‖ / ‖w‖ := by
              simp only [w', map_smul, smul_eq_mul, Real.norm_eq_abs]
              split_ifs with h0
              · rw [abs_of_nonneg h0]; ring
              · rw [abs_of_neg (not_le.1 h0)]; ring
            rw [h1, lt_div_iff₀ hw_pos]
            exact hw
          have hgw'_pos : 0 < g i w' := lt_of_le_of_lt hc_nonneg hw'_val
          set s_sc : ℝ := (1 + c / g i w') / 2
          have hs_lt : s_sc < 1 := by
            have : c / g i w' < 1 := (div_lt_one hgw'_pos).2 hw'_val
            dsimp only [s_sc]
            linarith
          have hs_pos : 0 < s_sc := by
            have : 0 ≤ c / g i w' := div_nonneg hc_nonneg hgw'_pos.le
            dsimp only [s_sc]
            linarith
          refine ⟨s_sc • w', ?_, ?_⟩
          · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hw'_norm, mul_one]
            exact hs_lt
          · have hcg : c < g i (s_sc • w') := by
              rw [map_smul, smul_eq_mul]
              have hcs : c / g i w' < s_sc := by
                have : c / g i w' < 1 := (div_lt_one hgw'_pos).2 hw'_val
                dsimp only [s_sc]
                linarith
              calc
                c = (c / g i w') * g i w' := (div_mul_cancel₀ c hgw'_pos.ne').symm
                _ < s_sc * g i w' := mul_lt_mul_of_pos_right hcs hgw'_pos
            have hmul : (r i + ε) * c < (r i + ε) * g i (s_sc • w') :=
              mul_lt_mul_of_pos_left hcg hri
            have hge : (r i + ε) * ‖g i‖ - δ / n ≤ (r i + ε) * c := by
              have hc_ge : ‖g i‖ - δ / ((n : ℝ) * (r i + ε)) ≤ c := le_max_right _ _
              calc
                (r i + ε) * ‖g i‖ - δ / n
                    = (r i + ε) * (‖g i‖ - δ / ((n : ℝ) * (r i + ε))) := by
                      field_simp [hri.ne', (Nat.cast_pos.2 hn).ne']
                _ ≤ (r i + ε) * c := mul_le_mul_of_nonneg_left hc_ge hri.le
            linarith
      choose v hv_norm hv_val using hex
      let y : Fin n → X := fun i => -((r i + ε) • v i)
      have hy : y ∈ s := fun i _ => by
        have hri : 0 < r i + ε := by linarith [hr i]
        simp only [y, mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hri]
        calc
          (r i + ε) * ‖v i‖ < (r i + ε) * 1 := mul_lt_mul_of_pos_left (hv_norm i) hri
          _ = r i + ε := mul_one _
      have hFy : F y = ∑ i, (r i + ε) * g i (v i) := by
        rw [hF_eq]
        simp only [y, map_neg, map_smul, smul_eq_mul, Finset.sum_neg_distrib, neg_neg]
      have hFy_lt : ∑ i, (r i + ε) * g i (v i) < u := hFy ▸ hFs y hy
      have hsum_le :
          ∑ i : Fin n, ((r i + ε) * ‖g i‖ - δ / n) ≤ ∑ i : Fin n, (r i + ε) * g i (v i) :=
        Finset.sum_le_sum fun i _ => (hv_val i).le
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.2 hn).ne'] at hsum_le
      linarith
  have hdual : ∑ i, g i (x i) ≤ ∑ i, r i * ‖g i‖ := h x r hr hpair g hsum
  have hexpand : ∑ i, (r i + ε) * ‖g i‖ = ∑ i, r i * ‖g i‖ + ε * ∑ i, ‖g i‖ := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_norm_le : ∑ i, ‖g i‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have : 0 < ε * ∑ i, ‖g i‖ := mul_pos hε hpos
    linarith
  have hsum_norm_eq : ∑ i, ‖g i‖ = 0 :=
    le_antisymm hsum_norm_le (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hgi_zero : ∀ i, ‖g i‖ = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (g j)).1 hsum_norm_eq i
      (Finset.mem_univ i)
  have hsum_r_zero : ∑ i, r i * ‖g i‖ = 0 := by
    simp [hgi_zero]
  linarith

/-- Dual characterization of the almost `(n, 2)`-ball intersection property. -/
theorem hasAlmostBallIntersectionProperty_iff_dual {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} :
    HasAlmostBallIntersectionProperty X n ↔
      ∀ (x : Fin n → X) (r : Fin n → ℝ), (∀ i, 0 ≤ r i) →
        (∀ i j, ‖x i - x j‖ ≤ r i + r j) →
        ∀ (f : Fin n → StrongDual ℝ X), ∑ i, f i = 0 →
          ∑ i, f i (x i) ≤ ∑ i, r i * ‖f i‖ :=
  ⟨fun hX x r hr hpair f hsum ↦
      dual_ineq_of_hasAlmostBallIntersectionProperty hX x r hr hpair f hsum,
   hasAlmostBallIntersectionProperty_of_dual_ineq⟩

/-! ### Section 2: Compact Extension Properties and Finite-Dimensional `ℓ_∞^n`-Approximation -/

/-- A real normed space `X` has the *compact operator extension property into `X`* if every compact
linear operator from a subspace `Y` of a real Banach space `Z` into `X` admits, for every `ε > 0`,
a compact linear extension to `Z` with norm at most `(1 + ε) * ‖T‖`. -/
def HasCompactExtensionInto (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (Y : Submodule ℝ Z) (T : Y →L[ℝ] X), IsCompactOperator T →
    ∀ ε : ℝ, 0 < ε →
      ∃ T' : Z →L[ℝ] X, IsCompactOperator T' ∧ (∀ y : Y, T' y = T y) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖

/-- A real normed space `X` has the *finite-dimensional extension property into `X`* if every
continuous linear operator from a subspace `Y` of a finite-dimensional real normed space `Z` into
`X` admits, for every `ε > 0`, a continuous linear extension to `Z` with norm at most
`(1 + ε) * ‖T‖`. -/
def HasFiniteDimExtensionInto (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Y : Submodule ℝ Z) (T : Y →L[ℝ] X),
    ∀ ε : ℝ, 0 < ε →
      ∃ T' : Z →L[ℝ] X, (∀ y : Y, T' y = T y) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖

/-- A real normed space `X` has the *metric compact operator extension property from `X`* if for
every isometric embedding `ι : X →ₗᵢ[ℝ] Z` into a real Banach space `Z`, every real Banach space
`W`, and every compact linear operator `T : X →L[ℝ] W`, there exists a compact linear operator
`T' : Z →L[ℝ] W` with `T' ∘ ι = T` and `‖T'‖ ≤ ‖T‖`.

Only the definition is stated in this file; extension theorems from `X` are proved elsewhere. -/
def HasMetricCompactExtensionFrom (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : X →ₗᵢ[ℝ] Z)
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (T : X →L[ℝ] W), IsCompactOperator T →
      ∃ T' : Z →L[ℝ] W, IsCompactOperator T' ∧ (∀ x : X, T' (ι x) = T x) ∧ ‖T'‖ ≤ ‖T‖

/-- A real normed space `X` has the *compact operator extension property from `X`* if every compact
linear operator from `X` into a real Banach space `W` extends to any ambient real Banach space `Z`
with norm increased by at most a factor `1 + ε`.

Only the definition is stated in this file; extension theorems from `X` are proved elsewhere. -/
def HasCompactExtensionFrom (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (ι : X →ₗᵢ[ℝ] Z)
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (T : X →L[ℝ] W), IsCompactOperator T →
    ∀ ε : ℝ, 0 < ε →
      ∃ T' : Z →L[ℝ] W, IsCompactOperator T' ∧ (∀ x : X, T' (ι x) = T x) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖

/-- A real normed space `X` has the *finite-dimensional `ℓ_∞^n`-subspace approximation property*
(the `ℒ_{∞, 1+}`-space property) if every finite-dimensional subspace `E ≤ X` is contained in a
finite-dimensional subspace `F ≤ X` that is `(1 + ε)`-isomorphic to `ℓ_∞^n` for some `n`. -/
def HasFiniteDimLInftyApprox (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (E : Submodule ℝ X), FiniteDimensional ℝ E →
    ∀ ε : ℝ, 0 < ε →
      ∃ (F : Submodule ℝ X) (n : ℕ) (Φ : F ≃L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)),
        E ≤ F ∧ (∀ x : F, ‖(x : X)‖ ≤ ‖Φ x‖) ∧ (∀ x : F, ‖Φ x‖ ≤ (1 + ε) * ‖(x : X)‖)

/-! ### Section 3: Finite-Dimensional `ℓ_∞^n`-Approximation Implies Ball Intersection and
Compact Extension Into `X` -/

/-- Coordinatewise Hahn-Banach norm-preserving extension of a continuous linear operator into
`ℓ_∞^n`. -/
lemma exists_extension_into_piLp_top {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Y : Submodule ℝ Z) (n : ℕ) (T : Y →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    ∃ T' : Z →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ), (∀ y : Y, T' y = T y) ∧ ‖T'‖ ≤ ‖T‖ := by
  let e : PiLp ⊤ (fun _ : Fin n ↦ ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    PiLp.continuousLinearEquiv ⊤ ℝ (fun _ : Fin n ↦ ℝ)
  let f : Fin n → (Y →L[ℝ] ℝ) :=
    fun i ↦ (ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp T)
  have hf_norm : ∀ i, ‖f i‖ ≤ ‖T‖ := fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y ↦ by
      calc ‖f i y‖ = ‖T y i‖ := rfl
        _ ≤ ‖T y‖ := PiLp.norm_apply_le (T y) i
        _ ≤ ‖T‖ * ‖y‖ := T.le_opNorm y
  choose g hg_ext hg_norm using fun i ↦ exists_extension_norm_eq Y (f i)
  refine ⟨e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi g), ?_, ?_⟩
  · intro y
    ext i
    exact hg_ext i y
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun z ↦ ?_
    rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ ?_) (by positivity)
    calc ‖(e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi g)) z i‖
        = ‖g i z‖ := rfl
      _ ≤ ‖g i‖ * ‖z‖ := (g i).le_opNorm z
      _ = ‖f i‖ * ‖z‖ := by rw [hg_norm i]
      _ ≤ ‖T‖ * ‖z‖ := mul_le_mul_of_nonneg_right (hf_norm i) (norm_nonneg z)

/-- A subspace `F ≤ X` that is `(1 + δ)`-isomorphic to `ℓ_∞^n` admits a continuous linear
projection `P : X →L[ℝ] X` onto `F` with `‖P‖ ≤ 1 + δ`. -/
lemma exists_proj_of_lInftyEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Submodule ℝ X} {n : ℕ} (Φ : F ≃L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : ∀ x : F, ‖(x : X)‖ ≤ ‖Φ x‖) (hhi : ∀ x : F, ‖Φ x‖ ≤ (1 + δ) * ‖(x : X)‖) :
    ∃ P : X →L[ℝ] X, (∀ x : F, P x = x) ∧ (∀ x : X, P x ∈ F) ∧ ‖P‖ ≤ 1 + δ := by
  obtain ⟨Φ', hΦ'_ext, hΦ'_norm⟩ := exists_extension_into_piLp_top F n Φ.toContinuousLinearMap
  have hΦ_norm : ‖Φ.toContinuousLinearMap‖ ≤ 1 + δ :=
    ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ hhi x
  refine ⟨F.subtypeL.comp (Φ.symm.toContinuousLinearMap.comp Φ'), ?_, ?_, ?_⟩
  · intro x
    simp [hΦ'_ext x]
  · intro x
    exact (Φ.symm (Φ' x)).2
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
    calc
      ‖(F.subtypeL.comp (Φ.symm.toContinuousLinearMap.comp Φ')) x‖
          = ‖((Φ.symm (Φ' x) : F) : X)‖ := rfl
      _ ≤ ‖Φ (Φ.symm (Φ' x))‖ := hlo (Φ.symm (Φ' x))
      _ = ‖Φ' x‖ := by rw [Φ.apply_symm_apply]
      _ ≤ ‖Φ'‖ * ‖x‖ := Φ'.le_opNorm x
      _ ≤ (1 + δ) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (hΦ'_norm.trans hΦ_norm) (norm_nonneg x)

/-- Any continuous linear operator `T : Y →L[ℝ] X` taking values in a subspace `F ≤ X` that is
`(1 + δ)`-isomorphic to `ℓ_∞^n` extends to `Z` with values in `F` and norm at most
`(1 + δ) * ‖T‖`. -/
lemma exists_extension_into_of_lInftyEquiv {Z X : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ Z) {F : Submodule ℝ X} {n : ℕ}
    (Φ : F ≃L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : ∀ x : F, ‖(x : X)‖ ≤ ‖Φ x‖) (hhi : ∀ x : F, ‖Φ x‖ ≤ (1 + δ) * ‖(x : X)‖)
    (T : Y →L[ℝ] X) (hTF : ∀ y : Y, T y ∈ F) :
    ∃ T' : Z →L[ℝ] X, (∀ y : Y, T' y = T y) ∧ (∀ z : Z, T' z ∈ F) ∧ ‖T'‖ ≤ (1 + δ) * ‖T‖ := by
  let S : Y →L[ℝ] PiLp ⊤ (fun _ : Fin n ↦ ℝ) :=
    Φ.toContinuousLinearMap.comp (T.codRestrict F hTF)
  have hSnorm : ‖S‖ ≤ (1 + δ) * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound S
      (mul_nonneg (by linarith) (norm_nonneg T)) fun y ↦ ?_
    calc
      ‖S y‖ = ‖Φ (T.codRestrict F hTF y)‖ := rfl
      _ ≤ (1 + δ) * ‖(T.codRestrict F hTF y : X)‖ := hhi _
      _ = (1 + δ) * ‖T y‖ := rfl
      _ ≤ (1 + δ) * (‖T‖ * ‖y‖) := by
        gcongr
        exact T.le_opNorm y
      _ = (1 + δ) * ‖T‖ * ‖y‖ := by ring
  obtain ⟨S', hS'ext, hS'norm⟩ := exists_extension_into_piLp_top Y n S
  refine ⟨(F.subtypeL.comp Φ.symm.toContinuousLinearMap).comp S', ?_, ?_, ?_⟩
  · intro y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Submodule.coe_subtypeL, Submodule.coe_subtype, hS'ext y]
    change (Φ.symm (Φ (T.codRestrict F hTF y)) : X) = T y
    rw [Φ.symm_apply_apply]
    rfl
  · intro z
    exact (Φ.symm (S' z)).2
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by linarith) (norm_nonneg T)) fun z ↦ ?_
    calc
      ‖((F.subtypeL.comp Φ.symm.toContinuousLinearMap).comp S') z‖
        = ‖(Φ.symm (S' z) : X)‖ := rfl
      _ ≤ ‖Φ (Φ.symm (S' z))‖ := hlo _
      _ = ‖S' z‖ := by rw [Φ.apply_symm_apply]
      _ ≤ ‖S'‖ * ‖z‖ := S'.le_opNorm z
      _ ≤ ((1 + δ) * ‖T‖) * ‖z‖ := by
        gcongr
        exact hS'norm.trans hSnorm

/-- Every space with the finite-dimensional `ℓ_∞^n`-subspace approximation property has the almost
`(n, 2)`-ball intersection property for every `n`. -/
theorem hasAlmostBallIntersectionProperty_of_hasFiniteDimLInftyApprox {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasFiniteDimLInftyApprox X) (n : ℕ) :
    HasAlmostBallIntersectionProperty X n := by
  rw [hasAlmostBallIntersectionProperty_iff_norm]
  intro x r hr hpair ε hε
  let E : Submodule ℝ X := Submodule.span ℝ (Set.range x)
  have hE : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let R : ℝ := ∑ i : Fin n, r i
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ hr i
  let δ : ℝ := ε / (R + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨F, m, Φ, hEF, hlo, hhi⟩ := hX E hE δ hδ
  let xF : Fin n → F := fun i ↦ ⟨x i, hEF (Submodule.subset_span (Set.mem_range_self i))⟩
  let y : Fin n → PiLp ⊤ (fun _ : Fin m ↦ ℝ) := fun i ↦ Φ (xF i)
  let r' : Fin n → ℝ := fun i ↦ (1 + δ) * r i
  have hr' : ∀ i, 0 ≤ r' i := fun i ↦ mul_nonneg (by linarith) (hr i)
  have hy_pair : ∀ i j, ‖y i - y j‖ ≤ r' i + r' j := fun i j ↦ by
    calc ‖y i - y j‖ = ‖Φ (xF i - xF j)‖ := by simp only [y, map_sub]
      _ ≤ (1 + δ) * ‖((xF i - xF j : F) : X)‖ := hhi (xF i - xF j)
      _ = (1 + δ) * ‖x i - x j‖ := by simp only [xF, Submodule.coe_sub]
      _ ≤ (1 + δ) * (r i + r j) := by gcongr; exact hpair i j
      _ = r' i + r' j := by simp only [r']; ring
  have hcoord : ∀ k : Fin m, ∃ wk : ℝ, ∀ i : Fin n, ‖wk - y i k‖ ≤ r' i := fun k ↦ by
    have hpair_k : ∀ i j : Fin n, i ≠ j →
        (closedBall (y i k) (r' i) ∩ closedBall (y j k) (r' j)).Nonempty := fun i j _ ↦ by
      rw [pairwise_closedBall_nonempty_iff (hr' i) (hr' j)]
      calc ‖y i k - y j k‖ = ‖(y i - y j) k‖ := rfl
        _ ≤ ‖y i - y j‖ := PiLp.norm_apply_le (y i - y j) k
        _ ≤ r' i + r' j := hy_pair i j
    obtain ⟨wk, hwk⟩ := real_hasBallIntersectionProperty n (fun i ↦ y i k) r' hr' hpair_k
    exact ⟨wk, fun i ↦ by simpa [mem_closedBall, dist_eq_norm] using mem_iInter.1 hwk i⟩
  choose wk hwk using hcoord
  let w : PiLp ⊤ (fun _ : Fin m ↦ ℝ) := WithLp.toLp ⊤ wk
  have hw : ∀ i : Fin n, ‖w - y i‖ ≤ r' i := fun i ↦ by
    rw [PiLp.norm_eq_ciSup]
    exact Real.iSup_le (fun k ↦ hwk k i) (hr' i)
  refine ⟨(Φ.symm w : X), fun i ↦ ?_⟩
  have hri : r i ≤ R := Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)
  have hδr : δ * r i ≤ ε := by
    calc δ * r i ≤ δ * (R + 1) := by gcongr; linarith
      _ = ε := div_mul_cancel₀ ε (by linarith)
  calc ‖(Φ.symm w : X) - x i‖
      = ‖((Φ.symm w - xF i : F) : X)‖ := by simp only [xF, Submodule.coe_sub]
    _ ≤ ‖Φ (Φ.symm w - xF i)‖ := hlo (Φ.symm w - xF i)
    _ = ‖w - y i‖ := by simp only [y, map_sub, ContinuousLinearEquiv.apply_symm_apply]
    _ ≤ r' i := hw i
    _ = r i + δ * r i := by simp only [r']; ring
    _ ≤ r i + ε := by linarith

/-- Every space with the finite-dimensional `ℓ_∞^n`-subspace approximation property has the almost
`4.2`-ball intersection property. -/
theorem hasAlmostFourBallIntersectionProperty_of_hasFiniteDimLInftyApprox {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasFiniteDimLInftyApprox X) :
    HasAlmostFourBallIntersectionProperty X :=
  hasAlmostBallIntersectionProperty_of_hasFiniteDimLInftyApprox hX 4

/-- Under finite-dimensional `ℓ_∞^n`-approximation, any compact linear operator `S : Y →L[ℝ] X`
can be approximated in operator norm by `P ∘ S` where `P` is a `(1 + δ)`-projection onto a
finite-dimensional subspace `F ≤ X` that is `(1 + δ)`-isomorphic to `ℓ_∞^m`. -/
lemma exists_finiteRank_approx_of_isCompactOperator {Y X : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasFiniteDimLInftyApprox X) (S : Y →L[ℝ] X) (hS : IsCompactOperator S)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (F : Submodule ℝ X) (m : ℕ) (Φ : F ≃L[ℝ] PiLp ⊤ (fun _ : Fin m ↦ ℝ)) (P : X →L[ℝ] X),
      (∀ x : F, ‖(x : X)‖ ≤ ‖Φ x‖) ∧ (∀ x : F, ‖Φ x‖ ≤ (1 + δ) * ‖(x : X)‖) ∧
      (∀ x : F, P x = x) ∧ (∀ x : X, P x ∈ F) ∧ ‖P‖ ≤ 1 + δ ∧ ‖S - P.comp S‖ ≤ η := by
  have htb : TotallyBounded (S '' closedBall (0 : Y) 1) :=
    (hS.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  have h2δ : 0 < 2 + δ := by linarith
  set ε : ℝ := η / (2 + δ)
  have hε : 0 < ε := div_pos hη h2δ
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb ε hε
  let E : Submodule ℝ X := Submodule.span ℝ t
  have hE_fin : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ ht_fin
  obtain ⟨F, m, Φ, hEF, hlo, hhi⟩ := hX E hE_fin δ hδ
  obtain ⟨P, hP_fix, hP_mem, hP_norm⟩ := exists_proj_of_lInftyEquiv Φ hδ.le hlo hhi
  refine ⟨F, m, Φ, P, hlo, hhi, hP_fix, hP_mem, hP_norm, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hη.le fun u ↦ ?_
  by_cases hu : u = 0
  · subst hu
    simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set u₀ : Y := ‖u‖⁻¹ • u
  have hu0_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ hu_pos.ne']
  have hu0_mem : u₀ ∈ closedBall (0 : Y) 1 := by
    simp [mem_closedBall, hu0_norm]
  have hSu0_mem : S u₀ ∈ ⋃ y ∈ t, ball y ε := ht_cov ⟨u₀, hu0_mem, rfl⟩
  simp only [mem_iUnion, mem_ball, dist_eq_norm] at hSu0_mem
  obtain ⟨y, hyt, hy_dist⟩ := hSu0_mem
  have hyF : y ∈ F := hEF (Submodule.subset_span hyt)
  have hPy : P y = y := hP_fix ⟨y, hyF⟩
  have h_eq : (S - P.comp S) u₀ = (S u₀ - y) - P (S u₀ - y) := by
    simp [map_sub, hPy]
  have h_bound_u0 : ‖(S - P.comp S) u₀‖ ≤ η := by
    calc ‖(S - P.comp S) u₀‖
        = ‖(S u₀ - y) - P (S u₀ - y)‖ := by rw [h_eq]
      _ ≤ ‖S u₀ - y‖ + ‖P (S u₀ - y)‖ := norm_sub_le _ _
      _ ≤ ‖S u₀ - y‖ + ‖P‖ * ‖S u₀ - y‖ := by
          gcongr
          exact P.le_opNorm _
      _ = (1 + ‖P‖) * ‖S u₀ - y‖ := by ring
      _ ≤ (1 + (1 + δ)) * ε := by
          have h1 : 1 + ‖P‖ ≤ 1 + (1 + δ) := by linarith
          have h2 : 0 ≤ 1 + ‖P‖ := by positivity
          exact mul_le_mul h1 hy_dist.le (norm_nonneg _) (by linarith)
      _ = η := by
          simp only [ε]
          field_simp [h2δ.ne']
          ring
  have hu_eq : (S - P.comp S) u = ‖u‖ • (S - P.comp S) u₀ := by
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  rw [hu_eq, norm_smul, Real.norm_of_nonneg hu_pos.le]
  calc ‖u‖ * ‖(S - P.comp S) u₀‖ ≤ ‖u‖ * η :=
        mul_le_mul_of_nonneg_left h_bound_u0 hu_pos.le
    _ = η * ‖u‖ := mul_comm _ _

/-- Single telescoping step: given a compact operator `S : Y →L[ℝ] X` from a subspace `Y ≤ Z`,
there exists a compact (finite-rank) operator `U : Z →L[ℝ] X` with `‖U‖ ≤ (1 + δ)^2 * ‖S‖`
whose restriction to `Y` approximates `S` within `η`. -/
lemma exists_telescoping_step {Z X : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasFiniteDimLInftyApprox X) (Y : Submodule ℝ Z)
    (S : Y →L[ℝ] X) (hS : IsCompactOperator S) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ U : Z →L[ℝ] X,
      IsCompactOperator U ∧ ‖U‖ ≤ (1 + δ) ^ 2 * ‖S‖ ∧ ‖S - U.comp Y.subtypeL‖ ≤ η := by
  obtain ⟨F, m, Φ, P, hlo, hhi, _, hPF, hPnorm, happrox⟩ :=
    exists_finiteRank_approx_of_isCompactOperator hX S hS hη hδ
  obtain ⟨U, hUext, hUF, hUnorm⟩ :=
    exists_extension_into_of_lInftyEquiv Y Φ hδ.le hlo hhi (P.comp S) (fun y ↦ hPF (S y))
  have : FiniteDimensional ℝ F := FiniteDimensional.of_injective Φ.toLinearMap Φ.injective
  have hUcomp : IsCompactOperator U := by
    refine ⟨(Subtype.val : F → X) '' closedBall (0 : F) ‖U‖,
      (isCompact_closedBall (0 : F) ‖U‖).image continuous_subtype_val,
      mem_of_superset (closedBall_mem_nhds (0 : Z) zero_lt_one) ?_⟩
    intro z hz
    refine ⟨⟨U z, hUF z⟩, ?_, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc ‖(⟨U z, hUF z⟩ : F)‖ = ‖U z‖ := rfl
      _ ≤ ‖U‖ * ‖z‖ := U.le_opNorm z
      _ ≤ ‖U‖ * 1 := by gcongr; exact mem_closedBall_zero_iff.1 hz
      _ = ‖U‖ := mul_one _
  have hUeq : U.comp Y.subtypeL = P.comp S := by
    ext y
    exact hUext y
  refine ⟨U, hUcomp, ?_, ?_⟩
  · calc ‖U‖ ≤ (1 + δ) * ‖P.comp S‖ := hUnorm
      _ ≤ (1 + δ) * (‖P‖ * ‖S‖) := by gcongr; exact ContinuousLinearMap.opNorm_comp_le P S
      _ ≤ (1 + δ) * ((1 + δ) * ‖S‖) := by gcongr
      _ = (1 + δ) ^ 2 * ‖S‖ := by ring
  · rw [hUeq]
    exact happrox

/-- Every real Banach space with the finite-dimensional `ℓ_∞^n`-subspace approximation property
has the compact operator extension property into `X`. -/
theorem hasCompactExtensionInto_of_hasFiniteDimLInftyApprox {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : HasFiniteDimLInftyApprox X) :
    HasCompactExtensionInto X := by
  intro Z _ _ _ Y T hT ε hε
  by_cases hT0 : T = 0
  · refine ⟨0, isCompactOperator_zero, fun y ↦ by simp [hT0], by simp [hT0]⟩
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  set c : ℝ := min ε 1
  have hc0 : 0 < c := lt_min hε zero_lt_one
  have hcε : c ≤ ε := min_le_left ε 1
  have hc1 : c ≤ 1 := min_le_right ε 1
  set δ : ℝ := c / 8
  set r : ℝ := c / 4
  have hδ : 0 < δ := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hrpos : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hstep : ∀ (n : ℕ) (S : { f : Y →L[ℝ] X // IsCompactOperator f }),
      ∃ U : Z →L[ℝ] X, IsCompactOperator U ∧ ‖U‖ ≤ (1 + δ) ^ 2 * ‖S.1‖ ∧
        ‖S.1 - U.comp Y.subtypeL‖ ≤ r ^ (n + 1) * ‖T‖ := fun n S ↦
    exists_telescoping_step hX Y S.1 S.2 (by positivity) hδ
  choose U_of hU_of_comp hU_of_norm hU_of_approx using hstep
  let S : ℕ → { f : Y →L[ℝ] X // IsCompactOperator f } :=
    Nat.rec ⟨T, hT⟩ fun n Sn ↦
      ⟨Sn.1 - (U_of n Sn).comp Y.subtypeL, Sn.2.sub ((hU_of_comp n Sn).comp_clm Y.subtypeL)⟩
  let U : ℕ → Z →L[ℝ] X := fun n ↦ U_of n (S n)
  have hS0 : (S 0).1 = T := rfl
  have hS_succ : ∀ n, (S (n + 1)).1 = (S n).1 - (U n).comp Y.subtypeL := fun _ ↦ rfl
  have hU_comp : ∀ n, IsCompactOperator (U n) := fun n ↦ hU_of_comp n (S n)
  have hU_norm : ∀ n, ‖U n‖ ≤ (1 + δ) ^ 2 * ‖(S n).1‖ := fun n ↦ hU_of_norm n (S n)
  have hS_norm : ∀ n, ‖(S n).1‖ ≤ r ^ n * ‖T‖ := by
    intro n
    cases n with
    | zero => simp [hS0]
    | succ k =>
      rw [hS_succ]
      exact hU_of_approx k (S k)
  have hU_bound : ∀ n, ‖U n‖ ≤ (1 + δ) ^ 2 * ‖T‖ * r ^ n := by
    intro n
    calc
      ‖U n‖ ≤ (1 + δ) ^ 2 * ‖(S n).1‖ := hU_norm n
      _ ≤ (1 + δ) ^ 2 * (r ^ n * ‖T‖) := by gcongr; exact hS_norm n
      _ = (1 + δ) ^ 2 * ‖T‖ * r ^ n := by ring
  have hgeom : Summable (fun n : ℕ ↦ (1 + δ) ^ 2 * ‖T‖ * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hU_summable_norm : Summable (fun n ↦ ‖U n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hU_bound hgeom
  have hU_summable : Summable U := hU_summable_norm.of_norm
  let T' : Z →L[ℝ] X := ∑' n, U n
  have hT'_hasSum : HasSum U T' := hU_summable.hasSum
  have hT'_tendsto : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, U n) atTop (𝓝 T') :=
    hT'_hasSum.tendsto_sum_nat
  have hsum_comp : ∀ N, IsCompactOperator ⇑(∑ n ∈ Finset.range N, U n) := by
    intro N
    induction N with
    | zero => simp [isCompactOperator_zero]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      exact ih.add (hU_comp N)
  have hT'_comp : IsCompactOperator T' :=
    isClosed_setOfPred_isCompactOperator.mem_of_tendsto hT'_tendsto (Eventually.of_forall hsum_comp)
  have htele : ∀ N, T - (∑ n ∈ Finset.range N, U n).comp Y.subtypeL = (S N).1 := by
    intro N
    induction N with
    | zero => simp [hS0]
    | succ N ih =>
      rw [Finset.sum_range_succ, ContinuousLinearMap.add_comp, ← sub_sub, ih, hS_succ]
  have hT'_ext : ∀ y : Y, T' y = T y := by
    intro y
    have h1 : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, U n) (y : Z)) atTop (𝓝 (T' y)) :=
      ((ContinuousLinearMap.apply ℝ X (y : Z)).continuous.tendsto T').comp hT'_tendsto
    have h2 : Tendsto (fun N ↦ ‖T y - (∑ n ∈ Finset.range N, U n) (y : Z)‖) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun N ↦ r ^ N * ‖T‖ * ‖y‖)
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
      · have htele_y : T y - (∑ n ∈ Finset.range N, U n) (y : Z) = (S N).1 y := by
          have := congrArg (fun f : Y →L[ℝ] X ↦ f y) (htele N)
          simpa using this
        rw [htele_y]
        calc
          ‖(S N).1 y‖ ≤ ‖(S N).1‖ * ‖y‖ := (S N).1.le_opNorm y
          _ ≤ (r ^ N * ‖T‖) * ‖y‖ := by gcongr; exact hS_norm N
      · have hpow : Tendsto (fun N ↦ r ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
        simpa using (hpow.mul_const ‖T‖).mul_const ‖y‖
    have h3 : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, U n) (y : Z)) atTop (𝓝 (T y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [norm_sub_rev] using h2
    exact tendsto_nhds_unique h1 h3
  have hT'_norm : ‖T'‖ ≤ (1 + ε) * ‖T‖ := by
    have hle1 : ‖T'‖ ≤ ∑' n, ‖U n‖ := norm_tsum_le_tsum_norm hU_summable_norm
    have hle2 : ∑' n, ‖U n‖ ≤ ∑' n, (1 + δ) ^ 2 * ‖T‖ * r ^ n :=
      hU_summable_norm.tsum_le_tsum hU_bound hgeom
    have hsum_val : ∑' n, (1 + δ) ^ 2 * ‖T‖ * r ^ n = (1 + δ) ^ 2 * ‖T‖ * (1 - r)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have hfac : (1 + δ) ^ 2 * (1 - r)⁻¹ ≤ 1 + c := by
      have h1r : 0 < 1 - r := by linarith
      rw [mul_inv_le_iff₀ h1r]
      dsimp only [δ, r]
      nlinarith
    calc
      ‖T'‖ ≤ ∑' n, ‖U n‖ := hle1
      _ ≤ ∑' n, (1 + δ) ^ 2 * ‖T‖ * r ^ n := hle2
      _ = (1 + δ) ^ 2 * ‖T‖ * (1 - r)⁻¹ := hsum_val
      _ = ((1 + δ) ^ 2 * (1 - r)⁻¹) * ‖T‖ := by ring
      _ ≤ (1 + c) * ‖T‖ := by gcongr
      _ ≤ (1 + ε) * ‖T‖ := by gcongr
  exact ⟨T', hT'_comp, hT'_ext, hT'_norm⟩

/-! ### Section 4: Equivalence Between Almost `(n, 2)`-Ball Intersection and
Finite-Dimensional Extension Into `X` -/

/-- The compact operator extension property into `X` implies the finite-dimensional extension
property into `X`. -/
lemma hasFiniteDimExtensionInto_of_hasCompactExtensionInto {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasCompactExtensionInto X) :
    HasFiniteDimExtensionInto X := by
  intro Z _ _ _ Y T ε hε
  have : CompleteSpace Z := FiniteDimensional.completeSpace ℝ Z
  have : ProperSpace Y := FiniteDimensional.proper ℝ Y
  have hT : IsCompactOperator T :=
    ⟨T '' closedBall (0 : Y) 1, (isCompact_closedBall (0 : Y) 1).image T.continuous,
      mem_of_superset (closedBall_mem_nhds (0 : Y) zero_lt_one)
        (subset_preimage_image T _)⟩
  obtain ⟨T', -, hT'ext, hT'norm⟩ := hX Z Y T hT ε hε
  exact ⟨T', hT'ext, hT'norm⟩


private lemma exists_approx_point_of_hasFiniteDimExtensionInto {X L : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (hX : HasFiniteDimExtensionInto X)
    (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (ι : E →ₗᵢ[ℝ] L) (w : L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : X, ∀ e : E, ‖z - (e : X)‖ ≤ (1 + δ) * ‖w - ι e‖ := by
  let Y₀ : Submodule ℝ L := LinearMap.range ι.toLinearMap
  let Z : Submodule ℝ L := Y₀ ⊔ Submodule.span ℝ {w}
  have : FiniteDimensional ℝ Y₀ := Module.Finite.range ι.toLinearMap
  have : FiniteDimensional ℝ (Submodule.span ℝ ({w} : Set L)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton w)
  have : FiniteDimensional ℝ Z := Submodule.finiteDimensional_sup Y₀ (Submodule.span ℝ {w})
  let Y : Submodule ℝ Z := Y₀.comap Z.subtype
  let eEquiv : E ≃ₗ[ℝ] Y₀ := LinearEquiv.ofInjective ι.toLinearMap ι.injective
  let toY₀ : Y →ₗ[ℝ] Y₀ :=
    { toFun := fun y ↦ ⟨((y : Z) : L), y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let T_lin : Y →ₗ[ℝ] X := E.subtype.comp (eEquiv.symm.toLinearMap.comp toY₀)
  have hT_bound : ∀ y : Y, ‖T_lin y‖ ≤ 1 * ‖y‖ := by
    intro y
    rw [one_mul]
    have hy : ι (eEquiv.symm (toY₀ y)) = ((y : Z) : L) :=
      congrArg Subtype.val (eEquiv.apply_symm_apply (toY₀ y))
    have hnorm : ‖T_lin y‖ = ‖y‖ := by
      calc
        ‖T_lin y‖ = ‖eEquiv.symm (toY₀ y)‖ := rfl
        _ = ‖ι (eEquiv.symm (toY₀ y))‖ := (ι.norm_map _).symm
        _ = ‖((y : Z) : L)‖ := by rw [hy]
        _ = ‖y‖ := rfl
    exact hnorm.le
  let T : Y →L[ℝ] X := T_lin.mkContinuous 1 hT_bound
  have hT_norm : ‖T‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one hT_bound
  obtain ⟨T', hT'ext, hT'norm⟩ := hX Z Y T δ hδ
  have hT'le : ‖T'‖ ≤ 1 + δ := hT'norm.trans (by nlinarith)
  let wZ : Z := ⟨w, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton w))⟩
  refine ⟨T' wZ, fun e ↦ ?_⟩
  let ye : Y := ⟨⟨ι e, Submodule.mem_sup_left ⟨e, rfl⟩⟩, ⟨e, rfl⟩⟩
  have hT'ye : T' (ye : Z) = (e : X) := by
    rw [hT'ext ye]
    change (eEquiv.symm (toY₀ ye) : X) = (e : X)
    have he : toY₀ ye = eEquiv e := rfl
    rw [he, eEquiv.symm_apply_apply]
  rw [← hT'ye, ← map_sub]
  calc
    ‖T' (wZ - (ye : Z))‖ ≤ ‖T'‖ * ‖wZ - (ye : Z)‖ := T'.le_opNorm _
    _ ≤ (1 + δ) * ‖w - ι e‖ := by
      gcongr
      exact le_of_eq rfl

/-- The finite-dimensional extension property into `X` implies the almost `(n, 2)`-ball
intersection property for every `n`. -/
theorem hasAlmostBallIntersectionProperty_of_hasFiniteDimExtensionInto {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasFiniteDimExtensionInto X) (n : ℕ) :
    HasAlmostBallIntersectionProperty X n := by
  rw [hasAlmostBallIntersectionProperty_iff_norm]
  intro x r hr hpair ε hε
  let E : Submodule ℝ X := Submodule.span ℝ (Set.range x)
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let xE : Fin n → E := fun i ↦ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  let ι := evalLpInftyLi E
  have hpair_lp : ∀ i j : Fin n, i ≠ j →
      (closedBall (ι (xE i)) (r i) ∩ closedBall (ι (xE j)) (r j)).Nonempty := by
    intro i j _
    rw [pairwise_closedBall_nonempty_iff (hr i) (hr j), ← map_sub, ι.norm_map]
    exact hpair i j
  obtain ⟨w, hw⟩ := lp_hasBallIntersectionProperty_top _ n (fun i ↦ ι (xE i)) r hr hpair_lp
  have hsum_nonneg : 0 ≤ ∑ i, r i := Finset.sum_nonneg (fun i _ ↦ hr i)
  let δ : ℝ := ε / (1 + ∑ i, r i)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨z, hz⟩ := exists_approx_point_of_hasFiniteDimExtensionInto hX E ι w hδ
  refine ⟨z, fun i ↦ ?_⟩
  have hwi : ‖w - ι (xE i)‖ ≤ r i := by
    simpa [dist_eq_norm] using mem_closedBall.1 (mem_iInter.1 hw i)
  have hri_le : r i ≤ ∑ j, r j := Finset.single_le_sum (fun j _ ↦ hr j) (Finset.mem_univ i)
  have hδri : δ * r i ≤ ε := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  calc
    ‖z - x i‖ = ‖z - (xE i : X)‖ := rfl
    _ ≤ (1 + δ) * ‖w - ι (xE i)‖ := hz (xE i)
    _ ≤ (1 + δ) * r i := by gcongr
    _ = r i + δ * r i := by ring
    _ ≤ r i + ε := by linarith

/-- The compact operator extension property into `X` implies the almost `4.2`-ball intersection
property. -/
theorem hasAlmostFourBallIntersectionProperty_of_hasCompactExtensionInto {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : HasCompactExtensionInto X) :
    HasAlmostFourBallIntersectionProperty X :=
  hasAlmostBallIntersectionProperty_of_hasFiniteDimExtensionInto
    (hasFiniteDimExtensionInto_of_hasCompactExtensionInto hX) 4

/-- Codimension-one extension of a linear operator from a finite-dimensional subspace `Y ≤ Z`
into `X`, assuming the almost `(n, 2)`-ball intersection property for all `n`. -/
lemma exists_codimOne_extension_of_hasAlmostBallIntersectionProperty {Z X : Type u}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n)
    (Y : Submodule ℝ Z) [FiniteDimensional ℝ Y]
    {z₀ : Z} (hz₀ : z₀ ∉ Y) (T : Y →L[ℝ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ T' : ↥(Y ⊔ Submodule.span ℝ {z₀}) →L[ℝ] X,
      (∀ y : Y, T' ⟨y, Submodule.mem_sup_left y.2⟩ = T y) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖ := by
  classical
  by_cases hT0 : T = 0
  · refine ⟨0, fun y ↦ by simp [hT0], ?_⟩
    simp [hT0]
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hYclosed : IsClosed (Y : Set Z) := Y.isClosed_of_finiteDimensional
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.mp hYclosed.isOpen_compl z₀ hz₀
  have hd_le : ∀ y : Y, d ≤ ‖(y : Z) - z₀‖ := by
    intro y
    have hnot : (y : Z) ∉ Metric.ball z₀ d := fun h ↦ hball h y.2
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hnot
    exact hnot
  set δ : ℝ := (ε / 2) * ‖T‖ * d
  have hδ : 0 < δ := by positivity
  set η : ℝ := (ε / 4) * d
  have hη : 0 < η := by positivity
  set R : ℝ := ((2 + ε) * ‖T‖ * ‖z₀‖ + δ) / (ε * ‖T‖)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : Y) R).totallyBounded η hη
  let F : Finset Y := insert (0 : Y) ht_fin.toFinset
  have h0F : (0 : Y) ∈ F := Finset.mem_insert_self (0 : Y) _
  have hF_cov : ∀ y : Y, ‖y‖ ≤ R → ∃ u ∈ F, ‖y - u‖ < η := by
    intro y hy
    have hy' : y ∈ Metric.closedBall (0 : Y) R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.mp (ht_cov hy')
    refine ⟨u, Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hu), ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hyu
  let e : Fin F.card ≃ F := F.equivFin.symm
  let u : Fin F.card → Y := fun i ↦ (e i).1
  obtain ⟨x₀, hx₀⟩ :=
    (hasAlmostBallIntersectionProperty_iff_norm.mp (hX F.card))
      (fun i ↦ T (u i)) (fun i ↦ ‖T‖ * ‖(u i : Z) - z₀‖)
      (fun i ↦ by positivity)
      (fun i j ↦ by
        calc ‖T (u i) - T (u j)‖ = ‖T (u i - u j)‖ := by rw [← map_sub]
          _ ≤ ‖T‖ * ‖u i - u j‖ := T.le_opNorm _
          _ = ‖T‖ * ‖((u i : Z) - z₀) + (z₀ - (u j : Z))‖ := by
            congr 1
            change ‖(u i : Z) - (u j : Z)‖ = _
            congr 1; abel
          _ ≤ ‖T‖ * (‖(u i : Z) - z₀‖ + ‖z₀ - (u j : Z)‖) := by
            gcongr; exact norm_add_le _ _
          _ = ‖T‖ * ‖(u i : Z) - z₀‖ + ‖T‖ * ‖(u j : Z) - z₀‖ := by
            rw [norm_sub_rev z₀ (u j : Z)]; ring)
      δ hδ
  have hx₀_mem : ∀ v ∈ F, ‖x₀ - T v‖ ≤ ‖T‖ * ‖(v : Z) - z₀‖ + δ := by
    intro v hv
    simpa [u] using hx₀ (e.symm ⟨v, hv⟩)
  have hx₀_all : ∀ y : Y, ‖x₀ - T y‖ ≤ (1 + ε) * ‖T‖ * ‖(y : Z) - z₀‖ := by
    intro y
    by_cases hyR : ‖y‖ ≤ R
    · obtain ⟨v, hvF, hyv⟩ := hF_cov y hyR
      have h1 : ‖x₀ - T v‖ ≤ ‖T‖ * ‖(v : Z) - z₀‖ + δ := hx₀_mem v hvF
      have h2 : ‖(v : Z) - z₀‖ ≤ ‖(y : Z) - z₀‖ + ‖y - v‖ := by
        calc ‖(v : Z) - z₀‖ = ‖((y : Z) - z₀) - ((y : Z) - (v : Z))‖ := by congr 1; abel
          _ ≤ ‖(y : Z) - z₀‖ + ‖(y : Z) - (v : Z)‖ := norm_sub_le _ _
          _ = ‖(y : Z) - z₀‖ + ‖y - v‖ := rfl
      have h3 : ‖T v - T y‖ ≤ ‖T‖ * ‖y - v‖ := by
        calc ‖T v - T y‖ = ‖T (v - y)‖ := by rw [← map_sub]
          _ ≤ ‖T‖ * ‖v - y‖ := T.le_opNorm _
          _ = ‖T‖ * ‖y - v‖ := by rw [norm_sub_rev]
      have h4 : ‖x₀ - T y‖ ≤ ‖x₀ - T v‖ + ‖T v - T y‖ := by
        calc ‖x₀ - T y‖ = ‖(x₀ - T v) + (T v - T y)‖ := by congr 1; abel
          _ ≤ ‖x₀ - T v‖ + ‖T v - T y‖ := norm_add_le _ _
      calc ‖x₀ - T y‖ ≤ ‖x₀ - T v‖ + ‖T v - T y‖ := h4
        _ ≤ (‖T‖ * ‖(v : Z) - z₀‖ + δ) + ‖T‖ * ‖y - v‖ := add_le_add h1 h3
        _ ≤ (‖T‖ * (‖(y : Z) - z₀‖ + ‖y - v‖) + δ) + ‖T‖ * ‖y - v‖ := by gcongr
        _ = ‖T‖ * ‖(y : Z) - z₀‖ + 2 * ‖T‖ * ‖y - v‖ + δ := by ring
        _ ≤ ‖T‖ * ‖(y : Z) - z₀‖ + 2 * ‖T‖ * η + δ := by gcongr
        _ = ‖T‖ * ‖(y : Z) - z₀‖ + ε * ‖T‖ * d := by simp only [η, δ]; ring
        _ ≤ ‖T‖ * ‖(y : Z) - z₀‖ + ε * ‖T‖ * ‖(y : Z) - z₀‖ := by gcongr; exact hd_le y
        _ = (1 + ε) * ‖T‖ * ‖(y : Z) - z₀‖ := by ring
    · push Not at hyR
      have hx₀_norm : ‖x₀‖ ≤ ‖T‖ * ‖z₀‖ + δ := by
        have h0 := hx₀_mem 0 h0F
        simpa using h0
      have hsub : ‖x₀ - T y‖ ≤ ‖x₀‖ + ‖T‖ * ‖y‖ := by
        calc ‖x₀ - T y‖ ≤ ‖x₀‖ + ‖T y‖ := norm_sub_le _ _
          _ ≤ ‖x₀‖ + ‖T‖ * ‖y‖ := by gcongr; exact T.le_opNorm y
      have htri : ‖y‖ - ‖z₀‖ ≤ ‖(y : Z) - z₀‖ := norm_sub_norm_le (y : Z) z₀
      have hεT : 0 < ε * ‖T‖ := mul_pos hε hTpos
      have hyR' : (2 + ε) * ‖T‖ * ‖z₀‖ + δ < ε * ‖T‖ * ‖y‖ := by
        have h := (div_lt_iff₀ hεT).mp hyR
        linarith
      have h1εT : 0 ≤ (1 + ε) * ‖T‖ := by positivity
      have htri' : (1 + ε) * ‖T‖ * (‖y‖ - ‖z₀‖) ≤ (1 + ε) * ‖T‖ * ‖(y : Z) - z₀‖ :=
        mul_le_mul_of_nonneg_left htri h1εT
      linarith
  have hdecomp : ∀ w : ↥(Y ⊔ Submodule.span ℝ {z₀}),
      ∃! p : Y × ℝ, (p.1 : Z) + p.2 • z₀ = (w : Z) := by
    intro w
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp w.2
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨(⟨y, hy⟩, a), hyz, ?_⟩
    rintro ⟨y', a'⟩ h'
    have h1 : (y' : Z) + a' • z₀ = y + a • z₀ := h'.trans hyz.symm
    have hdiff : (a' - a) • z₀ = y - (y' : Z) := by
      calc (a' - a) • z₀ = a' • z₀ - a • z₀ := sub_smul a' a z₀
        _ = ((y' : Z) + a' • z₀) - (y' : Z) - a • z₀ := by abel
        _ = (y + a • z₀) - (y' : Z) - a • z₀ := by rw [h1]
        _ = y - (y' : Z) := by abel
    have ha : a' = a := by
      by_contra hne
      have hne' : a' - a ≠ 0 := sub_ne_zero.mpr hne
      have hzY : z₀ ∈ Y := by
        have hmem : (a' - a) • z₀ ∈ Y := by
          rw [hdiff]
          exact Y.sub_mem hy y'.2
        have := Y.smul_mem (a' - a)⁻¹ hmem
        rwa [inv_smul_smul₀ hne'] at this
      exact hz₀ hzY
    subst ha
    have hy_eq : (y' : Z) = y := add_right_cancel h1
    exact Prod.ext (Subtype.ext hy_eq) rfl
  let decomp : ↥(Y ⊔ Submodule.span ℝ {z₀}) → Y × ℝ := fun w ↦ (hdecomp w).choose
  have hdecomp_spec : ∀ w, ((decomp w).1 : Z) + (decomp w).2 • z₀ = (w : Z) :=
    fun w ↦ (hdecomp w).choose_spec.1
  have hdecomp_eq : ∀ (w : ↥(Y ⊔ Submodule.span ℝ {z₀})) (y : Y) (a : ℝ),
      (y : Z) + a • z₀ = (w : Z) → decomp w = (y, a) :=
    fun w y a h ↦ ((hdecomp w).choose_spec.2 (y, a) h).symm
  let T'ₗ : ↥(Y ⊔ Submodule.span ℝ {z₀}) →ₗ[ℝ] X :=
    { toFun := fun w ↦ T (decomp w).1 + (decomp w).2 • x₀
      map_add' := fun w₁ w₂ ↦ by
        have hsum : decomp (w₁ + w₂) = ((decomp w₁).1 + (decomp w₂).1, (decomp w₁).2
            + (decomp w₂).2) := by
          apply hdecomp_eq
          push_cast
          rw [add_smul, ← hdecomp_spec w₁, ← hdecomp_spec w₂]
          abel
        rw [hsum, map_add, add_smul]
        abel
      map_smul' := fun c w ↦ by
        have hsmul : decomp (c • w) = (c • (decomp w).1, c * (decomp w).2) := by
          apply hdecomp_eq
          push_cast
          rw [mul_smul, ← smul_add, hdecomp_spec w]
        rw [hsmul, RingHom.id_apply, map_smul, smul_add, mul_smul] }
  have hbound : ∀ w : ↥(Y ⊔ Submodule.span ℝ {z₀}), ‖T'ₗ w‖ ≤ (1 + ε) * ‖T‖ * ‖w‖ := by
    intro w
    set p := decomp w
    have hpw : (p.1 : Z) + p.2 • z₀ = (w : Z) := hdecomp_spec w
    change ‖T p.1 + p.2 • x₀‖ ≤ (1 + ε) * ‖T‖ * ‖w‖
    by_cases hp2 : p.2 = 0
    · have hpw' : (p.1 : Z) = (w : Z) := by simpa [hp2] using hpw
      have hnorm : ‖p.1‖ = ‖w‖ := by
        change ‖(p.1 : Z)‖ = ‖(w : Z)‖
        rw [hpw']
      calc ‖T p.1 + p.2 • x₀‖ = ‖T p.1‖ := by simp [hp2]
        _ ≤ ‖T‖ * ‖p.1‖ := T.le_opNorm p.1
        _ ≤ (1 + ε) * ‖T‖ * ‖p.1‖ := by
          have : 0 ≤ ε * ‖T‖ * ‖p.1‖ := by positivity
          linarith
        _ = (1 + ε) * ‖T‖ * ‖w‖ := by rw [hnorm]
    · set y' : Y := (-p.2⁻¹) • p.1
      have hval : p.2 • (x₀ - T y') = T p.1 + p.2 • x₀ := by
        calc p.2 • (x₀ - T y')
            = p.2 • x₀ - p.2 • ((-p.2⁻¹) • T p.1) := by rw [smul_sub, map_smul]
          _ = p.2 • x₀ - (p.2 * -p.2⁻¹) • T p.1 := by rw [smul_smul]
          _ = p.2 • x₀ - (-1 : ℝ) • T p.1 := by rw [mul_neg, mul_inv_cancel₀ hp2]
          _ = T p.1 + p.2 • x₀ := by rw [neg_smul, one_smul, sub_neg_eq_add, add_comm]
      have hvec : p.2 • ((y' : Z) - z₀) = -(w : Z) := by
        calc p.2 • ((y' : Z) - z₀)
            = p.2 • ((-p.2⁻¹) • (p.1 : Z)) - p.2 • z₀ := by rw [smul_sub]; rfl
          _ = (p.2 * -p.2⁻¹) • (p.1 : Z) - p.2 • z₀ := by rw [smul_smul]
          _ = (-1 : ℝ) • (p.1 : Z) - p.2 • z₀ := by rw [mul_neg, mul_inv_cancel₀ hp2]
          _ = -((p.1 : Z) + p.2 • z₀) := by rw [neg_smul, one_smul]; abel
          _ = -(w : Z) := by rw [hpw]
      calc ‖T p.1 + p.2 • x₀‖ = ‖p.2 • (x₀ - T y')‖ := by rw [← hval]
        _ = ‖p.2‖ * ‖x₀ - T y'‖ := norm_smul _ _
        _ ≤ ‖p.2‖ * ((1 + ε) * ‖T‖ * ‖(y' : Z) - z₀‖) :=
          mul_le_mul_of_nonneg_left (hx₀_all y') (norm_nonneg _)
        _ = (1 + ε) * ‖T‖ * (‖p.2‖ * ‖(y' : Z) - z₀‖) := by ring
        _ = (1 + ε) * ‖T‖ * ‖p.2 • ((y' : Z) - z₀)‖ := by rw [norm_smul]
        _ = (1 + ε) * ‖T‖ * ‖-(w : Z)‖ := by rw [hvec]
        _ = (1 + ε) * ‖T‖ * ‖w‖ := by rw [norm_neg]; rfl
  refine ⟨T'ₗ.mkContinuous ((1 + ε) * ‖T‖) hbound, ?_, ?_⟩
  · intro y
    have hdec : decomp ⟨y, Submodule.mem_sup_left y.2⟩ = (y, 0) :=
      hdecomp_eq ⟨y, Submodule.mem_sup_left y.2⟩ y 0 (by simp)
    simp [LinearMap.mkContinuous_apply, T'ₗ, hdec]
  · exact LinearMap.mkContinuous_norm_le _ (by positivity) hbound

/-- The almost `(n, 2)`-ball intersection property for all `n` implies the finite-dimensional
extension property into `X`. -/
theorem hasFiniteDimExtensionInto_of_hasAlmostBallIntersectionProperty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ∀ n, HasAlmostBallIntersectionProperty X n) :
    HasFiniteDimExtensionInto X := by
  intro Z _ _ _ Y T ε hε
  suffices ∀ (k : ℕ) (Y : Submodule ℝ Z), Module.finrank ℝ Z - Module.finrank ℝ Y = k →
      ∀ (T : Y →L[ℝ] X) (ε : ℝ), 0 < ε →
        ∃ T' : Z →L[ℝ] X, (∀ y : Y, T' y = T y) ∧ ‖T'‖ ≤ (1 + ε) * ‖T‖ from
    this (Module.finrank ℝ Z - Module.finrank ℝ Y) Y rfl T ε hε
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Y hk T ε hε
    by_cases hY : Y = ⊤
    · let e : Z →L[ℝ] Y :=
        { toFun := fun z ↦ ⟨z, hY ▸ Submodule.mem_top⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := continuous_induced_rng.2 continuous_id }
      refine ⟨T.comp e, fun y ↦ rfl, ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
      have h1 : ‖(T.comp e) z‖ ≤ ‖T‖ * ‖z‖ := by
        simpa [e] using T.le_opNorm (e z)
      have h2 : 0 ≤ ε * ‖T‖ * ‖z‖ := by positivity
      linarith
    · have hex : ∃ z₀ : Z, z₀ ∉ Y := by
        by_contra h
        push Not at h
        exact hY (eq_top_iff.2 fun z _ ↦ h z)
      obtain ⟨z₀, hz₀⟩ := hex
      set Y₁ : Submodule ℝ Z := Y ⊔ Submodule.span ℝ {z₀}
      have hlt : Y < Y₁ := lt_of_le_of_ne le_sup_left fun heq ↦
        hz₀ (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self z₀))
      have hfr_lt : Module.finrank ℝ Y < Module.finrank ℝ Y₁ :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hfr_le : Module.finrank ℝ Y₁ ≤ Module.finrank ℝ Z :=
        Submodule.finrank_le Y₁
      let δ : ℝ := min 1 (ε / 3)
      have hδ : 0 < δ := lt_min zero_lt_one (by linarith)
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ2 : δ ≤ ε / 3 := min_le_right _ _
      obtain ⟨T₁, hT₁_ext, hT₁_norm⟩ :=
        exists_codimOne_extension_of_hasAlmostBallIntersectionProperty hX Y hz₀ T hδ
      obtain ⟨T', hT'_ext, hT'_norm⟩ :=
        ih (Module.finrank ℝ Z - Module.finrank ℝ Y₁) (by omega) Y₁ rfl T₁ δ hδ
      refine ⟨T', fun y ↦ ?_, ?_⟩
      · simpa using (hT'_ext ⟨y, Submodule.mem_sup_left y.2⟩).trans (hT₁_ext y)
      · calc ‖T'‖ ≤ (1 + δ) * ‖T₁‖ := hT'_norm
          _ ≤ (1 + δ) * ((1 + δ) * ‖T‖) := by gcongr
          _ = (1 + δ) * (1 + δ) * ‖T‖ := by ring
          _ ≤ (1 + ε) * ‖T‖ := by
            gcongr
            nlinarith

/-- Equivalence between the finite-dimensional extension property into `X` and the almost
`(n, 2)`-ball intersection property for all `n`. -/
theorem hasFiniteDimExtensionInto_iff_forall_hasAlmostBallIntersectionProperty {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasFiniteDimExtensionInto X ↔ ∀ n, HasAlmostBallIntersectionProperty X n :=
  ⟨hasAlmostBallIntersectionProperty_of_hasFiniteDimExtensionInto,
   hasFiniteDimExtensionInto_of_hasAlmostBallIntersectionProperty⟩

end PaperLib.Analysis.Normed.L1Predual.CompactExtension
