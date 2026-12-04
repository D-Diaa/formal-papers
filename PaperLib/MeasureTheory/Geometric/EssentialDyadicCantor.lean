module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import PaperLib.MeasureTheory.Geometric.DyadicContent

import PaperLib.MeasureTheory.Covering.HalfBallBesicovitch

/-!
# Dyadic-Capped Cantor Trees and Hausdorff Dimension Lower Bounds

This module constructs a finite-level weighted Cantor tree inside a finite-dimensional real normed
space `E` from an abstract dyadic-capped branching hypothesis relative to a Lipschitz chart
`Ψ : E → EuclideanSpace ℝ (Fin d)` and establishes a Carathéodory lower bound on the Hausdorff
dimension of the resulting `limsup` set of closed balls, proved entirely under standard Lean
axioms.

## Main results

- `PaperLib.MeasureTheory.ofReal_le_dimH_limsup_of_dyadicBranching`: given concentric closed balls
  `closedBall (x n) (R' n) ⊆ closedBall (x n) (R n)` with upper capacity bounds `c n ≤ C_up *
  R' n ^ s` and a dyadic-capped branching oracle preserving a `(2 * (4^d + 1))⁻¹` fraction of
  capacity under the `s`-dimensional unit dyadic Frostman cap, proves
  `ENNReal.ofReal t ≤ dimH (Filter.limsup (fun n ↦ Metric.closedBall (x n) (R n)) Filter.atTop)`
  for every `0 < t < s`.

## References

- É. Daviaud, *A dimensional mass transference principle for Borel probability measures and
  applications*, Advances in Mathematics **474** (2025), 110304, Section 3.
  DOI: `10.1016/j.aim.2025.110304`.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics 44, Cambridge University Press, 1995.
  DOI: `10.1017/CBO9780511623813`.
-/

public section

open Filter Metric Set
open _root_.MeasureTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Private Geometric Helpers -/

section GeometricHelpers

private lemma dist_gt_add_of_disjoint_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x₁ x₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : Disjoint (Metric.closedBall x₁ r₁) (Metric.closedBall x₂ r₂)) :
    r₁ + r₂ < dist x₁ x₂ := by
  by_contra hle; push Not at hle
  have hsum : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  let τ : ℝ := r₁ / (r₁ + r₂)
  let w : E := (1 - τ) • x₁ + τ • x₂
  have hτ0 : 0 ≤ τ := div_nonneg hr₁.le hsum.le
  have hτ1 : 0 ≤ 1 - τ := sub_nonneg.mpr ((div_le_one hsum).mpr (by linarith))
  have hw1 : w ∈ Metric.closedBall x₁ r₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show w - x₁ = τ • (x₂ - x₁) by dsimp [w]; module,
      norm_smul, Real.norm_of_nonneg hτ0, ← dist_eq_norm, dist_comm]
    exact (mul_le_mul_of_nonneg_left hle hτ0).trans_eq (div_mul_cancel₀ r₁ hsum.ne')
  have hw2 : w ∈ Metric.closedBall x₂ r₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show w - x₂ = (1 - τ) • (x₁ - x₂) by dsimp [w]; module,
      norm_smul, Real.norm_of_nonneg hτ1, ← dist_eq_norm]
    have h1τ : 1 - τ = r₂ / (r₁ + r₂) := by dsimp [τ]; field_simp [hsum.ne']; ring
    exact (mul_le_mul_of_nonneg_left hle hτ1).trans_eq
      (by rw [h1τ]; exact div_mul_cancel₀ r₂ hsum.ne')
  exact Set.disjoint_left.mp hdisj hw1 hw2

/-- Geometric packing bound: any finite pairwise-disjoint family of closed balls meeting
`ball y ρ` with radii strictly larger than `ρ` has cardinality bounded by a constant depending
only on `E`. -/
private lemma exists_large_ball_packing_const
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (y : E) {ρ : ℝ}, 0 < ρ →
      ∀ (S : Finset ℕ) (z : ℕ → E) (rad : ℕ → ℝ),
        (S : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (z m) (rad m)) →
        (∀ m ∈ S, (Metric.closedBall (z m) (rad m) ∩ Metric.ball y ρ).Nonempty ∧ ρ < rad m) →
        S.card ≤ N := by
  classical
  obtain ⟨N, hN1, hN⟩ := exists_card_le_of_pairwise_dist_ge E
    (R := 2) (δ := 1) (by norm_num) (by norm_num)
  refine ⟨N, hN1, fun y ρ hρ S z rad hdisj hS ↦ ?_⟩
  let q : ℕ → E := fun m ↦
    if h : (Metric.closedBall (z m) (rad m) ∩ Metric.ball y ρ).Nonempty then h.some else y
  let p : ℕ → E := fun m ↦ (1 - ρ / (2 * rad m)) • q m + (ρ / (2 * rad m)) • z m
  have hp_ball : ∀ m ∈ S, p m ∈ Metric.closedBall y (2 * ρ) := fun m hm ↦ by
    have ⟨hne, hrad⟩ := hS m hm
    have hq : q m ∈ Metric.closedBall (z m) (rad m) ∩ Metric.ball y ρ := by
      simpa only [q, hne, ↓reduceDIte] using hne.some_mem
    have hτ : 0 < ρ / (2 * rad m) := div_pos hρ (by linarith)
    have hpq : dist (p m) (q m) ≤ ρ / 2 := by
      rw [dist_eq_norm,
        show p m - q m = (ρ / (2 * rad m)) • (z m - q m) by dsimp [p]; module,
        norm_smul, Real.norm_of_nonneg hτ.le, ← dist_eq_norm, dist_comm]
      exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hq.1) hτ.le).trans_eq
        (by field_simp [(hρ.trans hrad).ne'])
    rw [Metric.mem_closedBall]
    linarith [dist_triangle (p m) (q m) y, Metric.mem_ball.mp hq.2]
  have hp_sub : ∀ m ∈ S, Metric.ball (p m) (ρ / 2) ⊆ Metric.closedBall (z m) (rad m) :=
    fun m hm w hw ↦ by
      have ⟨hne, hrad⟩ := hS m hm
      have hq : q m ∈ Metric.closedBall (z m) (rad m) ∩ Metric.ball y ρ := by
        simpa only [q, hne, ↓reduceDIte] using hne.some_mem
      have h1τ : 0 ≤ 1 - ρ / (2 * rad m) :=
        sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
      have hpz : dist (p m) (z m) ≤ rad m - ρ / 2 := by
        rw [dist_eq_norm,
          show p m - z m = (1 - ρ / (2 * rad m)) • (q m - z m) by dsimp [p]; module,
          norm_smul, Real.norm_of_nonneg h1τ, ← dist_eq_norm]
        exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hq.1) h1τ).trans_eq
          (by field_simp [(hρ.trans hrad).ne'])
      rw [Metric.mem_closedBall]
      linarith [dist_triangle w (p m) (z m), Metric.mem_ball.mp hw]
  have hp_sep : ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → 1 * ρ ≤ dist (p m₁) (p m₂) :=
    fun m₁ hm₁ m₂ hm₂ hne ↦ by
      rw [one_mul]; by_contra hlt; push Not at hlt
      let w : E := (1 / 2 : ℝ) • (p m₁ + p m₂)
      have hw₁ : w ∈ Metric.ball (p m₁) (ρ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm,
          show w - p m₁ = (1 / 2 : ℝ) • (p m₂ - p m₁) by dsimp [w]; module,
          norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, dist_comm]
        linarith
      have hw₂ : w ∈ Metric.ball (p m₂) (ρ / 2) := by
        rw [Metric.mem_ball, dist_eq_norm,
          show w - p m₂ = (1 / 2 : ℝ) • (p m₁ - p m₂) by dsimp [w]; module,
          norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
        linarith
      exact Set.disjoint_left.mp (hdisj hm₁ hm₂ hne) (hp_sub m₁ hm₁ hw₁) (hp_sub m₂ hm₂ hw₂)
  have hinj : Set.InjOn p S := fun m₁ hm₁ m₂ hm₂ heq ↦ by
    by_contra hne
    have := hp_sep m₁ hm₁ m₂ hm₂ hne
    rw [heq, dist_self] at this
    linarith
  rw [← Finset.card_image_of_injOn hinj]
  refine hN y hρ (S.image p)
    (fun u hu ↦ let ⟨m, hm, h⟩ := Finset.mem_image.mp hu; h ▸ hp_ball m hm)
    fun u hu v hv huv ↦ ?_
  rcases Finset.mem_image.mp hu with ⟨m₁, hm₁, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨m₂, hm₂, rfl⟩
  exact hp_sep m₁ hm₁ m₂ hm₂ (fun h ↦ huv (congrArg p h))

end GeometricHelpers

/-! ### Recursive Weighted Cantor Tree and Two-Scale Bound -/

section TreeConstruction

/-- Fixed geometric and branching parameters for the recursive Cantor tree construction. -/
private structure TreeCtx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) where
  Ψ : E → EuclideanSpace ℝ (Fin d)
  lam : ℝ
  L : ℝ
  hlam : 0 < lam
  hL : 1 ≤ L
  hhi : ∀ u v : E, dist (Ψ u) (Ψ v) ≤ lam * L * dist u v
  x : ℕ → E
  r : ℕ → ℝ
  R : ℕ → ℝ
  R' : ℕ → ℝ
  c : ℕ → ℝ
  hr_pos : ∀ n, 0 < r n
  hR'_pos : ∀ n, 0 < R' n
  hR'_hi : ∀ n, R' n < R n
  hR'_lt_r : ∀ n, R' n < r n
  s : ℝ
  t : ℝ
  hs : 0 < s
  ht : 0 < t
  hts : t < s
  n₀ : ℕ
  hn₀_sub : Metric.closedBall (x n₀) (R n₀) ⊆ Ψ ⁻¹' halfOpenUnitCube d
  hc_n₀_pos : 0 < c n₀
  hlam_L_Rn₀ : lam * L * R n₀ < 1 / 4
  N_big : ℕ
  hN_big : 1 ≤ N_big
  hpack : ∀ (y : E) {ρ : ℝ}, 0 < ρ → ∀ (S : Finset ℕ) (z : ℕ → E) (rad : ℕ → ℝ),
    (S : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (z m) (rad m)) →
    (∀ m ∈ S, (Metric.closedBall (z m) (rad m) ∩ Metric.ball y ρ).Nonempty ∧ ρ < rad m) →
    S.card ≤ N_big
  hc_le : ∀ n, Metric.ball (x n) (R' n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
    c n ≤ (5 : ℝ) ^ d * (2 : ℝ) ^ s * (lam * L) ^ s * (2 : ℝ) ^ s * R' n ^ s
  hbranch : ∀ n k {δ : ℝ}, 0 < δ → lam * L * δ < 1 → 0 < c n →
    Metric.ball (x n) (R' n) ⊆ Ψ ⁻¹' halfOpenUnitCube d →
    ∃ (Jn : Finset ℕ) (wn : ℕ → ℝ), Jn.Nonempty ∧
      (∀ m ∈ Jn, k + 1 ≤ m ∧ r m < δ ∧
        Metric.closedBall (x m) (r m) ⊆ Metric.ball (x n) (R' n)) ∧
      (Jn : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (x m) (R' m)) ∧
      (∀ m ∈ Jn, 0 < wn m ∧ wn m ≤ c m) ∧
      (∀ Q : UnitDyadicCube d, ∀ S : Finset ℕ, S ⊆ Jn →
        (∀ m ∈ S, Ψ (x m) ∈ Q.toSet ∧ lam * L * R' m ≤ (2 : ℝ) ^ (-(Q.level : ℤ))) →
        ∑ m ∈ S, wn m ≤ ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ s) ∧
      c n * (2 * ((4 : ℝ) ^ d + 1))⁻¹ ≤ ∑ m ∈ Jn, wn m

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}

private lemma TreeCtx.hL_pos (ctx : TreeCtx E d) : 0 < ctx.L := zero_lt_one.trans_le ctx.hL

private noncomputable def TreeCtx.c_d (_ctx : TreeCtx E d) : ℝ := (2 * ((4 : ℝ) ^ d + 1))⁻¹

private noncomputable def TreeCtx.C_up (ctx : TreeCtx E d) : ℝ :=
  (5 : ℝ) ^ d * (2 : ℝ) ^ ctx.s * (ctx.lam * ctx.L) ^ ctx.s * (2 : ℝ) ^ ctx.s

private noncomputable def TreeCtx.C_dyad (ctx : TreeCtx E d) : ℝ :=
  (5 : ℝ) ^ d * (2 * ctx.lam * ctx.L) ^ ctx.s

private noncomputable def TreeCtx.C_root (ctx : TreeCtx E d) : ℝ :=
  max 1 (ctx.C_dyad * ctx.c_d⁻¹ * (ctx.R' ctx.n₀) ^ (ctx.s - ctx.t))

private lemma TreeCtx.c_d_pos (ctx : TreeCtx E d) : 0 < ctx.c_d := by
  dsimp [TreeCtx.c_d]; positivity

private lemma TreeCtx.C_up_pos (ctx : TreeCtx E d) : 0 < ctx.C_up := by
  dsimp [TreeCtx.C_up]; have := ctx.hlam; have := ctx.hL_pos; positivity

private lemma TreeCtx.C_dyad_pos (ctx : TreeCtx E d) : 0 < ctx.C_dyad := by
  dsimp [TreeCtx.C_dyad]; have := ctx.hlam; have := ctx.hL_pos; positivity

private lemma TreeCtx.C_root_ge_one (ctx : TreeCtx E d) : 1 ≤ ctx.C_root := le_max_left _ _

/-- Level `k` of the recursive weighted Cantor tree. -/
private structure Level (ctx : TreeCtx E d) (k : ℕ) where
  L : Finset ℕ
  W : ℕ → ℝ
  δ : ℝ
  g : ℝ
  ρmin : ℝ
  L_ne : L.Nonempty
  δ_pos : 0 < δ
  g_pos : 0 < g
  ρmin_pos : 0 < ρmin
  disj : (L : Set ℕ).PairwiseDisjoint (fun n ↦ Metric.closedBall (ctx.x n) (ctx.R' n))
  sub_root : ∀ n ∈ L, Metric.closedBall (ctx.x n) (ctx.R' n) ⊆
    Metric.closedBall (ctx.x ctx.n₀) (ctx.R' ctx.n₀)
  W_pos : ∀ n ∈ L, 0 < W n
  W_le_c : ∀ n ∈ L, W n ≤ ctx.c_d ^ (-(k : ℤ)) * ctx.c n
  sum_W : ∑ n ∈ L, W n = ctx.c ctx.n₀
  gap : ∀ n ∈ L, ∀ n' ∈ L, n ≠ n' → g ≤ dist (ctx.x n) (ctx.x n') - ctx.R' n - ctx.R' n'
  hk : 1 ≤ k → (∀ n ∈ L, k ≤ n ∧ ctx.r n < δ) ∧ δ ≤ (2 : ℝ)⁻¹ ^ k ∧ ctx.lam * ctx.L * δ < 1 ∧
    ctx.C_up * ctx.c_d ^ (-(k : ℤ)) * δ ^ (ctx.s - ctx.t) ≤ 1 ∧
    (ctx.N_big : ℝ) * ctx.C_dyad * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * δ ^ (ctx.s - ctx.t) ≤ 1

/-- Transition data from level `k` to level `k + 1`. -/
private structure LevelStep (ctx : TreeCtx E d) {k : ℕ}
    (lv : Level ctx k) (lv' : Level ctx (k + 1)) where
  J : ℕ → Finset ℕ
  J_disj : (lv.L : Set ℕ).PairwiseDisjoint J
  L_eq : lv'.L = lv.L.biUnion J
  J_sub_ball : ∀ n ∈ lv.L, ∀ m ∈ J n,
    Metric.closedBall (ctx.x m) (ctx.r m) ⊆ Metric.ball (ctx.x n) (ctx.R' n)
  W_cons : ∀ n ∈ lv.L, ∑ m ∈ J n, lv'.W m = lv.W n
  frostman : ∀ n ∈ lv.L, ∀ Q : UnitDyadicCube d, ∀ S : Finset ℕ, S ⊆ J n →
    (∀ m ∈ S, ctx.Ψ (ctx.x m) ∈ Q.toSet ∧
      ctx.lam * ctx.L * ctx.R' m ≤ (2 : ℝ) ^ (-(Q.level : ℤ))) →
    ∑ m ∈ S, lv'.W m ≤
      ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ ctx.s
  δ_le_gap : lv'.δ ≤ lv.g / 4

private noncomputable def TreeCtx.levelZero (ctx : TreeCtx E d) : Level ctx 0 where
  L := {ctx.n₀}
  W := fun _ ↦ ctx.c ctx.n₀
  δ := ctx.R' ctx.n₀
  g := 1
  ρmin := ctx.R' ctx.n₀
  L_ne := Finset.singleton_nonempty ctx.n₀
  δ_pos := ctx.hR'_pos ctx.n₀
  g_pos := zero_lt_one
  ρmin_pos := ctx.hR'_pos ctx.n₀
  disj := by simp
  sub_root := fun n hn ↦ by rw [Finset.mem_singleton.mp hn]
  W_pos := fun _ _ ↦ ctx.hc_n₀_pos
  W_le_c := fun n hn ↦ by rw [Finset.mem_singleton.mp hn]; simp
  sum_W := by simp
  gap := fun n hn n' hn' hne ↦
    (hne ((Finset.mem_singleton.mp hn).trans (Finset.mem_singleton.mp hn').symm)).elim
  hk := fun h ↦ (Nat.not_succ_le_zero 0 h).elim

private lemma TreeCtx.exists_next_level (ctx : TreeCtx E d) (k : ℕ) (lv : Level ctx k) :
    ∃ lv' : Level ctx (k + 1), Nonempty (LevelStep ctx lv lv') := by
  classical
  have hst : 0 < ctx.s - ctx.t := sub_pos.mpr ctx.hts
  have hcd_pos : 0 < ctx.c_d := ctx.c_d_pos
  have hlamL : 0 < ctx.lam * ctx.L := mul_pos ctx.hlam ctx.hL_pos
  set Mk : ℝ := max (ctx.C_up * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)))
    ((ctx.N_big : ℝ) * ctx.C_dyad * ctx.c_d ^ (-((k + 2 : ℕ) : ℤ)))
  have hMk_pos : 0 < Mk :=
    lt_of_lt_of_le (mul_pos ctx.C_up_pos (zpow_pos hcd_pos _)) (le_max_left _ _)
  set δcap : ℝ := Mk⁻¹ ^ (ctx.s - ctx.t)⁻¹
  set δ' : ℝ := min (min (lv.g / 4) (lv.ρmin / 4))
    (min (min (2 * ctx.lam * ctx.L)⁻¹ ((2 : ℝ)⁻¹ ^ (k + 1))) δcap)
  have hδ'_pos : 0 < δ' := by
    have := lv.g_pos; have := lv.ρmin_pos; have := ctx.hlam; have := ctx.hL_pos
    exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity))
        (Real.rpow_pos_of_pos (inv_pos.mpr hMk_pos) _))
  have hδ'_gap : δ' ≤ lv.g / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'_pow : δ' ≤ (2 : ℝ)⁻¹ ^ (k + 1) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ'_dyad : ctx.lam * ctx.L * δ' < 1 := by
    have h1 : δ' ≤ (2 * ctx.lam * ctx.L)⁻¹ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    calc ctx.lam * ctx.L * δ' ≤ ctx.lam * ctx.L * (2 * ctx.lam * ctx.L)⁻¹ :=
          mul_le_mul_of_nonneg_left h1 hlamL.le
      _ = 1 / 2 := by field_simp [ctx.hlam.ne', ctx.hL_pos.ne']
      _ < 1 := by norm_num
  have hδ'_Mk : Mk * δ' ^ (ctx.s - ctx.t) ≤ 1 := by
    have hrpow : δ' ^ (ctx.s - ctx.t) ≤ Mk⁻¹ := by
      calc δ' ^ (ctx.s - ctx.t) ≤ δcap ^ (ctx.s - ctx.t) :=
            Real.rpow_le_rpow hδ'_pos.le ((min_le_right _ _).trans (min_le_right _ _)) hst.le
        _ = Mk⁻¹ := by
            rw [← Real.rpow_mul (inv_nonneg.mpr hMk_pos.le), inv_mul_cancel₀ hst.ne', Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hrpow hMk_pos.le).trans_eq (mul_inv_cancel₀ hMk_pos.ne')
  have hbr_all : ∀ n, ∃ (Jn : Finset ℕ) (wn : ℕ → ℝ), n ∈ lv.L → Jn.Nonempty ∧
      (∀ m ∈ Jn, k + 1 ≤ m ∧ ctx.r m < δ' ∧
        Metric.closedBall (ctx.x m) (ctx.r m) ⊆ Metric.ball (ctx.x n) (ctx.R' n)) ∧
      (Jn : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (ctx.x m) (ctx.R' m)) ∧
      (∀ m ∈ Jn, 0 < wn m ∧ wn m ≤ ctx.c m) ∧
      (∀ Q : UnitDyadicCube d, ∀ S : Finset ℕ, S ⊆ Jn →
        (∀ m ∈ S, ctx.Ψ (ctx.x m) ∈ Q.toSet ∧
          ctx.lam * ctx.L * ctx.R' m ≤ (2 : ℝ) ^ (-(Q.level : ℤ))) →
        ∑ m ∈ S, wn m ≤ ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ ctx.s) ∧
      ctx.c n * ctx.c_d ≤ ∑ m ∈ Jn, wn m := fun n ↦ by
    by_cases hn : n ∈ lv.L
    · have hU_sub : Metric.ball (ctx.x n) (ctx.R' n) ⊆ ctx.Ψ ⁻¹' halfOpenUnitCube d :=
        Metric.ball_subset_closedBall.trans <| (lv.sub_root n hn).trans <|
          (Metric.closedBall_subset_closedBall (ctx.hR'_hi ctx.n₀).le).trans ctx.hn₀_sub
      have hcn_pos : 0 < ctx.c n := pos_of_mul_pos_right
        ((lv.W_pos n hn).trans_le (lv.W_le_c n hn)) (zpow_pos hcd_pos _).le
      obtain ⟨Jn, wn, hsp⟩ := ctx.hbranch n k hδ'_pos hδ'_dyad hcn_pos hU_sub
      exact ⟨Jn, wn, fun _ ↦ hsp⟩
    · exact ⟨∅, fun _ ↦ 0, fun h ↦ (hn h).elim⟩
  choose J wRaw hsp using hbr_all
  have hJ_disj : (lv.L : Set ℕ).PairwiseDisjoint J := fun n₁ hn₁ n₂ hn₂ hne ↦
    Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦
      Set.disjoint_left.mp (lv.disj hn₁ hn₂ hne)
        (Metric.ball_subset_closedBall (((hsp n₁ hn₁).2.1 m hm₁).2.2
          (Metric.mem_closedBall_self (ctx.hr_pos m).le)))
        (Metric.ball_subset_closedBall (((hsp n₂ hn₂).2.1 m hm₂).2.2
          (Metric.mem_closedBall_self (ctx.hr_pos m).le)))
  let L' : Finset ℕ := lv.L.biUnion J
  have hL'_ne : L'.Nonempty :=
    let ⟨n, hn⟩ := lv.L_ne
    let ⟨m, hm⟩ := (hsp n hn).1
    ⟨m, Finset.mem_biUnion.mpr ⟨n, hn, hm⟩⟩
  let Ssum : ℕ → ℝ := fun n ↦ ∑ m ∈ J n, wRaw n m
  have hSsum_pos : ∀ n ∈ lv.L, 0 < Ssum n := fun n hn ↦
    (mul_pos (pos_of_mul_pos_right ((lv.W_pos n hn).trans_le (lv.W_le_c n hn))
      (zpow_pos hcd_pos _).le) hcd_pos).trans_le (hsp n hn).2.2.2.2.2
  let W' : ℕ → ℝ := fun m ↦ if h : ∃ n ∈ lv.L, m ∈ J n then
    lv.W (Classical.choose h) * (wRaw (Classical.choose h) m / Ssum (Classical.choose h)) else 0
  have hW'_eq : ∀ n ∈ lv.L, ∀ m ∈ J n, W' m = lv.W n * (wRaw n m / Ssum n) := fun n hn m hm ↦ by
    have hex : ∃ n' ∈ lv.L, m ∈ J n' := ⟨n, hn, hm⟩
    simp only [W', hex, ↓reduceDIte]
    obtain ⟨hn', hm'⟩ := Classical.choose_spec hex
    rw [show Classical.choose hex = n by
      by_contra hne; exact Finset.disjoint_left.mp (hJ_disj hn' hn hne) hm' hm]
  have hratio_le : ∀ n ∈ lv.L, lv.W n / Ssum n ≤ ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) := fun n hn ↦ by
    have hcn_pos : 0 < ctx.c n := pos_of_mul_pos_right
      ((lv.W_pos n hn).trans_le (lv.W_le_c n hn)) (zpow_pos hcd_pos _).le
    calc lv.W n / Ssum n
        ≤ (ctx.c_d ^ (-(k : ℤ)) * ctx.c n) / (ctx.c n * ctx.c_d) :=
          div_le_div₀ (by positivity) (lv.W_le_c n hn) (mul_pos hcn_pos hcd_pos)
            (hsp n hn).2.2.2.2.2
      _ = ctx.c_d ^ (-(k : ℤ)) * ctx.c_d⁻¹ := by field_simp [hcn_pos.ne', hcd_pos.ne']
      _ = ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) := by
          rw [← zpow_neg_one, ← zpow_add₀ hcd_pos.ne']; congr 1; omega
  have hL'_disj : (L' : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (ctx.x m) (ctx.R' m)) :=
    fun m₁ hm₁ m₂ hm₂ hne ↦ by
      obtain ⟨n₁, hn₁, hm₁J⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hm₁)
      obtain ⟨n₂, hn₂, hm₂J⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hm₂)
      by_cases hn : n₁ = n₂
      · subst hn; exact (hsp n₁ hn₁).2.2.1 hm₁J hm₂J hne
      · exact (lv.disj hn₁ hn₂ hn).mono
          ((Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m₁).le).trans <|
            ((hsp n₁ hn₁).2.1 m₁ hm₁J).2.2.trans Metric.ball_subset_closedBall)
          ((Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m₂).le).trans <|
            ((hsp n₂ hn₂).2.1 m₂ hm₂J).2.2.trans Metric.ball_subset_closedBall)
  have hW_cons : ∀ n ∈ lv.L, ∑ m ∈ J n, W' m = lv.W n := fun n hn ↦ by
    calc ∑ m ∈ J n, W' m = ∑ m ∈ J n, lv.W n * (wRaw n m / Ssum n) :=
          Finset.sum_congr rfl fun m hm ↦ hW'_eq n hn m hm
      _ = lv.W n * ((∑ m ∈ J n, wRaw n m) / Ssum n) := by rw [← Finset.mul_sum, Finset.sum_div]
      _ = lv.W n := by rw [div_self (hSsum_pos n hn).ne', mul_one]
  set pairs : Finset (ℕ × ℕ) := (L' ×ˢ L').filter fun p ↦ p.1 ≠ p.2
  let g' : ℝ := if h : pairs.Nonempty then
    min 1 (pairs.inf' h fun p ↦ dist (ctx.x p.1) (ctx.x p.2) - ctx.R' p.1 - ctx.R' p.2) else 1
  have hg'_pos : 0 < g' := by
    dsimp [g']; split_ifs with h
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff h).mpr fun p hp ↦ ?_)
      obtain ⟨hpL, hpne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpL
      linarith [dist_gt_add_of_disjoint_closedBall (ctx.hR'_pos p.1) (ctx.hR'_pos p.2)
        (hL'_disj hp1 hp2 hpne)]
    · exact zero_lt_one
  refine ⟨⟨L', W', δ', g', L'.inf' hL'_ne ctx.R', hL'_ne, hδ'_pos, hg'_pos,
    (Finset.lt_inf'_iff hL'_ne).mpr fun m _ ↦ ctx.hR'_pos m, hL'_disj, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨J, hJ_disj, rfl, fun n hn m hm ↦ ((hsp n hn).2.1 m hm).2.2, hW_cons, ?_, hδ'_gap⟩⟩⟩
  · intro m hm; obtain ⟨n, hn, hmJ⟩ := Finset.mem_biUnion.mp hm
    exact (Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m).le).trans <|
      ((hsp n hn).2.1 m hmJ).2.2.trans <| Metric.ball_subset_closedBall.trans (lv.sub_root n hn)
  · intro m hm; obtain ⟨n, hn, hmJ⟩ := Finset.mem_biUnion.mp hm
    rw [hW'_eq n hn m hmJ]
    exact mul_pos (lv.W_pos n hn) (div_pos ((hsp n hn).2.2.2.1 m hmJ).1 (hSsum_pos n hn))
  · intro m hm; obtain ⟨n, hn, hmJ⟩ := Finset.mem_biUnion.mp hm
    rw [hW'_eq n hn m hmJ, ← mul_div_assoc, mul_div_right_comm]
    exact mul_le_mul (hratio_le n hn) ((hsp n hn).2.2.2.1 m hmJ).2
      ((hsp n hn).2.2.2.1 m hmJ).1.le (zpow_pos hcd_pos _).le
  · calc ∑ m ∈ L', W' m = ∑ n ∈ lv.L, ∑ m ∈ J n, W' m := Finset.sum_biUnion hJ_disj
      _ = ∑ n ∈ lv.L, lv.W n := Finset.sum_congr rfl fun n hn ↦ hW_cons n hn
      _ = ctx.c ctx.n₀ := lv.sum_W
  · intro m₁ hm₁ m₂ hm₂ hne
    have hmem : (m₁, m₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hne⟩
    have hne_pairs : pairs.Nonempty := ⟨(m₁, m₂), hmem⟩
    simp only [g', hne_pairs, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le _ hmem)
  · intro _
    refine ⟨fun m hm ↦ let ⟨n, hn, hmJ⟩ := Finset.mem_biUnion.mp hm
        ⟨((hsp n hn).2.1 m hmJ).1, ((hsp n hn).2.1 m hmJ).2.1⟩,
      hδ'_pow, hδ'_dyad,
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ'_pos.le _)).trans hδ'_Mk,
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ'_pos.le _)).trans hδ'_Mk⟩
  · intro n hn Q S hSJ hS
    have hsum_eq : ∑ m ∈ S, W' m = (lv.W n / Ssum n) * ∑ m ∈ S, wRaw n m := by
      calc ∑ m ∈ S, W' m = ∑ m ∈ S, (lv.W n / Ssum n) * wRaw n m :=
            Finset.sum_congr rfl fun m hm ↦
              by rw [hW'_eq n hn m (hSJ hm), ← mul_div_assoc, mul_div_right_comm]
        _ = _ := (Finset.mul_sum _ _ _).symm
    rw [hsum_eq]
    exact mul_le_mul (hratio_le n hn) ((hsp n hn).2.2.2.2.1 Q S hSJ hS)
      (Finset.sum_nonneg fun m hm ↦ ((hsp n hn).2.2.2.1 m (hSJ hm)).1.le) (zpow_pos hcd_pos _).le

private noncomputable def TreeCtx.lv (ctx : TreeCtx E d) : (k : ℕ) → Level ctx k
  | 0 => ctx.levelZero
  | k + 1 => Classical.choose (ctx.exists_next_level k (ctx.lv k))

private noncomputable def TreeCtx.step (ctx : TreeCtx E d) (k : ℕ) :
    LevelStep ctx (ctx.lv k) (ctx.lv (k + 1)) :=
  Classical.choice (Classical.choose_spec (ctx.exists_next_level k (ctx.lv k)))

private lemma TreeCtx.W_le_rpow_t (ctx : TreeCtx E d) {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (hn : n ∈ (ctx.lv k).L) :
    (ctx.lv k).W n ≤ ctx.R' n ^ ctx.t ∧ ctx.R' n ^ ctx.t < (ctx.lv k).δ ^ ctx.t := by
  have hsub : Metric.ball (ctx.x n) (ctx.R' n) ⊆ ctx.Ψ ⁻¹' halfOpenUnitCube d :=
    Metric.ball_subset_closedBall.trans <| ((ctx.lv k).sub_root n hn).trans <|
      (Metric.closedBall_subset_closedBall (ctx.hR'_hi ctx.n₀).le).trans ctx.hn₀_sub
  have hR'_lt : ctx.R' n < (ctx.lv k).δ := (ctx.hR'_lt_r n).trans (((ctx.lv k).hk hk).1 n hn).2
  have hR'_pos : 0 < ctx.R' n := ctx.hR'_pos n
  have hsplit : ctx.R' n ^ ctx.s = ctx.R' n ^ (ctx.s - ctx.t) * ctx.R' n ^ ctx.t := by
    rw [← Real.rpow_add hR'_pos, sub_add_cancel]
  have h1 : (ctx.lv k).W n ≤ ctx.R' n ^ ctx.t := by
    calc (ctx.lv k).W n ≤ ctx.c_d ^ (-(k : ℤ)) * ctx.c n := (ctx.lv k).W_le_c n hn
      _ ≤ ctx.c_d ^ (-(k : ℤ)) * (ctx.C_up * ctx.R' n ^ ctx.s) :=
          mul_le_mul_of_nonneg_left (ctx.hc_le n hsub) (zpow_pos ctx.c_d_pos _).le
      _ = (ctx.C_up * ctx.c_d ^ (-(k : ℤ)) * ctx.R' n ^ (ctx.s - ctx.t)) * ctx.R' n ^ ctx.t := by
          rw [hsplit]; ring
      _ ≤ (ctx.C_up * ctx.c_d ^ (-(k : ℤ)) * (ctx.lv k).δ ^ (ctx.s - ctx.t)) *
            ctx.R' n ^ ctx.t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR'_pos.le hR'_lt.le
              (sub_pos.mpr ctx.hts).le) (mul_pos ctx.C_up_pos (zpow_pos ctx.c_d_pos _)).le)
            (Real.rpow_pos_of_pos hR'_pos _).le
      _ ≤ 1 * ctx.R' n ^ ctx.t :=
          mul_le_mul_of_nonneg_right ((ctx.lv k).hk hk).2.2.2.1 (Real.rpow_pos_of_pos hR'_pos _).le
      _ = ctx.R' n ^ ctx.t := one_mul _
  exact ⟨h1, Real.rpow_lt_rpow hR'_pos.le hR'_lt ctx.ht⟩

private noncomputable def TreeCtx.active (ctx : TreeCtx E d) (y : E) (ρ : ℝ) (i : ℕ) :
    Finset ℕ := by
  classical
  exact (ctx.lv i).L.filter fun n ↦
    (Metric.closedBall (ctx.x n) (ctx.R' n) ∩ Metric.ball y ρ).Nonempty

private lemma TreeCtx.mem_active_iff (ctx : TreeCtx E d) {y : E} {ρ : ℝ} {i n : ℕ} :
    n ∈ ctx.active y ρ i ↔
      n ∈ (ctx.lv i).L ∧ (Metric.closedBall (ctx.x n) (ctx.R' n) ∩ Metric.ball y ρ).Nonempty := by
  classical simp only [TreeCtx.active, Finset.mem_filter]

private noncomputable def TreeCtx.smallChildren (ctx : TreeCtx E d) (k n : ℕ) (y : E) (ρ : ℝ) :
    Finset ℕ := by
  classical
  exact ((ctx.step k).J n).filter fun m ↦
    (Metric.closedBall (ctx.x m) (ctx.R' m) ∩ Metric.ball y ρ).Nonempty ∧ ctx.R' m ≤ ρ

private lemma TreeCtx.mem_smallChildren_iff (ctx : TreeCtx E d) {k n m : ℕ} {y : E} {ρ : ℝ} :
    m ∈ ctx.smallChildren k n y ρ ↔ m ∈ (ctx.step k).J n ∧
      (Metric.closedBall (ctx.x m) (ctx.R' m) ∩ Metric.ball y ρ).Nonempty ∧ ctx.R' m ≤ ρ := by
  classical simp only [TreeCtx.smallChildren, Finset.mem_filter]

/-- Dyadic Frostman bound on small children of `n ∈ L_k` with radius `≤ ρ`. -/
private lemma TreeCtx.small_children_sum_le (ctx : TreeCtx E d) (k : ℕ) {n : ℕ}
    (hn : n ∈ (ctx.lv k).L) (y : E) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ctx.R' n) :
    ∑ m ∈ ctx.smallChildren k n y ρ, (ctx.lv (k + 1)).W m ≤
      ctx.C_dyad * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * ρ ^ ctx.s := by
  classical
  have hlamL_pos : 0 < ctx.lam * ctx.L := mul_pos ctx.hlam ctx.hL_pos
  have hlamL_ρ_pos : 0 < ctx.lam * ctx.L * ρ := mul_pos hlamL_pos hρ_pos
  have hlamL_ρ_lt : ctx.lam * ctx.L * ρ < 1 := by
    cases k with
    | zero =>
      have hn0 : n = ctx.n₀ := Finset.mem_singleton.mp hn
      subst hn0
      linarith [mul_lt_mul_of_pos_left (hρ_le.trans_lt (ctx.hR'_hi ctx.n₀)) hlamL_pos,
        ctx.hlam_L_Rn₀]
    | succ k' =>
      have h1 : ρ < (ctx.lv (k' + 1)).δ :=
        hρ_le.trans_lt
          ((ctx.hR'_lt_r n).trans (((ctx.lv (k' + 1)).hk (Nat.succ_pos k')).1 n hn).2)
      exact (mul_lt_mul_of_pos_left h1 hlamL_pos).trans
        ((ctx.lv (k' + 1)).hk (Nat.succ_pos k')).2.2.1
  have hEx : ∃ j : ℕ, (2 : ℝ) ^ (-(j : ℤ)) ≤ ctx.lam * ctx.L * ρ := by
    have hpow : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ))) atTop (𝓝 0) := by
      have : (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℤ))) = fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j := by
        ext j; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (hpow.eventually (ge_mem_nhds hlamL_ρ_pos)).exists
  let j₀ : ℕ := Nat.find hEx
  have hj₀_le : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ ctx.lam * ctx.L * ρ := Nat.find_spec hEx
  have hj₀_pos : 0 < j₀ := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hj₀_le; norm_num at hj₀_le; linarith
  let ℓ : ℕ := j₀ - 1
  have hℓ_lt : ctx.lam * ctx.L * ρ < (2 : ℝ) ^ (-(ℓ : ℤ)) :=
    not_le.mp (Nat.find_min hEx (Nat.sub_lt hj₀_pos zero_lt_one))
  have hℓ_le : (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ 2 * (ctx.lam * ctx.L * ρ) := by
    have heq : (2 : ℝ) ^ (-(ℓ : ℤ)) = 2 * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
      rw [show -(ℓ : ℤ) = -(j₀ : ℤ) + 1 by dsimp [ℓ]; omega, zpow_add₀ (by norm_num), zpow_one,
        mul_comm]
    linarith
  set ℱ : Finset (Fin d → Fin (2 ^ ℓ)) := Finset.univ.filter fun c ↦
    (Metric.ball (ctx.Ψ y) (2 * (ctx.lam * ctx.L * ρ)) ∩ (UnitDyadicCube.mk ℓ c).toSet).Nonempty
  have hℱ_card : ℱ.card ≤ 5 ^ d :=
    UnitDyadicCube.card_level_inter_ball_le (ctx.Ψ y) (by linarith)
  have hU_sub : Metric.ball (ctx.x n) (ctx.R' n) ⊆ ctx.Ψ ⁻¹' halfOpenUnitCube d :=
    Metric.ball_subset_closedBall.trans <| ((ctx.lv k).sub_root n hn).trans <|
      (Metric.closedBall_subset_closedBall (ctx.hR'_hi ctx.n₀).le).trans ctx.hn₀_sub
  let coordOf : ℕ → (Fin d → Fin (2 ^ ℓ)) := fun m ↦
    if h : ctx.Ψ (ctx.x m) ∈ halfOpenUnitCube d then (UnitDyadicCube.ofPoint ℓ h).coord
    else fun _ ↦ ⟨0, by positivity⟩
  have hmaps : ∀ m ∈ ctx.smallChildren k n y ρ, coordOf m ∈ ℱ := fun m hm ↦ by
    obtain ⟨hmJ, ⟨z, hzB, hzy⟩, hmρ⟩ := ctx.mem_smallChildren_iff.mp hm
    have hmem : ctx.Ψ (ctx.x m) ∈ halfOpenUnitCube d :=
      hU_sub ((ctx.step k).J_sub_ball n hn m hmJ (Metric.mem_closedBall_self (ctx.hr_pos m).le))
    have hcube : ctx.Ψ (ctx.x m) ∈ (UnitDyadicCube.mk ℓ (coordOf m)).toSet := by
      simp only [coordOf, hmem, ↓reduceDIte]; exact UnitDyadicCube.mem_ofPoint ℓ hmem
    have hdist_xy : dist (ctx.x m) y < 2 * ρ := by
      have h1 : dist (ctx.x m) z ≤ ctx.R' m := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hzB
      linarith [dist_triangle (ctx.x m) z y, Metric.mem_ball.mp hzy]
    have hΨball : ctx.Ψ (ctx.x m) ∈ Metric.ball (ctx.Ψ y) (2 * (ctx.lam * ctx.L * ρ)) := by
      rw [Metric.mem_ball]
      calc dist (ctx.Ψ (ctx.x m)) (ctx.Ψ y) ≤ ctx.lam * ctx.L * dist (ctx.x m) y := ctx.hhi _ _
        _ < ctx.lam * ctx.L * (2 * ρ) := mul_lt_mul_of_pos_left hdist_xy hlamL_pos
        _ = 2 * (ctx.lam * ctx.L * ρ) := by ring
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ctx.Ψ (ctx.x m), hΨball, hcube⟩
  have hcd_nn : 0 ≤ ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) := (zpow_pos ctx.c_d_pos _).le
  calc ∑ m ∈ ctx.smallChildren k n y ρ, (ctx.lv (k + 1)).W m
      = ∑ c ∈ ℱ, ∑ m ∈ (ctx.smallChildren k n y ρ).filter (fun m ↦ coordOf m = c),
          (ctx.lv (k + 1)).W m := (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _c ∈ ℱ, ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(ℓ : ℤ))) ^ ctx.s := by
        refine Finset.sum_le_sum fun c _ ↦ (ctx.step k).frostman n hn (UnitDyadicCube.mk ℓ c) _
          (fun m hm ↦ (ctx.mem_smallChildren_iff.mp (Finset.mem_filter.mp hm).1).1) fun m hm ↦ ?_
        obtain ⟨hmS, hcm⟩ := Finset.mem_filter.mp hm
        obtain ⟨hmJ, _, hmρ⟩ := ctx.mem_smallChildren_iff.mp hmS
        have hmem : ctx.Ψ (ctx.x m) ∈ halfOpenUnitCube d :=
          hU_sub ((ctx.step k).J_sub_ball n hn m hmJ (Metric.mem_closedBall_self (ctx.hr_pos m).le))
        have hcube : ctx.Ψ (ctx.x m) ∈ (UnitDyadicCube.mk ℓ c).toSet := by
          rw [← hcm]; simp only [coordOf, hmem, ↓reduceDIte]
          exact UnitDyadicCube.mem_ofPoint ℓ hmem
        exact ⟨hcube, (mul_le_mul_of_nonneg_left hmρ hlamL_pos.le).trans hℓ_lt.le⟩
    _ = (ℱ.card : ℝ) * (ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(ℓ : ℤ))) ^ ctx.s) := by
        simp
    _ ≤ ((5 : ℝ) ^ d) * (ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * (2 * (ctx.lam * ctx.L * ρ)) ^ ctx.s) :=
        by
          have hcardR : (ℱ.card : ℝ) ≤ (5 : ℝ) ^ d := by exact_mod_cast hℱ_card
          have hrpow : ((2 : ℝ) ^ (-(ℓ : ℤ))) ^ ctx.s ≤ (2 * (ctx.lam * ctx.L * ρ)) ^ ctx.s :=
            Real.rpow_le_rpow (by positivity) hℓ_le ctx.hs.le
          exact mul_le_mul hcardR (mul_le_mul_of_nonneg_left hrpow hcd_nn)
            (mul_nonneg hcd_nn (Real.rpow_nonneg (by positivity) _)) (by positivity)
    _ = ctx.C_dyad * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * ρ ^ ctx.s := by
        dsimp only [TreeCtx.C_dyad]
        rw [show 2 * (ctx.lam * ctx.L * ρ) = (2 * ctx.lam * ctx.L) * ρ by ring,
          Real.mul_rpow (show (0 : ℝ) ≤ 2 * ctx.lam * ctx.L by linarith) hρ_pos.le]
        ring

private lemma TreeCtx.small_children_rpow_t_pos (ctx : TreeCtx E d) {k n : ℕ} (hk : 1 ≤ k)
    (hn : n ∈ (ctx.lv k).L) (y : E) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ctx.R' n) :
    ∑ m ∈ ctx.smallChildren k n y ρ, (ctx.lv (k + 1)).W m ≤ (ctx.N_big : ℝ)⁻¹ * ρ ^ ctx.t := by
  have hsmall := ctx.small_children_sum_le k hn y hρ_pos hρ_le
  have hρ_δ : ρ ≤ (ctx.lv k).δ :=
    hρ_le.trans ((ctx.hR'_lt_r n).trans (((ctx.lv k).hk hk).1 n hn).2).le
  have hN_pos : (0 : ℝ) < (ctx.N_big : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one ctx.hN_big)
  have hA_pos : 0 < ctx.C_dyad * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) :=
    mul_pos ctx.C_dyad_pos (zpow_pos ctx.c_d_pos _)
  have hcap : (ctx.C_dyad * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * ρ ^ (ctx.s - ctx.t)) *
      (ctx.N_big : ℝ) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hρ_pos.le hρ_δ (sub_pos.mpr ctx.hts).le) (mul_pos hN_pos hA_pos).le
    have h2 : (ctx.N_big : ℝ) * (ctx.C_dyad * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ))) *
        (ctx.lv k).δ ^ (ctx.s - ctx.t) ≤ 1 := by
      simpa [mul_assoc] using ((ctx.lv k).hk hk).2.2.2.2
    linarith [h1.trans h2]
  have hcoef : ctx.C_dyad * ctx.c_d ^ (-((k + 1 : ℕ) : ℤ)) * ρ ^ (ctx.s - ctx.t) ≤
      (ctx.N_big : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hN_pos]; exact hcap
  have hsplit : ρ ^ ctx.s = ρ ^ (ctx.s - ctx.t) * ρ ^ ctx.t := by
    rw [← Real.rpow_add hρ_pos, sub_add_cancel]
  rw [hsplit] at hsmall
  exact (hsmall.trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos hρ_pos _).le)

private lemma TreeCtx.active_sum_step (ctx : TreeCtx E d) (j : ℕ) (y : E) (ρ : ℝ) :
    ctx.active y ρ (j + 1) ⊆ (ctx.active y ρ j).biUnion (ctx.step j).J ∧
      ∑ u ∈ ctx.active y ρ (j + 1), (ctx.lv (j + 1)).W u ≤
        ∑ n ∈ ctx.active y ρ j, (ctx.lv j).W n := by
  classical
  have hsub : ctx.active y ρ (j + 1) ⊆ (ctx.active y ρ j).biUnion (ctx.step j).J := fun u hu ↦ by
    obtain ⟨huL, z, hzB, hzy⟩ := ctx.mem_active_iff.mp hu
    rw [(ctx.step j).L_eq] at huL
    obtain ⟨n, hnL, hun⟩ := Finset.mem_biUnion.mp huL
    have hz_n : z ∈ Metric.closedBall (ctx.x n) (ctx.R' n) :=
      Metric.ball_subset_closedBall ((ctx.step j).J_sub_ball n hnL u hun
        (Metric.closedBall_subset_closedBall (ctx.hR'_lt_r u).le hzB))
    exact Finset.mem_biUnion.mpr ⟨n, ctx.mem_active_iff.mpr ⟨hnL, z, hz_n, hzy⟩, hun⟩
  refine ⟨hsub, ?_⟩
  calc ∑ u ∈ ctx.active y ρ (j + 1), (ctx.lv (j + 1)).W u
      ≤ ∑ u ∈ (ctx.active y ρ j).biUnion (ctx.step j).J, (ctx.lv (j + 1)).W u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ by
          obtain ⟨n, hn, hun⟩ := Finset.mem_biUnion.mp hu
          exact ((ctx.lv (j + 1)).W_pos u (by
            rw [(ctx.step j).L_eq]
            exact Finset.mem_biUnion.mpr ⟨n, (ctx.mem_active_iff.mp hn).1, hun⟩)).le
    _ = ∑ n ∈ ctx.active y ρ j, ∑ u ∈ (ctx.step j).J n, (ctx.lv (j + 1)).W u :=
        Finset.sum_biUnion ((ctx.step j).J_disj.subset fun n hn ↦ (ctx.mem_active_iff.mp hn).1)
    _ = ∑ n ∈ ctx.active y ρ j, (ctx.lv j).W n :=
        Finset.sum_congr rfl fun n hn ↦ (ctx.step j).W_cons n (ctx.mem_active_iff.mp hn).1

private lemma TreeCtx.active_sum_antitone (ctx : TreeCtx E d) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂)
    (y : E) (ρ : ℝ) :
    ∑ u ∈ ctx.active y ρ j₂, (ctx.lv j₂).W u ≤ ∑ n ∈ ctx.active y ρ j₁, (ctx.lv j₁).W n := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact (ctx.active_sum_step m y ρ).2.trans ih

/-- Two-scale ball-intersection bound for the weighted Cantor tree. -/
private lemma TreeCtx.two_scale_ball_bound (ctx : TreeCtx E d) (y : E) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < ctx.R' ctx.n₀) {M₀ : ℕ}
    (hδ_lt : (ctx.lv (M₀ + 1)).δ < ρ) :
    ∑ u ∈ ctx.active y ρ (M₀ + 2), (ctx.lv (M₀ + 2)).W u ≤ (ctx.C_root + 1) * ρ ^ ctx.t := by
  classical
  have hρt_pos : 0 < ρ ^ ctx.t := Real.rpow_pos_of_pos hρ_pos ctx.t
  have hCroot1 : 1 ≤ ctx.C_root + 1 := by linarith [ctx.C_root_ge_one]
  by_cases hcard : (ctx.active y ρ (M₀ + 1)).card ≤ 1
  · refine (ctx.active_sum_antitone (Nat.le_succ (M₀ + 1)) y ρ).trans ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; positivity
    · obtain ⟨n, hn⟩ := Finset.card_eq_one.mp h1
      have hnL : n ∈ (ctx.lv (M₀ + 1)).L :=
        (ctx.mem_active_iff.mp (hn ▸ Finset.mem_singleton_self n)).1
      rw [hn, Finset.sum_singleton]
      have hW := ctx.W_le_rpow_t (Nat.succ_pos M₀) hnL
      have hδt := Real.rpow_lt_rpow (ctx.lv (M₀ + 1)).δ_pos.le hδ_lt ctx.ht
      nlinarith [hW.1, hW.2]
  have hEx : ∃ j : ℕ, 2 ≤ (ctx.active y ρ (j + 1)).card := ⟨M₀, by omega⟩
  have hk_le' : Nat.find hEx ≤ M₀ := Nat.find_min' hEx (by omega)
  have hk_ge2' : 2 ≤ (ctx.active y ρ (Nat.find hEx + 1)).card := Nat.find_spec hEx
  have hAk_le1' : (ctx.active y ρ (Nat.find hEx)).card ≤ 1 := by
    rcases Nat.eq_zero_or_pos (Nat.find hEx) with hk0 | hk_pos
    · rw [hk0]
      calc (ctx.active y ρ 0).card ≤ (ctx.lv 0).L.card := Finset.card_filter_le _ _
        _ = 1 := by simp [TreeCtx.lv, TreeCtx.levelZero]
    · have hmin := Nat.find_min hEx (show Nat.find hEx - 1 < Nat.find hEx by omega)
      rw [Nat.sub_add_cancel hk_pos] at hmin; omega
  generalize Nat.find hEx = k at hk_le' hk_ge2' hAk_le1'
  have hAk_ne : (ctx.active y ρ k).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub := (ctx.active_sum_step k y ρ).1
    rw [hemp, Finset.biUnion_empty, Finset.subset_empty] at hsub
    rw [hsub] at hk_ge2'; simp at hk_ge2'
  obtain ⟨n, hAk_eq⟩ :=
    Finset.card_eq_one.mp (le_antisymm hAk_le1' (Finset.one_le_card.mpr hAk_ne))
  have hnL : n ∈ (ctx.lv k).L :=
    (ctx.mem_active_iff.mp (hAk_eq ▸ Finset.mem_singleton_self n)).1
  by_cases hρ_le_Rn : ρ ≤ ctx.R' n
  · have hAk1_sub : ctx.active y ρ (k + 1) ⊆ (ctx.step k).J n := by
      have hsub := (ctx.active_sum_step k y ρ).1
      rwa [hAk_eq, Finset.singleton_biUnion] at hsub
    set Ssmall : Finset ℕ := (ctx.active y ρ (k + 1)).filter fun m ↦ ctx.R' m ≤ ρ
    set Sbig : Finset ℕ := (ctx.active y ρ (k + 1)).filter fun m ↦ ¬ ctx.R' m ≤ ρ
    have hstep_A : ∑ u ∈ ctx.active y ρ (M₀ + 2), (ctx.lv (M₀ + 2)).W u ≤
        ∑ m ∈ Ssmall, (ctx.lv (k + 1)).W m +
          ∑ m ∈ Sbig, ∑ m' ∈ ((ctx.step (k + 1)).J m).filter (fun m' ↦
            (Metric.closedBall (ctx.x m') (ctx.R' m') ∩ Metric.ball y ρ).Nonempty),
            (ctx.lv (k + 2)).W m' := by
      refine (ctx.active_sum_antitone (Nat.add_le_add_right hk_le' 2) y ρ).trans ?_
      have hsub2 := (ctx.active_sum_step (k + 1) y ρ).1
      have hdisj2 : (ctx.active y ρ (k + 1) : Set ℕ).PairwiseDisjoint (ctx.step (k + 1)).J :=
        (ctx.step (k + 1)).J_disj.subset fun m hm ↦ (ctx.mem_active_iff.mp hm).1
      have heq_set : ctx.active y ρ (k + 2) = (ctx.active y ρ (k + 1)).biUnion (fun m ↦
          ((ctx.step (k + 1)).J m).filter fun m' ↦
            (Metric.closedBall (ctx.x m') (ctx.R' m') ∩ Metric.ball y ρ).Nonempty) := by
        ext m'; simp only [ctx.mem_active_iff, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ⟨hm'L, hinter⟩
          obtain ⟨m, hmA, hm'J⟩ :=
            Finset.mem_biUnion.mp (hsub2 (ctx.mem_active_iff.mpr ⟨hm'L, hinter⟩))
          exact ⟨m, ctx.mem_active_iff.mp hmA, hm'J, hinter⟩
        · rintro ⟨m, ⟨hmL, _⟩, hm'J, hinter⟩
          exact ⟨by rw [(ctx.step (k + 1)).L_eq]; exact Finset.mem_biUnion.mpr ⟨m, hmL, hm'J⟩,
            hinter⟩
      rw [heq_set, Finset.sum_biUnion (fun m₁ hm₁ m₂ hm₂ hne ↦
          (hdisj2 hm₁ hm₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        ← Finset.sum_filter_add_sum_filter_not (ctx.active y ρ (k + 1)) (fun m ↦ ctx.R' m ≤ ρ)]
      refine add_le_add_left (Finset.sum_le_sum fun m hm ↦ ?_) _
      have hmL : m ∈ (ctx.lv (k + 1)).L := (ctx.mem_active_iff.mp (Finset.mem_filter.mp hm).1).1
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m' hm' _ ↦
        ((ctx.lv (k + 2)).W_pos m' (by
          rw [(ctx.step (k + 1)).L_eq]; exact Finset.mem_biUnion.mpr ⟨m, hmL, hm'⟩)).le).trans_eq
        ((ctx.step (k + 1)).W_cons m hmL)
    have hsmall_sub : Ssmall ⊆ ctx.smallChildren k n y ρ := fun m hm ↦ by
      obtain ⟨hmA, hmρ⟩ := Finset.mem_filter.mp hm
      exact ctx.mem_smallChildren_iff.mpr ⟨hAk1_sub hmA, (ctx.mem_active_iff.mp hmA).2, hmρ⟩
    have hterm1 : ∑ m ∈ Ssmall, (ctx.lv (k + 1)).W m ≤ ctx.C_root * ρ ^ ctx.t := by
      have hsub_le : ∑ m ∈ Ssmall, (ctx.lv (k + 1)).W m ≤
          ∑ m ∈ ctx.smallChildren k n y ρ, (ctx.lv (k + 1)).W m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsmall_sub fun m hm _ ↦
          ((ctx.lv (k + 1)).W_pos m (by
            rw [(ctx.step k).L_eq]
            exact Finset.mem_biUnion.mpr ⟨n, hnL, (ctx.mem_smallChildren_iff.mp hm).1⟩)).le
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hn0 : n = ctx.n₀ := Finset.mem_singleton.mp hnL
        subst hn0
        have h1 := hsub_le.trans (ctx.small_children_sum_le 0 hnL y hρ_pos hρ_le_Rn)
        have hsplit : ρ ^ ctx.s = ρ ^ (ctx.s - ctx.t) * ρ ^ ctx.t := by
          rw [← Real.rpow_add hρ_pos, sub_add_cancel]
        have hrpow := Real.rpow_le_rpow hρ_pos.le hρ_le_Rn (sub_pos.mpr ctx.hts).le
        have hcoef : ctx.C_dyad * ctx.c_d⁻¹ * ρ ^ (ctx.s - ctx.t) ≤ ctx.C_root :=
          (mul_le_mul_of_nonneg_left hrpow (mul_pos ctx.C_dyad_pos
            (inv_pos.mpr ctx.c_d_pos)).le).trans (le_max_right _ _)
        rw [hsplit] at h1
        exact (h1.trans_eq (by simp [mul_assoc])).trans
          (mul_le_mul_of_nonneg_right hcoef hρt_pos.le)
      · have hN1 : (ctx.N_big : ℝ)⁻¹ ≤ ctx.C_root :=
          (inv_le_one_of_one_le₀ (by exact_mod_cast ctx.hN_big)).trans ctx.C_root_ge_one
        exact (hsub_le.trans (ctx.small_children_rpow_t_pos hk_pos hnL y hρ_pos hρ_le_Rn)).trans
          (mul_le_mul_of_nonneg_right hN1 hρt_pos.le)
    have hSbig_card : Sbig.card ≤ ctx.N_big := ctx.hpack y hρ_pos Sbig ctx.x ctx.R'
      ((ctx.lv (k + 1)).disj.subset fun m hm ↦
        (ctx.mem_active_iff.mp (Finset.mem_filter.mp hm).1).1)
      fun m hm ↦ ⟨(ctx.mem_active_iff.mp (Finset.mem_filter.mp hm).1).2,
        not_le.mp (Finset.mem_filter.mp hm).2⟩
    have hgap_lt : (ctx.lv (k + 1)).g < 2 * ρ := by
      obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (ctx.active y ρ (k + 1)).card)
      obtain ⟨hm₁L, w₁, hw₁B, hw₁y⟩ := ctx.mem_active_iff.mp hm₁
      obtain ⟨hm₂L, w₂, hw₂B, hw₂y⟩ := ctx.mem_active_iff.mp hm₂
      have hg := (ctx.lv (k + 1)).gap m₁ hm₁L m₂ hm₂L hne
      have hd₁ : dist (ctx.x m₁) w₁ ≤ ctx.R' m₁ := by
        rw [dist_comm]; exact Metric.mem_closedBall.mp hw₁B
      have htri : dist (ctx.x m₁) (ctx.x m₂) ≤
          dist (ctx.x m₁) w₁ + dist w₁ y + dist w₂ y + dist w₂ (ctx.x m₂) := by
        have := dist_triangle (ctx.x m₁) w₁ (ctx.x m₂)
        have := dist_triangle w₁ y (ctx.x m₂)
        have := dist_triangle y w₂ (ctx.x m₂)
        rw [dist_comm y w₂] at this
        linarith
      linarith [Metric.mem_ball.mp hw₁y, Metric.mem_ball.mp hw₂y, Metric.mem_closedBall.mp hw₂B]
    have hδk2_lt : (ctx.lv (k + 2)).δ < ρ := by
      linarith [(ctx.step (k + 1)).δ_le_gap, (ctx.lv (k + 1)).g_pos]
    have hN_pos : (0 : ℝ) < (ctx.N_big : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one ctx.hN_big)
    have hterm2 : ∑ m ∈ Sbig, ∑ m' ∈ ((ctx.step (k + 1)).J m).filter (fun m' ↦
          (Metric.closedBall (ctx.x m') (ctx.R' m') ∩ Metric.ball y ρ).Nonempty),
          (ctx.lv (k + 2)).W m' ≤ ρ ^ ctx.t := by
      have hinner : ∀ m ∈ Sbig, ∑ m' ∈ ((ctx.step (k + 1)).J m).filter (fun m' ↦
            (Metric.closedBall (ctx.x m') (ctx.R' m') ∩ Metric.ball y ρ).Nonempty),
            (ctx.lv (k + 2)).W m' ≤ (ctx.N_big : ℝ)⁻¹ * ρ ^ ctx.t := fun m hm ↦ by
        obtain ⟨hmA, hmgt⟩ := Finset.mem_filter.mp hm
        have hmL : m ∈ (ctx.lv (k + 1)).L := (ctx.mem_active_iff.mp hmA).1
        have hfilt_sub : ((ctx.step (k + 1)).J m).filter (fun m' ↦
            (Metric.closedBall (ctx.x m') (ctx.R' m') ∩ Metric.ball y ρ).Nonempty) ⊆
          ctx.smallChildren (k + 1) m y ρ := fun m' hm' ↦ by
          obtain ⟨hm'J, hinter⟩ := Finset.mem_filter.mp hm'
          have hm'L : m' ∈ (ctx.lv (k + 2)).L := by
            rw [(ctx.step (k + 1)).L_eq]; exact Finset.mem_biUnion.mpr ⟨m, hmL, hm'J⟩
          exact ctx.mem_smallChildren_iff.mpr ⟨hm'J, hinter,
            (((ctx.hR'_lt_r m').trans (((ctx.lv (k + 2)).hk (Nat.succ_pos _)).1 m' hm'L).2).trans
              hδk2_lt).le⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun m' hm' _ ↦
          ((ctx.lv (k + 2)).W_pos m' (by
            rw [(ctx.step (k + 1)).L_eq]
            exact Finset.mem_biUnion.mpr ⟨m, hmL, (ctx.mem_smallChildren_iff.mp hm').1⟩)).le).trans
          (ctx.small_children_rpow_t_pos (Nat.succ_pos k) hmL y hρ_pos (not_le.mp hmgt).le)
      calc ∑ m ∈ Sbig, ∑ m' ∈ ((ctx.step (k + 1)).J m).filter _, (ctx.lv (k + 2)).W m'
          ≤ ∑ _m ∈ Sbig, (ctx.N_big : ℝ)⁻¹ * ρ ^ ctx.t := Finset.sum_le_sum hinner
        _ = (Sbig.card : ℝ) * ((ctx.N_big : ℝ)⁻¹ * ρ ^ ctx.t) := by simp
        _ ≤ (ctx.N_big : ℝ) * ((ctx.N_big : ℝ)⁻¹ * ρ ^ ctx.t) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hSbig_card)
              (mul_nonneg (inv_nonneg.mpr hN_pos.le) hρt_pos.le)
        _ = ρ ^ ctx.t := by field_simp [hN_pos.ne']
    exact (hstep_A.trans (add_le_add hterm1 hterm2)).trans_eq (by ring)
  · have hRn_lt : ctx.R' n < ρ := not_le.mp hρ_le_Rn
    have hk_pos : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      subst hk0
      have hn0 : n = ctx.n₀ := Finset.mem_singleton.mp hnL
      linarith [hn0 ▸ hRn_lt]
    refine (ctx.active_sum_antitone (by omega : k ≤ M₀ + 2) y ρ).trans ?_
    rw [hAk_eq, Finset.sum_singleton]
    have hW := (ctx.W_le_rpow_t hk_pos hnL).1
    have hRt_lt := Real.rpow_lt_rpow (ctx.hR'_pos n).le hRn_lt ctx.ht
    nlinarith

/-- The Cantor intersection `K` lies in `limsup closedBall (x n) (R n)` and has strictly
positive `t`-dimensional Hausdorff measure. -/
private lemma TreeCtx.dimH_limsup_ge_t (ctx : TreeCtx E d) :
    ENNReal.ofReal ctx.t ≤ dimH (limsup (fun n ↦ Metric.closedBall (ctx.x n) (ctx.R n)) atTop) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let Kseq : ℕ → Set E := fun k ↦ ⋃ n ∈ (ctx.lv k).L, Metric.closedBall (ctx.x n) (ctx.R' n)
  let K : Set E := ⋂ k : ℕ, Kseq k
  have hKseq_anti : Antitone Kseq := antitone_nat_of_succ_le fun k z hz ↦ by
    obtain ⟨m, hmL, hzm⟩ := mem_iUnion₂.mp hz
    rw [(ctx.step k).L_eq] at hmL; obtain ⟨n, hnL, hmJ⟩ := Finset.mem_biUnion.mp hmL
    exact mem_iUnion₂.mpr ⟨n, hnL,
      Metric.ball_subset_closedBall ((ctx.step k).J_sub_ball n hnL m hmJ
        (Metric.closedBall_subset_closedBall (ctx.hR'_lt_r m).le hzm))⟩
  have hKseq_comp : ∀ k, IsCompact (Kseq k) := fun k ↦
    ((ctx.lv k).L.finite_toSet).isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  have hK_comp : IsCompact K := (hKseq_comp 0).of_isClosed_subset
    (isClosed_iInter fun k ↦ (hKseq_comp k).isClosed) (iInter_subset Kseq 0)
  have hK_sub : K ⊆ limsup (fun n ↦ Metric.closedBall (ctx.x n) (ctx.R n)) atTop := fun z hz ↦ by
    rw [limsup_eq_iInf_iSup_of_nat]; refine mem_iInter.mpr fun N ↦ ?_
    obtain ⟨n, hnL, hzn⟩ := mem_iUnion₂.mp (mem_iInter.mp hz (max 1 N))
    exact mem_iUnion₂.mpr ⟨n,
      (le_max_right 1 N).trans (((ctx.lv (max 1 N)).hk (le_max_left 1 N)).1 n hnL).1,
      Metric.closedBall_subset_closedBall (ctx.hR'_hi n).le hzn⟩
  have hH_ge : ENNReal.ofReal (ctx.c ctx.n₀ / (ctx.C_root + 1)) ≤ μH[ctx.t] K := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le (ENNReal.ofReal (ctx.R' ctx.n₀ / 4))
      (ENNReal.ofReal_pos.mpr (by linarith [ctx.hR'_pos ctx.n₀])) ?_
    refine le_iInf₂ fun V hVcov ↦ le_iInf fun hVdiam ↦ ?_
    set Srhs : ℝ≥0∞ := ∑' i : ℕ, ⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t
    by_cases htop : Srhs = ⊤
    · rw [htop]; exact le_top
    have hC1_pos : 0 < ctx.C_root + 1 := by linarith [ctx.C_root_ge_one]
    rw [← ENNReal.ofReal_toReal htop, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
      div_le_iff₀ hC1_pos]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : 0 < ε / (ctx.C_root + 1) := div_pos hε hC1_pos
    have hball_pick : ∀ i : ℕ, ∃ (yi : E) (ρi : ℝ), 0 < ρi ∧ ρi < ctx.R' ctx.n₀ ∧
        V i ⊆ Metric.ball yi ρi ∧
        ρi ^ ctx.t ≤ (⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t).toReal +
          (ε / (ctx.C_root + 1)) * (2 : ℝ)⁻¹ ^ (i + 1) := fun i ↦ by
      have hd_ne : Metric.ediam (V i) ≠ ⊤ := ((hVdiam i).trans_lt ENNReal.ofReal_lt_top).ne
      set di : ℝ := (Metric.ediam (V i)).toReal
      have hR4_nn : 0 ≤ ctx.R' ctx.n₀ / 4 := by linarith [ctx.hR'_pos ctx.n₀]
      have hdi_le : di ≤ ctx.R' ctx.n₀ / 4 := by
        simpa [ENNReal.toReal_ofReal hR4_nn] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hVdiam i)
      have hlim : Tendsto (fun η : ℝ ↦ (di + η) ^ ctx.t) (𝓝 0) (𝓝 (di ^ ctx.t)) := by
        have hc : Continuous (fun η : ℝ ↦ (di + η) ^ ctx.t) :=
          (Real.continuous_rpow_const ctx.ht.le).comp (continuous_const.add continuous_id)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      have hstep_pos : (0 : ℝ) < (ε / (ctx.C_root + 1)) * (2 : ℝ)⁻¹ ^ (i + 1) := by positivity
      obtain ⟨δi, hδi_pos, hδi⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually (gt_mem_nhds
        (show di ^ ctx.t < di ^ ctx.t + (ε / (ctx.C_root + 1)) * (2 : ℝ)⁻¹ ^ (i + 1) by
          linarith)))
      let ηi : ℝ := min (δi / 2) (ctx.R' ctx.n₀ / 2)
      have hηi_pos : 0 < ηi := lt_min (half_pos hδi_pos) (half_pos (ctx.hR'_pos ctx.n₀))
      have hηi_lt : (di + ηi) ^ ctx.t <
          di ^ ctx.t + (ε / (ctx.C_root + 1)) * (2 : ℝ)⁻¹ ^ (i + 1) :=
        hδi (by rw [Real.dist_eq, sub_zero, abs_of_pos hηi_pos]
                exact (min_le_left _ _).trans_lt (half_lt_self hδi_pos))
      have hdi_t : di ^ ctx.t =
          (⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t).toReal := by
        by_cases hne : (V i).Nonempty
        · rw [iSup_pos hne, ENNReal.toReal_rpow]
        · have hem : V i = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          simp [di, hem, Real.zero_rpow ctx.ht.ne']
      refine ⟨if h : (V i).Nonempty then h.some else 0, di + ηi,
        by linarith [ENNReal.toReal_nonneg (a := Metric.ediam (V i))],
        by linarith [min_le_right (δi / 2) (ctx.R' ctx.n₀ / 2)], fun v hv ↦ ?_,
        hdi_t ▸ hηi_lt.le⟩
      have hne : (V i).Nonempty := ⟨v, hv⟩
      simp only [hne, ↓reduceDIte, Metric.mem_ball]
      have hdist_le : dist v hne.some ≤ di := by
        have hed := Metric.edist_le_ediam_of_mem hv hne.some_mem
        rw [edist_dist] at hed
        simpa [ENNReal.toReal_ofReal dist_nonneg] using ENNReal.toReal_mono hd_ne hed
      linarith
    choose yCov ρCov hρ_pos hρ_lt hV_sub hρ_bound using hball_pick
    obtain ⟨I₀, hI₀⟩ := hK_comp.elim_finite_subcover (fun i ↦ Metric.ball (yCov i) (ρCov i))
      (fun _ ↦ Metric.isOpen_ball) (hVcov.trans (iUnion_mono hV_sub))
    let W : Set E := ⋃ i ∈ I₀, Metric.ball (yCov i) (ρCov i)
    have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hM₁_ex : ∃ M₁ : ℕ, Kseq M₁ ⊆ W := by
      by_contra hall; push Not at hall
      have hcomp_diff : ∀ k, IsCompact (Kseq k \ W) := fun k ↦ (hKseq_comp k).diff hW_open
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun k ↦ Kseq k \ W) (fun k ↦ Set.sdiff_subset_sdiff_left (hKseq_anti (Nat.le_succ k)))
        (fun k ↦ let ⟨w, hw1, hw2⟩ := Set.not_subset.mp (hall k); ⟨w, hw1, hw2⟩)
        (hcomp_diff 0) (fun k ↦ (hcomp_diff k).isClosed)
      exact (mem_iInter.mp hz 0).2 (hI₀ (mem_iInter.mpr fun k ↦ (mem_iInter.mp hz k).1))
    obtain ⟨M₁, hM₁⟩ := hM₁_ex
    have hI₀_ne : I₀.Nonempty := by
      obtain ⟨n, hn⟩ := (ctx.lv M₁).L_ne
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp
        (hM₁ (mem_iUnion₂.mpr ⟨n, hn, Metric.mem_closedBall_self (ctx.hR'_pos n).le⟩))
      exact ⟨i, hi⟩
    have hpow_tend : Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ (j + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    obtain ⟨M₀, hM₀_ge, hM₀_lt⟩ := ((Filter.eventually_ge_atTop M₁).and (hpow_tend.eventually
      (gt_mem_nhds ((Finset.lt_inf'_iff hI₀_ne).mpr fun i _ ↦ hρ_pos i)))).exists
    have hδ_lt : ∀ i ∈ I₀, (ctx.lv (M₀ + 1)).δ < ρCov i := fun i hi ↦
      (((ctx.lv (M₀ + 1)).hk (Nat.succ_pos M₀)).2.1.trans_lt hM₀_lt).trans_le (Finset.inf'_le _ hi)
    have hsum_le_bi : ctx.c ctx.n₀ ≤
        ∑ i ∈ I₀, ∑ u ∈ ctx.active (yCov i) (ρCov i) (M₀ + 2), (ctx.lv (M₀ + 2)).W u := by
      rw [← (ctx.lv (M₀ + 2)).sum_W]
      have hpt : ∀ u ∈ (ctx.lv (M₀ + 2)).L, (ctx.lv (M₀ + 2)).W u ≤
          ∑ i ∈ I₀, if u ∈ ctx.active (yCov i) (ρCov i) (M₀ + 2) then (ctx.lv (M₀ + 2)).W u
            else 0 := fun u hu ↦ by
        obtain ⟨i, hi, hball⟩ := mem_iUnion₂.mp (hM₁ (hKseq_anti (by omega : M₁ ≤ M₀ + 2)
          (mem_iUnion₂.mpr ⟨u, hu, Metric.mem_closedBall_self (ctx.hR'_pos u).le⟩)))
        have hact : u ∈ ctx.active (yCov i) (ρCov i) (M₀ + 2) :=
          ctx.mem_active_iff.mpr
            ⟨hu, ctx.x u, Metric.mem_closedBall_self (ctx.hR'_pos u).le, hball⟩
        have hsingle := Finset.single_le_sum (f := fun j ↦
            if u ∈ ctx.active (yCov j) (ρCov j) (M₀ + 2) then (ctx.lv (M₀ + 2)).W u else 0)
          (fun j _ ↦ by split_ifs; exacts [((ctx.lv (M₀ + 2)).W_pos u hu).le, le_rfl]) hi
        simpa [hact] using hsingle
      calc ∑ u ∈ (ctx.lv (M₀ + 2)).L, (ctx.lv (M₀ + 2)).W u
          ≤ ∑ u ∈ (ctx.lv (M₀ + 2)).L, ∑ i ∈ I₀,
              if u ∈ ctx.active (yCov i) (ρCov i) (M₀ + 2) then (ctx.lv (M₀ + 2)).W u else 0 :=
            Finset.sum_le_sum hpt
        _ = ∑ i ∈ I₀, ∑ u ∈ (ctx.lv (M₀ + 2)).L,
              if u ∈ ctx.active (yCov i) (ρCov i) (M₀ + 2) then (ctx.lv (M₀ + 2)).W u else 0 :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_filter]; congr 1; ext u; simp [ctx.mem_active_iff]
    have hdiam_sum : ∑ i ∈ I₀, (⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t).toReal ≤
        Srhs.toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      calc ∑ i ∈ I₀, ENNReal.ofReal (⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t).toReal
          = ∑ i ∈ I₀, ⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t :=
            Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_toReal
              (ne_top_of_le_ne_top htop (le_tsum (fun j ↦ ⨆ (_ : (V j).Nonempty),
                Metric.ediam (V j) ^ ctx.t) i))
        _ ≤ Srhs := sum_le_tsum I₀
    have hgeom_sum : ∑ i ∈ I₀, (2 : ℝ)⁻¹ ^ (i + 1) ≤ 1 := by
      have hgeom : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) := by
        simpa [pow_succ] using summable_geometric_two.mul_right (2 : ℝ)⁻¹
      have hval : (∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1)) = 1 := by
        have h1 : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) =
            fun i : ℕ ↦ (2 : ℝ)⁻¹ * (1 / 2 : ℝ) ^ i := by
          ext i; rw [pow_succ', one_div]
        rw [h1, tsum_mul_left, tsum_geometric_two]; norm_num
      exact (hgeom.sum_le_tsum I₀ fun _ _ ↦ by positivity).trans_eq hval
    calc ctx.c ctx.n₀ ≤ ∑ i ∈ I₀, (ctx.C_root + 1) * ρCov i ^ ctx.t := hsum_le_bi.trans <|
          Finset.sum_le_sum fun i hi ↦
            ctx.two_scale_ball_bound (yCov i) (hρ_pos i) (hρ_lt i) (hδ_lt i hi)
      _ = (ctx.C_root + 1) * ∑ i ∈ I₀, ρCov i ^ ctx.t := (Finset.mul_sum _ _ _).symm
      _ ≤ (ctx.C_root + 1) * ∑ i ∈ I₀,
            ((⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t).toReal +
              (ε / (ctx.C_root + 1)) * (2 : ℝ)⁻¹ ^ (i + 1)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hρ_bound i) hC1_pos.le
      _ = (ctx.C_root + 1) * (∑ i ∈ I₀,
            (⨆ (_ : (V i).Nonempty), Metric.ediam (V i) ^ ctx.t).toReal) +
            ε * ∑ i ∈ I₀, (2 : ℝ)⁻¹ ^ (i + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
          congr 1; field_simp [hC1_pos.ne']
      _ ≤ (ctx.C_root + 1) * Srhs.toReal + ε * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hdiam_sum hC1_pos.le)
            (mul_le_mul_of_nonneg_left hgeom_sum hε.le)
      _ = Srhs.toReal * (ctx.C_root + 1) + ε := by ring
  have hH_ne_zero : μH[ctx.t] K ≠ 0 :=
    ((ENNReal.ofReal_pos.mpr (div_pos ctx.hc_n₀_pos (by linarith [ctx.C_root_ge_one]))).trans_le
      hH_ge).ne'
  have hdimK : ENNReal.ofReal ctx.t ≤ dimH K := by
    have hnn : ((ctx.t.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ dimH K :=
      le_dimH_of_hausdorffMeasure_ne_zero (d := ctx.t.toNNReal)
        (by rwa [Real.coe_toNNReal ctx.t ctx.ht.le])
    simpa [ENNReal.ofReal] using hnn
  exact hdimK.trans (dimH_mono hK_sub)

end TreeConstruction

/-! ### Main Hausdorff Dimension Lower Bound -/

/-- **Hausdorff dimension lower bound from dyadic-capped branching**: given a Lipschitz chart
`Ψ : E → EuclideanSpace ℝ (Fin d)` on a finite-dimensional real normed space `E`, concentric closed
balls `closedBall (x n) (R' n) ⊆ closedBall (x n) (R n)` with `R' n < r n` and upper capacity
bounds `c n ≤ 5^d * 2^s * (lam * L)^s * 2^s * R' n ^ s`, and a dyadic-capped branching oracle
preserving at least a `(2 * (4^d + 1))⁻¹` fraction of capacity under the `s`-dimensional unit
dyadic Frostman cap, the `limsup` set of `closedBall (x n) (R n)` has Hausdorff dimension at least
`t` for every `0 < t < s`. -/
theorem ofReal_le_dimH_limsup_of_dyadicBranching
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (Ψ : E → EuclideanSpace ℝ (Fin d))
    {lam L : ℝ} (hlam : 0 < lam) (hL : 1 ≤ L)
    (hhi : ∀ u v : E, dist (Ψ u) (Ψ v) ≤ lam * L * dist u v)
    {x : ℕ → E} {r R R' c : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hR'_pos : ∀ n, 0 < R' n)
    (hR'_hi : ∀ n, R' n < R n) (hR'_lt_r : ∀ n, R' n < r n)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hts : t < s)
    {n₀ : ℕ} (hn₀_sub : Metric.closedBall (x n₀) (R n₀) ⊆ Ψ ⁻¹' MeasureTheory.halfOpenUnitCube d)
    (hc_n₀_pos : 0 < c n₀) (hlam_L_Rn₀ : lam * L * R n₀ < 1 / 4)
    (hc_le : ∀ n, Metric.ball (x n) (R' n) ⊆ Ψ ⁻¹' MeasureTheory.halfOpenUnitCube d →
      c n ≤ (5 : ℝ) ^ d * (2 : ℝ) ^ s * (lam * L) ^ s * (2 : ℝ) ^ s * R' n ^ s)
    (hbranch : ∀ n k {δ : ℝ}, 0 < δ → lam * L * δ < 1 → 0 < c n →
      Metric.ball (x n) (R' n) ⊆ Ψ ⁻¹' MeasureTheory.halfOpenUnitCube d →
      ∃ (Jn : Finset ℕ) (wn : ℕ → ℝ), Jn.Nonempty ∧
        (∀ m ∈ Jn, k + 1 ≤ m ∧ r m < δ ∧
          Metric.closedBall (x m) (r m) ⊆ Metric.ball (x n) (R' n)) ∧
        (Jn : Set ℕ).PairwiseDisjoint (fun m ↦ Metric.closedBall (x m) (R' m)) ∧
        (∀ m ∈ Jn, 0 < wn m ∧ wn m ≤ c m) ∧
        (∀ Q : MeasureTheory.UnitDyadicCube d, ∀ S : Finset ℕ, S ⊆ Jn →
          (∀ m ∈ S, Ψ (x m) ∈ Q.toSet ∧ lam * L * R' m ≤ (2 : ℝ) ^ (-(Q.level : ℤ))) →
          ∑ m ∈ S, wn m ≤ ((2 : ℝ) ^ (-(Q.level : ℤ))) ^ s) ∧
        c n * (2 * ((4 : ℝ) ^ d + 1))⁻¹ ≤ ∑ m ∈ Jn, wn m) :
    ENNReal.ofReal t ≤ dimH (Filter.limsup (fun n ↦ Metric.closedBall (x n) (R n)) Filter.atTop) :=
  by
    obtain ⟨N_big, hN_big, hpack⟩ := exists_large_ball_packing_const E
    let ctx : TreeCtx E d :=
      { Ψ, lam, L, hlam, hL, hhi, x, r, R, R', c,
        hr_pos, hR'_pos, hR'_hi, hR'_lt_r, s, t, hs, ht, hts,
        n₀, hn₀_sub, hc_n₀_pos, hlam_L_Rn₀, N_big, hN_big, hpack, hc_le, hbranch }
    exact ctx.dimH_limsup_ge_t

end PaperLib.MeasureTheory
