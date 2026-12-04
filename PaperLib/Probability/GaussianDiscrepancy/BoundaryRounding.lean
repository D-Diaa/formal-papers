module

public import PaperLib.Probability.GaussianDiscrepancy.CubeProjection

import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Separation-Oracle Ellipsoid Nearest-Cube Projection and Boundary Rounding

Building on `PaperLib.Probability.GaussianDiscrepancy.CubeProjection`, this module formalizes
the algorithmic convex-optimization and rounding components of constructive Gaussian discrepancy
minimization:

1. **Separation oracles (`ProbabilityTheory.SeparationOracle`,
   `ProbabilityTheory.canonicalSeparationOracle`,
   `ProbabilityTheory.polytopeSeparationOracle`)**: abstract separation oracle interface for a set
   $K \subseteq \mathbb{R}^n$, together with the canonical Hilbert-projection oracle for any
   nonempty closed convex set and an explicit constraint-scanning oracle for symmetric-slab
   polytopes $\bigcap_{i \in I} \{|\langle v_i, x \rangle| \le \lambda_i\}$.
2. **Coordinate boundary rounding and Minkowski-gauge perturbation
   (`ProbabilityTheory.roundCoord`, `ProbabilityTheory.roundNearCube`,
   `ProbabilityTheory.gauge_roundNearCube_le`,
   `ProbabilityTheory.roundNearCube_mem_of_shrunk`)**: snaps near-$\pm 1$ coordinates within
   accuracy $\eta \in (0, 1)$ to $\pm 1$, preserves all $\pm 1$ coordinates of $y^*$, bounds
   $\mathrm{gauge}_K(\bar y) \le 1 + (n + 1) \eta / r$, and proves exact membership
   $\bar y \in K \cap [-1, 1]^n$ when $y^* \in (1 - (n + 1)\eta / r) K \cap [-1, 1]^n$.
3. **Central-cut half-ball ellipsoid method (`ProbabilityTheory.lownerJohnHalfBallEquiv`,
   `ProbabilityTheory.ellipsoidNearestCube`, `ProbabilityTheory.ellipsoidQueryCount`,
   `ProbabilityTheory.ellipsoidNearestCube_spec`)**: oracle-only algorithm (receiving solely the
   query function `qfn`, never $K$) finding $\tilde y \in K \cap [-1, 1]^n$ within Euclidean
   distance $\eta$ of $y^*(x^*)$ in at most
   $O\bigl(n^2 (\log n + \log(1 / \eta) + \log R + \log(1 / r))\bigr)$ separation queries.

## Main declarations

- `ProbabilityTheory.SeparationOracle`, `ProbabilityTheory.canonicalSeparationOracle`,
  `ProbabilityTheory.polytopeSeparationOracle`: separation oracle interface and canonical
  instances.
- `ProbabilityTheory.roundCoord`, `ProbabilityTheory.roundNearCube`,
  `ProbabilityTheory.roundNearCube_mem_stdCube`,
  `ProbabilityTheory.tightCubeCoords_subset_roundNearCube`,
  `ProbabilityTheory.gauge_roundNearCube_le`,
  `ProbabilityTheory.roundNearCube_mem_of_shrunk`: boundary rounding and Minkowski-gauge error
  analysis.
- `ProbabilityTheory.lownerJohnHalfBallEquiv`,
  `ProbabilityTheory.det_lownerJohnHalfBallEquiv_le`: Löwner–John half-ball rank-one update and
  exponential determinant contraction $\det M_u \le \exp(-1 / (2(n + 1)))$.
- `ProbabilityTheory.ellipsoidQueryBudget`, `ProbabilityTheory.ellipsoidNearestCube`,
  `ProbabilityTheory.ellipsoidQueryCount`, `ProbabilityTheory.ellipsoidNearestCube_spec`:
  polynomial-query ellipsoid projection onto $K \cap [-1, 1]^n$.
-/

public section

open MeasureTheory Metric Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Separation Oracles for Convex Bodies and Symmetric Polytopes -/

section Oracles

/-- Separation oracle for a subset $K \subseteq \mathbb{R}^n$: on query $q$, returns `none` when
$q \in K$, or `some a` ($a \ne 0$) separating $q$ from $K$ via
$\forall y \in K,\, \langle a, y \rangle \le \langle a, q \rangle$. -/
@[ext]
structure SeparationOracle {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) where
  /-- Oracle query returning `none` if $q \in K$ or `some a` separating $q$ from $K$. -/
  query : EuclideanSpace ℝ (Fin n) → Option (EuclideanSpace ℝ (Fin n))
  /-- Certification of membership when `query q = none`. -/
  mem_of_none : ∀ {q}, query q = none → q ∈ K
  /-- Nonzero separating hyperplane certificate when `query q = some a`. -/
  sep_of_some : ∀ {q a}, query q = some a → a ≠ 0 ∧ ∀ y ∈ K, ⟪a, y⟫ ≤ ⟪a, q⟫

/-- Induced separation oracle for the positive homothety $s \cdot K$ ($s > 0$). -/
noncomputable def SeparationOracle.smul {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (orc : SeparationOracle K) {s : ℝ} (hs : 0 < s) :
    SeparationOracle (s • K) where
  query q := orc.query (s⁻¹ • q)
  mem_of_none {q} hq := ⟨s⁻¹ • q, orc.mem_of_none hq, smul_inv_smul₀ hs.ne' q⟩
  sep_of_some {q a} hq := by
    obtain ⟨hne, hsep⟩ := orc.sep_of_some hq
    refine ⟨hne, fun y hy ↦ ?_⟩
    rcases hy with ⟨z, hzK, rfl⟩
    have hz := hsep z hzK
    rw [inner_smul_right] at hz
    rw [inner_smul_right]
    calc s * ⟪a, z⟫ ≤ s * (s⁻¹ * ⟪a, q⟫) := mul_le_mul_of_nonneg_left hz hs.le
      _ = ⟪a, q⟫ := mul_inv_cancel_left₀ hs.ne' _

/-- Query evaluation for the scaled separation oracle `orc.smul hs`. -/
@[simp]
theorem SeparationOracle.smul_query {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (orc : SeparationOracle K) {s : ℝ} (hs : 0 < s) (q : EuclideanSpace ℝ (Fin n)) :
    (orc.smul hs).query q = orc.query (s⁻¹ • q) := by rfl

/-- Induced separation oracle for the nonvanishing diagonal coordinate pullback
$\mathrm{diagScale}\,w^{-1}(K)$ ($\forall i,\, w_i \ne 0$), making $1$ query to `orc` per query. -/
noncomputable def SeparationOracle.diagScale {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (orc : SeparationOracle K) {w : Fin n → ℝ} (hw : ∀ i : Fin n, w i ≠ 0) :
    SeparationOracle (ProbabilityTheory.diagScale w ⁻¹' K) where
  query q := (orc.query (ProbabilityTheory.diagScale w q)).map (ProbabilityTheory.diagScale w)
  mem_of_none {q} hq := orc.mem_of_none (Option.map_eq_none_iff.mp hq)
  sep_of_some {q g} hq := by
    obtain ⟨a, ha_eq, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨ha_ne, hsep⟩ := orc.sep_of_some ha_eq
    have hinner : ∀ x y : EuclideanSpace ℝ (Fin n),
        ⟪ProbabilityTheory.diagScale w x, y⟫ = ⟪x, ProbabilityTheory.diagScale w y⟫ := fun x y ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real, diagScale_apply]
      ring
    refine ⟨fun hg0 ↦ ha_ne ?_, fun y hy ↦ ?_⟩
    · ext i
      have hi := congrArg (fun v ↦ v.ofLp i) hg0
      simp only [diagScale_apply, PiLp.zero_apply, mul_eq_zero] at hi
      exact hi.resolve_left (hw i)
    · rw [hinner, hinner]
      exact hsep _ hy

/-- Query evaluation for the diagonally scaled separation oracle `orc.diagScale hw`. -/
@[simp]
theorem SeparationOracle.diagScale_query {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (orc : SeparationOracle K) {w : Fin n → ℝ} (hw : ∀ i : Fin n, w i ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) :
    (orc.diagScale hw).query q =
      (orc.query (ProbabilityTheory.diagScale w q)).map (ProbabilityTheory.diagScale w) := by rfl

/-- Canonical Hilbert-projection separation oracle for any nonempty closed convex set
$K \subseteq \mathbb{R}^n$. -/
noncomputable def canonicalSeparationOracle {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) :
    SeparationOracle K := by
  classical
  let proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun q ↦
    let z₀ := hK_ne.some
    let S := K ∩ closedBall q ‖q - z₀‖
    have hS_ne : S.Nonempty :=
      ⟨z₀, hK_ne.some_mem, by simp [mem_closedBall, dist_comm, dist_eq_norm]⟩
    have hS_comp : IsCompact S := (isCompact_closedBall q ‖q - z₀‖).inter_left hK_closed
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ‖q - y‖ :=
      continuous_norm.comp (continuous_const.sub continuous_id)
    (hS_comp.exists_isMinOn hS_ne hcont.continuousOn).choose
  have hproj_spec : ∀ q, proj q ∈ K ∧ ∀ y ∈ K, ‖q - proj q‖ ≤ ‖q - y‖ := fun q ↦ by
    let z₀ := hK_ne.some
    let S := K ∩ closedBall q ‖q - z₀‖
    have hS_ne : S.Nonempty :=
      ⟨z₀, hK_ne.some_mem, by simp [mem_closedBall, dist_comm, dist_eq_norm]⟩
    have hS_comp : IsCompact S := (isCompact_closedBall q ‖q - z₀‖).inter_left hK_closed
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ ‖q - y‖ :=
      continuous_norm.comp (continuous_const.sub continuous_id)
    have hspec := (hS_comp.exists_isMinOn hS_ne hcont.continuousOn).choose_spec
    have hp_mem : proj q ∈ S := hspec.1
    have hp_min : ∀ y ∈ S, ‖q - proj q‖ ≤ ‖q - y‖ := hspec.2
    refine ⟨hp_mem.1, fun y hyK ↦ ?_⟩
    by_cases hyB : y ∈ closedBall q ‖q - z₀‖
    · exact hp_min y ⟨hyK, hyB⟩
    · have hz0_mem : z₀ ∈ S := ⟨hK_ne.some_mem, by simp [mem_closedBall, dist_comm, dist_eq_norm]⟩
      have hgt : ‖q - z₀‖ < ‖q - y‖ := by
        simpa [mem_closedBall, dist_comm, dist_eq_norm] using hyB
      exact (hp_min z₀ hz0_mem).trans hgt.le
  refine
    { query := fun q ↦ if q ∈ K then none else some (q - proj q)
      mem_of_none := fun {q} hq ↦ by
        by_cases hm : q ∈ K
        · exact hm
        · simp [hm] at hq
      sep_of_some := fun {q a} hq ↦ ?_ }
  by_cases hm : q ∈ K
  · simp [hm] at hq
  · simp only [hm, ↓reduceIte, Option.some.injEq] at hq
    subst hq
    obtain ⟨hpK, hp_min⟩ := hproj_spec q
    have hne : q - proj q ≠ 0 := fun h0 ↦ hm (by rwa [sub_eq_zero.mp h0])
    refine ⟨hne, fun y hyK ↦ ?_⟩
    have hvar : ⟪q - proj q, y - proj q⟫ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      let d := y - proj q
      rcases eq_or_ne d 0 with hd0 | hd_ne
      · simp [d, hd0] at hpos
      · have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
        let t : ℝ := min (1 / 2) (⟪q - proj q, d⟫ / ‖d‖ ^ 2)
        have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hpos hdn)
        have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
        let yt := (1 - t) • proj q + t • y
        have hytK : yt ∈ K := hK_conv hpK hyK (by linarith) ht_pos.le (by ring)
        have hdiff : q - yt = (q - proj q) - t • d := by
          dsimp [yt, d]; module
        have hsq : ‖q - yt‖ ^ 2 < ‖q - proj q‖ ^ 2 := by
          rw [hdiff, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos ht_pos, mul_pow]
          have htd : t * ‖d‖ ^ 2 ≤ ⟪q - proj q, d⟫ := by
            have := min_le_right (1 / 2 : ℝ) (⟪q - proj q, d⟫ / ‖d‖ ^ 2)
            exact (le_div_iff₀ hdn).mp this
          nlinarith
        have hge := hp_min yt hytK
        have hge_sq : ‖q - proj q‖ ^ 2 ≤ ‖q - yt‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hge 2
        linarith
    have hpos_norm : 0 ≤ ‖q - proj q‖ ^ 2 := sq_nonneg _
    have hid : ⟪q - proj q, y⟫ - ⟪q - proj q, q⟫ =
        ⟪q - proj q, y - proj q⟫ - ‖q - proj q‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_right, ← inner_sub_right]
      congr 1; abel
    linarith

/-- The canonical separation oracle returns `none` on $q$ iff $q \in K$. -/
theorem canonicalSeparationOracle_query_eq_none_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (q : EuclideanSpace ℝ (Fin n)) :
    (canonicalSeparationOracle hK_ne hK_closed hK_conv).query q = none ↔ q ∈ K := by
  let orc := canonicalSeparationOracle hK_ne hK_closed hK_conv
  refine ⟨orc.mem_of_none, fun hqK ↦ ?_⟩
  cases hq : orc.query q with
  | none => rfl
  | some a =>
      exfalso
      dsimp [orc, canonicalSeparationOracle] at hq
      simp [hqK] at hq

/-- Explicit constraint-scanning separation oracle for a finite symmetric-slab polytope
$P = \bigcap_{i \in I} \{x \in \mathbb{R}^n : |\langle v_i, x \rangle| \le \lambda_i\}$
with non-negative half-widths $\lambda_i \ge 0$. -/
noncomputable def polytopeSeparationOracle {n : ℕ} {ι : Type*} [LinearOrder ι]
    (I : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) (lam : ι → ℝ)
    (hlam : ∀ i ∈ I, 0 ≤ lam i) :
    SeparationOracle (⋂ i ∈ I, gaussianStrip (v i) (lam i)) := by
  classical
  let viol : EuclideanSpace ℝ (Fin n) → Finset ι := fun q ↦
    I.filter fun i ↦ lam i < |⟪v i, q⟫|
  refine
    { query := fun q ↦
        if h : (viol q).Nonempty then
          let i₀ := (viol q).min' h
          some (if 0 ≤ ⟪v i₀, q⟫ then v i₀ else -v i₀)
        else none
      mem_of_none := fun {q} hq ↦ by
        by_cases h : (viol q).Nonempty
        · simp [h] at hq
        · simp only [mem_iInter, mem_gaussianStrip_iff]
          intro i hi
          by_contra hlt
          push Not at hlt
          exact h ⟨i, Finset.mem_filter.mpr ⟨hi, hlt⟩⟩
      sep_of_some := fun {q a} hq ↦ ?_ }
  by_cases h : (viol q).Nonempty
  · simp only [h, ↓reduceDIte, Option.some.injEq] at hq
    let i₀ := (viol q).min' h
    have hi₀_mem := Finset.mem_filter.mp ((viol q).min'_mem h)
    have hi₀_I : i₀ ∈ I := hi₀_mem.1
    have hi₀_gt : lam i₀ < |⟪v i₀, q⟫| := hi₀_mem.2
    have hvi₀_ne : v i₀ ≠ 0 := by
      intro h0
      simp [h0] at hi₀_gt
      linarith [hlam i₀ hi₀_I]
    subst hq
    split_ifs with hsgn
    · refine ⟨hvi₀_ne, fun y hy ↦ ?_⟩
      have hy_i₀ : |⟪v i₀, y⟫| ≤ lam i₀ := by
        simpa [mem_gaussianStrip_iff] using Set.mem_iInter₂.mp hy i₀ hi₀_I
      rw [abs_of_nonneg hsgn] at hi₀_gt
      exact (le_abs_self _).trans (hy_i₀.trans hi₀_gt.le)
    · refine ⟨neg_ne_zero.mpr hvi₀_ne, fun y hy ↦ ?_⟩
      have hy_i₀ : |⟪v i₀, y⟫| ≤ lam i₀ := by
        simpa [mem_gaussianStrip_iff] using Set.mem_iInter₂.mp hy i₀ hi₀_I
      rw [abs_of_neg (not_le.mp hsgn)] at hi₀_gt
      simp only [inner_neg_left]
      exact (neg_le_abs _).trans (hy_i₀.trans hi₀_gt.le)
  · simp [h] at hq

/-- The polytope separation oracle returns `none` on $q$ iff $q$ lies in all symmetric strips. -/
theorem polytopeSeparationOracle_query_eq_none_iff {n : ℕ} {ι : Type*} [LinearOrder ι]
    (I : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) (lam : ι → ℝ)
    (hlam : ∀ i ∈ I, 0 ≤ lam i) (q : EuclideanSpace ℝ (Fin n)) :
    (polytopeSeparationOracle I v lam hlam).query q = none ↔
      q ∈ ⋂ i ∈ I, gaussianStrip (v i) (lam i) := by
  let orc := polytopeSeparationOracle I v lam hlam
  refine ⟨orc.mem_of_none, fun hqP ↦ ?_⟩
  cases hq : orc.query q with
  | none => rfl
  | some _ =>
      exfalso
      by_cases hviol : (I.filter fun i ↦ lam i < |⟪v i, q⟫|).Nonempty
      · obtain ⟨hi_I, hi_gt⟩ := Finset.mem_filter.mp ((I.filter _).min'_mem hviol)
        exact not_le_of_gt hi_gt (mem_gaussianStrip_iff.mp (Set.mem_iInter₂.mp hqP _ hi_I))
      · dsimp [orc, polytopeSeparationOracle] at hq; simp [hviol] at hq

end Oracles

/-! ### Section 2: Boundary Rounding and Minkowski-Gauge Perturbation -/

section Rounding

/-- One-dimensional boundary-rounding map snapping $[-1, 1]$-boundary neighbors within $\eta$ to
$\pm 1$ and clamping the interior to $[-1, 1]$. -/
noncomputable def roundCoord (η t : ℝ) : ℝ :=
  if |t - 1| ≤ η then 1
  else if |t + 1| ≤ η then -1
  else min 1 (max (-1) t)

/-- Definitional unfolding of `roundCoord η t`. -/
theorem roundCoord_def (η t : ℝ) :
    roundCoord η t =
      if |t - 1| ≤ η then 1
      else if |t + 1| ≤ η then -1
      else min 1 (max (-1) t) := by rfl

/-- Coordinatewise boundary-rounding map $\mathrm{round}_\eta(\tilde y) \in [-1, 1]^n$. -/
noncomputable def roundNearCube {n : ℕ} (η : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ roundCoord η (y.ofLp i)

/-- Coordinatewise evaluation of `roundNearCube η y`. -/
@[simp]
theorem roundNearCube_apply {n : ℕ} (η : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (roundNearCube η y).ofLp i = roundCoord η (y.ofLp i) := by rfl

/-- `roundNearCube η y` always belongs to the standard hypercube $[-1, 1]^n$. -/
theorem roundNearCube_mem_stdCube {n : ℕ} (η : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    roundNearCube η y ∈ stdCube n := mem_stdCube_iff.mpr fun i ↦ by
  simp only [roundNearCube_apply, roundCoord]
  split_ifs
  · norm_num
  · norm_num
  · rw [abs_le]
    exact ⟨le_min (by norm_num) (le_max_left (-1) _), min_le_left 1 _⟩

/-- `roundNearCube η yTilde` preserves every $\{-1, 1\}$ coordinate of $y^*$ when
$\|\tilde y - y^*\|_2 \le \eta < 1$. -/
theorem roundNearCube_eq_of_mem_tightCubeCoords {n : ℕ} {η : ℝ} (hη1 : η < 1)
    {yStar yTilde : EuclideanSpace ℝ (Fin n)} (hdist : ‖yTilde - yStar‖ ≤ η)
    {i : Fin n} (hi : i ∈ tightCubeCoords yStar) :
    (roundNearCube η yTilde).ofLp i = yStar.ofLp i := by
  have hcoord : |yTilde.ofLp i - yStar.ofLp i| ≤ η := by
    have hle : ‖(yTilde - yStar).ofLp i‖ ≤ ‖yTilde - yStar‖ := PiLp.norm_apply_le _ i
    simpa [Real.norm_eq_abs] using hle.trans hdist
  rcases mem_tightCubeCoords_iff.mp hi with h1 | hm1
  · rw [h1] at hcoord ⊢
    simp [roundNearCube_apply, roundCoord, hcoord]
  · rw [hm1] at hcoord ⊢
    have hplus : |yTilde.ofLp i + 1| ≤ η := by simpa [sub_neg_eq_add] using hcoord
    have hnot1 : ¬ |yTilde.ofLp i - 1| ≤ η := by
      have htri : 2 - |yTilde.ofLp i + 1| ≤ |yTilde.ofLp i - 1| := by
        have h := abs_sub_abs_le_abs_sub (2 : ℝ) (yTilde.ofLp i + 1)
        have heq : |(2 : ℝ) - (yTilde.ofLp i + 1)| = |yTilde.ofLp i - 1| := by
          rw [← abs_neg]; ring_nf
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), heq] at h
        exact h
      linarith
    simp [roundNearCube_apply, roundCoord, hnot1, hplus]

/-- Inclusion of tight $\{-1, 1\}$ coordinates under `roundNearCube η`. -/
theorem tightCubeCoords_subset_roundNearCube {n : ℕ} {η : ℝ} (hη1 : η < 1)
    {yStar yTilde : EuclideanSpace ℝ (Fin n)} (hdist : ‖yTilde - yStar‖ ≤ η) :
    tightCubeCoords yStar ⊆ tightCubeCoords (roundNearCube η yTilde) := fun i hi ↦ by
  rw [← abs_eq_one_iff_mem_tightCubeCoords] at hi ⊢
  rwa [roundNearCube_eq_of_mem_tightCubeCoords hη1 hdist
    (abs_eq_one_iff_mem_tightCubeCoords.mp hi)]

/-- Euclidean perturbation bound $\|\mathrm{round}_\eta(\tilde y) - \tilde y\|_2 \le \sqrt{n}\,\eta$
whenever $\|\tilde y - y^*\|_2 \le \eta$ for some $y^* \in [-1, 1]^n$. -/
theorem norm_roundNearCube_sub_le {n : ℕ} {η : ℝ} (hη0 : 0 ≤ η)
    {yStar yTilde : EuclideanSpace ℝ (Fin n)} (hyS : yStar ∈ stdCube n)
    (hdist : ‖yTilde - yStar‖ ≤ η) :
    ‖roundNearCube η yTilde - yTilde‖ ≤ √(n : ℝ) * η := by
  have hcoord_le : ∀ i : Fin n, |(roundNearCube η yTilde).ofLp i - yTilde.ofLp i| ≤ η := fun i ↦ by
    have hdiff : |yTilde.ofLp i - yStar.ofLp i| ≤ η := by
      have hle : ‖(yTilde - yStar).ofLp i‖ ≤ ‖yTilde - yStar‖ := PiLp.norm_apply_le _ i
      simpa [Real.norm_eq_abs] using hle.trans hdist
    have hyi := abs_le.mp (mem_stdCube_iff.mp hyS i)
    have hti := abs_le.mp hdiff
    simp only [roundNearCube_apply, roundCoord]
    split_ifs with h1 h2
    · rw [abs_sub_comm]; exact h1
    · have : |-1 - yTilde.ofLp i| = |yTilde.ofLp i + 1| := by rw [← abs_neg]; ring_nf
      rw [this]; exact h2
    · rw [abs_le]
      rcases le_or_gt (yTilde.ofLp i) (-1) with hlo | hgt_lo
      · rw [max_eq_left hlo, min_eq_right (by norm_num)]
        constructor <;> linarith
      · rw [max_eq_right hgt_lo.le]
        rcases le_or_gt (yTilde.ofLp i) 1 with hhi | hgt_hi
        · rw [min_eq_right hhi]; simp [hη0]
        · rw [min_eq_left hgt_hi.le]
          constructor <;> linarith
  have hsq : ‖roundNearCube η yTilde - yTilde‖ ^ 2 ≤ (√(n : ℝ) * η) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine (Finset.sum_le_sum (g := fun _ : Fin n ↦ η ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hη0]; exact hcoord_le i)
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
    ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity)))

/-- **Minkowski-Gauge Rounding Perturbation Lemma**: if $K \subseteq \mathbb{R}^n$ is convex and
contains $\overline{B}(0, r)$ ($r > 0$), $y^* \in K \cap [-1, 1]^n$, $0 \le \eta$, and
$\|\tilde y - y^*\|_2 \le \eta$, then
$\mathrm{gauge}_K(\mathrm{round}_\eta(\tilde y)) \le 1 + (n + 1)\eta / r$. -/
theorem gauge_roundNearCube_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K) {r : ℝ} (hr0 : 0 < r)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K)
    {η : ℝ} (hη0 : 0 ≤ η)
    {yStar yTilde : EuclideanSpace ℝ (Fin n)} (hyStar : yStar ∈ K ∩ stdCube n)
    (hdist : ‖yTilde - yStar‖ ≤ η) :
    gauge K (roundNearCube η yTilde) ≤ 1 + ((n : ℝ) + 1) * (η / r) := by
  let yBar := roundNearCube η yTilde
  let Δ := yBar - yStar
  have hsqrt_le : √(n : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have hΔ_norm : ‖Δ‖ ≤ ((n : ℝ) + 1) * η := by
    have htri : ‖yBar - yStar‖ ≤ ‖yBar - yTilde‖ + ‖yTilde - yStar‖ :=
      (congrArg norm (by abel : yBar - yStar = (yBar - yTilde) + (yTilde - yStar))).trans_le
        (norm_add_le _ _)
    have hround := norm_roundNearCube_sub_le hη0 hyStar.2 hdist
    have hmul_le : √(n : ℝ) * η ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right hsqrt_le hη0
    dsimp [Δ, yBar] at htri ⊢
    linarith
  let α : ℝ := ((n : ℝ) + 1) * (η / r)
  have hα_nn : 0 ≤ α := by positivity
  have h1α_pos : 0 < 1 + α := by linarith
  refine gauge_le_of_mem h1α_pos.le ?_
  rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
  · have hΔ0 : Δ = 0 := by
      have hη_zero : η = 0 := by
        dsimp [α] at hα0
        have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hdiv0 : η / r = 0 := (mul_eq_zero.mp hα0.symm).resolve_left hn1_pos.ne'
        exact (div_eq_zero_iff.mp hdiv0).resolve_right hr0.ne'
      have hn0 : ‖Δ‖ ≤ 0 := by simpa [hη_zero] using hΔ_norm
      exact norm_le_zero_iff.mp hn0
    have hyBar_eq : yBar = yStar := sub_eq_zero.mp hΔ0
    change yBar ∈ (1 + α) • K
    rw [← hα0, add_zero, one_smul, hyBar_eq]
    exact hyStar.1
  · let w : EuclideanSpace ℝ (Fin n) := α⁻¹ • Δ
    have hw_mem : w ∈ K := by
      refine hball ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hα_pos]
      have hα_r : α * r = ((n : ℝ) + 1) * η := by
        dsimp [α]; field_simp [hr0.ne']
      rw [inv_mul_le_iff₀ hα_pos, hα_r]
      exact hΔ_norm
    let z : EuclideanSpace ℝ (Fin n) := (1 / (1 + α)) • yStar + (α / (1 + α)) • w
    have hzK : z ∈ K := hK_conv hyStar.1 hw_mem (by positivity) (by positivity)
      (by field_simp [h1α_pos.ne'])
    refine ⟨z, hzK, ?_⟩
    dsimp [z, w, Δ]
    rw [smul_add, smul_smul, smul_smul, mul_one_div_cancel h1α_pos.ne', one_smul,
      mul_div_cancel₀ _ h1α_pos.ne', smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul,
      add_sub_cancel]

/-- Exact $K \cap [-1, 1]^n$ membership after boundary rounding when $y^*$ lies in the shrunk body
$(1 - (n + 1)\eta / r) K \cap [-1, 1]^n$ (e.g. $(1 + 2(n + 1)\eta / r)^{-1} K$ for
$(n + 1)\eta / r \le 1 / 2$). -/
theorem roundNearCube_mem_of_shrunk {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_conv : Convex ℝ K) {r : ℝ} (hr0 : 0 < r)
    (hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ K)
    {η : ℝ} (hη0 : 0 ≤ η) (hβ : ((n : ℝ) + 1) * (η / r) < 1)
    {yStar yTilde : EuclideanSpace ℝ (Fin n)}
    (hyStar : yStar ∈ ((1 - ((n : ℝ) + 1) * (η / r)) • K) ∩ stdCube n)
    (hdist : ‖yTilde - yStar‖ ≤ η) :
    roundNearCube η yTilde ∈ K ∩ stdCube n := by
  refine ⟨?_, roundNearCube_mem_stdCube η yTilde⟩
  rcases hyStar.1 with ⟨z₀, hz₀K, hz₀_eq⟩
  let yBar := roundNearCube η yTilde
  let Δ := yBar - yStar
  have hsqrt_le : √(n : ℝ) ≤ (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      exact (Real.sqrt_le_iff).mpr ⟨by positivity, by nlinarith⟩
  have hΔ_norm : ‖Δ‖ ≤ ((n : ℝ) + 1) * η := by
    have htri : ‖yBar - yStar‖ ≤ ‖yBar - yTilde‖ + ‖yTilde - yStar‖ :=
      (congrArg norm (by abel : yBar - yStar = (yBar - yTilde) + (yTilde - yStar))).trans_le
        (norm_add_le _ _)
    have hround := norm_roundNearCube_sub_le hη0 hyStar.2 hdist
    have hmul_le : √(n : ℝ) * η ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right hsqrt_le hη0
    dsimp [Δ, yBar] at htri ⊢
    linarith
  let β : ℝ := ((n : ℝ) + 1) * (η / r)
  have hβ_nn : 0 ≤ β := by positivity
  rcases eq_or_lt_of_le hβ_nn with hβ0 | hβ_pos
  · have hη_zero : η = 0 := by
      dsimp [β] at hβ0
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv0 : η / r = 0 := (mul_eq_zero.mp hβ0.symm).resolve_left hn1_pos.ne'
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hr0.ne'
    have hΔ0 : Δ = 0 := norm_le_zero_iff.mp (by simpa [hη_zero] using hΔ_norm)
    have hyBar_eq : yBar = yStar := sub_eq_zero.mp hΔ0
    have hz₀_same : z₀ = yStar := by
      have : (1 - β) • z₀ = yStar := hz₀_eq
      rwa [← hβ0, sub_zero, one_smul] at this
    change yBar ∈ K
    rwa [hyBar_eq, ← hz₀_same]
  · let w : EuclideanSpace ℝ (Fin n) := β⁻¹ • Δ
    have hwK : w ∈ K := by
      refine hball ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hβ_pos]
      have hβ_r : β * r = ((n : ℝ) + 1) * η := by dsimp [β]; field_simp [hr0.ne']
      rw [inv_mul_le_iff₀ hβ_pos, hβ_r]
      exact hΔ_norm
    have hcomb : (1 - β) • z₀ + β • w ∈ K :=
      hK_conv hz₀K hwK (by dsimp [β]; linarith) hβ_pos.le (by ring)
    have hz₀_β : (1 - β) • z₀ = yStar := hz₀_eq
    have heq : (1 - β) • z₀ + β • w = yBar := by
      dsimp [w, Δ]
      rw [hz₀_β, smul_smul, mul_inv_cancel₀ hβ_pos.ne', one_smul, add_sub_cancel]
    change yBar ∈ K
    rwa [← heq]

end Rounding

/-! ### Section 3: Löwner–John Half-Ball Step and Central-Cut Ellipsoid Method -/

section Ellipsoid

/-- Löwner–John linear equivalence $M_u$ enclosing the unit half-ball
$\{z \in \overline{B}(0, 1) : \langle u, z \rangle \le 0\}$ around center
$-(n + 1)^{-1} u$ for $n \ge 2$ and $\|u\|_2 = 1$. -/
noncomputable def lownerJohnHalfBallEquiv {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := by
  let α : ℝ := √((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))
  let β : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (by positivity) (by nlinarith))
  have hβ_pos : 0 < β := div_pos (by positivity) (by positivity)
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  let fwd : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ α • (v - ⟪u, v⟫ • u) + β • ⟪u, v⟫ • u
      map_add' := fun x y ↦ by rw [inner_add_right]; module
      map_smul' := fun c x ↦ by simp only [inner_smul_right, RingHom.id_apply]; module }
  let bwd : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ α⁻¹ • (v - ⟪u, v⟫ • u) + β⁻¹ • ⟪u, v⟫ • u
      map_add' := fun x y ↦ by rw [inner_add_right]; module
      map_smul' := fun c x ↦ by simp only [inner_smul_right, RingHom.id_apply]; module }
  refine
    { toFun := fwd
      map_add' := fwd.map_add
      map_smul' := fwd.map_smul
      invFun := bwd
      left_inv := fun v ↦ ?_
      right_inv := fun v ↦ ?_ }
  · dsimp [fwd, bwd]
    rw [inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_smul_right, huu]
    have h1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hα_pos.ne'
    have h2 : β⁻¹ * β = 1 := inv_mul_cancel₀ hβ_pos.ne'
    calc α⁻¹ • (α • (v - ⟪u, v⟫ • u) + β • ⟪u, v⟫ • u -
            (α * (⟪u, v⟫ - ⟪u, v⟫ * 1) + β * (⟪u, v⟫ * 1)) • u) +
          β⁻¹ • (α * (⟪u, v⟫ - ⟪u, v⟫ * 1) + β * (⟪u, v⟫ * 1)) • u
        = (α⁻¹ * α) • (v - ⟪u, v⟫ • u) + (β⁻¹ * β) • ⟪u, v⟫ • u := by module
      _ = v := by rw [h1, h2]; module
  · dsimp [fwd, bwd]
    rw [inner_add_right, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_smul_right, inner_smul_right, huu]
    have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
    have h2 : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ_pos.ne'
    calc α • (α⁻¹ • (v - ⟪u, v⟫ • u) + β⁻¹ • ⟪u, v⟫ • u -
            (α⁻¹ * (⟪u, v⟫ - ⟪u, v⟫ * 1) + β⁻¹ * (⟪u, v⟫ * 1)) • u) +
          β • (α⁻¹ * (⟪u, v⟫ - ⟪u, v⟫ * 1) + β⁻¹ * (⟪u, v⟫ * 1)) • u
        = (α * α⁻¹) • (v - ⟪u, v⟫ • u) + (β * β⁻¹) • ⟪u, v⟫ • u := by module
      _ = v := by rw [h1, h2]; module

/-- Forward evaluation of `lownerJohnHalfBallEquiv`. -/
@[simp]
theorem lownerJohnHalfBallEquiv_apply {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    lownerJohnHalfBallEquiv hn hu v =
      √((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) • (v - ⟪u, v⟫ • u) +
        ((n : ℝ) / ((n : ℝ) + 1)) • ⟪u, v⟫ • u := by rfl

/-- Inverse evaluation of `(lownerJohnHalfBallEquiv hn hu).symm`. -/
@[simp]
theorem lownerJohnHalfBallEquiv_symm_apply {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin n)) :
    (lownerJohnHalfBallEquiv hn hu).symm v =
      (√((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)))⁻¹ • (v - ⟪u, v⟫ • u) +
        ((n : ℝ) / ((n : ℝ) + 1))⁻¹ • ⟪u, v⟫ • u := by rfl

/-- Enclosure of the unit half-ball $\{z \in \overline{B}(0, 1) : \langle u, z \rangle \le 0\}$
inside the Löwner–John ellipsoid centered at $-(n + 1)^{-1} u$. -/
theorem lownerJohnHalfBallEquiv_encloses {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ 1) (hcut : ⟪u, z⟫ ≤ 0) :
    ∃ z' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      z = -(((n : ℝ) + 1)⁻¹ • u) + lownerJohnHalfBallEquiv hn hu z' := by
  let M := lownerJohnHalfBallEquiv hn hu
  let w : EuclideanSpace ℝ (Fin n) := -(((n : ℝ) + 1)⁻¹ • u)
  let z' := M.symm (z - w)
  refine ⟨z', ?_, by dsimp only [z', M]; rw [LinearEquiv.apply_symm_apply]; dsimp only [w]; abel⟩
  rw [mem_closedBall_zero_iff]
  let α : ℝ := √((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))
  let β : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_sq : α ^ 2 = (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) :=
    Real.sq_sqrt (div_nonneg (by positivity) (by nlinarith))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (by positivity) (by nlinarith))
  have hβ_pos : 0 < β := div_pos (by positivity) (by positivity)
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  set t : ℝ := ⟪u, z⟫
  have ht_ge : -1 ≤ t := by
    have habs : |t| ≤ 1 := by
      calc |⟪u, z⟫| ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
        _ ≤ 1 * 1 := by rw [hu]; linarith [norm_nonneg z]
        _ = 1 := one_mul 1
    exact (abs_le.mp habs).1
  let p : EuclideanSpace ℝ (Fin n) := z - t • u
  have hp_orth : ⟪u, p⟫ = 0 := by
    dsimp [p]; rw [inner_sub_right, inner_smul_right, huu, mul_one]; ring
  have hp_sq : ‖p‖ ^ 2 ≤ 1 - t ^ 2 := by
    have hnorm : ‖p‖ ^ 2 = ‖z‖ ^ 2 - t ^ 2 := by
      dsimp [p]
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm u z, norm_smul,
        Real.norm_eq_abs, hu, mul_one, sq_abs]
      ring
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    linarith
  have hz'_eq : z' = α⁻¹ • p + (β⁻¹ * (t + ((n : ℝ) + 1)⁻¹)) • u := by
    have hzw : z - w = p + (t + ((n : ℝ) + 1)⁻¹) • u := by
      dsimp [p, w]; module
    change α⁻¹ • ((z - w) - ⟪u, z - w⟫ • u) + β⁻¹ • ⟪u, z - w⟫ • u = _
    rw [hzw, inner_add_right, hp_orth, inner_smul_right, huu, zero_add, mul_one]
    module
  have hz'_sq : ‖z'‖ ^ 2 = (α⁻¹) ^ 2 * ‖p‖ ^ 2 + (β⁻¹ * (t + ((n : ℝ) + 1)⁻¹)) ^ 2 := by
    rw [hz'_eq, norm_add_sq_real, inner_smul_right, real_inner_smul_left,
      real_inner_comm u p, hp_orth, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, hu, mul_one, mul_pow, sq_abs, sq_abs]
    ring
  have hinv_α : (α⁻¹) ^ 2 = ((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2 := by
    rw [inv_pow, hα_sq, inv_div]
  have hinv_β : β⁻¹ * (t + ((n : ℝ) + 1)⁻¹) = (((n : ℝ) + 1) * t + 1) / (n : ℝ) := by
    dsimp [β]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn0, hn1]
  have hsq_le1 : ‖z'‖ ^ 2 ≤ 1 := by
    rw [hz'_sq, hinv_α, hinv_β]
    have h1 : (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * ‖p‖ ^ 2 ≤
        (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * (1 - t ^ 2) :=
      mul_le_mul_of_nonneg_left hp_sq (div_nonneg (by nlinarith) (by positivity))
    have h2 : (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) * (1 - t ^ 2) +
        ((((n : ℝ) + 1) * t + 1) / (n : ℝ)) ^ 2 =
        1 + 2 * ((n : ℝ) + 1) * t * (t + 1) / (n : ℝ) ^ 2 := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn0]; ring
    have ht_prod : t * (t + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcut (by linarith)
    have hneg_term : 2 * ((n : ℝ) + 1) * t * (t + 1) / (n : ℝ) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    linarith
  nlinarith [norm_nonneg z']

/-- **Löwner–John Determinant Contraction**:
$0 < \det M_u \le \exp\bigl(-\frac{1}{2(n + 1)}\bigr)$ for $n \ge 2$ and $\|u\|_2 = 1$. -/
theorem det_lownerJohnHalfBallEquiv_le {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    0 < LinearMap.det (lownerJohnHalfBallEquiv hn hu).toLinearMap ∧
      LinearMap.det (lownerJohnHalfBallEquiv hn hu).toLinearMap ≤
        Real.exp (-1 / (2 * ((n : ℝ) + 1))) := by
  let M := (lownerJohnHalfBallEquiv hn hu).toLinearMap
  let α : ℝ := √((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))
  let β : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (by positivity) (by nlinarith))
  have hβ_pos : 0 < β := div_pos (by positivity) (by positivity)
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ℝ ∙ u
  let eSplit : (L × Lᗮ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun pq ↦ (pq.1 : _) + (pq.2 : _)
      map_add' := fun _ _ ↦ by simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by simp [smul_add]
      invFun := fun x ↦ (L.orthogonalProjectionOnto x, Lᗮ.orthogonalProjectionOnto x)
      left_inv := fun pq ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change L.starProjection ((pq.1 : EuclideanSpace ℝ (Fin n)) + (pq.2 : _)) = pq.1.1
          rw [map_add, L.starProjection_mem_subspace_eq_self pq.1]
          have h0 : L.starProjection (pq.2 : EuclideanSpace ℝ (Fin n)) = 0 :=
            L.starProjection_apply_eq_zero_iff.mpr (by simp)
          rw [h0, add_zero]
        · change Lᗮ.starProjection ((pq.1 : EuclideanSpace ℝ (Fin n)) + (pq.2 : _)) = pq.2.1
          rw [map_add, Lᗮ.starProjection_mem_subspace_eq_self pq.2]
          have h0 : Lᗮ.starProjection (pq.1 : EuclideanSpace ℝ (Fin n)) = 0 :=
            Lᗮ.starProjection_apply_eq_zero_iff.mpr (Submodule.le_orthogonal_orthogonal L pq.1.2)
          rw [h0, zero_add]
      right_inv := fun x ↦ L.starProjection_add_starProjection_orthogonal x }
  let Pdiag := LinearMap.prodMap (β • (LinearMap.id : L →ₗ[ℝ] L))
    (α • (LinearMap.id : Lᗮ →ₗ[ℝ] Lᗮ))
  have hMe : ∀ pq : L × Lᗮ, M (eSplit pq) = eSplit (Pdiag pq) := fun pq ↦ by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp pq.1.2
    have hq_orth : ⟪u, pq.2.1⟫ = 0 :=
      inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal' L pq.2.1).mp pq.2.2 u (Submodule.mem_span_singleton_self u))
    have hMp : M pq.1.1 = β • pq.1.1 := by
      change α • (pq.1.1 - ⟪u, pq.1.1⟫ • u) + β • ⟪u, pq.1.1⟫ • u = _
      rw [← hs, inner_smul_right, huu, mul_one, sub_self, smul_zero, zero_add, smul_comm]
    have hMq : M pq.2.1 = α • pq.2.1 := by
      change α • (pq.2.1 - ⟪u, pq.2.1⟫ • u) + β • ⟪u, pq.2.1⟫ • u = _
      rw [hq_orth, zero_smul, sub_zero, smul_zero, add_zero]
    change M (pq.1.1 + pq.2.1) = β • pq.1.1 + α • pq.2.1
    rw [map_add, hMp, hMq]
  have hconj : (eSplit.symm : _ →ₗ[ℝ] _) ∘ₗ M ∘ₗ (eSplit.symm.symm : _ →ₗ[ℝ] _) = Pdiag := by
    refine LinearMap.ext fun pq ↦ ?_
    change eSplit.symm (M (eSplit pq)) = Pdiag pq
    rw [hMe pq, eSplit.symm_apply_apply]
  have hdim_L : Module.finrank ℝ L = 1 := finrank_span_singleton hu_ne
  have hdim_perp : Module.finrank ℝ Lᗮ = n - 1 := by
    have hsum := L.finrank_add_finrank_orthogonal
    rw [hdim_L, finrank_euclideanSpace_fin] at hsum
    omega
  have hdet_eq : LinearMap.det M = β * α ^ (n - 1) := by
    rw [← LinearMap.det_conj M eSplit.symm, hconj, LinearMap.det_prodMap,
      LinearMap.det_smul, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
      mul_one, mul_one, hdim_L, hdim_perp, pow_one]
  rw [hdet_eq]
  refine ⟨mul_pos hβ_pos (pow_pos hα_pos _), ?_⟩
  have hβ_le : β ≤ Real.exp (-1 / ((n : ℝ) + 1)) := by
    have hb_eq : β = -1 / ((n : ℝ) + 1) + 1 := by
      dsimp [β]; have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]; ring
    rw [hb_eq]
    exact Real.add_one_le_exp _
  have hα_le : α ^ (n - 1) ≤ Real.exp (1 / (2 * ((n : ℝ) + 1))) := by
    have hα2 : α ^ 2 ≤ Real.exp (1 / ((n : ℝ) ^ 2 - 1)) := by
      have hsq : α ^ 2 = 1 / ((n : ℝ) ^ 2 - 1) + 1 := by
        dsimp [α]
        rw [Real.sq_sqrt (div_nonneg (by positivity) (by nlinarith))]
        have hne : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hne]; ring
      rw [hsq]
      exact Real.add_one_le_exp _
    have hα1 : α ≤ Real.exp (1 / (2 * ((n : ℝ) ^ 2 - 1))) := by
      have he : Real.exp (1 / ((n : ℝ) ^ 2 - 1)) =
          Real.exp (1 / (2 * ((n : ℝ) ^ 2 - 1))) ^ 2 := by
        rw [pow_two (Real.exp _), ← Real.exp_add]
        congr 1
        have hne : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [hne]; ring
      rw [he] at hα2
      nlinarith [Real.exp_pos (1 / (2 * ((n : ℝ) ^ 2 - 1)))]
    have hpow_le : α ^ (n - 1) ≤ Real.exp (((n - 1 : ℕ) : ℝ) * (1 / (2 * ((n : ℝ) ^ 2 - 1)))) :=
      (pow_le_pow_left₀ hα_pos.le hα1 (n - 1)).trans_eq (Real.exp_nat_mul _ (n - 1)).symm
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hfrac : ((n : ℝ) - 1) * (1 / (2 * ((n : ℝ) ^ 2 - 1))) = 1 / (2 * ((n : ℝ) + 1)) := by
      have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h3 : (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) := by ring
      rw [h3]; field_simp [h1, h2]
    rwa [hcast, hfrac] at hpow_le
  calc β * α ^ (n - 1)
      ≤ Real.exp (-1 / ((n : ℝ) + 1)) * Real.exp (1 / (2 * ((n : ℝ) + 1))) :=
        mul_le_mul hβ_le hα_le (pow_nonneg hα_pos.le _) (Real.exp_pos _).le
    _ = Real.exp (-1 / (2 * ((n : ℝ) + 1))) := by
        rw [← Real.exp_add]
        congr 1
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]; ring

end Ellipsoid

end ProbabilityTheory

end
