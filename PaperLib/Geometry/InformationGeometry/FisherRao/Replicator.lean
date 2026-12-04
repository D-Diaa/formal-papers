module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Geometry.InformationGeometry.FisherRao.Simplex
public import PaperLib.Geometry.InformationGeometry.FisherRao.SimplexMetric

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Optimization.VariationalAnalysis.AnalyticKL

/-!
# Replicator Dynamics, Potential Ascent, and Asymptotic Convergence

Continuous-time replicator dynamics on `PaperLib.InformationGeometry.OpenSimplex` and
`PaperLib.InformationGeometry.ClosedSimplex` in `PaperLib.InformationGeometry`.

## Main definitions

- `IsReplicatorSol`: interior replicator trajectory on an arbitrary time set `s : Set ℝ` using
  `HasDerivWithinAt`.
- `IsClosedSimplexNash`: Nash equilibrium predicate on `ClosedSimplex c`.
- `sphereSimplexLift`: rational radial lift `y ↦ (y_j^2 / ∑_k y_k^2)_j` from `ℝ^c \ {0}` onto
  `ClosedSimplex c`.

## Main results

- `isReplicatorSol_simplexExp_iff`, `isReplicatorSol_iff_simplexLog`,
  `exists_unique_replicatorSol_of_lipschitz`, `exists_unique_replicatorSol_of_lipschitzOn`:
  exponential tangent-space lifting and global well-posedness for Lipschitz payoff fields.
- `hasDerivWithinAt_potential_along_replicator`, `monotoneOn_potential_along_replicator`:
  Fisher–Rao Lyapunov potential ascent along gradient replicator trajectories.
- `closedReplicatorOp_eq_zero_iff_support`, `isClosedSimplexNash_iff_inner_le`,
  `IsClosedSimplexNash.closedReplicatorOp_eq_zero`,
  `IsClosedSimplexNash.of_openSimplex_closedReplicatorOp_eq_zero`,
  `hasDerivWithinAt_log_div_along_replicator`, `tendsto_replicator_mem_nash`:
  restricted/Nash equilibrium characterizations and Bomze's logarithmic ratio criterion.
- `replicatorSol_omega_limit_isRestrictedEquilibrium`, `tendsto_replicator_of_finite_equilibria`,
  `tendsto_replicator_of_analytic`: $\omega$-limit invariance and asymptotic point convergence
  under finite-equilibria and real-analyticity hypotheses.

## References

- S. Amari and H. Nagaoka, *Methods of Information Geometry*, AMS, 2007 (`10.1090/mmono/191`).
- S. Amari, *Information Geometry and Its Applications*, Springer, 2016
  (`10.1007/978-4-431-55978-8`).
- N. Ay, J. Jost, H. V. Lê, and L. J. Schwachhöfer, *Information Geometry*, Springer, 2017
  (`10.1007/978-3-319-56478-4`).
- P. D. Taylor and L. B. Jonker, *Evolutionary stable strategies and game dynamics*, Mathematical
  Biosciences, 1978 (`10.1016/0025-5564(78)90077-9`).
- P.-A. Absil, R. Mahony, and B. Andrews, *Convergence of the Iterates of Descent Methods for
  Analytic Cost Functions*, SIAM Journal on Optimization, 2005 (`10.1137/040605266`).
-/

public section

open Bundle ContinuousLinearMap Filter Manifold Metric Set Topology
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace PaperLib.InformationGeometry

section ReplicatorODE

/-- A curve `p : ℝ → OpenSimplex c` is a replicator trajectory for `F` on `s : Set ℝ` if
`d/dt p(t) = replicatorOp (p t) (F (p t))` within `s` at every `t ∈ s`. -/
@[expose] def IsReplicatorSol {c : ℕ} (F : OpenSimplex c → EuclideanSpace ℝ (Fin c))
    (p : ℝ → OpenSimplex c) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (p τ).val) (replicatorOp (p t) (F (p t))).1 s t

theorem isReplicatorSol_def {c : ℕ}
    (F : OpenSimplex c → EuclideanSpace ℝ (Fin c)) (p : ℝ → OpenSimplex c) (s : Set ℝ) :
    IsReplicatorSol F p s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (p τ).val) (replicatorOp (p t) (F (p t))).1 s t :=
  Iff.rfl

theorem isReplicatorSol_univ_iff {c : ℕ}
    {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)} {p : ℝ → OpenSimplex c} :
    IsReplicatorSol F p Set.univ ↔
      ∀ t : ℝ, HasDerivAt (fun τ ↦ (p τ).val) (replicatorOp (p t) (F (p t))).1 t := by
  simp [IsReplicatorSol, hasDerivWithinAt_univ]

theorem IsReplicatorSol.mono {c : ℕ} {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)}
    {p : ℝ → OpenSimplex c} {s₁ s₂ : Set ℝ} (hp : IsReplicatorSol F p s₂) (hsub : s₁ ⊆ s₂) :
    IsReplicatorSol F p s₁ := fun t ht ↦ (hp t (hsub ht)).mono hsub

theorem isReplicatorSol_mono {c : ℕ} {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)}
    {p : ℝ → OpenSimplex c} {s₁ s₂ : Set ℝ} (hsub : s₁ ⊆ s₂) (hp : IsReplicatorSol F p s₂) :
    IsReplicatorSol F p s₁ := hp.mono hsub

private lemma hasDerivWithinAt_euclidean_iff {c : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin c)}
    {u : EuclideanSpace ℝ (Fin c)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt f u s t ↔ ∀ j : Fin c, HasDerivWithinAt (fun τ ↦ f τ j) (u j) s t := by
  refine ⟨fun h j ↦ (coordProj c j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hpi : HasDerivWithinAt (fun τ j ↦ f τ j) (fun j ↦ u j) s t :=
    (hasFDerivWithinAt_pi.2 fun j ↦ (h j).hasFDerivWithinAt).hasDerivWithinAt.congr_deriv
      (by ext j; simp)
  exact (toEuclideanEquiv c).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi

theorem hasDerivWithinAt_openSimplex_val_iff {c : ℕ} {p : ℝ → OpenSimplex c}
    {u : EuclideanSpace ℝ (Fin c)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ ↦ (p τ).val) u s t ↔
      ∀ j : Fin c, HasDerivWithinAt (fun τ ↦ p τ j) (u j) s t :=
  hasDerivWithinAt_euclidean_iff

theorem hasDerivAt_openSimplex_val_iff {c : ℕ} {p : ℝ → OpenSimplex c}
    {u : EuclideanSpace ℝ (Fin c)} {t : ℝ} : HasDerivAt (fun τ ↦ (p τ).val) u t ↔
      ∀ j : Fin c, HasDerivAt (fun τ ↦ p τ j) (u j) t := by
  simpa only [← hasDerivWithinAt_univ] using
    (hasDerivWithinAt_openSimplex_val_iff (p := p) (u := u) (s := Set.univ) (t := t))

theorem isReplicatorSol_iff_coord {c : ℕ} {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)}
    {p : ℝ → OpenSimplex c} {s : Set ℝ} :
    IsReplicatorSol F p s ↔ ∀ t ∈ s, ∀ j : Fin c, HasDerivWithinAt (fun τ ↦ p τ j)
      (p t j * (F (p t) j - ∑ k : Fin c, p t k * F (p t) k)) s t := by
  refine forall₂_congr fun t _ ↦ ?_; rw [hasDerivWithinAt_openSimplex_val_iff]
  simp_rw [replicatorOp_apply]

theorem IsReplicatorSol.continuousOn_val {c : ℕ}
    {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)} {p : ℝ → OpenSimplex c} {s : Set ℝ}
    (hp : IsReplicatorSol F p s) : ContinuousOn (fun τ ↦ (p τ).val) s :=
  fun t ht ↦ (hp t ht).continuousWithinAt

theorem IsReplicatorSol.continuousOn {c : ℕ} {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)}
    {p : ℝ → OpenSimplex c} {s : Set ℝ} (hp : IsReplicatorSol F p s) : ContinuousOn p s :=
  (OpenSimplex.isInducing_val c).continuousOn_iff.2 hp.continuousOn_val

private lemma hasDerivWithinAt_coe_simplexExp_curve {c : ℕ} (p₀ : OpenSimplex c)
    {v : ℝ → TangentSimplex c} {w : EuclideanSpace ℝ (Fin c)} {s : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt (fun τ ↦ (v τ).1) w s t) :
    HasDerivWithinAt (fun τ ↦ (simplexExp p₀ (v τ).1).val)
      (replicatorOp (simplexExp p₀ (v t).1) w).1 s t := by
  rw [hasDerivWithinAt_openSimplex_val_iff]; intro j
  have hvj := hasDerivWithinAt_euclidean_iff.1 hv
  have hnum : ∀ k : Fin c, HasDerivWithinAt (fun τ ↦ p₀ k * Real.exp ((v τ).1 k))
      (p₀ k * (Real.exp ((v t).1 k) * w k)) s t := fun k ↦ (hvj k).exp.const_mul (p₀ k)
  have hden : HasDerivWithinAt (fun τ ↦ ∑ k : Fin c, p₀ k * Real.exp ((v τ).1 k))
      (∑ k : Fin c, p₀ k * (Real.exp ((v t).1 k) * w k)) s t :=
    HasDerivWithinAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hnum k
  set S : ℝ := ∑ k : Fin c, p₀ k * Real.exp ((v t).1 k)
  have hS_ne : S ≠ 0 := (sum_mul_exp_pos p₀ (v t).1).ne'
  refine ((hnum j).div hden hS_ne).congr_deriv ?_; rw [replicatorOp_apply]
  simp only [simplexExp_apply]
  have hsum_w : (∑ k : Fin c, p₀ k * Real.exp ((v t).1 k) / S * w k) =
      (∑ k : Fin c, p₀ k * (Real.exp ((v t).1 k) * w k)) / S := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  change (p₀ j * (Real.exp ((v t).1 j) * w j) * S -
      p₀ j * Real.exp ((v t).1 j) * ∑ k : Fin c, p₀ k * (Real.exp ((v t).1 k) * w k)) / S ^ 2 =
    p₀ j * Real.exp ((v t).1 j) / S * (w j - ∑ k : Fin c, p₀ k * Real.exp ((v t).1 k) / S * w k)
  rw [hsum_w]; field_simp [hS_ne]

private lemma hasDerivWithinAt_tangent_of_coe_simplexExp_curve {c : ℕ} [NeZero c]
    (p₀ : OpenSimplex c) {v : ℝ → TangentSimplex c} {u : EuclideanSpace ℝ (Fin c)}
    {s : Set ℝ} {t : ℝ}
    (hp : HasDerivWithinAt (fun τ ↦ (simplexExp p₀ (v τ).1).val) u s t) :
    HasDerivWithinAt (fun τ ↦ (v τ).1)
      (tangentSimplexProj c (WithLp.toLp 2 fun j ↦ u j / simplexExp p₀ (v t).1 j)).1 s t := by
  set p : OpenSimplex c := simplexExp p₀ (v t).1
  have hcoord := hasDerivWithinAt_openSimplex_val_iff.1 hp
  have hlog : ∀ j : Fin c,
      HasDerivWithinAt (fun τ ↦ Real.log (simplexExp p₀ (v τ).1 j / p₀ j)) (u j / p j) s t :=
    fun j ↦ by
      refine ((hcoord j).div_const (p₀ j) |>.log
        (div_pos ((simplexExp p₀ (v t).1).pos j) (p₀.pos j)).ne').congr_deriv ?_
      have hpj : p j ≠ 0 := p.ne_zero j; have hp0j : p₀ j ≠ 0 := (p₀.pos j).ne'
      dsimp [p]; field_simp
  have hpi : HasDerivWithinAt
      (fun τ ↦ WithLp.toLp 2 fun j ↦ Real.log (simplexExp p₀ (v τ).1 j / p₀ j))
      (WithLp.toLp 2 fun j ↦ u j / p j) s t := hasDerivWithinAt_euclidean_iff.2 hlog
  have hcomp := (TangentSimplex c).subtypeL.hasFDerivAt.comp_hasDerivWithinAt t
    ((tangentSimplexProj c).hasFDerivAt.comp_hasDerivWithinAt t hpi)
  have hev : (⇑(TangentSimplex c).subtypeL ∘ (⇑(tangentSimplexProj c) ∘
        fun τ ↦ WithLp.toLp 2 fun j ↦ Real.log (simplexExp p₀ (v τ).1 j / p₀ j))) =
      fun τ ↦ (v τ).1 := funext fun τ ↦ by
    have h := congrArg Subtype.val (simplexLog_simplexExp p₀ (v τ))
    rw [Function.comp_apply, Function.comp_apply, Submodule.coe_subtypeL]; exact h
  rw [hev] at hcomp; exact hcomp

/-- Equivalence between interior replicator trajectories `p(t) = simplexExp p₀ (v t).1` and
tangent-space ODE trajectories `v'(t) = tangentSimplexProj c (F (simplexExp p₀ (v t).1))`. -/
theorem isReplicatorSol_simplexExp_iff {c : ℕ} [NeZero c] (p₀ : OpenSimplex c)
    (F : OpenSimplex c → EuclideanSpace ℝ (Fin c)) (v : ℝ → TangentSimplex c) (s : Set ℝ) :
    IsReplicatorSol F (fun t ↦ simplexExp p₀ (v t).1) s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (v τ).1)
        (tangentSimplexProj c (F (simplexExp p₀ (v t).1))).1 s t := by
  refine ⟨fun hp t ht ↦ ?_, fun hv t ht ↦ ?_⟩
  · set p : OpenSimplex c := simplexExp p₀ (v t).1
    refine (hasDerivWithinAt_tangent_of_coe_simplexExp_curve p₀ (hp t ht)).congr_deriv ?_
    ext j; simp only [tangentSimplexProj_apply, replicatorOp_apply]
    set μ : ℝ := ∑ k : Fin c, p k * F p k
    have hdiv : ∀ k : Fin c, p k * (F p k - μ) / p k = F p k - μ :=
      fun k ↦ by field_simp [p.ne_zero k]
    change (WithLp.toLp 2 fun k ↦ p k * (F p k - μ) / p k) j -
        (∑ k : Fin c, (WithLp.toLp 2 fun m ↦ p m * (F p m - μ) / p m) k) * (c : ℝ)⁻¹ =
      F p j - (∑ k : Fin c, F p k) * (c : ℝ)⁻¹
    simp only [hdiv, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (NeZero.ne c)]; ring
  · simpa only [replicatorOp_tangentSimplexProj] using
      hasDerivWithinAt_coe_simplexExp_curve p₀ (hv t ht)

/-- Equivalence between replicator trajectories `p` and their `simplexLog p₀` lifts. -/
theorem isReplicatorSol_iff_simplexLog {c : ℕ} [NeZero c] (p₀ : OpenSimplex c)
    (F : OpenSimplex c → EuclideanSpace ℝ (Fin c)) (p : ℝ → OpenSimplex c) (s : Set ℝ) :
    IsReplicatorSol F p s ↔
      ∀ t ∈ s, HasDerivWithinAt (fun τ ↦ (simplexLog p₀ (p τ)).1)
        (tangentSimplexProj c (F (p t))).1 s t := by
  have h := isReplicatorSol_simplexExp_iff p₀ F (fun t ↦ simplexLog p₀ (p t)) s
  have heq : (fun t ↦ simplexExp p₀ (simplexLog p₀ (p t)).1) = p :=
    funext fun t ↦ simplexExp_simplexLog p₀ (p t)
  rw [heq] at h; refine h.trans (forall₂_congr fun t _ ↦ ?_); rw [simplexExp_simplexLog]

section GlobalPicardLindelof

private lemma exists_local_integralCurve_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) (x₀ : E) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) ((K : ℝ) + 1)⁻¹,
      HasDerivWithinAt α (G (α t)) (Icc (0 : ℝ) ((K : ℝ) + 1)⁻¹) t := by
  let ε : ℝ := ((K : ℝ) + 1)⁻¹; have hε_pos : 0 < ε := inv_pos.2 (by positivity)
  let a : ℝ≥0 := ‖G x₀‖₊ + 1; let L : ℝ≥0 := (K + 1) * a
  have hb : ∀ x ∈ closedBall x₀ a, ‖G x‖ ≤ L := fun x hx ↦ by
    have hlip : ‖G x - G x₀‖ ≤ K * dist x x₀ := by simpa [dist_eq_norm] using hG.dist_le_mul x x₀
    have hdx : dist x x₀ ≤ a := Metric.mem_closedBall.1 hx; have hgx : ‖G x₀‖ ≤ a := by simp [a]
    calc ‖G x‖ ≤ ‖G x - G x₀‖ + ‖G x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ K * dist x x₀ + ‖G x₀‖ := add_le_add hlip le_rfl
      _ ≤ K * a + a := add_le_add (mul_le_mul_of_nonneg_left hdx K.2) hgx
      _ = L := by simp [L]; ring
  have hm : (L : ℝ) * max (ε - 0) ((0 : ℝ) - 0) ≤ (a : ℝ) - (0 : ℝ≥0) := by
    simp only [sub_zero, NNReal.coe_zero]; rw [max_eq_left hε_pos.le]; dsimp [L, ε]; field_simp; rfl
  exact (IsPicardLindelof.of_time_independent
    (t₀ := ⟨0, le_rfl, hε_pos.le⟩) hb hG.lipschitzOnWith
      hm).exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private noncomputable def localStepOfLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) (x : E) :
    ℝ → E := Classical.choose (exists_local_integralCurve_of_lipschitz hG x)

private lemma localStepOfLipschitz_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) (x : E) :
    localStepOfLipschitz hG x 0 = x :=
  (Classical.choose_spec (exists_local_integralCurve_of_lipschitz hG x)).1

private lemma localStepOfLipschitz_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) (x : E) :
    ∀ t ∈ Icc (0 : ℝ) ((K : ℝ) + 1)⁻¹, HasDerivWithinAt (localStepOfLipschitz hG x)
      (G (localStepOfLipschitz hG x t)) (Icc (0 : ℝ) ((K : ℝ) + 1)⁻¹) t :=
  (Classical.choose_spec (exists_local_integralCurve_of_lipschitz hG x)).2

private noncomputable def forwardCurveOfLipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G)
    (x₀ : E) : ℝ → E :=
  let ε : ℝ := ((K : ℝ) + 1)⁻¹
  let orb : ℕ → E := Nat.rec x₀ (fun _ prev ↦ localStepOfLipschitz hG prev ε)
  fun t ↦ localStepOfLipschitz hG (orb ⌊t / ε⌋₊) (t - ⌊t / ε⌋₊ * ε)

private lemma forwardCurveOfLipschitz_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) (x₀ : E) :
    forwardCurveOfLipschitz hG x₀ 0 = x₀ := by
  dsimp [forwardCurveOfLipschitz]; rw [zero_div, Nat.floor_zero]
  change localStepOfLipschitz hG x₀ (0 - ↑(0 : ℕ) * ((K : ℝ) + 1)⁻¹) = x₀
  rw [Nat.cast_zero, zero_mul, sub_zero, localStepOfLipschitz_zero]

private lemma forwardCurveOfLipschitz_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G)
    (x₀ : E) (n : ℕ) :
    let ε : ℝ := ((K : ℝ) + 1)⁻¹
    ∀ t ∈ Icc ((n : ℝ) * ε) (((n + 1 : ℕ) : ℝ) * ε),
      HasDerivWithinAt (forwardCurveOfLipschitz hG x₀)
        (G (forwardCurveOfLipschitz hG x₀ t)) (Icc ((n : ℝ) * ε) (((n + 1 : ℕ) : ℝ) * ε)) t := by
  intro ε t ht; let orb : ℕ → E := Nat.rec x₀ (fun _ prev ↦ localStepOfLipschitz hG prev ε)
  have hε_pos : 0 < ε := inv_pos.2 (by positivity)
  have heq : ∀ s ∈ Icc ((n : ℝ) * ε) (((n + 1 : ℕ) : ℝ) * ε),
      forwardCurveOfLipschitz hG x₀ s = localStepOfLipschitz hG (orb n) (s - n * ε) := by
    intro s hs; rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hdiv : ((n + 1 : ℕ) : ℝ) * ε / ε = ((n + 1 : ℕ) : ℝ) :=
        mul_div_cancel_right₀ _ hε_pos.ne'
      change localStepOfLipschitz hG (orb ⌊((n + 1 : ℕ) : ℝ) * ε / ε⌋₊)
          (((n + 1 : ℕ) : ℝ) * ε - ⌊((n + 1 : ℕ) : ℝ) * ε / ε⌋₊ * ε) =
        localStepOfLipschitz hG (orb n) (((n + 1 : ℕ) : ℝ) * ε - n * ε)
      rw [hdiv, Nat.floor_natCast, sub_self, localStepOfLipschitz_zero,
        show ((n + 1 : ℕ) : ℝ) * ε - (n : ℝ) * ε = ε from by push_cast; ring]
    · have hle_div : (n : ℝ) ≤ s / ε := (le_div_iff₀ hε_pos).2 hs.1
      have hfl : ⌊s / ε⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hle_div)).2
        ⟨hle_div, by simpa using (div_lt_iff₀ hε_pos).2 hlt⟩
      change localStepOfLipschitz hG (orb ⌊s / ε⌋₊) (s - ⌊s / ε⌋₊ * ε) =
        localStepOfLipschitz hG (orb n) (s - n * ε)
      rw [hfl]
  have hmem : t - (n : ℝ) * ε ∈ Icc 0 ε :=
    ⟨sub_nonneg.2 ht.1, by have h2 := ht.2; push_cast at h2; linarith⟩
  have hmaps : MapsTo (fun s : ℝ ↦ s - (n : ℝ) * ε)
      (Icc ((n : ℝ) * ε) (((n + 1 : ℕ) : ℝ) * ε)) (Icc 0 ε) := fun s hs ↦
    ⟨sub_nonneg.2 hs.1, by have hs2 := hs.2; push_cast at hs2; linarith⟩
  have h1 := (localStepOfLipschitz_deriv hG (orb n) (t - (n : ℝ) * ε)
    hmem).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivAt_id t).sub_const ((n : ℝ) * ε)).hasDerivWithinAt hmaps
  rw [heq t ht]
  exact (h1.congr_deriv (by simp) : HasDerivWithinAt
    (fun s ↦ localStepOfLipschitz hG (orb n) (s - (n : ℝ) * ε))
    (G (localStepOfLipschitz hG (orb n) (t - (n : ℝ) * ε)))
    (Icc ((n : ℝ) * ε) (((n + 1 : ℕ) : ℝ) * ε)) t).congr heq (heq t ht)

private lemma forwardCurveOfLipschitz_hasDerivAt_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G)
    (x₀ : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (forwardCurveOfLipschitz hG x₀) (G (forwardCurveOfLipschitz hG x₀ t)) t := by
  let ε : ℝ := ((K : ℝ) + 1)⁻¹; have hε_pos : 0 < ε := inv_pos.2 (by positivity)
  let n : ℕ := ⌊t / ε⌋₊
  have hn_le : (n : ℝ) * ε ≤ t := (le_div_iff₀ hε_pos).1 (Nat.floor_le (div_pos ht hε_pos).le)
  have ht_lt : t < ((n + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε_pos).1 (by
    simpa [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / ε))
  rcases eq_or_lt_of_le hn_le with hne | hlt
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
      rw [hn0, CharP.cast_eq_zero, zero_mul] at hne; linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have ht_eq : t = ((m + 1 : ℕ) : ℝ) * ε := by rw [← hne, hm_eq]
    have hIic : HasDerivWithinAt (forwardCurveOfLipschitz hG x₀)
        (G (forwardCurveOfLipschitz hG x₀ t)) (Iic t) t := by
      have hm_le : (m : ℝ) * ε ≤ t := by rw [ht_eq]; push_cast; linarith
      exact (forwardCurveOfLipschitz_hasDerivWithinAt_Icc hG x₀ m t
        ⟨hm_le, ht_eq.le⟩).mono_of_mem_nhdsWithin
        (by rw [ht_eq]; exact Icc_mem_nhdsLE (by push_cast; linarith))
    have hIci : HasDerivWithinAt (forwardCurveOfLipschitz hG x₀)
        (G (forwardCurveOfLipschitz hG x₀ t)) (Ici t) t := by
      have ht_lt' : t < ((m + 1 + 1 : ℕ) : ℝ) * ε := by simpa [hm_eq, Nat.add_assoc] using ht_lt
      exact (forwardCurveOfLipschitz_hasDerivWithinAt_Icc hG x₀ (m + 1) t
        ⟨ht_eq.symm.le, ht_lt'.le⟩).mono_of_mem_nhdsWithin
        (by rw [← ht_eq]; exact Icc_mem_nhdsGE ht_lt')
    simpa using hIic.union hIci
  · exact (forwardCurveOfLipschitz_hasDerivWithinAt_Icc hG x₀ n t ⟨hn_le, ht_lt.le⟩).hasDerivAt
      (Icc_mem_nhds hlt ht_lt)

/-- Global existence and uniqueness of integral curves for globally Lipschitz vector fields. -/
theorem exists_unique_integralCurve_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G)
    (x₀ : E) : ∃! γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (G (γ t)) t := by
  let fwd := forwardCurveOfLipschitz hG x₀; let bwd := forwardCurveOfLipschitz hG.neg x₀
  let γ : ℝ → E := fun t ↦ if 0 ≤ t then fwd t else bwd (-t)
  have hfwd0 : fwd 0 = x₀ := forwardCurveOfLipschitz_zero hG x₀
  have hbwd0 : bwd 0 = x₀ := forwardCurveOfLipschitz_zero hG.neg x₀
  have hγ_nonneg : ∀ t ≥ 0, γ t = fwd t := fun t ht ↦ ite_eq_left ht
  have hγ_nonpos : ∀ t ≤ 0, γ t = bwd (-t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [γ, hfwd0, hbwd0]
    · exact ite_eq_right (not_le.2 hlt)
  have hderiv : ∀ t : ℝ, HasDerivAt γ (G (γ t)) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h2 := (forwardCurveOfLipschitz_hasDerivAt_pos hG.neg x₀
        (neg_pos.2 ht)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_neg t)
      refine (h2.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht)
        fun τ (hτ : τ < 0) ↦ hγ_nonpos τ hτ.le)).congr_deriv ?_
      simp [hγ_nonpos t ht.le, bwd]
    · let ε₁ : ℝ := ((K : ℝ) + 1)⁻¹; have h01_lt : (0 : ℝ) < ε₁ := inv_pos.2 (by positivity)
      have hmem0 : (0 : ℝ) ∈
          Icc ((0 : ℕ) * ((K : ℝ) + 1)⁻¹) (((0 + 1 : ℕ) : ℝ) * ((K : ℝ) + 1)⁻¹) := by
        simp [ε₁, h01_lt.le]
      have hIci : HasDerivWithinAt γ (G (γ 0)) (Ici 0) 0 := by
        have h1 := forwardCurveOfLipschitz_hasDerivWithinAt_Icc hG x₀ 0 0 hmem0
        rw [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h1
        exact ((h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE h01_lt)).congr
          (fun τ (hτ : 0 ≤ τ) ↦ hγ_nonneg τ hτ) (hγ_nonneg 0 le_rfl)).congr_deriv
          (by rw [hγ_nonneg 0 le_rfl])
      have hIic : HasDerivWithinAt γ (G (γ 0)) (Iic 0) 0 := by
        have h1 := forwardCurveOfLipschitz_hasDerivWithinAt_Icc hG.neg x₀ 0 0 hmem0
        rw [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h1
        have hmaps : MapsTo (fun τ : ℝ ↦ -τ) (Icc (-ε₁) 0) (Icc 0 ε₁) :=
          fun τ hτ ↦ ⟨neg_nonneg.2 hτ.2, neg_le.1 hτ.1⟩
        have h1' : HasDerivWithinAt bwd ((-G) (bwd (-0))) (Icc 0 ε₁) (-0) := by simpa using h1
        have hcomp : HasDerivWithinAt (fun τ ↦ bwd (-τ)) (G (γ 0)) (Icc (-ε₁) 0) 0 :=
          (h1'.hasFDerivWithinAt.comp_hasDerivWithinAt 0
            (hasDerivAt_neg 0).hasDerivWithinAt hmaps).congr_deriv
            (by simp [hbwd0, hγ_nonneg 0 le_rfl, hfwd0])
        exact (hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (neg_lt_zero.2 h01_lt))).congr
          (fun τ (hτ : τ ≤ 0) ↦ hγ_nonpos τ hτ) (by simp [hbwd0, hγ_nonneg 0 le_rfl, hfwd0])
      simpa using hIic.union hIci
    · exact ((forwardCurveOfLipschitz_hasDerivAt_pos hG x₀ ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun τ (hτ : 0 < τ) ↦
          hγ_nonneg τ hτ.le)).congr_deriv (by rw [hγ_nonneg t ht.le])
  refine ⟨γ, ⟨hγ_nonneg 0 le_rfl |>.trans hfwd0, hderiv⟩, fun γ' ⟨h0', hd'⟩ ↦ ?_⟩
  exact ODE_solution_unique_univ (fun _ ↦ hG.lipschitzOnWith)
    (fun t ↦ ⟨hd' t, mem_univ _⟩) (fun t ↦ ⟨hderiv t, mem_univ _⟩)
    (h0'.trans (hγ_nonneg 0 le_rfl |>.trans hfwd0).symm)

end GlobalPicardLindelof

private lemma hasDerivAt_tangentSimplex_iff {c : ℕ} [NeZero c]
    {v : ℝ → TangentSimplex c} {w : TangentSimplex c} {t : ℝ} :
    HasDerivAt (fun τ ↦ (v τ).1) w.1 t ↔ HasDerivAt v w t := by
  refine ⟨fun h ↦ ?_, fun h ↦ (TangentSimplex c).subtypeL.hasFDerivAt.comp_hasDerivAt t h⟩
  simpa only [Function.comp_def, tangentSimplexProj_coe_tangent] using
    (tangentSimplexProj c).hasFDerivAt.comp_hasDerivAt t h

private lemma lipschitzWith_tangentSimplexProj (c : ℕ) [NeZero c] :
    LipschitzWith 1 (tangentSimplexProj c) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact norm_tangentSimplexProj_le c (u - v)

private lemma exists_unique_replicatorSol_of_tangentLipschitz {c : ℕ} [NeZero c]
    {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)}
    (hF : ∀ p₀ : OpenSimplex c, ∃ K : ℝ≥0, LipschitzWith K
      (fun v : TangentSimplex c ↦ tangentSimplexProj c (F (simplexExp p₀ v.1))))
    (p₀ : OpenSimplex c) : ∃! p : ℝ → OpenSimplex c, p 0 = p₀ ∧ IsReplicatorSol F p Set.univ := by
  have hcomp : CompleteSpace (TangentSimplex c) :=
    FiniteDimensional.completeSpace ℝ (TangentSimplex c)
  obtain ⟨K, hK⟩ := hF p₀; obtain ⟨v, ⟨hv0, hv_deriv⟩, hv_uniq⟩ :=
    exists_unique_integralCurve_of_lipschitz hK 0
  let p : ℝ → OpenSimplex c := fun t ↦ simplexExp p₀ (v t).1
  refine ⟨p, ⟨by simp [p, hv0], (isReplicatorSol_simplexExp_iff p₀ F v Set.univ).2
    (fun t _ ↦ (hasDerivAt_tangentSimplex_iff.2 (hv_deriv t)).hasDerivWithinAt)⟩,
    fun p' ⟨hp'0, hp'_sol⟩ ↦ ?_⟩
  let v' : ℝ → TangentSimplex c := fun t ↦ simplexLog p₀ (p' t)
  have hv'_eq : v' = v := hv_uniq v' ⟨by simp [v', hp'0], fun t ↦
    hasDerivAt_tangentSimplex_iff.1 (by
      simpa only [v', simplexExp_simplexLog, hasDerivWithinAt_univ] using
        (isReplicatorSol_iff_simplexLog p₀ F p' Set.univ).1 hp'_sol t (mem_univ t))⟩
  ext t j; have h1 := congrArg (fun f : ℝ → TangentSimplex c ↦ (simplexExp p₀ (f t).1) j) hv'_eq
  simpa only [v', p, simplexExp_simplexLog] using h1

/-- Global existence and uniqueness of replicator trajectories for Lipschitz payoff fields on
`OpenSimplex c`. -/
theorem exists_unique_replicatorSol_of_lipschitz {c : ℕ} [NeZero c] {K : ℝ≥0}
    {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)} (hF : LipschitzWith K F)
    (p₀ : OpenSimplex c) : ∃! p : ℝ → OpenSimplex c, p 0 = p₀ ∧ IsReplicatorSol F p Set.univ := by
  refine exists_unique_replicatorSol_of_tangentLipschitz (fun q₀ ↦ ⟨K, ?_⟩) p₀
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  calc dist (tangentSimplexProj c (F (simplexExp q₀ u.1))) (tangentSimplexProj c (F (simplexExp q₀
    v.1)))
      ≤ 1 * dist (F (simplexExp q₀ u.1)) (F (simplexExp q₀ v.1)) :=
        (lipschitzWith_tangentSimplexProj c).dist_le_mul _ _
    _ ≤ 1 * (K * dist (simplexExp q₀ u.1) (simplexExp q₀ v.1)) :=
        mul_le_mul_of_nonneg_left (hF.dist_le_mul _ _) zero_le_one
    _ ≤ 1 * (K * (1 * dist u.1 v.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((lipschitzWith_simplexExp c q₀).dist_le_mul u.1 v.1) K.2) zero_le_one
    _ = K * dist u v := by simp [Subtype.dist_eq]

/-- Global existence and uniqueness of replicator trajectories for ambient payoff fields that are
Lipschitz on `{q.val | q : OpenSimplex c}`. -/
theorem exists_unique_replicatorSol_of_lipschitzOn {c : ℕ} [NeZero c] {K : ℝ≥0}
    {F : EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin c)}
    (hF : LipschitzOnWith K F {q.val | q : OpenSimplex c}) (p₀ : OpenSimplex c) :
    ∃! p : ℝ → OpenSimplex c, p 0 = p₀ ∧ IsReplicatorSol (fun q ↦ F q.val) p Set.univ := by
  refine exists_unique_replicatorSol_of_tangentLipschitz (fun q₀ ↦ ⟨K, ?_⟩) p₀
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  calc dist (tangentSimplexProj c (F (simplexExp q₀ u.1).val))
        (tangentSimplexProj c (F (simplexExp q₀ v.1).val))
      ≤ 1 * dist (F (simplexExp q₀ u.1).val) (F (simplexExp q₀ v.1).val) :=
        (lipschitzWith_tangentSimplexProj c).dist_le_mul _ _
    _ ≤ 1 * (K * dist (simplexExp q₀ u.1).val (simplexExp q₀ v.1).val) :=
        mul_le_mul_of_nonneg_left
          (hF.dist_le_mul _ ⟨simplexExp q₀ u.1, rfl⟩ _ ⟨simplexExp q₀ v.1, rfl⟩) zero_le_one
    _ ≤ 1 * (K * (1 * dist u.1 v.1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((lipschitzWith_coe_simplexExp q₀).dist_le_mul u.1 v.1) K.2) zero_le_one
    _ = K * dist u v := by simp [Subtype.dist_eq]

end ReplicatorODE

section LyapunovAndBomze

/-- Along a replicator trajectory for a gradient field `F = ∇J`, the potential `J(p(t))` increases
at rate equal to the squared Fisher–Rao norm of the replicator velocity. -/
theorem hasDerivWithinAt_potential_along_replicator {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {F : EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin c)}
    (hJ : ∀ q : OpenSimplex c, HasFDerivAt J (innerSL ℝ (F q.val)) q.val)
    {p : ℝ → OpenSimplex c} {s : Set ℝ}
    (hp : IsReplicatorSol (fun q ↦ F q.val) p s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ J (p τ).val)
      (@norm (TangentSpace 𝓘(ℝ, TangentSimplex c) (p t)) _
        (replicatorOp (p t) (F (p t).val)) ^ 2) s t := by
  let u : TangentSpace 𝓘(ℝ, TangentSimplex c) (p t) := replicatorOp (p t) (F (p t).val)
  have hp' : HasDerivWithinAt (fun τ ↦ (p τ).val) (u : TangentSimplex c).1 s t := hp t ht
  refine ((hJ (p t)).comp_hasDerivWithinAt t hp').congr_deriv ?_
  have h1 : (innerSL ℝ (F (p t).val)) (u : TangentSimplex c).1 =
      inner ℝ (F (p t).val) (u : TangentSimplex c).1 :=
    InnerProductSpace.toDual_apply_apply (x := F (p t).val) (y := (u : TangentSimplex c).1)
  rw [h1]; change inner ℝ (F (p t).val) (u : TangentSimplex c).1 = ‖u‖ ^ 2
  rw [← inner_fisherRao_replicatorOp c (p t) (F (p t).val) u]; exact real_inner_self_eq_norm_sq u

/-- Along a replicator trajectory for `gradient J`, the potential `J(p(t))` increases at rate
equal to the squared Fisher–Rao Riemannian gradient norm `‖mgradient J (p t)‖ ^ 2`. -/
theorem hasDerivWithinAt_potential_along_replicator_mgradient {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ}
    (hJ : ∀ q : OpenSimplex c, DifferentiableAt ℝ J q.val)
    {p : ℝ → OpenSimplex c} {s : Set ℝ}
    (hp : IsReplicatorSol (fun q ↦ gradient J q.val) p s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ J (p τ).val)
      (‖TauCeti.Manifold.mgradient 𝓘(ℝ, TangentSimplex c)
        (fun q : OpenSimplex c ↦ J q.val) (p t)‖ ^ 2) s t := by
  rw [mgradient_eq_replicatorOp_gradient c (hJ (p t))]
  exact hasDerivWithinAt_potential_along_replicator (fun q ↦ (hJ q).hasGradientAt.hasFDerivAt)
    hp ht

/-- On any convex time set `s`, a potential `J` is monotone nondecreasing along any replicator
trajectory of its gradient field. -/
theorem monotoneOn_potential_along_replicator {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {F : EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin c)}
    (hJ : ∀ q : OpenSimplex c, HasFDerivAt J (innerSL ℝ (F q.val)) q.val)
    {p : ℝ → OpenSimplex c} {s : Set ℝ} (hs : Convex ℝ s)
    (hp : IsReplicatorSol (fun q ↦ F q.val) p s) : MonotoneOn (fun t ↦ J (p t).val) s :=
  monotoneOn_of_deriv_nonneg hs
    (fun t ht ↦ (hasDerivWithinAt_potential_along_replicator hJ hp ht).continuousWithinAt)
    (fun t ht ↦ ((hasDerivWithinAt_potential_along_replicator hJ hp
      (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.1 ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [((hasDerivWithinAt_potential_along_replicator hJ hp (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.1 ht)).deriv]
      exact sq_nonneg _)

/-- A state `p : ClosedSimplex c` is a Nash equilibrium for `F : ClosedSimplex c → ℝ^c` if every
active strategy `j` (`p j > 0`) achieves the maximal payoff `F p k ≤ F p j` for all `k`. -/
@[expose] def IsClosedSimplexNash {c : ℕ} (F : ClosedSimplex c → EuclideanSpace ℝ (Fin c))
    (p : ClosedSimplex c) : Prop :=
  ∀ j : Fin c, 0 < p j → ∀ k : Fin c, F p k ≤ F p j

theorem isClosedSimplexNash_def {c : ℕ}
    (F : ClosedSimplex c → EuclideanSpace ℝ (Fin c)) (p : ClosedSimplex c) :
    IsClosedSimplexNash F p ↔ ∀ j : Fin c, 0 < p j → ∀ k : Fin c, F p k ≤ F p j := Iff.rfl

/-- Support characterization of restricted equilibria: `closedReplicatorOp p x = 0` if and only if
every active coordinate `0 < p j` achieves the mean payoff `inner ℝ x p.val`. -/
theorem closedReplicatorOp_eq_zero_iff_support {c : ℕ}
    {p : ClosedSimplex c} {x : EuclideanSpace ℝ (Fin c)} :
    closedReplicatorOp p x = 0 ↔ ∀ j : Fin c, 0 < p j → x j = inner ℝ x p.val := by
  have hinner : inner ℝ x p.val = ∑ k : Fin c, p k * x k := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply, conj_trivial]; rfl
  rw [hinner]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun v : TangentSimplex c ↦ v.1 j) h
    rw [closedReplicatorOp_apply, Submodule.coe_zero, PiLp.zero_apply] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hj.ne')
  · ext j
    change (closedReplicatorOp p x).1 j = (0 : EuclideanSpace ℝ (Fin c)) j
    rw [closedReplicatorOp_apply, PiLp.zero_apply]
    rcases eq_or_lt_of_le (p.nonneg j) with hj0 | hjpos
    · rw [← hj0, zero_mul]
    · rw [h j hjpos, sub_self, mul_zero]

theorem isClosedSimplexNash_iff_inner_le {c : ℕ}
    {F : ClosedSimplex c → EuclideanSpace ℝ (Fin c)} {p : ClosedSimplex c} :
    IsClosedSimplexNash F p ↔ ∀ k : Fin c, F p k ≤ inner ℝ (F p) p.val := by
  have hinner : inner ℝ (F p) p.val = ∑ j : Fin c, p j * F p j := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial]; rfl
  rw [hinner]; refine ⟨fun hnash k ↦ ?_, fun hle j hj k ↦ ?_⟩
  · calc F p k = (∑ j : Fin c, p j) * F p k := by rw [ClosedSimplex.sum_eq_one, one_mul]
      _ = ∑ j : Fin c, p j * F p k := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin c, p j * F p j := Finset.sum_le_sum fun j _ ↦ by
          rcases eq_or_lt_of_le (p.nonneg j) with hj0 | hjpos
          · rw [← hj0, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hnash j hjpos k) hjpos.le
  · have hsum_zero : ∑ i : Fin c, p i * ((∑ m : Fin c, p m * F p m) - F p i) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ClosedSimplex.sum_eq_one,
        one_mul, sub_self]
    have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ p i * ((∑ m : Fin c, p m * F p m) - F p i) :=
      fun i _ ↦ mul_nonneg (p.nonneg i) (sub_nonneg.2 (hle i))
    have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum_zero j (Finset.mem_univ j)
    exact (hle k).trans_eq (sub_eq_zero.1 ((mul_eq_zero.1 hj_zero).resolve_left hj.ne'))

theorem IsClosedSimplexNash.closedReplicatorOp_eq_zero {c : ℕ}
    {F : ClosedSimplex c → EuclideanSpace ℝ (Fin c)} {p : ClosedSimplex c}
    (hp : IsClosedSimplexNash F p) : closedReplicatorOp p (F p) = 0 := by
  rw [closedReplicatorOp_eq_zero_iff_support]
  intro j hj
  have hinner : inner ℝ (F p) p.val = ∑ k : Fin c, p k * F p k := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply, conj_trivial]; rfl
  refine le_antisymm (isClosedSimplexNash_iff_inner_le.mp hp j) ?_
  rw [hinner]
  calc ∑ k : Fin c, p k * F p k
      ≤ ∑ k : Fin c, p k * F p j := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hp j hj k) (p.nonneg k)
    _ = F p j := by rw [← Finset.sum_mul, ClosedSimplex.sum_eq_one, one_mul]

/-- Every interior restricted equilibrium `ClosedSimplex.ofOpen p` is a Nash equilibrium. -/
theorem IsClosedSimplexNash.of_openSimplex_closedReplicatorOp_eq_zero {c : ℕ}
    {F : ClosedSimplex c → EuclideanSpace ℝ (Fin c)} {p : OpenSimplex c}
    (hp : closedReplicatorOp (ClosedSimplex.ofOpen p) (F (ClosedSimplex.ofOpen p)) = 0) :
    IsClosedSimplexNash F (ClosedSimplex.ofOpen p) := by
  rw [isClosedSimplexNash_iff_inner_le]
  intro k
  exact (closedReplicatorOp_eq_zero_iff_support.mp hp k (p.pos k)).le

/-- Bomze's logarithmic ratio derivative identity along interior replicator trajectories. -/
theorem hasDerivWithinAt_log_div_along_replicator {c : ℕ}
    {F : OpenSimplex c → EuclideanSpace ℝ (Fin c)} {p : ℝ → OpenSimplex c} {s : Set ℝ}
    (hp : IsReplicatorSol F p s) {t : ℝ} (ht : t ∈ s) (i j : Fin c) :
    HasDerivWithinAt (fun τ ↦ Real.log (p τ i) - Real.log (p τ j))
      (F (p t) i - F (p t) j) s t := by
  have hcoord := isReplicatorSol_iff_coord.1 hp t ht
  have hi : HasDerivWithinAt (fun τ ↦ Real.log (p τ i))
      (F (p t) i - ∑ k : Fin c, p t k * F (p t) k) s t := by
    convert (hcoord i).log (p t |>.ne_zero i) using 1; field_simp [p t |>.ne_zero i]
  have hj : HasDerivWithinAt (fun τ ↦ Real.log (p τ j))
      (F (p t) j - ∑ k : Fin c, p t k * F (p t) k) s t := by
    convert (hcoord j).log (p t |>.ne_zero j) using 1; field_simp [p t |>.ne_zero j]
  convert hi.sub hj using 1; ring

/-- **Bomze's criterion**: every limit point `p_star : ClosedSimplex c` as `t → ∞` of an interior
replicator trajectory for a continuous payoff field `Fbar` is a Nash equilibrium of `Fbar`. -/
theorem tendsto_replicator_mem_nash {c : ℕ}
    {Fbar : ClosedSimplex c → EuclideanSpace ℝ (Fin c)} (hF : Continuous Fbar)
    {p : ℝ → OpenSimplex c} (hp : IsReplicatorSol (fun q ↦ Fbar (ClosedSimplex.ofOpen q)) p (Ici 0))
    {p_star : ClosedSimplex c} (hlim : Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝
      p_star)) :
    IsClosedSimplexNash Fbar p_star := by
  intro j hj k; by_contra! hlt; have hlt' : Fbar p_star j < Fbar p_star k := hlt
  set δ : ℝ := (Fbar p_star k - Fbar p_star j) / 2; have hδ : 0 < δ := half_pos (sub_pos.2 hlt')
  have hdiff_lim :
      Tendsto (fun t ↦ Fbar (ClosedSimplex.ofOpen (p t)) k - Fbar (ClosedSimplex.ofOpen (p t)) j)
        atTop (𝓝 (Fbar p_star k - Fbar p_star j)) :=
    ((coordProj c k).continuous.comp hF |>.tendsto p_star |>.comp hlim).sub
      ((coordProj c j).continuous.comp hF |>.tendsto p_star |>.comp hlim)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1
    (hdiff_lim.eventually (Ici_mem_nhds (half_lt_self (sub_pos.2 hlt'))))
  set T : ℝ := max T₀ 0; have hT_nonneg : 0 ≤ T := le_max_right _ _
  let g : ℝ → ℝ := fun t ↦ Real.log (p t k) - Real.log (p t j)
  let g' : ℝ → ℝ := fun t ↦ Fbar (ClosedSimplex.ofOpen (p t)) k - Fbar (ClosedSimplex.ofOpen (p
    t)) j
  have hg_deriv : ∀ t ≥ T, HasDerivWithinAt g (g' t) (Ici 0) t :=
    fun t ht ↦ hasDerivWithinAt_log_div_along_replicator hp (hT_nonneg.trans ht) k j
  have hg_growth : ∀ t ≥ T, g T + δ * (t - T) ≤ g t := by
    intro t ht; rcases eq_or_lt_of_le ht with rfl | hTt
    · simp
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hTt
        (fun s hs ↦ (hg_deriv s hs.1).continuousWithinAt.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hT_nonneg)))
        (fun s hs ↦ (hg_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds (hT_nonneg.trans_lt hs.1)))
      have hδ_le : δ ≤ (g t - g T) / (t - T) := (hT₀ ξ ((le_max_left T₀ 0).trans
        hξ.1.le)).trans_eq hslope
      rw [le_div_iff₀ (sub_pos.2 hTt)] at hδ_le; linarith
  have hpj_lim : Tendsto (fun t ↦ Real.log (p t j)) atTop (𝓝 (Real.log (p_star j))) :=
    (Real.continuousAt_log hj.ne').tendsto.comp ((ClosedSimplex.continuous_apply c j).tendsto
      p_star |>.comp hlim)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (hpj_lim.eventually (Ici_mem_nhds (sub_one_lt (Real.log (p_star j)))))
  let t : ℝ := max (max T T₁) (T + (1 - Real.log (p_star j) - g T + 1) / δ)
  have htT : T ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have htT₁ : T₁ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hlog_k : Real.log (p t k) ≤ 0 := Real.log_nonpos (p t |>.nonneg k) (p t |>.le_one k)
  have hgt_upper : g t ≤ 1 - Real.log (p_star j) := by have hj_lb := hT₁ t htT₁; dsimp [g]; linarith
  have hgt_lower : 1 - Real.log (p_star j) < g t := by
    have h3 : (1 - Real.log (p_star j) - g T + 1) / δ ≤ t - T := by
      linarith [le_max_right (max T T₁) (T + (1 - Real.log (p_star j) - g T + 1) / δ)]
    rw [div_le_iff₀ hδ, mul_comm] at h3; linarith [hg_growth t htT]
  linarith

end LyapunovAndBomze

section FiniteEquilibriaConvergence

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {c : ℕ}
    (f : Fin c → α → ℝ) (hf : ∀ j, Continuous (f j)) :
    Continuous (fun a ↦ ∑ j : Fin c, f j a) := by
  have h : ∀ s : Finset (Fin c), Continuous (fun a ↦ ∑ j ∈ s, f j a) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ j ∈ insert a s, f j x) = fun x ↦ f a x + ∑ j ∈ s, f j x :=
        funext fun _ ↦ Finset.sum_insert ha
      rw [heq]; exact (hf a).add ih
  exact h Finset.univ

private lemma eventually_notMem_of_isCompact_disjoint_equilibria {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {F : EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin c)}
    {U : Set (EuclideanSpace ℝ (Fin c))} (hSU : {q.val | q : ClosedSimplex c} ⊆ U)
    (hJ : ∀ x ∈ U, HasFDerivAt J (innerSL ℝ (F x)) x)
    (hF_cont : ContinuousOn F {q.val | q : ClosedSimplex c})
    {p : ℝ → OpenSimplex c} (hp : IsReplicatorSol (fun q ↦ F q.val) p (Ici 0))
    {K : Set (ClosedSimplex c)} (hK : IsCompact K)
    (hdisj : ∀ q ∈ K, closedReplicatorOp q (F q.val) ≠ 0) :
    ∀ᶠ t in atTop, ClosedSimplex.ofOpen (p t) ∉ K := by
  by_contra hfreq; rw [not_eventually, Filter.frequently_atTop] at hfreq
  choose tseq htseq_ge htseq_not using hfreq
  have htseq_top : Tendsto (fun n : ℕ ↦ tseq n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ htseq_ge n) tendsto_natCast_atTop_atTop
  obtain ⟨q_star, hq_star_mem, φ, hφ_mono, hφ_lim⟩ :=
    hK.tendsto_subseq (fun n : ℕ ↦ not_not.1 (htseq_not n))
  let qcurve : ℝ → ClosedSimplex c := fun t ↦ ClosedSimplex.ofOpen (p t)
  let ψ : ClosedSimplex c → ℝ := fun q ↦
    ∑ j : Fin c, q j * (F q.val j - ∑ k : Fin c, q k * F q.val k) ^ 2
  have hF_comp : Continuous (fun q : ClosedSimplex c ↦ F q.val) :=
    hF_cont.comp_continuous (ClosedSimplex.continuous_val c) fun q ↦ ⟨q, rfl⟩
  have hF_coord : ∀ j : Fin c, Continuous (fun q : ClosedSimplex c ↦ F q.val j) :=
    fun j ↦ (coordProj c j).continuous.comp hF_comp
  have hψ_cont : Continuous ψ := continuous_sum_fin _ fun j ↦ (ClosedSimplex.continuous_apply c
    j).mul
    (((hF_coord j).sub (continuous_sum_fin _ fun k ↦
      (ClosedSimplex.continuous_apply c k).mul (hF_coord k))).pow 2)
  have hψ_pos : 0 < ψ q_star := by
    have hnonneg : ∀ j ∈ Finset.univ,
        0 ≤ q_star j * (F q_star.val j - ∑ k : Fin c, q_star k * F q_star.val k) ^ 2 :=
      fun j _ ↦ mul_nonneg (q_star.nonneg j) (sq_nonneg _)
    refine lt_of_le_of_ne (Finset.sum_nonneg hnonneg) (fun hzero ↦ hdisj q_star hq_star_mem ?_)
    ext j; change (closedReplicatorOp q_star (F q_star.val)).1 j = (0 : EuclideanSpace ℝ (Fin c)) j
    rw [closedReplicatorOp_apply, PiLp.zero_apply]
    rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hzero.symm
        j (Finset.mem_univ j)) with hqj | hsq
    · rw [hqj, zero_mul]
    · rw [sq_eq_zero_iff.1 hsq, mul_zero]
  set η : ℝ := ψ q_star / 2; have hη : 0 < η := half_pos hψ_pos
  obtain ⟨δ, hδ, hδ_ball⟩ : ∃ δ > 0, ∀ q' : ClosedSimplex c, ‖q'.val - q_star.val‖ < δ → η ≤ ψ q'
    := by
    have hmem : {q' : ClosedSimplex c | η ≤ ψ q'} ∈ 𝓝 q_star :=
      hψ_cont.continuousAt.eventually (Ici_mem_nhds (half_lt_self hψ_pos))
    rw [(ClosedSimplex.isInducing_val c).nhds_eq_comap, Filter.mem_comap] at hmem
    obtain ⟨U_v, hU_mem, hU_sub⟩ := hmem; obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU_mem
    exact ⟨δ, hδ, fun q' hqq' ↦ hU_sub (hball (by rwa [Metric.mem_ball, dist_eq_norm]))⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF_comp.continuousOn
  set M' : ℝ := max M 0; set τ : ℝ := δ / (2 * (M' + 1)); have hτ : 0 < τ := div_pos hδ (by
    positivity)
  have hJ_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun r ↦ J (p r).val) (ψ (qcurve t)) (Ici 0) t :=
    fun t ht ↦ by
    refine (hasDerivWithinAt_potential_along_replicator
      (fun q ↦ hJ q.val (hSU ⟨ClosedSimplex.ofOpen q, rfl⟩)) hp ht).congr_deriv ?_
    rw [norm_fisherRao_replicatorOp_sq]; dsimp [ψ, qcurve]
    have hterm : ∀ j : Fin c, p t j * (F (p t).val j - ∑ k : Fin c, p t k * F (p t).val k) ^ 2 =
        p t j * F (p t).val j ^ 2 - 2 * (∑ k : Fin c, p t k * F (p t).val k) * (p t j * F (p
          t).val j) +
          (∑ k : Fin c, p t k * F (p t).val k) ^ 2 * p t j := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      OpenSimplex.sum_eq_one]; ring
  have hJ_mono : MonotoneOn (fun r ↦ J (p r).val) (Ici 0) :=
    monotoneOn_potential_along_replicator (fun q ↦ hJ q.val (hSU ⟨ClosedSimplex.ofOpen q, rfl⟩))
      (convex_Ici 0) hp
  have hJ_on : ContinuousOn J {q.val | q : ClosedSimplex c} :=
    fun x hx ↦ (hJ x (hSU hx)).continuousAt.continuousWithinAt
  have hJ_comp : Continuous (fun q : ClosedSimplex c ↦ J q.val) :=
    hJ_on.comp_continuous (ClosedSimplex.continuous_val c) fun q ↦ ⟨q, rfl⟩
  obtain ⟨B, hB⟩ := (isCompact_univ : IsCompact (univ : Set (ClosedSimplex
    c))).exists_bound_of_continuousOn
    hJ_comp.continuousOn
  have hJ_bdd : BddAbove ((fun r ↦ J (p r).val) '' Ici 0) :=
    ⟨B, by rintro _ ⟨t, _, rfl⟩; exact le_trans (le_abs_self _) (hB (ClosedSimplex.ofOpen (p t))
      (mem_univ _))⟩
  set J_inf : ℝ := sSup ((fun r ↦ J (p r).val) '' Ici 0)
  have hJ_le : ∀ t ≥ 0, J (p t).val ≤ J_inf := fun t ht ↦ le_csSup hJ_bdd ⟨t, ht, rfl⟩
  have hmemJ0 : J (p 0).val ∈ (fun r ↦ J (p r).val) '' Ici 0 := ⟨0, le_rfl, rfl⟩
  have hJ_lim : Tendsto (fun r ↦ J (p r).val) atTop (𝓝 J_inf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨J (p 0).val, hmemJ0⟩ (sub_lt_self
      J_inf hε)
    have h1 : J_inf - ε < J (p T).val := hlt; refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hJ_le t (hT0.trans ht)))]
    have h2 : J (p T).val ≤ J (p t).val := hJ_mono hT0 (hT0.trans ht) ht; linarith
  have hsub_top : Tendsto (fun n : ℕ ↦ tseq (φ n)) atTop atTop :=
    htseq_top.comp (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
  have hφ_val : Tendsto (fun n : ℕ ↦ (ClosedSimplex.ofOpen (p (tseq (φ n)))).val) atTop (𝓝
    q_star.val) :=
    (ClosedSimplex.continuous_val c).continuousAt.tendsto.comp hφ_lim
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((hJ_lim.comp hsub_top).eventually (Ioi_mem_nhds (sub_lt_self J_inf (mul_pos hη hτ)))).and
      (hφ_val.eventually (Metric.ball_mem_nhds q_star.val (half_pos hδ))) |>.and
      (hsub_top.eventually (Filter.eventually_ge_atTop (0 : ℝ))))
  obtain ⟨⟨hJN, hqN⟩, htN0⟩ := hN N le_rfl; let t := tseq (φ N)
  have hqN' : ‖(p t).val - q_star.val‖ < δ / 2 := by
    change (ClosedSimplex.ofOpen (p t)).val ∈ Metric.ball q_star.val (δ / 2) at hqN
    rwa [Metric.mem_ball, dist_eq_norm] at hqN
  have hdist_le : ∀ s ∈ Icc t (t + τ), ‖(qcurve s).val - q_star.val‖ < δ := fun s hs ↦ by
    have hmv : ‖(p s).val - (p t).val‖ ≤ (M' + 1) * (s - t) :=
      norm_image_sub_le_of_norm_deriv_right_le_segment
        (fun r hr ↦ (hp r (htN0.trans hr.1)).continuousWithinAt.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 htN0)))
        (fun r hr ↦ (hp r (htN0.trans hr.1)).mono (Ici_subset_Ici.2 (htN0.trans hr.1)))
        (fun r _ ↦ by
          have hMr : ‖F (p r).val‖ ≤ M := hM (ClosedSimplex.ofOpen (p r)) (mem_univ _)
          exact (norm_replicatorOp_le (p r) (F (p r).val)).trans
            (hMr.trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)))) s hs
    have htri := norm_add_le ((p s).val - (p t).val) ((p t).val - q_star.val)
    have hadd_eq : ((p s).val - (p t).val) + ((p t).val - q_star.val) =
        (qcurve s).val - q_star.val := sub_add_sub_cancel _ _ _
    rw [hadd_eq] at htri; have hM1 : M' + 1 ≠ 0 := by positivity
    have hst_le : ‖(p s).val - (p t).val‖ ≤ δ / 2 := by
      have h1 : ‖(p s).val - (p t).val‖ ≤ (M' + 1) * τ :=
        hmv.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
      have h2 : (M' + 1) * τ = δ / 2 := by dsimp [τ]; field_simp [hM1]
      exact h1.trans_eq h2
    linarith
  have hinc : η * τ ≤ J (p (t + τ)).val - J (p t).val := by
    have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t (t + τ))
      (fun r hr ↦ (hJ_deriv r (htN0.trans hr.1)).continuousWithinAt.mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 htN0)))
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        exact ((hJ_deriv r (htN0.trans hr.1.le)).hasDerivAt
          (Ici_mem_nhds (htN0.trans_lt hr.1))).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ by
        rw [interior_Icc] at hr
        rw [((hJ_deriv r (htN0.trans hr.1.le)).hasDerivAt
          (Ici_mem_nhds (htN0.trans_lt hr.1))).deriv]
        exact hδ_ball (qcurve r) (hdist_le r (Ioo_subset_Icc_self hr)))
      t (left_mem_Icc.2 (by linarith)) (t + τ) (right_mem_Icc.2 (by linarith)) (by linarith)
    simpa only [add_sub_cancel_left] using hmv
  have hJN' : J_inf - η * τ < J (p t).val := hJN
  have hsup : J (p (t + τ)).val ≤ J_inf := hJ_le (t + τ) (by linarith)
  linarith

/-- Every $\omega$-limit point of an interior replicator trajectory for a $C^1$ potential with
continuous gradient on the closed simplex is a restricted equilibrium (`closedReplicatorOp q = 0`).
-/
theorem replicatorSol_omega_limit_isRestrictedEquilibrium {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {F : EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin c)}
    {U : Set (EuclideanSpace ℝ (Fin c))} (hSU : {q.val | q : ClosedSimplex c} ⊆ U)
    (hJ : ∀ x ∈ U, HasFDerivAt J (innerSL ℝ (F x)) x)
    (hF_cont : ContinuousOn F {q.val | q : ClosedSimplex c})
    {p : ℝ → OpenSimplex c} (hp : IsReplicatorSol (fun q ↦ F q.val) p (Ici 0))
    {q_star : ClosedSimplex c} (t : ℕ → ℝ) (ht_top : Tendsto t atTop atTop)
    (ht_lim : Tendsto (fun n ↦ ClosedSimplex.ofOpen (p (t n))) atTop (𝓝 q_star)) :
    closedReplicatorOp q_star (F q_star.val) = 0 := by
  classical
  by_contra hne
  have hF_comp : Continuous (fun q : ClosedSimplex c ↦ F q.val) :=
    hF_cont.comp_continuous (ClosedSimplex.continuous_val c) fun q ↦ ⟨q, rfl⟩
  let op : ClosedSimplex c → EuclideanSpace ℝ (Fin c) := fun q ↦ closedReplicatorOp q (F q.val)
  have hop_cont : Continuous op :=
    (contDiff_replicatorOp_ambient c 0).continuous.comp ((ClosedSimplex.continuous_val c).prodMk
      hF_comp)
  let K : Set (ClosedSimplex c) := {q : ClosedSimplex c | ‖op q_star‖ / 2 ≤ ‖op q‖}
  have hK_comp : IsCompact K := (isClosed_le continuous_const hop_cont.norm).isCompact
  have hne' : op q_star ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hpos : 0 < ‖op q_star‖ := norm_pos_iff.mpr hne'
  have hdisj : ∀ q ∈ K, closedReplicatorOp q (F q.val) ≠ 0 :=
    fun q (hq : ‖op q_star‖ / 2 ≤ ‖op q‖) h0 ↦
      (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hpos) hq)) (congrArg Subtype.val h0)
  have hev := eventually_notMem_of_isCompact_disjoint_equilibria hSU hJ hF_cont hp hK_comp hdisj
  have hmem_nhds : K ∈ 𝓝 q_star :=
    hop_cont.norm.continuousAt.eventually (Ici_mem_nhds (half_lt_self hpos))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ht_lim.eventually hmem_nhds).and (ht_top.eventually hev))
  exact (hN N le_rfl).2 (hN N le_rfl).1

/-- Trajectory-level convergence for $C^1$ potentials with finitely many restricted equilibria. -/
theorem tendsto_replicatorSol_of_finite_equilibria {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {F : EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin c)}
    {U : Set (EuclideanSpace ℝ (Fin c))} (hSU : {q.val | q : ClosedSimplex c} ⊆ U)
    (hJ : ∀ x ∈ U, HasFDerivAt J (innerSL ℝ (F x)) x)
    (hF_cont : ContinuousOn F {q.val | q : ClosedSimplex c})
    (hfin : {q : ClosedSimplex c | closedReplicatorOp q (F q.val) = 0}.Finite)
    {p : ℝ → OpenSimplex c} (hp : IsReplicatorSol (fun q ↦ F q.val) p (Ici 0)) :
    ∃ p_star : ClosedSimplex c, Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) ∧
      IsClosedSimplexNash (fun q ↦ F q.val) p_star := by
  classical
  let E : Set (ClosedSimplex c) := {q : ClosedSimplex c | closedReplicatorOp q (F q.val) = 0}
  have hF_comp : Continuous (fun q : ClosedSimplex c ↦ F q.val) :=
    hF_cont.comp_continuous (ClosedSimplex.continuous_val c) fun q ↦ ⟨q, rfl⟩
  have hev_ball : ∀ r > 0, ∀ᶠ t in atTop,
      ∃ e ∈ E, ‖(ClosedSimplex.ofOpen (p t)).val - e.val‖ < r := by
    intro r hr; let K : Set (ClosedSimplex c) := {q : ClosedSimplex c | ∀ e ∈ E, r ≤ ‖q.val -
      e.val‖}
    have hK_eq : K = ⋂ e ∈ E, {q : ClosedSimplex c | r ≤ ‖q.val - e.val‖} := by ext q; simp [K]
    have hK_comp : IsCompact K := by
      rw [hK_eq]; exact (isClosed_biInter fun e _ ↦
        isClosed_le continuous_const ((ClosedSimplex.continuous_val c).sub
          continuous_const).norm).isCompact
    filter_upwards [eventually_notMem_of_isCompact_disjoint_equilibria hSU hJ hF_cont hp
      hK_comp (fun q hq h0 ↦ by have hle := hq q h0; rw [sub_self, norm_zero] at hle; linarith)]
      with t ht
    by_contra! hnone; exact ht fun e he ↦ hnone e he
  let pairs : Set (ClosedSimplex c × ClosedSimplex c) := {x | x.1 ∈ E ∧ x.2 ∈ E ∧ x.1 ≠ x.2}
  have hpairs_fin : pairs.Finite := (hfin.prod hfin).subset fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩
  obtain ⟨r₀, hr₀, hr₀_sep⟩ :
      ∃ r₀ > 0, ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → 3 * r₀ ≤ ‖e₁.val - e₂.val‖ := by
    by_cases hne : pairs.Nonempty
    · obtain ⟨⟨e₁, e₂⟩, hmem, hmin⟩ := hpairs_fin.toFinset.exists_min_image
        (fun x : ClosedSimplex c × ClosedSimplex c ↦ ‖x.1.val - x.2.val‖)
        (hpairs_fin.toFinset_nonempty.2 hne)
      rw [Set.Finite.mem_toFinset] at hmem
      have hpos : 0 < ‖e₁.val - e₂.val‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦
        hmem.2.2 (ClosedSimplex.val_injective c h))
      exact ⟨‖e₁.val - e₂.val‖ / 3, div_pos hpos (by norm_num),
        fun a ha b hb hab ↦ by linarith [hmin (a, b) (hpairs_fin.mem_toFinset.2 ⟨ha, hb, hab⟩)]⟩
    · exact ⟨1, one_pos, fun a ha b hb hab ↦ False.elim (hne ⟨(a, b), ha, hb, hab⟩)⟩
  have hr₀_uniq : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ q : ClosedSimplex c,
      ‖q.val - e₁.val‖ < r₀ → ‖q.val - e₂.val‖ < r₀ → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ q hq₁ hq₂; by_contra hne
    have hsep := hr₀_sep e₁ he₁ e₂ he₂ hne; have htri := norm_sub_le (e₁.val - q.val) (e₂.val -
      q.val)
    have hsub_eq : (e₁.val - q.val) - (e₂.val - q.val) = e₁.val - e₂.val := by abel
    rw [hsub_eq, norm_sub_rev e₁.val q.val, norm_sub_rev e₂.val q.val] at htri; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hev_ball (r₀ / 2) (half_pos hr₀))
  obtain ⟨p_star, hp_star_mem, hp_star_dist⟩ := hT₀ (max T₀ 0) (le_max_left _ _)
  let t₀ : ℝ := max T₀ 0; have ht₀_nonneg : 0 ≤ t₀ := le_max_right _ _
  have hstay : ∀ t ≥ t₀, ‖(ClosedSimplex.ofOpen (p t)).val - p_star.val‖ < r₀ / 2 := by
    intro t ht; by_contra! hfar
    obtain ⟨e', he', hqe'⟩ := hT₀ t ((le_max_left T₀ 0).trans ht)
    have hne' : e' ≠ p_star := by rintro rfl; linarith
    have hgt_r0 : r₀ < ‖(ClosedSimplex.ofOpen (p t)).val - p_star.val‖ := by
      have hsep := hr₀_sep e' he' p_star hp_star_mem hne'
      have htri := norm_sub_le (e'.val - (ClosedSimplex.ofOpen (p t)).val)
        (p_star.val - (ClosedSimplex.ofOpen (p t)).val)
      have hsub_eq : (e'.val - (ClosedSimplex.ofOpen (p t)).val) -
          (p_star.val - (ClosedSimplex.ofOpen (p t)).val) = e'.val - p_star.val := by abel
      rw [hsub_eq, norm_sub_rev e'.val (ClosedSimplex.ofOpen (p t)).val,
        norm_sub_rev p_star.val (ClosedSimplex.ofOpen (p t)).val] at htri; linarith
    have hcont : ContinuousOn (fun s ↦ ‖(ClosedSimplex.ofOpen (p s)).val - p_star.val‖) (Icc t₀ t)
      :=
      (((isReplicatorSol_mono (Ici_subset_Ici.2 ht₀_nonneg) hp).continuousOn_val.mono
        Icc_subset_Ici_self).sub continuousOn_const).norm
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc ht hcont
      ⟨hp_star_dist.le.trans (by linarith), (by linarith : (3 / 4 : ℝ) * r₀ ≤ _).trans hgt_r0.le⟩
    obtain ⟨e_s, he_s, hqs⟩ := hT₀ s ((le_max_left T₀ 0).trans hs.1)
    have heq_s : e_s = p_star := hr₀_uniq e_s he_s p_star hp_star_mem _
      (hqs.trans (half_lt_self hr₀)) (by linarith)
    rw [heq_s] at hqs; linarith
  have hlim : Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) := by
    rw [(ClosedSimplex.isInducing_val c).tendsto_nhds_iff, Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hev_ball (min (r₀ / 2) ε) (lt_min (half_pos hr₀) hε))
    refine ⟨max t₀ T₁, fun t ht ↦ ?_⟩; obtain ⟨e, he, hqe⟩ := hT₁ t ((le_max_right _ _).trans ht)
    have heq : e = p_star := hr₀_uniq e he p_star hp_star_mem _
      (hqe.trans_le ((min_le_left _ _).trans (half_lt_self hr₀).le))
      ((hstay t ((le_max_left _ _).trans ht)).trans (half_lt_self hr₀))
    rw [heq] at hqe; rw [dist_eq_norm]; exact hqe.trans_le (min_le_right _ _)
  exact ⟨p_star, hlim, tendsto_replicator_mem_nash hF_comp hp hlim⟩

/-- **Point convergence for $C^1$ potentials with finitely many restricted equilibria**: if `J` is
$C^1$ on an open neighborhood `U` of `{q.val | q : ClosedSimplex c}` with Lipschitz gradient `F`
and finitely many restricted equilibria on `ClosedSimplex c`, then for every `p₀ : OpenSimplex c`
the unique global replicator trajectory starting at `p₀` converges to a Nash equilibrium. -/
theorem tendsto_replicator_of_finite_equilibria {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {F : EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin c)}
    {U : Set (EuclideanSpace ℝ (Fin c))} (hSU : {q.val | q : ClosedSimplex c} ⊆ U)
    (hJ : ∀ x ∈ U, HasFDerivAt J (innerSL ℝ (F x)) x)
    {K : ℝ≥0} (hF_lip : LipschitzOnWith K F {q.val | q : ClosedSimplex c})
    (hfin : {q : ClosedSimplex c | closedReplicatorOp q (F q.val) = 0}.Finite)
    (p₀ : OpenSimplex c) :
    ∃! p : ℝ → OpenSimplex c,
      p 0 = p₀ ∧ IsReplicatorSol (fun q ↦ F q.val) p Set.univ ∧
        ∃ p_star : ClosedSimplex c,
          Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) ∧
            IsClosedSimplexNash (fun q ↦ F q.val) p_star := by
  have hsub : {q.val | q : OpenSimplex c} ⊆ {q.val | q : ClosedSimplex c} := by
    rintro _ ⟨q, rfl⟩; exact ⟨ClosedSimplex.ofOpen q, rfl⟩
  obtain ⟨p, ⟨hp0, hp_sol⟩, hp_uniq⟩ := exists_unique_replicatorSol_of_lipschitzOn (hF_lip.mono
    hsub) p₀
  have hconv := tendsto_replicatorSol_of_finite_equilibria hSU hJ hF_lip.continuousOn hfin
    (isReplicatorSol_mono (subset_univ _) hp_sol)
  exact ⟨p, ⟨hp0, hp_sol, hconv⟩, fun p' ⟨hp'0, hp'_sol, _⟩ ↦ hp_uniq p' ⟨hp'0, hp'_sol⟩⟩

end FiniteEquilibriaConvergence

section AnalyticLojasiewiczConvergence

/-- Rational radial lift `y ↦ (y_j^2 / ∑_k y_k^2)_j` from `ℝ^c \ {0}` onto `ClosedSimplex c`. -/
@[expose] def sphereSimplexLift (c : ℕ) (y : EuclideanSpace ℝ (Fin c)) : EuclideanSpace ℝ (Fin c) :=
  WithLp.toLp 2 fun j ↦ y j ^ 2 / ∑ k : Fin c, y k ^ 2

@[simp] theorem sphereSimplexLift_apply (c : ℕ) (y : EuclideanSpace ℝ (Fin c)) (j : Fin c) :
    sphereSimplexLift c y j = y j ^ 2 / ∑ k : Fin c, y k ^ 2 := rfl

private lemma sum_sq_eq_norm_sq {c : ℕ} (y : EuclideanSpace ℝ (Fin c)) :
    ∑ k : Fin c, y k ^ 2 = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs,
    sq_abs]

private lemma sphereSimplexLift_mem_closedSimplex {c : ℕ} {y : EuclideanSpace ℝ (Fin c)}
    (hy : y ≠ 0) : sphereSimplexLift c y ∈ {q.val | q : ClosedSimplex c} := by
  have hden : ∑ k : Fin c, y k ^ 2 ≠ 0 := by
    rw [sum_sq_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  refine ⟨⟨sphereSimplexLift c y, ?_, fun j ↦
    div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)⟩, rfl⟩
  change (∑ j : Fin c, y j ^ 2 / ∑ k : Fin c, y k ^ 2) = 1; rw [← Finset.sum_div, div_self hden]

@[simp] theorem sphereSimplexLift_simplexSphereMap (c : ℕ) (p : OpenSimplex c) :
    sphereSimplexLift c (simplexSphereMap c p) = p.val := by
  ext j; rw [sphereSimplexLift_apply]
  have hterm : ∀ k : Fin c, simplexSphereMap c p k ^ 2 = 4 * p k := fun k ↦ by
    rw [simplexSphereMap_apply, mul_pow, Real.sq_sqrt (p.nonneg k)]; norm_num
  simp_rw [hterm, ← Finset.mul_sum, OpenSimplex.sum_eq_one, mul_one]
  change 4 * p j / 4 = p j; ring

private lemma analyticAt_sphereSimplexLift {c : ℕ} {y : EuclideanSpace ℝ (Fin c)} (hy : y ≠ 0) :
    AnalyticAt ℝ (sphereSimplexLift c) y := by
  have hden : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin c) ↦ ∑ k : Fin c, z k ^ 2) y := by
    convert Finset.analyticAt_sum Finset.univ
      (fun k (_ : k ∈ Finset.univ) ↦ ((coordProj c k).analyticAt y).pow 2) using 1
    ext z; simp
  have hne : ∑ k : Fin c, y k ^ 2 ≠ 0 := by
    rw [sum_sq_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  have hsum : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin c) ↦
      ∑ j : Fin c, (z j ^ 2 / ∑ k : Fin c, z k ^ 2) • (Pi.single j (1 : ℝ) : Fin c → ℝ)) y := by
    convert Finset.analyticAt_sum Finset.univ (fun j (_ : j ∈ Finset.univ) ↦
      ((((coordProj c j).analyticAt y).pow 2).div hden hne).smul
        (analyticAt_const (v := (Pi.single j (1 : ℝ) : Fin c → ℝ)))) using 1
    ext z; simp
  have hpi : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin c) ↦
      fun j : Fin c ↦ z j ^ 2 / ∑ k : Fin c, z k ^ 2) y := by
    refine hsum.congr (Filter.Eventually.of_forall fun z ↦ ?_); ext i; simp [Pi.single_apply]
  exact (toEuclideanEquiv c).symm.analyticAt _ |>.comp hpi

private lemma gradient_comp_sphereSimplexLift {c : ℕ}
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {U : Set (EuclideanSpace ℝ (Fin c))}
    (hSU : {q.val | q : ClosedSimplex c} ⊆ U) (hJ : AnalyticOnNhd ℝ J U)
    {y : EuclideanSpace ℝ (Fin c)} (hy : ‖y‖ = 2) :
    gradient (J ∘ sphereSimplexLift c) y =
      WithLp.toLp 2 fun j : Fin c ↦
        (1 / 2 : ℝ) * y j *
          (gradient J (sphereSimplexLift c y) j -
            inner ℝ (sphereSimplexLift c y) (gradient J (sphereSimplexLift c y))) := by
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; norm_num)
  have hsum4 : ∑ k : Fin c, y k ^ 2 = 4 := by rw [sum_sq_eq_norm_sq, hy]; norm_num
  have hnum : ∀ j : Fin c,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin c) ↦ z j ^ 2) ((2 * y j) • coordProj c j) y :=
    fun j ↦ ((coordProj c j).hasFDerivAt.pow 2).congr_fderiv (by ext v; simp)
  have hden : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin c) ↦ ∑ k : Fin c, z k ^ 2)
      (∑ k : Fin c, (2 * y k) • coordProj c k) y :=
    (HasFDerivAt.sum fun k _ ↦ hnum k).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
      by simp)
  have hden_ne : ∑ k : Fin c, y k ^ 2 ≠ 0 := by rw [hsum4]; norm_num
  have hinv_den : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin c) ↦ (∑ k : Fin c, z k ^ 2)⁻¹)
      (-(16⁻¹ : ℝ) • ∑ k : Fin c, (2 * y k) • coordProj c k) y := by
    refine ((hasDerivAt_inv hden_ne).comp_hasFDerivAt y hden).congr_fderiv ?_
    ext v; simp only [neg_smul, neg_apply, smul_apply, sum_apply, coordProj_apply, smul_eq_mul]
    rw [show ∑ x : Fin c, y x ^ 2 = 4 from hsum4]; norm_num
  have hdiv : ∀ j : Fin c,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin c) ↦ z j ^ 2 / ∑ k : Fin c, z k ^ 2)
        ((16⁻¹ : ℝ) • ((4 : ℝ) • ((2 * y j) • coordProj c j) -
          (y j ^ 2) • ∑ k : Fin c, (2 * y k) • coordProj c k)) y := fun j ↦ by
    refine ((hnum j).mul hinv_den).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _) |>.congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, smul_apply, sum_apply, coordProj_apply, smul_eq_mul]
    rw [show ∑ x : Fin c, y x ^ 2 = 4 from hsum4]; ring
  let dLift : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin c) :=
    (toEuclideanEquiv c).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin c ↦
        (16⁻¹ : ℝ) • ((4 : ℝ) • ((2 * y i) • coordProj c i) -
          (y i ^ 2) • ∑ k : Fin c, (2 * y k) • coordProj c k))
  have hlift : HasFDerivAt (sphereSimplexLift c) dLift y :=
    (toEuclideanEquiv c).symm.hasFDerivAt.comp y (hasFDerivAt_pi.2 hdiv)
  have hp_mem : sphereSimplexLift c y ∈ U := hSU (sphereSimplexLift_mem_closedSimplex hy_ne)
  have hJ_at := (hJ (sphereSimplexLift c y) hp_mem).differentiableAt.hasGradientAt.hasFDerivAt
  set w : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 fun j : Fin c ↦
    (1 / 2 : ℝ) * y j *
      (gradient J (sphereSimplexLift c y) j -
        inner ℝ (sphereSimplexLift c y) (gradient J (sphereSimplexLift c y)))
  have hcomp : HasFDerivAt (J ∘ sphereSimplexLift c) (innerSL ℝ w) y := by
    refine (hJ_at.comp y hlift).congr_fderiv ?_; ext v
    rw [coe_comp, Function.comp_apply, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
      PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [w]
    rw [PiLp.inner_apply (sphereSimplexLift c y) (gradient J (sphereSimplexLift c y))]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsum_inner :
        ∑ k : Fin c, gradient J (sphereSimplexLift c y) k * (sphereSimplexLift c y) k =
          ∑ k : Fin c, (y k ^ 2 / 4) * gradient J (sphereSimplexLift c y) k :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [sphereSimplexLift_apply, show ∑ m : Fin c, y m ^ 2 = 4 from hsum4, mul_comm]
    rw [hsum_inner]
    have hlhs_eq :
        ∑ x : Fin c, dLift v x * gradient J (sphereSimplexLift c y) x =
          ∑ j : Fin c,
            (16⁻¹ * (4 * (2 * y j * v j) - y j ^ 2 * ∑ k : Fin c, 2 * y k * v k)) *
              gradient J (sphereSimplexLift c y) j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [dLift]
    rw [hlhs_eq]
    have hfactor : ∀ j : Fin c,
        (16⁻¹ * (4 * (2 * y j * v j) - y j ^ 2 * ∑ k : Fin c, 2 * y k * v k)) *
          gradient J (sphereSimplexLift c y) j =
        (1 / 2 : ℝ) * y j * gradient J (sphereSimplexLift c y) j * v j -
          ((y j ^ 2 / 4) * gradient J (sphereSimplexLift c y) j) *
            ∑ k : Fin c, (1 / 2 : ℝ) * y k * v k := fun j ↦ by
      rw [show (∑ k : Fin c, 2 * y k * v k) = 4 * ∑ k : Fin c, (1 / 2 : ℝ) * y k * v k from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring]
      ring
    have hrhs : ∀ j : Fin c, v j * ((1 / 2 : ℝ) * y j *
          (gradient J (sphereSimplexLift c y) j -
            ∑ k : Fin c, (y k ^ 2 / 4) * gradient J (sphereSimplexLift c y) k)) =
        (1 / 2 : ℝ) * y j * gradient J (sphereSimplexLift c y) j * v j -
          ((1 / 2 : ℝ) * y j * v j) *
            ∑ k : Fin c, (y k ^ 2 / 4) * gradient J (sphereSimplexLift c y) k := fun j ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ hfactor j, Finset.sum_congr rfl fun j _ ↦ hrhs j,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; ring
  have h1 := ((hJ (sphereSimplexLift c y) hp_mem).comp
    (analyticAt_sphereSimplexLift hy_ne)).differentiableAt.hasGradientAt
  exact (h1.unique hcomp.hasGradientAt).trans
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c))).symm_apply_apply w)

private lemma hasDerivWithinAt_simplexSphereMap_along_replicator {c : ℕ}
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {U : Set (EuclideanSpace ℝ (Fin c))}
    (hSU : {q.val | q : ClosedSimplex c} ⊆ U) (hJ : AnalyticOnNhd ℝ J U)
    {p : ℝ → OpenSimplex c} {s : Set ℝ}
    (hp : IsReplicatorSol (fun q ↦ gradient J q.val) p s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt (fun τ ↦ simplexSphereMap c (p τ))
      (gradient (J ∘ sphereSimplexLift c) (simplexSphereMap c (p t))) s t := by
  rw [gradient_comp_sphereSimplexLift hSU hJ (norm_simplexSphereMap c (p t)),
    sphereSimplexLift_simplexSphereMap, hasDerivWithinAt_euclidean_iff]; intro j
  have hsqrt := ((isReplicatorSol_iff_coord.1 hp t ht j).sqrt (p t |>.ne_zero j)).const_mul 2
  refine hsqrt.congr_deriv ?_
  have hinner : inner ℝ (p t).val (gradient J (p t).val) =
      ∑ k : Fin c, p t k * gradient J (p t).val k := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [RCLike.inner_apply, conj_trivial]; change gradient J (p t).val k * p t k = _; ring
  have hsq : Real.sqrt (p t j) ^ 2 = p t j := Real.sq_sqrt (p t |>.nonneg j)
  have hsqrt_ne : Real.sqrt (p t j) ≠ 0 := (Real.sqrt_pos.2 (p t |>.pos j)).ne'
  have hdiv : p t j / (2 * Real.sqrt (p t j)) = (1 / 2 : ℝ) * Real.sqrt (p t j) := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hsqrt_ne)]
    calc p t j = Real.sqrt (p t j) ^ 2 := hsq.symm
      _ = (1 / 2 : ℝ) * Real.sqrt (p t j) * (2 * Real.sqrt (p t j)) := by ring
  rw [hinner]
  calc 2 * (p t j * (gradient J (p t).val j - ∑ k : Fin c, p t k * gradient J (p t).val k) /
        (2 * Real.sqrt (p t j)))
      = 2 * (p t j / (2 * Real.sqrt (p t j))) *
          (gradient J (p t).val j - ∑ k : Fin c, p t k * gradient J (p t).val k) := by ring
    _ = 2 * ((1 / 2 : ℝ) * Real.sqrt (p t j)) *
          (gradient J (p t).val j - ∑ k : Fin c, p t k * gradient J (p t).val k) := by rw [hdiv]
    _ = (1 / 2 : ℝ) * (2 * Real.sqrt (p t j)) *
          (gradient J (p t).val j - ∑ k : Fin c, p t k * gradient J (p t).val k) := by ring

private lemma tendsto_of_sphere_gradient_flow_analytic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → ℝ} (hH : ∀ z ∈ Metric.sphere (0 : E) 2, AnalyticAt ℝ H z)
    {y : ℝ → E} (hy_sph : ∀ t ≥ 0, y t ∈ Metric.sphere (0 : E) 2)
    (hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (gradient H (y t)) (Ici 0) t) :
    ∃ y_star ∈ Metric.sphere (0 : E) 2, Tendsto y atTop (𝓝 y_star) := by
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  have hHy_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ H (y τ)) (‖gradient H (y t)‖ ^ 2) (Ici 0) t :=
    fun t ht ↦ by
    have hH_at := (hH (y t) (hy_sph t ht)).differentiableAt.hasGradientAt.hasFDerivAt
    refine (hH_at.comp_hasDerivWithinAt t (hy_deriv t ht)).congr_deriv ?_
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hHy_mono : MonotoneOn (fun τ ↦ H (y τ)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hHy_deriv t ht).continuousWithinAt)
      (fun t ht ↦ ((hHy_deriv t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.1 ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [((hHy_deriv t (interior_subset ht)).hasDerivAt
          (mem_interior_iff_mem_nhds.1 ht)).deriv]
        exact sq_nonneg _)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 2).exists_bound_of_continuousOn
    (fun z hz ↦ (hH z hz).continuousAt.continuousWithinAt)
  have hHy_bdd : BddAbove ((fun τ ↦ H (y τ)) '' Ici 0) :=
    ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact le_trans (le_abs_self _) (hB (y t) (hy_sph t ht))⟩
  set H_inf : ℝ := sSup ((fun τ ↦ H (y τ)) '' Ici 0)
  have hHy_le : ∀ t ≥ 0, H (y t) ≤ H_inf := fun t ht ↦ le_csSup hHy_bdd ⟨t, ht, rfl⟩
  have hmem0 : H (y 0) ∈ (fun τ ↦ H (y τ)) '' Ici 0 := ⟨0, le_rfl, rfl⟩
  have hHy_lim : Tendsto (fun τ ↦ H (y τ)) atTop (𝓝 H_inf) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨T, hT0, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup ⟨H (y 0), hmem0⟩ (sub_lt_self H_inf hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (hHy_le t (hT0.trans ht)))]
    linarith [hHy_mono hT0 (hT0.trans ht) ht]
  obtain ⟨y_star, hy_star_sph, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_sphere (0 : E) 2).tendsto_subseq (fun n : ℕ ↦ hy_sph n (Nat.cast_nonneg n))
  have hHy_star : H y_star = H_inf := tendsto_nhds_unique
    ((hH y_star hy_star_sph).continuousAt.tendsto.comp hφ_lim)
    (hHy_lim.comp (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
  by_cases hreach : ∃ T₀ ≥ 0, H (y T₀) = H_inf
  · obtain ⟨T₀, hT₀, hHT₀⟩ := hreach
    have hconst_H : ∀ t ≥ T₀, H (y t) = H_inf := fun t ht ↦
      le_antisymm (hHy_le t (hT₀.trans ht)) (hHT₀ ▸ hHy_mono hT₀ (hT₀.trans ht) ht)
    have hderiv_zero : ∀ t > T₀, HasDerivAt y 0 t := fun t ht ↦ by
      have hH_zero := (hasDerivAt_const t H_inf).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun τ (hτ : T₀ < τ) ↦ hconst_H τ hτ.le)
      have hN : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds (hT₀.trans_lt ht)
      have hgrad0 := norm_eq_zero.1 (sq_eq_zero_iff.1
        (((hHy_deriv t (hT₀.trans ht.le)).hasDerivAt hN).unique hH_zero))
      simpa only [hgrad0] using (hy_deriv t (hT₀.trans ht.le)).hasDerivAt hN
    have hconst_y : ∀ t ≥ T₀ + 1, y t = y (T₀ + 1) := fun t ht ↦
      (convex_Ioi T₀).is_const_of_fderivWithin_eq_zero
        (fun s (hs : T₀ < s) ↦ (hderiv_zero s hs).differentiableAt.differentiableWithinAt)
        (fun s (hs : T₀ < s) ↦ by
          rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hderiv_zero s hs).hasFDerivAt.fderiv]; ext;
            simp)
        (by linarith : T₀ < t) (by linarith : T₀ < T₀ + 1)
    exact ⟨y (T₀ + 1), hy_sph (T₀ + 1) (by linarith), tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨T₀ + 1, fun t ht ↦ (hconst_y t ht).symm⟩)⟩
  · have hlt_inf : ∀ t ≥ 0, H (y t) < H_inf := fun t ht ↦
      lt_of_le_of_ne (hHy_le t ht) fun h ↦ hreach ⟨t, ht, h⟩
    obtain ⟨W, hW_mem, μ, hμ, β, hβ, hloj⟩ :=
      VariationalAnalysis.exists_lojasiewicz_gradient_ineq_of_analyticAt (hH y_star hy_star_sph)
    obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 hW_mem
    have hβ_pos : 0 < β := zero_lt_one.trans hβ.1
    set α : ℝ := 1 - β⁻¹; have hα : 0 < α := sub_pos.2 (inv_lt_one_of_one_lt₀ hβ.1)
    set c_L : ℝ := μ ^ β⁻¹; have hc_L : 0 < c_L := Real.rpow_pos_of_pos hμ β⁻¹
    let Φ : ℝ → ℝ := fun t ↦ (H_inf - H (y t)) ^ α
    have hΦ_deriv : ∀ t ≥ 0, HasDerivWithinAt Φ
        (-‖gradient H (y t)‖ ^ 2 * α * (H_inf - H (y t)) ^ (α - 1)) (Ici 0) t := fun t ht ↦ by
      have hbase : HasDerivWithinAt (fun τ ↦ H_inf - H (y τ))
          (-‖gradient H (y t)‖ ^ 2) (Ici 0) t :=
        ((hasDerivWithinAt_const t (Ici 0) H_inf).sub (hHy_deriv t ht)).congr_deriv (by ring)
      exact (hbase.rpow_const (Or.inl (sub_pos.2 (hlt_inf t ht)).ne')).congr_deriv (by ring)
    have hseg_bound : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        (∀ s ∈ Icc a b, y s ∈ Metric.ball y_star r) → ‖y b - y a‖ ≤ (Φ a - Φ b) / (α * c_L) := by
      intro a b ha hab hball; let Bfun : ℝ → ℝ := fun s ↦ (Φ a - Φ s) / (α * c_L)
      have hB_deriv : ∀ s ≥ 0, HasDerivWithinAt Bfun
          (‖gradient H (y s)‖ ^ 2 * α * (H_inf - H (y s)) ^ (α - 1) / (α * c_L)) (Ici 0) s :=
        fun s hs ↦ by
          convert ((hasDerivWithinAt_const s (Ici 0) (Φ a)).sub (hΦ_deriv s hs)).div_const
            (α * c_L) using 1
          ring
      have hspeed : ∀ s ∈ Ico a b, ‖gradient H (y s)‖ ≤
            ‖gradient H (y s)‖ ^ 2 * α * (H_inf - H (y s)) ^ (α - 1) / (α * c_L) := by
        intro s hs; have hs0 : 0 ≤ s := ha.trans hs.1
        have hsub_pos : 0 < H_inf - H (y s) := sub_pos.2 (hlt_inf s hs0)
        have hloj_s := hloj (y s) (hr_sub (hball s (Ico_subset_Icc_self hs)))
        rw [hHy_star, abs_of_neg (sub_neg.2 (hlt_inf s hs0)), neg_sub] at hloj_s
        have hrpow := Real.rpow_le_rpow (mul_nonneg hμ.le hsub_pos.le) hloj_s (inv_pos.2 hβ_pos).le
        rw [Real.mul_rpow hμ.le hsub_pos.le, ← Real.rpow_mul (norm_nonneg _),
          mul_inv_cancel₀ hβ_pos.ne', Real.rpow_one] at hrpow
        set tpow : ℝ := (H_inf - H (y s)) ^ β⁻¹
        have htpow_pos : 0 < tpow := Real.rpow_pos_of_pos hsub_pos β⁻¹
        have hnorm_pos : 0 < ‖gradient H (y s)‖ := lt_of_lt_of_le (mul_pos hc_L htpow_pos) hrpow
        have hexp : (H_inf - H (y s)) ^ (α - 1) = tpow⁻¹ := by
          rw [show α - 1 = -β⁻¹ from by dsimp [α]; ring, Real.rpow_neg hsub_pos.le]
        rw [hexp, le_div_iff₀ (mul_pos hα hc_L)]
        calc ‖gradient H (y s)‖ * (α * c_L)
            = ‖gradient H (y s)‖ * α * (c_L * tpow) * tpow⁻¹ := by field_simp
          _ ≤ ‖gradient H (y s)‖ * α * ‖gradient H (y s)‖ * tpow⁻¹ := by gcongr
          _ = ‖gradient H (y s)‖ ^ 2 * α * tpow⁻¹ := by ring
      simpa [Bfun] using image_norm_le_of_norm_deriv_right_le_deriv_boundary'
        ((hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha))).sub continuousOn_const)
        (fun s hs ↦ by
          simpa using ((hy_deriv s (ha.trans hs.1)).sub
            (hasDerivWithinAt_const s (Ici 0) (y a))).mono (Ici_subset_Ici.2 (ha.trans hs.1)))
        (by simp [Bfun])
        (fun s hs ↦ (hB_deriv s (ha.trans hs.1)).continuousWithinAt.mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 ha)))
        (fun s hs ↦ (hB_deriv s (ha.trans hs.1)).mono (Ici_subset_Ici.2 (ha.trans hs.1)))
        hspeed (right_mem_Icc.2 hab)
    have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
      have hsub : Tendsto (fun t ↦ H_inf - H (y t)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := H_inf)).sub hHy_lim
      simpa [Φ, Real.zero_rpow hα.ne'] using hsub.rpow_const (Or.inr hα.le)
    have hdiv_lim : Tendsto (fun t ↦ Φ t / (α * c_L)) atTop (𝓝 0) := by
      simpa using hΦ_lim.div_const (α * c_L)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      ((hdiv_lim.comp (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)).eventually
        (Iio_mem_nhds (by linarith : (0 : ℝ) < r / 4)))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hφ_lim.eventually (Metric.ball_mem_nhds y_star (by linarith : (0 : ℝ) < r / 4)))
    let N : ℕ := max N₁ N₂; let t_N : ℝ := (φ N : ℝ); have ht_N0 : 0 ≤ t_N := Nat.cast_nonneg _
    have hΦ_N : Φ t_N / (α * c_L) < r / 4 := hN₁ N (le_max_left _ _)
    have hy_N : ‖y t_N - y_star‖ < r / 4 := by simpa [t_N, dist_eq_norm] using hN₂ N (le_max_right
      _ _)
    have hstay_ball : ∀ t ≥ t_N, y t ∈ Metric.ball y_star r := by
      intro t ht; by_contra hout; rw [Metric.mem_ball, dist_eq_norm, not_lt] at hout
      let S : Set ℝ := {s : ℝ | t_N ≤ s ∧ (3 / 4 : ℝ) * r ≤ ‖y s - y_star‖}
      have hS_ne : S.Nonempty := ⟨t, ht, by linarith⟩
      have hS_closed : IsClosed S := by
        have hS_eq : S = Ici t_N ∩ (Ici 0 ∩ {s : ℝ | (3 / 4 : ℝ) * r ≤ ‖y s - y_star‖}) := by
          ext s; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ht_N0.trans h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [hS_eq]; exact isClosed_Ici.inter
          ((hy_cont.sub continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Ici
            isClosed_Ici)
      have hS_bdd : BddBelow S := ⟨t_N, fun _ hs ↦ hs.1⟩
      set t_star : ℝ := sInf S; have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have ht_N_lt : t_N < t_star := lt_of_le_of_ne ht_star_mem.1 fun h ↦ by
        rw [← h] at ht_star_mem; linarith [ht_star_mem.2]
      have hIco_lt : ∀ s ∈ Ico t_N t_star, ‖y s - y_star‖ < (3 / 4 : ℝ) * r := fun s hs ↦ by
        by_contra! hge; exact absurd (csInf_le hS_bdd ⟨hs.1, hge⟩) (not_le.2 hs.2)
      have ht_star_le : ‖y t_star - y_star‖ ≤ (3 / 4 : ℝ) * r := by
        by_contra! hgt
        have hN_star : Ici (0 : ℝ) ∈ 𝓝 t_star := Ici_mem_nhds (ht_N0.trans_lt ht_N_lt)
        obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.1
          ((((hy_deriv t_star (ht_N0.trans ht_star_mem.1)).hasDerivAt hN_star).continuousAt.sub
            continuousAt_const).norm.eventually (Ioi_mem_nhds hgt))
        let s₀ : ℝ := max t_N (t_star - δ' / 2); have hs₀_lt : s₀ < t_star := max_lt ht_N_lt (by
          linarith)
        have hs₀_mem : s₀ ∈ S := ⟨le_max_left _ _, (hball' (by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [le_max_right t_N (t_star - δ' / 2)])).le⟩
        exact absurd (csInf_le hS_bdd hs₀_mem) (not_le.2 hs₀_lt)
      have hseg := hseg_bound t_N t_star ht_N0 ht_star_mem.1 fun s hs ↦ by
        rw [Metric.mem_ball, dist_eq_norm]
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · linarith
        · exact (hIco_lt s ⟨hs.1, hlt⟩).trans (by linarith)
      have hΦ_nn : 0 ≤ Φ t_star := Real.rpow_nonneg (sub_nonneg.2 (hHy_le t_star (ht_N0.trans
        ht_star_mem.1))) α
      have hdiv_le : (Φ t_N - Φ t_star) / (α * c_L) ≤ Φ t_N / (α * c_L) :=
        div_le_div_of_nonneg_right (by linarith) (mul_pos hα hc_L).le
      have htri : ‖y t_star - y_star‖ ≤ ‖y t_star - y t_N‖ + ‖y t_N - y_star‖ := by
        simpa using norm_add_le (y t_star - y t_N) (y t_N - y_star)
      linarith [ht_star_mem.2]
    refine ⟨y_star, hy_star_sph, ?_⟩; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
      (hdiv_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))
    set t₁ : ℝ := max t_N T₁; have ht₁_N : t_N ≤ t₁ := le_max_left _ _
    have ht₁_0 : 0 ≤ t₁ := ht_N0.trans ht₁_N; have hΦ_t₁ : Φ t₁ / (α * c_L) < ε / 3 := hT₁ t₁
      (le_max_right _ _)
    obtain ⟨m, hm_t₁, hm_dist⟩ :=
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).eventually
        (Filter.eventually_ge_atTop t₁) |>.and
        (hφ_lim.eventually (Metric.ball_mem_nhds y_star (by positivity : (0 : ℝ) < ε / 3)))).exists
    refine ⟨t₁, fun t ht ↦ ?_⟩
    have h1 := hseg_bound t₁ t ht₁_0 ht fun s hs ↦ hstay_ball s (ht₁_N.trans hs.1)
    have h2 := hseg_bound t₁ (φ m) ht₁_0 hm_t₁ fun s hs ↦ hstay_ball s (ht₁_N.trans hs.1)
    have h3 : ‖y (φ m) - y_star‖ < ε / 3 := by simpa [dist_eq_norm] using hm_dist
    have hΦt_nn : 0 ≤ Φ t := Real.rpow_nonneg (sub_nonneg.2 (hHy_le t (ht₁_0.trans ht))) α
    have hΦm_nn : 0 ≤ Φ (φ m) := Real.rpow_nonneg (sub_nonneg.2 (hHy_le (φ m) (ht₁_0.trans
      hm_t₁))) α
    have h1' : (Φ t₁ - Φ t) / (α * c_L) ≤ Φ t₁ / (α * c_L) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos hα hc_L).le
    have h2' : (Φ t₁ - Φ (φ m)) / (α * c_L) ≤ Φ t₁ / (α * c_L) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos hα hc_L).le
    rw [dist_eq_norm]
    have htri : ‖y t - y_star‖ ≤ ‖y t - y t₁‖ + ‖y (φ m) - y t₁‖ + ‖y (φ m) - y_star‖ := by
      have hA := norm_sub_le (y t - y t₁) (y (φ m) - y t₁)
      have hsub_eq : (y t - y t₁) - (y (φ m) - y t₁) = y t - y (φ m) := by abel
      rw [hsub_eq] at hA; have hB := norm_add_le (y t - y (φ m)) (y (φ m) - y_star)
      have hadd_eq : (y t - y (φ m)) + (y (φ m) - y_star) = y t - y_star := by abel
      rw [hadd_eq] at hB; linarith
    linarith

private lemma contDiffOn_gradient_of_analyticOnNhd {c : ℕ}
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {U : Set (EuclideanSpace ℝ (Fin c))}
    (hU : IsOpen U) (hJ : AnalyticOnNhd ℝ J U) : ContDiffOn ℝ 1 (gradient J) U := by
  have hJ_cd : ContDiffOn ℝ 2 J U := (hJ.contDiffOn (IsOpen.uniqueDiffOn hU)).of_le le_top
  have hm : ((1 : ℕ∞) : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞) := le_rfl
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin c))).symm.contDiff.comp_contDiffOn
    (hJ_cd.fderiv_of_isOpen hU hm)

private lemma exists_lipschitzOn_gradient_of_analyticOnNhd {c : ℕ}
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {U : Set (EuclideanSpace ℝ (Fin c))}
    (hU : IsOpen U) (hSU : {q.val | q : ClosedSimplex c} ⊆ U) (hJ : AnalyticOnNhd ℝ J U) :
    ∃ K : ℝ≥0, LipschitzOnWith K (gradient J) {q.val | q : ClosedSimplex c} := by
  let S : Set (EuclideanSpace ℝ (Fin c)) := {q.val | q : ClosedSimplex c}
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab; refine ⟨⟨a • p.val + b • q.val, ?_, fun j ↦ ?_⟩,
      rfl⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ClosedSimplex.coe_val, ClosedSimplex.sum_eq_one]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ClosedSimplex.coe_val]
      exact add_nonneg (mul_nonneg ha (p.nonneg j)) (mul_nonneg hb (q.nonneg j))
  have hS_comp : IsCompact S := by
    have heq : S = Set.range (ClosedSimplex.val : ClosedSimplex c → EuclideanSpace ℝ (Fin c)) := by
      ext x; simp [S]
    rw [heq]; exact isCompact_range (ClosedSimplex.continuous_val c)
  have hU_uniq : UniqueDiffOn ℝ U := IsOpen.uniqueDiffOn hU
  have hgrad_cd := contDiffOn_gradient_of_analyticOnNhd hU hJ
  have hgrad_diff : DifferentiableOn ℝ (gradient J) U := hgrad_cd.differentiableOn one_ne_zero
  have hnorm_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ (gradient J) x‖) U :=
    ((hgrad_cd.continuousOn_fderivWithin hU_uniq le_rfl).congr fun x hx ↦ by
      rw [fderivWithin_eq_fderiv (hU_uniq x hx)
        ((hgrad_diff x hx).differentiableAt (IsOpen.mem_nhds hU hx))]).norm
  obtain ⟨K, hK⟩ := hS_comp.exists_bound_of_continuousOn (hnorm_cont.mono hSU)
  let K0 : ℝ≥0 := ⟨max K 0, le_max_right K 0⟩
  refine ⟨K0, hS_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x hx ↦ ((hgrad_diff x (hSU hx)).differentiableAt
      (IsOpen.mem_nhds hU (hSU hx))).hasFDerivAt.hasFDerivWithinAt)
    fun x hx ↦ Subtype.mk_le_mk.mpr ((by simpa using hK x hx :
      ‖fderiv ℝ (gradient J) x‖ ≤ K).trans (le_max_left K 0))⟩

/-- Global existence and uniqueness of replicator trajectories for real-analytic potentials on an
open neighborhood of `{q.val | q : ClosedSimplex c}`. -/
theorem exists_unique_replicatorSol_of_analytic {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {U : Set (EuclideanSpace ℝ (Fin c))}
    (hU : IsOpen U) (hSU : {q.val | q : ClosedSimplex c} ⊆ U)
    (hJ : AnalyticOnNhd ℝ J U) (p₀ : OpenSimplex c) :
    ∃! p : ℝ → OpenSimplex c, p 0 = p₀ ∧ IsReplicatorSol (fun q ↦ gradient J q.val) p Set.univ := by
  obtain ⟨K, hK⟩ := exists_lipschitzOn_gradient_of_analyticOnNhd hU hSU hJ
  have hsub : {q.val | q : OpenSimplex c} ⊆ {q.val | q : ClosedSimplex c} := by
    rintro _ ⟨q, rfl⟩; exact ⟨ClosedSimplex.ofOpen q, rfl⟩
  exact exists_unique_replicatorSol_of_lipschitzOn (hK.mono hsub) p₀

/-- Trajectory-level convergence for real-analytic potentials via the square-root sphere lift and
the real-analytic Łojasiewicz gradient inequality. -/
theorem tendsto_replicatorSol_of_analytic {c : ℕ}
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {U : Set (EuclideanSpace ℝ (Fin c))}
    (hU : IsOpen U) (hSU : {q.val | q : ClosedSimplex c} ⊆ U)
    (hJ : AnalyticOnNhd ℝ J U) {p : ℝ → OpenSimplex c}
    (hp : IsReplicatorSol (fun q ↦ gradient J q.val) p (Ici 0)) :
    ∃ p_star : ClosedSimplex c, Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) ∧
      IsClosedSimplexNash (fun q ↦ gradient J q.val) p_star := by
  have hH : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin c)) 2,
      AnalyticAt ℝ (J ∘ sphereSimplexLift c) z := fun z hz ↦ by
    have hz_ne : z ≠ 0 := norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz]; norm_num)
    exact (hJ _ (hSU (sphereSimplexLift_mem_closedSimplex hz_ne))).comp
      (analyticAt_sphereSimplexLift hz_ne)
  let y : ℝ → EuclideanSpace ℝ (Fin c) := fun t ↦ simplexSphereMap c (p t)
  obtain ⟨y_star, hy_star_sph, hy_lim⟩ := tendsto_of_sphere_gradient_flow_analytic hH
    (fun t _ ↦ mem_sphere_zero_iff_norm.2 (norm_simplexSphereMap c (p t)))
    (fun t ht ↦ hasDerivWithinAt_simplexSphereMap_along_replicator hSU hJ hp ht)
  have hy_star_ne : y_star ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hy_star_sph]; norm_num)
  obtain ⟨p_star, hp_star_val⟩ := sphereSimplexLift_mem_closedSimplex hy_star_ne
  have hlim : Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) := by
    rw [(ClosedSimplex.isInducing_val c).tendsto_nhds_iff]
    have heq : ClosedSimplex.val ∘ (fun t ↦ ClosedSimplex.ofOpen (p t)) =
        fun t ↦ sphereSimplexLift c (y t) := by ext t j; simp [y]
    rw [heq, hp_star_val]; exact (analyticAt_sphereSimplexLift
      hy_star_ne).continuousAt.tendsto.comp hy_lim
  have hgrad_cont : Continuous (fun q : ClosedSimplex c ↦ gradient J q.val) :=
    (contDiffOn_gradient_of_analyticOnNhd hU hJ).continuousOn.comp_continuous
      (ClosedSimplex.continuous_val c) fun q ↦ hSU ⟨q, rfl⟩
  exact ⟨p_star, hlim, tendsto_replicator_mem_nash hgrad_cont hp hlim⟩

/-- **Point convergence for real-analytic potentials**: if `J` is real-analytic on an open
neighborhood `U` of `{q.val | q : ClosedSimplex c}`, then for every `p₀ : OpenSimplex c` the
unique global replicator trajectory of `gradient J` starting at `p₀` converges to a Nash
equilibrium. -/
theorem tendsto_replicator_of_analytic {c : ℕ} [NeZero c]
    {J : EuclideanSpace ℝ (Fin c) → ℝ} {U : Set (EuclideanSpace ℝ (Fin c))}
    (hU : IsOpen U) (hSU : {q.val | q : ClosedSimplex c} ⊆ U)
    (hJ : AnalyticOnNhd ℝ J U) (p₀ : OpenSimplex c) :
    ∃! p : ℝ → OpenSimplex c,
      p 0 = p₀ ∧ IsReplicatorSol (fun q ↦ gradient J q.val) p Set.univ ∧
        ∃ p_star : ClosedSimplex c,
          Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) ∧
            IsClosedSimplexNash (fun q ↦ gradient J q.val) p_star := by
  obtain ⟨p, ⟨hp0, hp_sol⟩, hp_uniq⟩ := exists_unique_replicatorSol_of_analytic hU hSU hJ p₀
  have hconv := tendsto_replicatorSol_of_analytic hU hSU hJ (hp_sol.mono (subset_univ _))
  exact ⟨p, ⟨hp0, hp_sol, hconv⟩, fun p' ⟨hp'0, hp'_sol, _⟩ ↦ hp_uniq p' ⟨hp'0, hp'_sol⟩⟩

end AnalyticLojasiewiczConvergence

section Examples

example :
    let e₁ : ClosedSimplex 2 := ⟨WithLp.toLp 2 ![(0 : ℝ), 1],
      by change ∑ j : Fin 2, ![(0 : ℝ), 1] j = 1; rw [Fin.sum_univ_two]; norm_num,
      fun j ↦ by fin_cases j <;> norm_num⟩
    let F : ClosedSimplex 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![(1 : ℝ), 2]
    IsClosedSimplexNash F e₁ := by
  intro e₁ F j hj k; fin_cases j
  · change (0 : ℝ) < ![(0 : ℝ), 1] 0 at hj; norm_num at hj
  · fin_cases k <;> simp [F]

example :
    let p₀ : OpenSimplex 2 :=
      { val := WithLp.toLp 2 ![(1 / 3 : ℝ), 2 / 3]
        sum_eq_one' := by
          change ∑ j : Fin 2, ![(1 / 3 : ℝ), 2 / 3] j = 1; rw [Fin.sum_univ_two]; norm_num
        pos' := fun j ↦ by fin_cases j <;> norm_num }
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    ∃! p : ℝ → OpenSimplex 2,
      p 0 = p₀ ∧ IsReplicatorSol (fun q ↦ gradient J q.val) p Set.univ ∧
        ∃ p_star : ClosedSimplex 2,
          Tendsto (fun t ↦ ClosedSimplex.ofOpen (p t)) atTop (𝓝 p_star) ∧
            IsClosedSimplexNash (fun q ↦ gradient J q.val) p_star := by
  intro p₀ J
  have hJ : AnalyticOnNhd ℝ J Set.univ := fun x _ ↦ by
    have heq : J = fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) := by
      ext y; dsimp [J]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
    rw [heq]; exact analyticAt_const.mul
      (((coordProj 2 0).analyticAt x).pow 2 |>.add (((coordProj 2 1).analyticAt x).pow 2))
  exact tendsto_replicator_of_analytic isOpen_univ (subset_univ _) hJ p₀

end Examples

end PaperLib.InformationGeometry

end
