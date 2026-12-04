module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Probability.SkorokhodSpace.IntervalUniform
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight

import PaperLib.Analysis.LocallyConvex.NuclearSeparable
import PaperLib.Probability.FunctionalLimit.SkorokhodSpace.DualTightnessBound
import PaperLib.Probability.FunctionalLimit.SkorokhodSpace.IntervalCompactness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Mitoma's Tightness Criterion and Sequential Compactness in $D([0, T], N')$

Establishes endpoint-evaluation continuity and Hausdorff separation on the general compact-interval
Skorokhod space $D([0, T], E)$ (`ProbabilityTheory.SkorokhodIcc T E`), algebraic linearity and
forward pushforward of tightness along strong-dual coordinate evaluations
(`SkorokhodIcc.evalDual`), the Mitoma–Jakubowski tightness and sequential relative compactness
theorem (`mitoma_tightness_skorokhodIcc`) on $D([0, T], N'_\beta)$
(`SkorokhodIcc T (StrongDual ℝ N)`) for a real nuclear Fréchet space $N$ and horizon $T > 0$
(Mitoma, *Ann. Probab.* **11** (1983), 989–999, Theorems 3.1 & 4.1; Jakubowski,
*Ann. Inst. H. Poincaré Probab. Statist.* **22** (1986), no. 3, 263–285, Theorem 4.6), its
equivalence and subsequential-uniqueness convergence corollaries, and unconditional base-case and
sharpness results under standard Lean axioms.

## Main results

- **Endpoint evaluations, Hausdorff separation, and forward tightness pushforward**:
  `PaperLib.ProbabilityTheory.SkorokhodIcc.uniformContinuous_eval_zero`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.continuous_eval_zero`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.uniformContinuous_eval_right`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.continuous_eval_right`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.instT2Space`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.evalDual_zero`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.evalDual_add`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.evalDual_neg`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.evalDual_smul`,
  `PaperLib.ProbabilityTheory.SkorokhodIcc.evalDual_const`,
  `PaperLib.ProbabilityTheory.isTightMeasureSet_map_evalDual_of_isTightMeasureSet`.
- **Mitoma–Jakubowski tightness and sequential compactness theorems**:
  `PaperLib.ProbabilityTheory.mitoma_tightness_skorokhodIcc`,
  `PaperLib.ProbabilityTheory.jakubowski_sequential_compactness_skorokhodIcc`.
- **Equivalence and subsequential-uniqueness corollaries**:
  `PaperLib.ProbabilityTheory.isTightMeasureSet_skorokhodIcc_strongDual_iff`,
  `PaperLib.ProbabilityTheory.exists_subseq_tendsto_skorokhodIcc_strongDual_of_tight`,
  `PaperLib.ProbabilityTheory.tendsto_skorokhodIcc_strongDual_of_tight_of_subseq_unique`.
- **Zero-dimensional base case and sharpness counterexample**:
  `PaperLib.ProbabilityTheory.mitoma_tightness_skorokhodIcc_of_subsingleton`,
  `PaperLib.ProbabilityTheory.not_isTightMeasureSet_skorokhodIcc_strongDual_escaping_dirac`.

## References

* I. Mitoma, *Tightness of probabilities on $C([0,1]; \mathcal{S}')$ and
  $D([0,1]; \mathcal{S}')$*, Ann. Probab. **11** (1983), no. 4, 989–999.
* A. Jakubowski, *On the Skorokhod topology*, Ann. Inst. H. Poincaré Probab. Statist. **22**
  (1986), no. 3, 263–285.
* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), 2nd ed.,
  John Wiley & Sons, New York, Chapter 3, ISBN 0-471-19745-9.

## Tags

Skorokhod space, Mitoma tightness, Jakubowski compactness, nuclear Fréchet space, strong dual
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology Uniformity

open ProbabilityTheory
open ProbabilityTheory.SkorokhodIcc (TimeChange uniformity_hasBasis skorokhodEntourage
  evalDual const)

namespace PaperLib

namespace ProbabilityTheory

/-! ### Part 1: Endpoint Evaluations, Hausdorff Separation, and Forward Tightness Pushforward -/

namespace SkorokhodIcc

section EndpointAndSeparation

variable {T : ℝ} {E : Type*} [UniformSpace E]

/-- Evaluation at the left endpoint $0 \in [0, T]$ ($0 \le T$) is uniformly continuous for the
Skorokhod $J_1$ uniformity on `SkorokhodIcc T E`, since every time change fixes $0$. -/
theorem uniformContinuous_eval_zero (hT : 0 ≤ T) :
    UniformContinuous (fun x : SkorokhodIcc T E ↦ x ⟨0, le_rfl, hT⟩) := fun U hU ↦ by
  refine Filter.mem_map.mpr (Filter.mem_of_superset
    (uniformity_hasBasis.mem_of_mem (i := (1, U)) ⟨zero_lt_one, hU⟩) ?_)
  rintro ⟨x, y⟩ ⟨γ, _, hγU⟩
  simpa only [mem_preimage, TimeChange.map_zero γ hT] using hγU ⟨0, le_rfl, hT⟩

/-- Continuity of evaluation at the left endpoint $0 \in [0, T]$ ($0 \le T$) on
`SkorokhodIcc T E`. -/
@[continuity, fun_prop]
theorem continuous_eval_zero (hT : 0 ≤ T) :
    Continuous (fun x : SkorokhodIcc T E ↦ x ⟨0, le_rfl, hT⟩) :=
  (uniformContinuous_eval_zero hT).continuous

/-- Evaluation at the right endpoint $T \in [0, T]$ ($0 \le T$) is uniformly continuous for the
Skorokhod $J_1$ uniformity on `SkorokhodIcc T E`, since every time change fixes $T$. -/
theorem uniformContinuous_eval_right (hT : 0 ≤ T) :
    UniformContinuous (fun x : SkorokhodIcc T E ↦ x ⟨T, hT, le_rfl⟩) := fun U hU ↦ by
  refine Filter.mem_map.mpr (Filter.mem_of_superset
    (uniformity_hasBasis.mem_of_mem (i := (1, U)) ⟨zero_lt_one, hU⟩) ?_)
  rintro ⟨x, y⟩ ⟨γ, _, hγU⟩
  simpa only [mem_preimage, TimeChange.map_right γ hT] using hγU ⟨T, hT, le_rfl⟩

/-- Continuity of evaluation at the right endpoint $T \in [0, T]$ ($0 \le T$) on
`SkorokhodIcc T E`. -/
@[continuity, fun_prop]
theorem continuous_eval_right (hT : 0 ≤ T) :
    Continuous (fun x : SkorokhodIcc T E ↦ x ⟨T, hT, le_rfl⟩) :=
  (uniformContinuous_eval_right hT).continuous

/-- For any Hausdorff uniform space $E$ and any $T \in \mathbb{R}$, `SkorokhodIcc T E` is a
Hausdorff (`T2Space`) space under the Skorokhod $J_1$ topology (using right-continuity of càdlàg
paths on $[0, T)$ and endpoint invariance at $T$). -/
instance instT2Space [T2Space E] : T2Space (SkorokhodIcc T E) := by
  have : T0Space (SkorokhodIcc T E) := by
    rw [t0Space_iff_inseparable]
    intro x y hxy
    have hker : ∀ ε > 0, ∀ U ∈ 𝓤 E, (x, y) ∈ skorokhodEntourage T ε U := fun ε hε U hU ↦
      inseparable_iff_ker_uniformity.mp hxy _
        (uniformity_hasBasis.mem_of_mem (i := (ε, U)) ⟨hε, hU⟩)
    ext t₀
    have hT : 0 ≤ T := t₀.2.1.trans t₀.2.2
    refine eq_of_forall_symmetric fun {W} hW _ ↦ ?_
    rcases eq_or_lt_of_le t₀.2.2 with htT | htT
    · have ht_eq : t₀ = ⟨T, hT, le_rfl⟩ := Subtype.ext htT
      rcases hker 1 zero_lt_one W hW with ⟨γ, _, hγW⟩
      rw [ht_eq]
      simpa only [TimeChange.map_right γ hT] using hγW ⟨T, hT, le_rfl⟩
    · rcases comp_symm_mem_uniformity_sets hW with ⟨V, hV, _, hVV⟩
      rcases comp_symm_mem_uniformity_sets hV with ⟨U, hU, hU_symm, hUU⟩
      have hx_rc := Filter.mem_map.mp (x.isRightContinuous t₀ (SetRel.ball_mem_nhds (x t₀) hU))
      have hy_rc := Filter.mem_map.mp (y.isRightContinuous t₀ (SetRel.ball_mem_nhds (y t₀) hU))
      rcases Metric.mem_nhdsWithin_iff.mp (Filter.inter_mem hx_rc hy_rc) with ⟨δ, hδ, hδ_sub⟩
      let η : ℝ := min (δ / 2) ((T - (t₀ : ℝ)) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ) (by linarith)
      let s₁ : Icc (0 : ℝ) T := ⟨(t₀ : ℝ) + η, by linarith [t₀.2.1],
        by linarith [min_le_right (δ / 2) ((T - (t₀ : ℝ)) / 2)]⟩
      rcases hker (η / 2) (half_pos hη_pos) U hU with ⟨γ, hγt, hγU⟩
      have hγ_close : |(γ s₁ : ℝ) - (s₁ : ℝ)| < η / 2 := hγt s₁
      have hs₁_mem : s₁ ∈ Metric.ball t₀ δ ∩ Ioi t₀ := by
        refine ⟨?_, show (t₀ : ℝ) < (t₀ : ℝ) + η by linarith⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |((t₀ : ℝ) + η) - (t₀ : ℝ)| < δ
        rw [add_sub_cancel_left, abs_of_pos hη_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hγs₁_mem : γ s₁ ∈ Metric.ball t₀ δ ∩ Ioi t₀ := by
        have habs := abs_lt.mp hγ_close
        have hgt : (t₀ : ℝ) < (γ s₁ : ℝ) := by linarith
        refine ⟨?_, hgt⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
        linarith [min_le_left (δ / 2) ((T - (t₀ : ℝ)) / 2)]
      have hx_step : (x t₀, x (γ s₁)) ∈ U :=
        hU_symm.symm _ _ (SetRel.mem_ball.mp (mem_preimage.mp (hδ_sub hγs₁_mem).1))
      have hy_step : (y s₁, y t₀) ∈ U :=
        SetRel.mem_ball.mp (mem_preimage.mp (hδ_sub hs₁_mem).2)
      exact hVV ⟨y s₁, hUU ⟨x (γ s₁), hx_step, hγU s₁⟩,
        hUU ⟨y s₁, refl_mem_uniformity hU, hy_step⟩⟩
  infer_instance

end EndpointAndSeparation

section EvalDualAlgebra

variable {T : ℝ} {N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [ContinuousSMul ℝ N]

/-- Dual evaluation at $0 \in N$ is the zero linear map on `SkorokhodIcc T (StrongDual ℝ N)`. -/
@[simp, grind =]
lemma evalDual_zero :
    (evalDual (T := T) (0 : N) : SkorokhodIcc T (StrongDual ℝ N) →ₗ[ℝ] SkorokhodIcc T ℝ) = 0 := by
  ext X t; simp

/-- Dual evaluation `evalDual` is additive in the test vector $x \in N$. -/
@[simp, grind =]
lemma evalDual_add (x y : N) :
    evalDual (T := T) (x + y) = evalDual (T := T) x + evalDual (T := T) y := by
  ext X t; simp

/-- Dual evaluation `evalDual` commutes with negation of the test vector $x \in N$. -/
@[simp, grind =]
lemma evalDual_neg (x : N) :
    evalDual (T := T) (-x) = -evalDual (T := T) x := by
  ext X t; simp

/-- Dual evaluation `evalDual` commutes with real scalar multiplication of the test vector
$x \in N$. -/
@[simp, grind =]
lemma evalDual_smul (c : ℝ) (x : N) :
    evalDual (T := T) (c • x) = c • evalDual (T := T) x := by
  ext X t; simp

/-- Dual evaluation at $x \in N$ maps a constant functional path `SkorokhodIcc.const φ` to the
constant real path `SkorokhodIcc.const (φ x)`. -/
@[simp, grind =]
lemma evalDual_const (x : N) (φ : StrongDual ℝ N) :
    evalDual (T := T) x (SkorokhodIcc.const φ) = SkorokhodIcc.const (φ x) := by
  ext _t; simp

end EvalDualAlgebra

end SkorokhodIcc

section ForwardTightness

/-- **Forward coordinatewise tightness in $D([0, T], N')$**: if an indexed family of Borel measures
$\{\mu_i\}_{i \in \iota}$ on `SkorokhodIcc T (StrongDual ℝ N)` is tight, then for every test vector
$x \in N$, the pushforward family $\{(\mathrm{evalDual}\;x)_\# \mu_i\}_{i \in \iota}$ on
`SkorokhodIcc T ℝ` is tight. Proved unconditionally under standard Lean axioms for any real
topological vector space $N$ with continuous scalar multiplication and any $T \in \mathbb{R}$. -/
theorem isTightMeasureSet_map_evalDual_of_isTightMeasureSet
    {ι N : Type*} [AddCommGroup N] [Module ℝ N] [TopologicalSpace N] [ContinuousSMul ℝ N]
    {T : ℝ} {μ : ι → Measure (SkorokhodIcc T (StrongDual ℝ N))}
    (h : IsTightMeasureSet (Set.range μ)) (x : N) :
    IsTightMeasureSet (Set.range fun i : ι ↦ (μ i).map (SkorokhodIcc.evalDual x)) := by
  have hmap := h.map (SkorokhodIcc.continuous_evalDual (T := T) x)
  rwa [← Set.range_comp] at hmap

end ForwardTightness

/-! ### Part 2: Mitoma–Jakubowski Tightness and Sequential Relative Compactness -/

section MitomaStepHelper

private lemma nuclear_lift_dist_le
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N] [IsTopologicalAddGroup N]
    {T : ℝ} (hT : 0 < T)
    {q q₂ : Seminorm ℝ N} (hq_cont : Continuous q) (hq₂_cont : Continuous q₂)
    {T₁ : q₂.LocalCompletion →L[ℝ] q.LocalCompletion}
    (hT₁_eq : ∀ x : N, T₁ (q₂.toLocalCompletion x) = q.toLocalCompletion x)
    {a : ℕ → ℝ} {f_m : ℕ → StrongDual ℝ q₂.LocalCompletion} {y_m : ℕ → q.LocalCompletion}
    (ha : Summable fun n ↦ ‖a n‖) (hf_m : ∀ n, ‖f_m n‖ ≤ 1) (hy_m : ∀ n, ‖y_m n‖ ≤ 1)
    (hT₁_sum : ∀ x, HasSum (fun n ↦ a n • (f_m n) x • y_m n) (T₁ x))
    {R M_target : ℝ} (hR_pos : 0 < R) (hM_target_pos : 0 < M_target)
    {M : ℕ} (htail_le : 2 * R * ∑' m : ℕ, ‖a (m + M)‖ ≤ M_target / 4)
    {x_m : ℕ → N}
    (hx_m : ∀ m, ‖y_m m - q.toLocalCompletion (x_m m)‖ ≤
      M_target / (8 * R * ((∑ j ∈ Finset.range M, ‖a j‖) + 1)))
    {X : SkorokhodIcc T (StrongDual ℝ N)}
    (hX_bnd : ∀ (t : Icc (0 : ℝ) T) (x : N), |X t x| ≤ R * q x)
    {Y : SkorokhodIcc 1 (StrongDual ℝ q₂.LocalCompletion)}
    (hYX : SkorokhodIcc.map (PaperLib.Seminorm.strongDualPrecompCLM hq₂_cont)
      (PaperLib.Seminorm.strongDualPrecompCLM hq₂_cont).continuous Y =
        PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X)
    (u v : unitInterval) :
    dist (Y u) (Y v) ≤
      (∑ m : Fin M, |(PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X) u
        (‖a m.1‖ • x_m m.1) -
        (PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X) v (‖a m.1‖ • x_m m.1)|) +
          M_target / 2 := by
  let X₁ := PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X
  let A_tot : ℝ := ∑ m ∈ Finset.range M, ‖a m‖
  have hA_tot_nn : 0 ≤ A_tot := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hι_inj : Function.Injective (PaperLib.Seminorm.strongDualPrecompCLM hq₂_cont) :=
    PaperLib.Seminorm.strongDualPrecompCLM_injective hq₂_cont
  obtain ⟨ψu, hψu_ball, hψu_eq⟩ := PaperLib.Seminorm.exists_mem_closedBall_strongDualPrecompCLM_eq
    hq_cont (X₁ u) hR_pos.le fun x ↦ hX_bnd (iccZeroOneOrderIso T hT u) x
  obtain ⟨ψv, hψv_ball, hψv_eq⟩ := PaperLib.Seminorm.exists_mem_closedBall_strongDualPrecompCLM_eq
    hq_cont (X₁ v) hR_pos.le fun x ↦ hX_bnd (iccZeroOneOrderIso T hT v) x
  have hY_eq : ∀ (t : unitInterval) (ψ : StrongDual ℝ q.LocalCompletion),
      PaperLib.Seminorm.strongDualPrecompCLM hq_cont ψ = X₁ t →
      Y t = ContinuousLinearMap.precomp ℝ T₁ ψ := fun t ψ hψ ↦ hι_inj (by
    have h1 : (PaperLib.Seminorm.strongDualPrecompCLM hq₂_cont) (Y t) = X₁ t := by
      simpa [SkorokhodIcc.map_apply, X₁, PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne_apply]
        using congrArg (fun f : SkorokhodIcc 1 (StrongDual ℝ N) ↦ f t) hYX
    rw [h1, ← hψ]; ext x
    simp [PaperLib.Seminorm.strongDualPrecompCLM_apply, hT₁_eq x])
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (half_pos hM_target_pos).le) fun w ↦ ?_
  rw [sub_apply, hY_eq u ψu hψu_eq, hY_eq v ψv hψv_eq, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← sub_apply]
  have hψdiff_norm : ‖ψu - ψv‖ ≤ 2 * R := (norm_sub_le _ _).trans (by
    linarith [show ‖ψu‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hψu_ball,
      show ‖ψv‖ ≤ R by simpa [Metric.mem_closedBall, dist_zero_right] using hψv_ball])
  have hy_bnd : ∀ m : ℕ, |(ψu - ψv) (y_m m)| ≤ 2 * R := fun m ↦
    ((ψu - ψv).le_opNorm _).trans ((mul_le_mul hψdiff_norm (hy_m m) (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _))
  have hseries : HasSum (fun m : ℕ ↦ a m * f_m m w * (ψu - ψv) (y_m m)) ((ψu - ψv) (T₁ w)) :=
    ((hT₁_sum w).map (ψu - ψv) (ψu - ψv).continuous).congr_fun fun m ↦ by
      dsimp only [Function.comp_apply]; rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have habs_sum : Summable fun m : ℕ ↦ ‖a m‖ * ‖w‖ * (2 * R) :=
    (ha.mul_right ‖w‖).mul_right (2 * R)
  have hnorm_sum : Summable fun m : ℕ ↦ |a m * f_m m w * (ψu - ψv) (y_m m)| :=
    habs_sum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ by
      rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        (((Real.norm_eq_abs _).symm.trans_le ((f_m m).le_opNorm w)).trans
          ((mul_le_mul_of_nonneg_right (hf_m m) (norm_nonneg w)).trans_eq (one_mul _)))
        (abs_nonneg _)) (hy_bnd m) (abs_nonneg _) (by positivity)
  have hs1 : Summable fun m : ℕ ↦ ‖a m‖ * |(ψu - ψv) (y_m m)| :=
    (ha.mul_right (2 * R)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦
      mul_le_mul_of_nonneg_left (hy_bnd m) (norm_nonneg _)
  have hsum_mid : Summable fun m : ℕ ↦ ‖w‖ * (‖a m‖ * |(ψu - ψv) (y_m m)|) :=
    habs_sum.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ by
      calc ‖w‖ * (‖a m‖ * |(ψu - ψv) (y_m m)|) ≤ ‖w‖ * (‖a m‖ * (2 * R)) := by
            gcongr; exact hy_bnd m
        _ = ‖a m‖ * ‖w‖ * (2 * R) := by ring
  have htsum_le : |(ψu - ψv) (T₁ w)| ≤
      ‖w‖ * (∑ m ∈ Finset.range M, ‖a m‖ * |(ψu - ψv) (y_m m)| +
        2 * R * ∑' m : ℕ, ‖a (m + M)‖) := calc
    |(ψu - ψv) (T₁ w)| ≤ ∑' m : ℕ, |a m * f_m m w * (ψu - ψv) (y_m m)| := by
          have hg_norm : Summable fun m : ℕ ↦ ‖a m * f_m m w * (ψu - ψv) (y_m m)‖ := by
            simpa only [Real.norm_eq_abs] using hnorm_sum
          rw [← hseries.tsum_eq, ← Real.norm_eq_abs]
          exact (norm_tsum_le_tsum_norm hg_norm).trans_eq (tsum_congr fun _ ↦ Real.norm_eq_abs _)
    _ ≤ ∑' m : ℕ, ‖w‖ * (‖a m‖ * |(ψu - ψv) (y_m m)|) :=
          hnorm_sum.tsum_le_tsum (fun m ↦ by
            rw [abs_mul, abs_mul, Real.norm_eq_abs (a m)]
            have hfw : |f_m m w| ≤ ‖w‖ :=
              ((Real.norm_eq_abs _).symm.trans_le ((f_m m).le_opNorm w)).trans
                ((mul_le_mul_of_nonneg_right (hf_m m) (norm_nonneg w)).trans_eq (one_mul _))
            calc |a m| * |f_m m w| * |(ψu - ψv) (y_m m)|
                ≤ |a m| * ‖w‖ * |(ψu - ψv) (y_m m)| := by gcongr
              _ = ‖w‖ * (|a m| * |(ψu - ψv) (y_m m)|) := by ring) hsum_mid
    _ = ‖w‖ * (∑ m ∈ Finset.range M, ‖a m‖ * |(ψu - ψv) (y_m m)| +
          ∑' m : ℕ, ‖a (m + M)‖ * |(ψu - ψv) (y_m (m + M))|) := by
          rw [tsum_mul_left, hs1.sum_add_tsum_nat_add M]
    _ ≤ ‖w‖ * (∑ m ∈ Finset.range M, ‖a m‖ * |(ψu - ψv) (y_m m)| +
          2 * R * ∑' m : ℕ, ‖a (m + M)‖) := by
          gcongr
          rw [← tsum_mul_left]
          exact Summable.tsum_le_tsum
            (fun m ↦ (mul_le_mul_of_nonneg_left (hy_bnd _) (norm_nonneg _)).trans_eq
              (mul_comm _ _))
            (hs1.comp_injective (add_left_injective M))
            ((ha.comp_injective (add_left_injective M)).mul_left _)
  have hhead : ∑ m ∈ Finset.range M, ‖a m‖ * |(ψu - ψv) (y_m m)| ≤
      (∑ m : Fin M, |X₁ u (‖a m.1‖ • x_m m.1) - X₁ v (‖a m.1‖ • x_m m.1)|) + M_target / 4 := by
    have hstep_m : ∀ m : ℕ, ‖a m‖ * |(ψu - ψv) (y_m m)| ≤
        ‖a m‖ * |X₁ u (x_m m) - X₁ v (x_m m)| +
          ‖a m‖ * (2 * R * (M_target / (8 * R * (A_tot + 1)))) := fun m ↦ by
      have hqx : (ψu - ψv) (q.toLocalCompletion (x_m m)) = X₁ u (x_m m) - X₁ v (x_m m) := by
        rw [sub_apply, ← PaperLib.Seminorm.strongDualPrecompCLM_apply hq_cont,
          ← PaperLib.Seminorm.strongDualPrecompCLM_apply hq_cont, hψu_eq, hψv_eq]
      have htri : |(ψu - ψv) (y_m m)| ≤
          |X₁ u (x_m m) - X₁ v (x_m m)| + 2 * R * (M_target / (8 * R * (A_tot + 1))) := calc
        |(ψu - ψv) (y_m m)| = |(ψu - ψv) (q.toLocalCompletion (x_m m)) +
            (ψu - ψv) (y_m m - q.toLocalCompletion (x_m m))| := by rw [← map_add, add_sub_cancel]
        _ ≤ |X₁ u (x_m m) - X₁ v (x_m m)| +
              ‖ψu - ψv‖ * ‖y_m m - q.toLocalCompletion (x_m m)‖ := by
            rw [← hqx]; exact (abs_add_le _ _).trans (add_le_add le_rfl ((ψu - ψv).le_opNorm _))
        _ ≤ |X₁ u (x_m m) - X₁ v (x_m m)| + 2 * R * (M_target / (8 * R * (A_tot + 1))) :=
            add_le_add le_rfl (mul_le_mul hψdiff_norm (hx_m m) (norm_nonneg _) (by positivity))
      calc ‖a m‖ * |(ψu - ψv) (y_m m)| ≤ ‖a m‖ * _ := mul_le_mul_of_nonneg_left htri (norm_nonneg _)
        _ = _ := by ring
    calc ∑ m ∈ Finset.range M, ‖a m‖ * |(ψu - ψv) (y_m m)|
        ≤ ∑ m ∈ Finset.range M, ‖a m‖ * |X₁ u (x_m m) - X₁ v (x_m m)| +
            A_tot * (2 * R * (M_target / (8 * R * (A_tot + 1)))) := by
          dsimp only [A_tot]
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun m _ ↦ hstep_m m
      _ ≤ (∑ m : Fin M, |X₁ u (‖a m.1‖ • x_m m.1) - X₁ v (‖a m.1‖ • x_m m.1)|) + M_target / 4 := by
          gcongr
          · rw [← Fin.sum_univ_eq_sum_range (fun m ↦ ‖a m‖ * |X₁ u (x_m m) - X₁ v (x_m m)|)]
            exact (Finset.sum_congr rfl fun m _ ↦ by
              rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul,
                abs_of_nonneg (norm_nonneg _)]).le
          · rw [show A_tot * (2 * R * (M_target / (8 * R * (A_tot + 1)))) =
                (A_tot / (A_tot + 1)) * (M_target / 4) by field_simp; ring]
            exact mul_le_of_le_one_left (by positivity)
              ((div_le_one (by positivity)).mpr (by linarith))
  rw [Real.norm_eq_abs]
  dsimp only [X₁] at hhead
  have hcomb : ∑ m ∈ Finset.range M, ‖a m‖ * |(ψu - ψv) (y_m m)| +
      2 * R * ∑' m : ℕ, ‖a (m + M)‖ ≤
      (∑ m : Fin M, |(PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X) u
        (‖a m.1‖ • x_m m.1) -
        (PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X) v (‖a m.1‖ • x_m m.1)|) +
          M_target / 2 :=
    (add_le_add hhead htail_le).trans_eq (by ring)
  exact htsum_le.trans
    ((mul_le_mul_of_nonneg_left hcomb (norm_nonneg _)).trans_eq (mul_comm _ _))

private lemma exists_stepModulus_event_of_nuclear
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsTopologicalAddGroup N] [ContinuousSMul ℝ N]
    [IsFrechetSpace ℝ N]
    {T : ℝ} (hT : 0 < T) (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)))
    (htight : ∀ x : N, IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x)))
    {q q₂ : Seminorm ℝ N} (hq_cont : Continuous q) (hq₂_cont : Continuous q₂)
    (hle : q ≤ q₂)
    (hT₁_nuc : Seminorm.localLinkingOfLe hle ∈
      TauCeti.nuclearOperators ℝ q₂.LocalCompletion q.LocalCompletion)
    {R : ℝ} (hR_pos : 0 < R) (A₁ : Set (SkorokhodIcc T (StrongDual ℝ N)))
    (hA₁_bound : ∀ X ∈ A₁, ∀ (t : Icc (0 : ℝ) T) (x : N), |X t x| ≤ R * q x)
    {ε₁ : ℝ≥0∞} (hε₁_pos : 0 < ε₁) (r : ℕ) :
    ∃ (δ_r : ℝ) (A₂ : Set (SkorokhodIcc T (StrongDual ℝ N))),
      0 < δ_r ∧ δ_r < 1 / 4 ∧ MeasurableSet A₂ ∧
      (∀ n : ℕ, (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) A₂ᶜ ≤
        ε₁ * (1 / 2 : ℝ≥0∞) ^ (r + 1)) ∧
      ∀ (X : SkorokhodIcc T (StrongDual ℝ N)), X ∈ A₁ → X ∈ A₂ →
        ∀ (Y : SkorokhodIcc 1 (StrongDual ℝ q₂.LocalCompletion)),
          SkorokhodIcc.map (PaperLib.Seminorm.strongDualPrecompCLM hq₂_cont)
            (PaperLib.Seminorm.strongDualPrecompCLM hq₂_cont).continuous Y =
              PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X →
          PaperLib.ProbabilityTheory.SkorokhodIcc.stepModulus Y δ_r < 1 / ((r : ℝ) + 1) := by
  classical
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.polynormableSpace (𝕜 := ℝ) (E := N)
  obtain ⟨a, f_m, y_m, ha, hf_m, hy_m, hT₁_sum⟩ :=
    TauCeti.mem_nuclearOperators_iff_exists_unit_hasSum.1 hT₁_nuc
  let M_target : ℝ := (1 / ((r : ℝ) + 1)) / 5
  have hM_target_pos : 0 < M_target := by positivity
  obtain ⟨M₀, hM₀⟩ := ((ha.hasSum.tendsto_sum_nat).eventually
    (Metric.ball_mem_nhds _ (show 0 < M_target / (8 * R) by positivity))).exists
  let M : ℕ := M₀ + 1
  have htail_le : 2 * R * ∑' m : ℕ, ‖a (m + M)‖ ≤ M_target / 4 := by
    have hdecomp₀ := ha.sum_add_tsum_nat_add M₀
    have htsum_eq : ∑' m : ℕ, ‖a (m + M)‖ ≤ ∑' m : ℕ, ‖a (m + M₀)‖ := by
      have h1 : ∑' m : ℕ, ‖a (m + M₀)‖ = ‖a M₀‖ + ∑' m : ℕ, ‖a (m + M)‖ := by
        simpa only [Function.comp_apply, zero_add, add_comm 1 M₀, add_assoc, M] using
          (ha.comp_injective (add_left_injective M₀)).tsum_eq_zero_add
      linarith [norm_nonneg (a M₀)]
    have hlt₀ : ∑' m : ℕ, ‖a (m + M₀)‖ < M_target / (8 * R) := by
      have hball := Metric.mem_ball.mp hM₀
      have hnn : 0 ≤ ∑' m : ℕ, ‖a m‖ - ∑ m ∈ Finset.range M₀, ‖a m‖ := by
        linarith [show 0 ≤ ∑' m : ℕ, ‖a (m + M₀)‖ from tsum_nonneg fun _ ↦ norm_nonneg _]
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hnn] at hball
      linarith
    calc 2 * R * ∑' m : ℕ, ‖a (m + M)‖
        ≤ 2 * R * ∑' m : ℕ, ‖a (m + M₀)‖ := mul_le_mul_of_nonneg_left htsum_eq (by positivity)
      _ ≤ 2 * R * (M_target / (8 * R)) := mul_le_mul_of_nonneg_left hlt₀.le (by positivity)
      _ = M_target / 4 := by field_simp; ring
  let A_tot : ℝ := ∑ m ∈ Finset.range M, ‖a m‖
  have happrox : ∀ m : ℕ, ∃ x : N,
      ‖y_m m - q.toLocalCompletion x‖ ≤ M_target / (8 * R * (A_tot + 1)) := fun m ↦ by
    have hA_tot_nn : 0 ≤ A_tot := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp q.denseRange_toLocalCompletion (y_m m)
      (M_target / (8 * R * (A_tot + 1))) (by positivity)
    exact ⟨x, by simpa [dist_eq_norm, norm_sub_rev] using hx.le⟩
  choose x_m hx_m using happrox
  let v_m : Fin M → N := fun m ↦ ‖a m.1‖ • x_m m.1
  let η_r : ℝ := M_target / (8 * (M : ℝ))
  have hη_r_pos : 0 < η_r := by positivity
  let S_pair : Finset N :=
    Finset.image v_m Finset.univ ∪
      Finset.image (fun p : Fin M × Fin M ↦ v_m p.1 + v_m p.2) Finset.univ
  have hS_ne : S_pair.Nonempty := ⟨v_m ⟨0, Nat.succ_pos M₀⟩,
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let p_budget : ℝ≥0∞ := (ε₁ * (1 / 2 : ℝ≥0∞) ^ (r + 1)) / ((S_pair.card : ℝ≥0∞) + 1)
  have hp_budget_pos : 0 < p_budget := ENNReal.div_pos
    (mul_ne_zero hε₁_pos.ne' (pow_ne_zero _ (by norm_num)))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  have hδ_vec : ∀ w : N, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ n : ℕ,
      ((μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual w))
        { f : SkorokhodIcc T ℝ |
          η_r ≤ skorokhodStepModulus (skorokhodIccEquivD01 hT f) δ } ≤ p_budget := fun w ↦ by
    obtain ⟨δ, hδ0, hδ1, hδ⟩ :=
      PaperLib.MeasureTheory.IsTightMeasureSet.exists_skorokhodStepModulus_lt_of_skorokhodIcc
        hT (htight w) hη_r_pos hp_budget_pos
    exact ⟨δ, hδ0, hδ1, fun n ↦ hδ _ ⟨n, rfl⟩⟩
  choose δ_raw hδ_raw_pos hδ_raw_lt1 hδ_raw_le using hδ_vec
  let δ'_r : ℝ := min (1 / 2) (S_pair.inf' hS_ne δ_raw)
  have hδ'_pos : 0 < δ'_r := lt_min (by norm_num)
    ((Finset.lt_inf'_iff hS_ne).mpr fun w _ ↦ hδ_raw_pos w)
  have hδ'_le : δ'_r ≤ 1 / 2 := min_le_left _ _
  have hδ'_lt1 : δ'_r < 1 := hδ'_le.trans_lt (by norm_num)
  let δ_r : ℝ := δ'_r / 4
  have hδ_r_pos : 0 < δ_r := by positivity
  have hδ_r_lt4 : δ_r < 1 / 4 := by dsimp only [δ_r]; linarith
  have h4δ : 4 * δ_r = δ'_r := by dsimp only [δ_r]; ring
  let A₂ : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
    ⋂ w : S_pair, { X | skorokhodStepModulus
      (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual w.1 X)) δ'_r < η_r }
  have hA₂_meas : MeasurableSet A₂ := MeasurableSet.iInter fun w ↦
    ((isOpen_skorokhodStepModulus_lt hδ'_lt1 η_r).preimage
      ((skorokhodIccEquivD01 hT).continuous.comp
        (SkorokhodIcc.continuous_evalDual w.1))).measurableSet
  have hA₂_prob : ∀ n : ℕ, (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) A₂ᶜ ≤
      ε₁ * (1 / 2 : ℝ≥0∞) ^ (r + 1) := fun n ↦ by
    have hcomp : A₂ᶜ = ⋃ w ∈ S_pair, { X : SkorokhodIcc T (StrongDual ℝ N) |
        η_r ≤ skorokhodStepModulus
          (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual w X)) δ'_r } := by ext X; simp [A₂]
    rw [hcomp]
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ w ∈ S_pair, (μ n : Measure _) { X : SkorokhodIcc T (StrongDual ℝ N) |
        η_r ≤ skorokhodStepModulus
          (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual w X)) δ'_r } ≤ p_budget := fun w hw ↦ by
      have hmset : MeasurableSet { f : SkorokhodIcc T ℝ |
          η_r ≤ skorokhodStepModulus (skorokhodIccEquivD01 hT f) (δ_raw w) } := by
        convert ((isOpen_skorokhodStepModulus_lt (hδ_raw_lt1 w) η_r).preimage
          (skorokhodIccEquivD01 hT).continuous).isClosed_compl.measurableSet using 1
        ext f; simp
      calc (μ n : Measure _) { X | η_r ≤ skorokhodStepModulus
              (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual w X)) δ'_r }
          ≤ (μ n : Measure _) ((SkorokhodIcc.evalDual w) ⁻¹' { f |
              η_r ≤ skorokhodStepModulus (skorokhodIccEquivD01 hT f) (δ_raw w) }) :=
            measure_mono fun _ hX ↦ hX.trans
              (skorokhodStepModulus_mono _ ((min_le_right _ _).trans (Finset.inf'_le δ_raw hw)))
        _ = ((μ n : Measure _).map (SkorokhodIcc.evalDual w)) { f |
              η_r ≤ skorokhodStepModulus (skorokhodIccEquivD01 hT f) (δ_raw w) } :=
            (Measure.map_apply (SkorokhodIcc.measurable_evalDual w) hmset).symm
        _ ≤ p_budget := hδ_raw_le w n
    calc ∑ w ∈ S_pair, _ ≤ ∑ _w ∈ S_pair, p_budget := Finset.sum_le_sum hterm
      _ = (S_pair.card : ℝ≥0∞) * p_budget := by simp
      _ ≤ ((S_pair.card : ℝ≥0∞) + 1) * p_budget :=
          mul_le_mul_of_nonneg_right le_self_add bot_le
      _ = ε₁ * (1 / 2 : ℝ≥0∞) ^ (r + 1) := by
          dsimp only [p_budget]; exact ENNReal.mul_div_cancel (by positivity)
            (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩)
  refine ⟨δ_r, A₂, hδ_r_pos, hδ_r_lt4, hA₂_meas, hA₂_prob, fun X hXA₁ hXA₂ Y hYX ↦ ?_⟩
  let X₁ := PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X
  have hY_dist := nuclear_lift_dist_le hT hq_cont hq₂_cont
    (fun x ↦ Seminorm.localLinkingOfLe_apply_toLocalCompletion hle x)
    ha hf_m hy_m hT₁_sum hR_pos hM_target_pos htail_le hx_m (hA₁_bound X hXA₁) hYX
  have hstep_mod_w : ∀ w ∈ S_pair,
      skorokhodStepModulus (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual w X)) δ'_r < η_r :=
    fun w hw ↦ Set.mem_iInter.mp hXA₂ ⟨w, hw⟩
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hMη_single : (M : ℝ) * η_r = M_target / 8 := by
    dsimp only [η_r]; field_simp [hM_ne]
  have hmod3 : PaperLib.ProbabilityTheory.SkorokhodIcc.modulus3 Y (3 * δ_r) ≤ M_target := by
    refine PaperLib.ProbabilityTheory.SkorokhodIcc.modulus3_le hM_target_pos.le
      fun t₁ t t₂ h1 h2 hlen ↦ ?_
    let a_c : Fin M → ℝ := fun m ↦ X₁ t (v_m m) - X₁ t₁ (v_m m)
    let b_c : Fin M → ℝ := fun m ↦ X₁ t₂ (v_m m) - X₁ t (v_m m)
    have hlen' : (t₂ : ℝ) - (t₁ : ℝ) ≤ δ'_r := hlen.trans (by rw [← h4δ]; linarith)
    have h1_c : ∀ m ∈ (Finset.univ : Finset (Fin M)), min |a_c m| |b_c m| ≤ η_r := fun m _ ↦ by
      simpa [a_c, b_c, X₁] using (min_abs_sub_le_skorokhodModulus3
        (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (v_m m) X)) h1 h2 hlen').trans
        (PaperLib.ProbabilityTheory.skorokhodModulus3_le_of_skorokhodStepModulus_lt
          hδ'_lt1 (hstep_mod_w (v_m m)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    have h2_c : ∀ m ∈ (Finset.univ : Finset (Fin M)), ∀ j ∈ (Finset.univ : Finset (Fin M)),
        m ≠ j → min |a_c m + a_c j| |b_c m + b_c j| ≤ η_r := fun m _ j _ _ ↦ by
      simpa [a_c, b_c, X₁, map_add, add_sub_add_comm] using (min_abs_sub_le_skorokhodModulus3
        (skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (v_m m + v_m j) X)) h1 h2 hlen').trans
        (PaperLib.ProbabilityTheory.skorokhodModulus3_le_of_skorokhodStepModulus_lt
          hδ'_lt1 (hstep_mod_w (v_m m + v_m j)
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (m, j))))))
    have hpair := PaperLib.ProbabilityTheory.SkorokhodIcc.min_sup_abs_le_two_mul_of_pair
      Finset.univ a_c b_c hη_r_pos.le h1_c h2_c
    by_cases ha_all : ∀ m : Fin M, |a_c m| ≤ 2 * η_r
    · refine (min_le_left _ _).trans ((hY_dist t t₁).trans ?_)
      have hsum_a : ∑ m : Fin M, |a_c m| ≤ (M : ℝ) * (2 * η_r) :=
        (Finset.sum_le_sum fun m _ ↦ ha_all m).trans_eq (by simp)
      linarith
    · push Not at ha_all; rcases ha_all with ⟨m₀, _⟩
      refine (min_le_right _ _).trans ((hY_dist t₂ t).trans ?_)
      have hb_all : ∀ j : Fin M, |b_c j| ≤ 2 * η_r := fun j ↦ by
        rcases min_cases |a_c m₀| |b_c j| with ⟨_, _h⟩ | ⟨_h, _⟩ <;>
          linarith [hpair m₀ (Finset.mem_univ _) j (Finset.mem_univ _)]
      have hsum_b : ∑ j : Fin M, |b_c j| ≤ (M : ℝ) * (2 * η_r) :=
        (Finset.sum_le_sum fun j _ ↦ hb_all j).trans_eq (by simp)
      linarith
  have h0_mod : ∀ s : unitInterval, (s : ℝ) < 2 * δ_r → dist (Y s) (Y 0) ≤ M_target := fun s hs ↦ by
    refine (hY_dist s 0).trans ?_
    have hsum : ∑ m : Fin M, |X₁ s (v_m m) - X₁ 0 (v_m m)| ≤ (M : ℝ) * η_r :=
      (Finset.sum_le_sum fun m _ ↦ by
        simpa [X₁] using (PaperLib.ProbabilityTheory.abs_sub_zero_lt_of_skorokhodStepModulus_lt
          hδ'_pos hδ'_lt1 (hstep_mod_w (v_m m)
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
          s (hs.trans_le (by rw [← h4δ]; linarith))).le).trans_eq (by simp)
    linarith
  have h1_mod : ∀ s : unitInterval, 1 - 4 * δ_r ≤ (s : ℝ) → s < 1 →
      dist (Y s) (Y ⟨1 - 4 * δ_r, by linarith, by linarith⟩) ≤ M_target := fun s hs1 hs2 ↦ by
    refine (hY_dist s ⟨1 - 4 * δ_r, by linarith, by linarith⟩).trans ?_
    have hsum : ∑ m : Fin M, |X₁ s (v_m m) -
        X₁ ⟨1 - 4 * δ_r, by linarith, by linarith⟩ (v_m m)| ≤ (M : ℝ) * η_r :=
      (Finset.sum_le_sum fun m _ ↦ by
        simpa [X₁, h4δ] using
          (PaperLib.ProbabilityTheory.abs_sub_one_sub_lt_of_skorokhodStepModulus_lt
            hδ'_pos hδ'_lt1 (hstep_mod_w (v_m m)
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
            s (by rw [← h4δ]; exact hs1) hs2).le).trans_eq (by simp)
    linarith
  have htarget_lt : 4 * M_target < 1 / ((r : ℝ) + 1) := by
    have hpos : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
    dsimp only [M_target]; linarith
  exact (PaperLib.ProbabilityTheory.SkorokhodIcc.stepModulus_le_of_modulus3 Y hδ_r_pos hδ_r_lt4
    hM_target_pos.le hmod3 h0_mod h1_mod).trans_lt htarget_lt

end MitomaStepHelper

section MitomaPillar

/-- **Mitoma's tightness criterion on $D([0, T], N'_\beta)$**
(Mitoma, *Ann. Probab.* **11** (1983), 989–999, Theorem 4.1):
let $N$ be a real nuclear Fréchet space, let $T > 0$, and let
$\mu : \mathbb{N} \to \mathrm{ProbabilityMeasure}(D([0, T], N'_\beta))$ be a sequence of Borel
probability measures on `SkorokhodIcc T (StrongDual ℝ N)` equipped with the strong dual topology on
`StrongDual ℝ N` and the Skorokhod $J_1$ uniformity. If for every test vector $x \in N$ the real
coordinate pushforward sequence $\{(\mathrm{evalDual}\;x)_\# \mu_n\}_{n \in \mathbb{N}}$ is tight
in $D([0, T], \mathbb{R})$, then $\{\mu_n\}_{n \in \mathbb{N}}$ is tight in
`SkorokhodIcc T (StrongDual ℝ N)`. -/
theorem mitoma_tightness_skorokhodIcc
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)))
    (htight : ∀ x : N, IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x))) :
    IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))) := by
  classical
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.polynormableSpace (𝕜 := ℝ) (E := N)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let ε₁ : ℝ≥0∞ := min (ε / 4) (1 / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) (by norm_num)
  let η₀ : ℝ≥0∞ := ε₁ / 108
  have hη₀_pos : 0 < η₀ := ENNReal.div_pos hε₁_pos.ne' (by norm_num : (108 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨h, h_mono, h_ws, h_hilb, h_nuc⟩ :=
    PaperLib.IsNuclearSpace.exists_monotone_hilbert_nuclear_seminorms_of_isFrechetSpace
      (𝕜 := ℝ) (E := N)
  obtain ⟨k₀, R, A₁, hR_pos, _, hA₁_prob, hA₁_bound⟩ :=
    PaperLib.ProbabilityTheory.exists_uniform_seminorm_bound_of_tight_evalDual
      hT μ htight h_ws h_mono h_hilb h_nuc hη₀_pos
  let q := h (k₀ + 1)
  let q₂ := h (k₀ + 2)
  have hq_cont : Continuous q := h_ws.continuous_seminorm (k₀ + 1)
  have hq₂_cont : Continuous q₂ := h_ws.continuous_seminorm (k₀ + 2)
  let T₁ : q₂.LocalCompletion →L[ℝ] q.LocalCompletion :=
    Seminorm.localLinkingOfLe (h_mono (Nat.le_succ (k₀ + 1)))
  have hT₁_nuc : T₁ ∈ TauCeti.nuclearOperators ℝ q₂.LocalCompletion q.LocalCompletion :=
    h_nuc (k₀ + 1)
  let K_ball : Set (StrongDual ℝ q₂.LocalCompletion) :=
    closure ((ContinuousLinearMap.precomp ℝ T₁ :
      StrongDual ℝ q.LocalCompletion →L[ℝ] StrongDual ℝ q₂.LocalCompletion) ''
      Metric.closedBall 0 R)
  have hK_ball : IsCompact K_ball :=
    PaperLib.LocallyConvex.isCompact_closure_precomp_image_closedBall hT₁_nuc R
  let ι : StrongDual ℝ q₂.LocalCompletion →L[ℝ] StrongDual ℝ N :=
    PaperLib.Seminorm.strongDualPrecompCLM hq₂_cont
  have hι_uc : UniformContinuous ι :=
    uniformContinuous_of_continuousAt_zero _ ι.continuous.continuousAt
  have hι_inj : Function.Injective ι := PaperLib.Seminorm.strongDualPrecompCLM_injective hq₂_cont
  have hstep_r : ∀ r : ℕ, ∃ (δ_r : ℝ) (A₂ : Set (SkorokhodIcc T (StrongDual ℝ N))),
      0 < δ_r ∧ δ_r < 1 / 4 ∧ MeasurableSet A₂ ∧
      (∀ n : ℕ, (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) A₂ᶜ ≤
        ε₁ * (1 / 2 : ℝ≥0∞) ^ (r + 1)) ∧
      ∀ (X : SkorokhodIcc T (StrongDual ℝ N)), X ∈ A₁ → X ∈ A₂ →
        ∀ (Y : SkorokhodIcc 1 (StrongDual ℝ q₂.LocalCompletion)),
          SkorokhodIcc.map ι ι.continuous Y =
              PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X →
          PaperLib.ProbabilityTheory.SkorokhodIcc.stepModulus Y δ_r < 1 / ((r : ℝ) + 1) :=
    fun r ↦ exists_stepModulus_event_of_nuclear hT μ htight hq_cont hq₂_cont
      (h_mono (Nat.le_succ (k₀ + 1))) hT₁_nuc hR_pos A₁ hA₁_bound hε₁_pos r
  choose δ_r A₂ hδ_r_pos hδ_r_lt4 _hA₂_meas hA₂_prob hstep_bound using hstep_r
  let A : Set (SkorokhodIcc T (StrongDual ℝ N)) := A₁ ∩ ⋂ r : ℕ, A₂ r
  let A_lift : Set (SkorokhodIcc 1 (StrongDual ℝ q₂.LocalCompletion)) :=
    { Y | (∀ t : unitInterval, Y t ∈ K_ball) ∧
      ∀ r : ℕ, PaperLib.ProbabilityTheory.SkorokhodIcc.stepModulus Y (δ_r r) < 1 / ((r : ℝ) + 1) }
  have hK_lift : IsCompact (closure A_lift) := by
    refine PaperLib.ProbabilityTheory.SkorokhodIcc.isCompact_closure_of_compact_eval_and_stepModulus
      hK_ball (fun _ hY t ↦ hY.1 t) fun η hη ↦ ?_
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hη
    exact ⟨δ_r r, hδ_r_pos r, (hδ_r_lt4 r).trans (by norm_num), fun _ hY ↦ (hY.2 r).trans hr⟩
  let K : Set (SkorokhodIcc T (StrongDual ℝ N)) :=
    (PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT).symm ''
      (SkorokhodIcc.map ι ι.continuous '' closure A_lift)
  refine ⟨K, (hK_lift.image (SkorokhodIcc.continuous_map_of_uniformContinuous hι_uc)).image
    (PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT).symm.continuous, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hA_sub : A ⊆ K := fun X hX ↦ by
    let X₁ := PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT X
    have hX₁_rng : ∀ t : unitInterval, X₁ t ∈ ι '' K_ball := fun t ↦ by
      obtain ⟨ψ, hψ_ball, hψ_eq⟩ :=
        PaperLib.Seminorm.exists_mem_closedBall_strongDualPrecompCLM_eq
          hq_cont (X₁ t) hR_pos.le fun x ↦ hA₁_bound X hX.1 (iccZeroOneOrderIso T hT t) x
      refine ⟨ContinuousLinearMap.precomp ℝ T₁ ψ, subset_closure ⟨ψ, hψ_ball, rfl⟩, ?_⟩
      rw [← hψ_eq]; ext x
      simp [ι, PaperLib.Seminorm.strongDualPrecompCLM_apply, T₁,
        Seminorm.localLinkingOfLe_apply_toLocalCompletion]
    obtain ⟨Y, hY_K, hY_map⟩ :=
      PaperLib.ProbabilityTheory.SkorokhodIcc.exists_lift_of_isCompact_range
        ι.continuous hι_inj hK_ball X₁ hX₁_rng
    exact ⟨X₁, ⟨Y, subset_closure ⟨hY_K, fun r ↦ hstep_bound r X hX.1 (Set.mem_iInter.mp hX.2 r)
      Y hY_map⟩, hY_map⟩,
      (PaperLib.ProbabilityTheory.skorokhodIccEquivIccOne hT).symm_apply_apply X⟩
  have hKc_sub : Kᶜ ⊆ A₁ᶜ ∪ ⋃ r : ℕ, (A₂ r)ᶜ := fun X hX ↦ by
    by_cases h1 : X ∈ A₁
    · right; rw [← Set.compl_iInter]; exact fun h2 ↦ hX (hA_sub ⟨h1, h2⟩)
    · exact Or.inl h1
  have hsum_half : ∑' r : ℕ, ε₁ * (1 / 2 : ℝ≥0∞) ^ (r + 1) ≤ ε₁ := by
    rw [ENNReal.tsum_mul_left]
    have h1 : (∑' r : ℕ, (1 / 2 : ℝ≥0∞) ^ (r + 1)) =
      (1 / 2 : ℝ≥0∞) * ∑' r : ℕ, (1 / 2 : ℝ≥0∞) ^ r := by
      simp_rw [pow_succ', ENNReal.tsum_mul_left]
    rw [h1, show (∑' r : ℕ, (1 / 2 : ℝ≥0∞) ^ r) = 2 by simp, one_div,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  calc (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))) Kᶜ
      ≤ (μ n : Measure _) (A₁ᶜ ∪ ⋃ r : ℕ, (A₂ r)ᶜ) := measure_mono hKc_sub
    _ ≤ (μ n : Measure _) A₁ᶜ + (μ n : Measure _) (⋃ r : ℕ, (A₂ r)ᶜ) := measure_union_le _ _
    _ ≤ 108 * η₀ + ∑' r : ℕ, ε₁ * (1 / 2 : ℝ≥0∞) ^ (r + 1) :=
        add_le_add (hA₁_prob n) ((measure_iUnion_le _).trans (tsum_le_tsum fun r ↦ hA₂_prob r n))
    _ ≤ ε₁ + ε₁ := add_le_add (by
        dsimp only [η₀]; rw [mul_comm,
          ENNReal.div_mul_cancel (by norm_num) (by norm_num)]) hsum_half
    _ = 2 * ε₁ := (two_mul _).symm
    _ ≤ ε := calc 2 * ε₁ ≤ 2 * (ε / 4) := by gcongr; exact min_le_left _ _
        _ ≤ ε := by
            rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul, ← mul_assoc]
            calc 2 * (2 * 2)⁻¹ * ε ≤ 1 * ε := by
                  gcongr
                  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)), ← mul_assoc,
                    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
                  exact ENNReal.inv_le_one.mpr (by norm_num)
              _ = ε := one_mul ε

/-- **Prokhorov–Jakubowski sequential relative compactness on $D([0, T], N'_\beta)$**
(Mitoma, *Ann. Probab.* **11** (1983), 989–999, Theorem 3.1; Jakubowski,
*Ann. Inst. H. Poincaré Probab. Statist.* **22** (1986), no. 3, 263–285, Theorem 4.6):
let $N$ be a real nuclear Fréchet space, let $T > 0$, and let
$\mu : \mathbb{N} \to \mathrm{ProbabilityMeasure}(D([0, T], N'_\beta))$ be a tight sequence of
Borel probability measures on `SkorokhodIcc T (StrongDual ℝ N)`. Then there exist a Borel
probability measure $\nu \in \mathrm{ProbabilityMeasure}(D([0, T], N'_\beta))$ and a strictly
increasing index sequence $\varphi : \mathbb{N} \to \mathbb{N}$ such that $\mu \circ \varphi \to
\nu$ weakly as $k \to \infty$. -/
theorem jakubowski_sequential_compactness_skorokhodIcc
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)))
    (htight : IsTightMeasureSet
      (Set.range fun n : ℕ ↦ (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))))) :
    ∃ (ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) (φ : ℕ → ℕ),
      StrictMono φ ∧ Filter.Tendsto (μ ∘ φ) Filter.atTop (𝓝 ν) := by
  classical
  have := IsFrechetSpace.isUniformAddGroup (𝕜 := ℝ) (E := N)
  have := IsFrechetSpace.polynormableSpace (𝕜 := ℝ) (E := N)
  have := PaperLib.IsNuclearSpace.separableSpace_of_isFrechetSpace (𝕜 := ℝ) (E := N)
  let α := SkorokhodIcc T (StrongDual ℝ N)
  let u : ℕ → ℝ≥0 := fun k ↦ (1 / 2 : ℝ≥0) ^ (k + 1)
  have hu_pos : ∀ k : ℕ, (0 : ℝ≥0∞) < (u k : ℝ≥0∞) := fun k ↦ by
    exact_mod_cast pow_pos (by norm_num : (0 : ℝ≥0) < 1 / 2) (k + 1)
  have hu_tend : Tendsto u atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hK_ex : ∀ k : ℕ, ∃ K : Set α, IsCompact K ∧ ∀ n : ℕ, (μ n : Measure α) Kᶜ ≤ u k :=
    fun k ↦ by
      obtain ⟨K, hK, hK_le⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight (u k : ℝ≥0∞) (hu_pos k)
      exact ⟨K, hK, fun n ↦ hK_le _ ⟨n, rfl⟩⟩
  choose K_raw hK_raw hK_le using hK_ex
  let K : ℕ → Set α := fun k ↦ ⋃ j ∈ Set.Iic k, K_raw j
  have hK_mono : Monotone K := fun _ _ h12 ↦
    Set.biUnion_mono (fun _ hj ↦ hj.trans h12) fun _ _ ↦ le_rfl
  have hK_comp : ∀ k : ℕ, IsCompact (K k) := fun k ↦
    (Set.finite_Iic k).isCompact_biUnion fun j _ ↦ hK_raw j
  let C : Set (ProbabilityMeasure α) := { ν | ∀ k : ℕ, ν (K k)ᶜ ≤ u k }
  have hC_cpt : IsCompact C :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu_tend hK_comp
      (Or.inr hK_mono)
  have hμ_mem : ∀ n : ℕ, μ n ∈ C := fun n k ↦ ENNReal.coe_le_coe.mp (by
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact (measure_mono (Set.compl_subset_compl.mpr
      (Set.subset_biUnion_of_mem (Set.mem_Iic.mpr le_rfl)))).trans (hK_le k n))
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq N
  let Φ : α → (ℕ → SkorokhodD01) := fun X r ↦
    skorokhodIccEquivD01 hT (SkorokhodIcc.evalDual (d r) X)
  have hΦ_cont : Continuous Φ := continuous_pi fun r ↦
    (skorokhodIccEquivD01 hT).continuous.comp (SkorokhodIcc.continuous_evalDual (d r))
  have hΦ_inj : Function.Injective Φ := fun X Y hXY ↦
    SkorokhodIcc.ext fun t ↦ ContinuousLinearMap.ext fun x ↦ by
      have hclosed : IsClosed { z : N | X t z = Y t z } :=
        isClosed_eq (X t).continuous (Y t).continuous
      have huniv : { z : N | X t z = Y t z } = Set.univ := by
        rw [← Set.univ_subset_iff, ← hd.closure_range]
        refine closure_minimal ?_ hclosed
        rintro _ ⟨r, rfl⟩
        simpa [Φ] using congrArg (fun f : ℕ → SkorokhodD01 ↦ f r ((iccZeroOneOrderIso T hT).symm t))
          hXY
      exact (Set.eq_univ_iff_forall.mp huniv) x
  let Ψ : ProbabilityMeasure α → ProbabilityMeasure (ℕ → SkorokhodD01) := fun ν ↦ ν.map Φ
  have hΨ_cont : Continuous Ψ := ProbabilityMeasure.continuous_map hΦ_cont
  have hsupp : ∀ ν ∈ C, (ν : Measure α) (⋃ k : ℕ, K k)ᶜ = 0 := fun ν hν ↦ by
    rw [Set.compl_iUnion]
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.tendsto_coe.mpr hu_tend) fun k ↦ ?_) bot_le
    calc (ν : Measure α) (⋂ j : ℕ, (K j)ᶜ) ≤ (ν : Measure α) (K k)ᶜ :=
          measure_mono (Set.iInter_subset _ k)
      _ ≤ (u k : ℝ≥0∞) := by
          rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
          exact ENNReal.coe_le_coe.mpr (hν k)
  have hΨ_inj : Set.InjOn Ψ C := fun ν₁ hν₁ ν₂ hν₂ hmap ↦
    ProbabilityMeasure.toMeasure_injective
      (PaperLib.MeasureTheory.eq_of_map_eq_of_isCompact_exhaustion hΦ_cont hΦ_inj hK_comp
        (hsupp ν₁ hν₁) (hsupp ν₂ hν₂)
        ((ProbabilityMeasure.toMeasure_map ν₁).symm.trans
          ((congrArg ProbabilityMeasure.toMeasure hmap).trans
            (ProbabilityMeasure.toMeasure_map ν₂))))
  obtain ⟨_, ⟨ν, hν_mem, rfl⟩, φ, hφ_mono, hφ_tend⟩ :=
    (hC_cpt.image hΨ_cont).isSeqCompact fun n ↦ ⟨μ n, hμ_mem n, rfl⟩
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
  let e_bij : C ≃ (Ψ '' C) := Equiv.Set.imageOfInjOn Ψ C hΨ_inj
  let homeo : C ≃ₜ (Ψ '' C) := Continuous.homeoOfEquivCompactToT2 (f := e_bij)
    ((hΨ_cont.comp continuous_subtype_val).subtype_mk _)
  let μC : ℕ → C := fun n ↦ ⟨μ n, hμ_mem n⟩
  let νC : C := ⟨ν, hν_mem⟩
  have htend_img : Tendsto (fun k ↦ homeo (μC (φ k))) atTop (𝓝 (homeo νC)) :=
    tendsto_subtype_rng.mpr hφ_tend
  have htend_C : Tendsto (μC ∘ φ) atTop (𝓝 νC) := by
    simpa [Function.comp_def, homeo.symm_apply_apply] using
      (homeo.symm.continuous.tendsto (homeo νC)).comp htend_img
  exact ⟨ν, φ, hφ_mono, (continuous_subtype_val.tendsto νC).comp htend_C⟩

/-- **Mitoma's equivalence for tightness in $D([0, T], N'_\beta)$**: for a real nuclear Fréchet
space $N$ and $T > 0$, a sequence of Borel probability measures $\{\mu_n\}_{n \in \mathbb{N}}$ on
`SkorokhodIcc T (StrongDual ℝ N)` is tight if and only if for every $x \in N$ the real coordinate
pushforwards $\{(\mathrm{evalDual}\;x)_\# \mu_n\}_{n \in \mathbb{N}}$ are tight in
`SkorokhodIcc T ℝ`. -/
theorem isTightMeasureSet_skorokhodIcc_strongDual_iff
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) :
    IsTightMeasureSet
        (Set.range fun n : ℕ ↦ (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))) ↔
      ∀ x : N, IsTightMeasureSet
        (Set.range fun n : ℕ ↦
          (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x)) :=
  ⟨fun h x ↦ isTightMeasureSet_map_evalDual_of_isTightMeasureSet h x,
    mitoma_tightness_skorokhodIcc hT μ⟩

/-- **Subsequential weak convergence from coordinatewise tightness in $D([0, T], N'_\beta)$**:
if $N$ is a real nuclear Fréchet space, $T > 0$, and the real pushforwards
$\{(\mathrm{evalDual}\;x)_\# \mu_n\}_{n \in \mathbb{N}}$ are tight in `SkorokhodIcc T ℝ` for every
$x \in N$, then $\{\mu_n\}_{n \in \mathbb{N}}$ admits a weakly convergent subsequence in
`ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))`. -/
theorem exists_subseq_tendsto_skorokhodIcc_strongDual_of_tight
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T)
    (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)))
    (htight : ∀ x : N, IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x))) :
    ∃ (ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) (φ : ℕ → ℕ),
      StrictMono φ ∧ Filter.Tendsto (μ ∘ φ) Filter.atTop (𝓝 ν) :=
  jakubowski_sequential_compactness_skorokhodIcc hT μ (mitoma_tightness_skorokhodIcc hT μ htight)

/-- **Full-sequence weak convergence in $D([0, T], N'_\beta)$ via tightness and subsequential
uniqueness**: if $N$ is a real nuclear Fréchet space, $T > 0$, $\{\mu_n\}_{n \in \mathbb{N}}$ is
coordinatewise tight along every $x \in N$, and every weakly convergent subsequence
$\mu \circ \varphi \to \nu'$ ($\varphi$ strictly increasing) has $\nu' = \nu$, then the full
sequence $\mu_n$ converges weakly to $\nu$. -/
theorem tendsto_skorokhodIcc_strongDual_of_tight_of_subseq_unique
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T)
    {μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    {ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (htight : ∀ x : N, IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x)))
    (huniq : ∀ (ν' : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) (φ : ℕ → ℕ),
      StrictMono φ → Filter.Tendsto (μ ∘ φ) Filter.atTop (𝓝 ν') → ν' = ν) :
    Filter.Tendsto μ Filter.atTop (𝓝 ν) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ψ, _, hnsψ⟩ := Filter.strictMono_subseq_of_tendsto_atTop hns
  let μsub : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N)) := fun k ↦ μ (ns (ψ k))
  have htight_sub : ∀ x : N, IsTightMeasureSet
      (Set.range fun k : ℕ ↦
        (μsub k : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x)) :=
    fun x ↦ (htight x).subset (by rintro _ ⟨k, rfl⟩; exact ⟨ns (ψ k), rfl⟩)
  obtain ⟨ν', θ, hθ, htend⟩ :=
    exists_subseq_tendsto_skorokhodIcc_strongDual_of_tight hT μsub htight_sub
  have hν' : ν' = ν := huniq ν' ((ns ∘ ψ) ∘ θ) (hnsψ.comp hθ) htend
  exact ⟨ψ ∘ θ, hν' ▸ htend⟩

end MitomaPillar

/-! ### Part 3: Zero-Dimensional Base Case and Sharpness Counterexample -/

section BaseCaseAndSharpness

private lemma probabilityMeasure_subsingleton_of_unique {α : Type*} [MeasurableSpace α]
    [Unique α] : Subsingleton (ProbabilityMeasure α) := by
  refine ⟨fun μ ν ↦ ProbabilityMeasure.toMeasure_injective (Measure.ext fun s _ ↦ ?_)⟩
  by_cases h : (default : α) ∈ s
  · have hs : s = Set.univ := eq_univ_of_forall fun a ↦ Subsingleton.elim a default ▸ h
    rw [hs, measure_univ, measure_univ]
  · have hs : s = ∅ := eq_empty_of_forall_notMem fun a ha ↦ h (Subsingleton.elim default a ▸ ha)
    rw [hs, measure_empty, measure_empty]

/-- **Unconditional zero-dimensional base case (`[Subsingleton N]`)**: when the test space $N$ is a
subsingleton, `StrongDual ℝ N` and `SkorokhodIcc T (StrongDual ℝ N)` have a single element, so both
implications of `mitoma_tightness_skorokhodIcc` hold unconditionally under standard Lean axioms for
every $T \in \mathbb{R}$. -/
theorem mitoma_tightness_skorokhodIcc_of_subsingleton
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N] [ContinuousSMul ℝ N]
    [Subsingleton N] {T : ℝ}
    (μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) :
    ((∀ x : N, IsTightMeasureSet
        (Set.range fun n : ℕ ↦
          (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))).map (SkorokhodIcc.evalDual x))) →
      IsTightMeasureSet
        (Set.range fun n : ℕ ↦ (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N))))) ∧
    (IsTightMeasureSet
        (Set.range fun n : ℕ ↦ (μ n : Measure (SkorokhodIcc T (StrongDual ℝ N)))) →
      ∃ (ν : ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) (φ : ℕ → ℕ),
        StrictMono φ ∧ Filter.Tendsto (μ ∘ φ) Filter.atTop (𝓝 ν)) := by
  have hdual_sub : Subsingleton (StrongDual ℝ N) :=
    ⟨fun f g ↦ ContinuousLinearMap.ext fun x ↦ by
      rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  have hskor_sub : Subsingleton (SkorokhodIcc T (StrongDual ℝ N)) :=
    ⟨fun X Y ↦ SkorokhodIcc.ext fun t ↦ hdual_sub.elim (X t) (Y t)⟩
  let _ : Unique (SkorokhodIcc T (StrongDual ℝ N)) :=
    { default := 0, uniq := fun X ↦ hskor_sub.elim X 0 }
  have _ : CompactSpace (SkorokhodIcc T (StrongDual ℝ N)) := Finite.compactSpace
  have hpm_sub : Subsingleton (ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))) :=
    probabilityMeasure_subsingleton_of_unique
  refine ⟨fun _ ↦ IsTightMeasureSet.of_compactSpace, fun _ ↦ ⟨μ 0, id, strictMono_id, ?_⟩⟩
  exact tendsto_const_nhds.congr fun n ↦ hpm_sub.elim (μ 0) (μ n)

/-- **Hypothesis-sharpness counterexample (unbounded escaping Dirac sequence on $N = \mathbb{R}$)**:
the one-dimensional test space $N = \mathbb{R}$ satisfies both `IsFrechetSpace ℝ ℝ` and
`IsNuclearSpace ℝ ℝ`, and for any $T > 0$, the sequence of Dirac probability measures $\mu_n$ on
`SkorokhodIcc T (StrongDual ℝ ℝ)` supported on the constant linear functionals
$t \mapsto n \cdot \mathrm{id}_{\mathbb{R}}$ fails coordinatewise tightness at the test vector
$1 \in \mathbb{R}$ and consequently fails tightness on `SkorokhodIcc T (StrongDual ℝ ℝ)`. Proved
under standard Lean axioms. -/
theorem not_isTightMeasureSet_skorokhodIcc_strongDual_escaping_dirac
    {T : ℝ} (hT : 0 < T) :
    IsFrechetSpace ℝ ℝ ∧ IsNuclearSpace ℝ ℝ ∧
      let μ : ℕ → ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ ℝ)) := fun n ↦
        ⟨Measure.dirac (SkorokhodIcc.const (n • ContinuousLinearMap.id ℝ ℝ)),
          Measure.dirac.isProbabilityMeasure⟩
      ¬ IsTightMeasureSet
          (Set.range fun n : ℕ ↦
            (μ n : Measure (SkorokhodIcc T (StrongDual ℝ ℝ))).map (SkorokhodIcc.evalDual (1 : ℝ))) ∧
        ¬ IsTightMeasureSet
          (Set.range fun n : ℕ ↦ (μ n : Measure (SkorokhodIcc T (StrongDual ℝ ℝ)))) := by
  refine ⟨IsFrechetSpace.of_normed, IsNuclearSpace.of_finiteDimensional, ?_⟩
  intro μ
  have hnot_coord : ¬ IsTightMeasureSet
      (Set.range fun n : ℕ ↦
        (μ n : Measure (SkorokhodIcc T (StrongDual ℝ ℝ))).map (SkorokhodIcc.evalDual (1 : ℝ))) := by
    intro htight
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    obtain ⟨K, hK_comp, hK_le⟩ := htight (1 / 2) (by norm_num)
    have hmem_K : ∀ n : ℕ, SkorokhodIcc.const (n : ℝ) ∈ K := fun n ↦ by
      have heval : SkorokhodIcc.evalDual (T := T) (1 : ℝ)
          (SkorokhodIcc.const (n • ContinuousLinearMap.id ℝ ℝ)) = SkorokhodIcc.const (n : ℝ) := by
        simp [nsmul_eq_mul]
      by_contra hnot
      have hle : ((Measure.dirac (SkorokhodIcc.const (n • ContinuousLinearMap.id ℝ ℝ))).map
          (SkorokhodIcc.evalDual (1 : ℝ))) Kᶜ ≤ 1 / 2 := hK_le _ ⟨n, rfl⟩
      have hmeas_c : MeasurableSet Kᶜ := hK_comp.isClosed.measurableSet.compl
      rw [Measure.map_apply (SkorokhodIcc.measurable_evalDual (1 : ℝ)) hmeas_c,
        Measure.dirac_apply' _ (hmeas_c.preimage (SkorokhodIcc.measurable_evalDual (1 : ℝ))),
        Set.indicator_of_mem (mem_preimage.mpr (by rw [heval]; exact mem_compl hnot)),
        Pi.one_apply] at hle
      norm_num at hle
    have hcomp0 : IsCompact ((fun x : SkorokhodIcc T ℝ ↦ x ⟨0, le_rfl, hT.le⟩) '' K) :=
      hK_comp.image (SkorokhodIcc.continuous_eval_zero hT.le)
    obtain ⟨M, hM⟩ := hcomp0.bddAbove
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hNM : (N : ℝ) ≤ M := hM ⟨SkorokhodIcc.const (N : ℝ), hmem_K N, rfl⟩
    linarith
  exact ⟨hnot_coord, fun h ↦
    hnot_coord (isTightMeasureSet_map_evalDual_of_isTightMeasureSet h (1 : ℝ))⟩

end BaseCaseAndSharpness

end ProbabilityTheory

end PaperLib
