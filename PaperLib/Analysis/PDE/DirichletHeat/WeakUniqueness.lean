module

public import PaperLib.Analysis.PDE.DirichletHeat.DiscreteApprox

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# One-Dimensional Dirichlet Heat Equations: Weak $L^2$ Compactness, Existence, and Uniqueness

Reusable Layer 3 analytical infrastructure on $(0, 1)$ for hydrodynamic limits and weak solutions
of the one-dimensional inhomogeneous Dirichlet heat equation: weak-$L^2$ sequential precompactness
in $C([0, T], L^2_w((0, 1)))$, time-slice and space-time weak formulations, backward-heat modal
test functions, uniqueness, zero-source existence, and positive/negative witnesses.

## Main declarations

* `TauCeti.PDE.exists_subseq_tendsto_weak_l2_uniform`
* `TauCeti.PDE.IsWeakDirichletHeatSol`, `TauCeti.PDE.isWeakDirichletHeatSol_iff`,
  `TauCeti.PDE.ae_eq_of_isWeakDirichletHeatSol`, `TauCeti.PDE.IsSpaceTimeDirichletTestFun`,
  `TauCeti.PDE.isSpaceTimeDirichletTestFun_iff`, `TauCeti.PDE.IsSpaceTimeWeakDirichletHeatSol`,
  `TauCeti.PDE.isSpaceTimeWeakDirichletHeatSol_iff`, `TauCeti.PDE.exists_backwardHeat_testFun`,
  `TauCeti.PDE.ae_eq_of_isSpaceTimeWeakDirichletHeatSol`,
  `TauCeti.PDE.exists_isSpaceTimeWeakDirichletHeatSol_zero_source`,
  `TauCeti.PDE.isWeakDirichletHeatSol_affine`,
  `TauCeti.PDE.not_isWeakDirichletHeatSol_const_one_zero_bc`,
  `TauCeti.PDE.isSpaceTimeWeakDirichletHeatSol_affine`,
  `TauCeti.PDE.not_isSpaceTimeWeakDirichletHeatSol_const_one_zero_bc`
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Set Topology
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Real

private lemma isFiniteMeasure_Ioo_zero_one :
    IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma intervalIntegral_zero_one_eq_Ioo (f : ℝ → ℝ) :
    ∫ u in (0 : ℝ)..1, f u = ∫ u in Ioo (0 : ℝ) 1, f u := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma memLp_two_Ioo_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have := isFiniteMeasure_Ioo_zero_one
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self) M
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hM u (Ioo_subset_Icc_self hu))

/-! ### Weak $L^2$ sequential precompactness in $C([0, T], L^2_w((0, 1)))$ -/

section WeakL2Compactness

private lemma norm_sq_toLp_Ioo {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ‖hf.toLp f‖ ^ 2 = ∫ x in (0 : ℝ)..1, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, hx, sq]

private lemma inner_toLp_Ioo {G f : ℝ → ℝ} (hG : MemLp G 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ⟪hG.toLp G, hf.toLp f⟫_ℝ = ∫ x in (0 : ℝ)..1, G x * f x := by
  rw [L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp, hf.coeFn_toLp] with x hxG hxf
  rw [RCLike.inner_apply, conj_trivial, hxG, hxf, mul_comm]

private lemma repr_toLp_Ioo (k : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    unitIntervalSineHilbertBasis.repr (hf.toLp f) k =
      Real.sqrt 2 * ∫ x in (0 : ℝ)..1, dirichletSineMode k x * f x := by
  rw [unitIntervalSineHilbertBasis_repr_eq_intervalIntegral]; congr 1
  rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Weak-$L^2$ sequential precompactness in $C([0, T], L^2_w((0, 1)))$: any sequence of curves
$u_n : [0, T] \to L^2((0, 1))$ with uniform $L^2$ norm bound $R$ and equicontinuous projections
onto every Dirichlet sine mode admits a strictly increasing subsequence converging uniformly on
$[0, T]$ against every $G \in L^2((0, 1))$ to a weakly continuous limit curve with $L^2$ norm at
most $R$. -/
theorem exists_subseq_tendsto_weak_l2_uniform (u : ℕ → ℝ → ℝ → ℝ) {T R : ℝ}
    (hR : 0 ≤ R)
    (hu : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      MemLp (u n t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
        (∫ x in (0 : ℝ)..1, (u n t x) ^ 2) ≤ R ^ 2)
    (hequi : ∀ k : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      |s - t| < δ → |(∫ x in (0 : ℝ)..1, dirichletSineMode k x * u n s x) -
        ∫ x in (0 : ℝ)..1, dirichletSineMode k x * u n t x| < ε) :
    ∃ (φ : ℕ → ℕ) (uLim : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        MemLp (uLim t) 2 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
          (∫ x in (0 : ℝ)..1, (uLim t x) ^ 2) ≤ R ^ 2) ∧
      (∀ G : ℝ → ℝ, MemLp G 2 (volume.restrict (Ioo (0 : ℝ) 1)) →
        ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1, G x * uLim t x) (Icc (0 : ℝ) T) ∧
        ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) T,
          |(∫ x in (0 : ℝ)..1, G x * u (φ m) t x) -
            ∫ x in (0 : ℝ)..1, G x * uLim t x| < ε) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hU_norm : ∀ n (t : Icc (0 : ℝ) T), ‖(hu n t.1 t.2).1.toLp (u n t.1)‖ ≤ R := fun n t ↦ by
    have hsq : ‖(hu n t.1 t.2).1.toLp (u n t.1)‖ ^ 2 ≤ R ^ 2 := by
      rw [norm_sq_toLp_Ioo]; exact (hu n t.1 t.2).2
    nlinarith [norm_nonneg ((hu n t.1 t.2).1.toLp (u n t.1))]
  have hbdd_mode : ∀ k n (t : Icc (0 : ℝ) T),
      |Real.sqrt 2 * ∫ x in (0 : ℝ)..1, dirichletSineMode k x * u n t.1 x| ≤ R := fun k n t ↦ by
    rw [← repr_toLp_Ioo k (hu n t.1 t.2).1, HilbertBasis.repr_apply_apply]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [unitIntervalSineHilbertBasis.orthonormal.1 k, one_mul]; exact hU_norm n t)
  have hmode_dist : ∀ k n (s t : Icc (0 : ℝ) T) {ε δ : ℝ},
      (∀ m, ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, |a - b| < δ →
        |(∫ x in (0 : ℝ)..1, dirichletSineMode k x * u m a x) -
          ∫ x in (0 : ℝ)..1, dirichletSineMode k x * u m b x| < ε / Real.sqrt 2) →
      dist s t < δ →
      |Real.sqrt 2 * (∫ x in (0 : ℝ)..1, dirichletSineMode k x * u n s.1 x) -
        Real.sqrt 2 * (∫ x in (0 : ℝ)..1, dirichletSineMode k x * u n t.1 x)| < ε := by
    intro k n s t ε δ hδu hst
    rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.2 two_pos)]
    exact (mul_lt_mul_of_pos_left (hδu n s.1 s.2 t.1 t.2
      (by simpa [Subtype.dist_eq, Real.dist_eq] using hst)) (Real.sqrt_pos.2 two_pos)).trans_eq
      (mul_div_cancel₀ ε (Real.sqrt_pos.2 two_pos).ne')
  let F : ℕ → ℕ → (Icc (0 : ℝ) T →ᵇ ℝ) := fun k n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t ↦ Real.sqrt 2 * ∫ x in (0 : ℝ)..1, dirichletSineMode k x * u n t.1 x)
      (by
        rw [Metric.continuous_iff]; intro t ε hε
        obtain ⟨δ, hδ, hδu⟩ := hequi k (ε / Real.sqrt 2) (div_pos hε (Real.sqrt_pos.2 two_pos))
        exact ⟨δ, hδ, fun s hs ↦ by rw [Real.dist_eq]; exact hmode_dist k n s t hδu hs⟩)
      R (fun t ↦ by simpa [Real.norm_eq_abs] using hbdd_mode k n t)
  have hK_compact : ∀ k : ℕ, IsCompact (closure (range (F k))) := fun k ↦ by
    have : CompactSpace (Icc (0 : ℝ) T) := isCompact_iff_compactSpace.1 isCompact_Icc
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-R) R) isCompact_Icc (range (F k))
      (fun f t ⟨n, hn⟩ ↦ by subst hn; exact abs_le.1 (hbdd_mode k n t)) fun t ↦ ?_
    rw [Metric.equicontinuousAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hδu⟩ := hequi k (ε / Real.sqrt 2) (div_pos hε (Real.sqrt_pos.2 two_pos))
    exact ⟨δ, hδ, fun s hs ⟨_, n, rfl⟩ ↦ by
      rw [dist_comm, Real.dist_eq]; exact hmode_dist k n s t hδu hs⟩
  obtain ⟨g, -, φ, hφ_mono, hφ_lim⟩ := (isCompact_univ_pi hK_compact).tendsto_subseq
    (x := fun n k ↦ F k n) (fun n k _ ↦ subset_closure ⟨n, rfl⟩)
  have hg_lim : ∀ k : ℕ, Tendsto (fun m ↦ F k (φ m)) atTop (𝓝 (g k)) := fun k ↦
    (tendsto_pi_nhds.1 hφ_lim) k
  have hsum_sq : ∀ t : Icc (0 : ℝ) T, Summable (fun k ↦ (g k t) ^ 2) ∧
      ∑' k, (g k t) ^ 2 ≤ R ^ 2 := fun t ↦ by
    have hfin_le : ∀ s : Finset ℕ, ∑ k ∈ s, (g k t) ^ 2 ≤ R ^ 2 := fun s ↦ by
      have htend : Tendsto (fun m ↦ ∑ k ∈ s, (F k (φ m) t) ^ 2) atTop
          (𝓝 (∑ k ∈ s, (g k t) ^ 2)) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' _ ih =>
          simp_rw [Finset.sum_cons]
          exact (((continuous_eval_const t).tendsto (g a) |>.comp (hg_lim a)).pow 2).add ih
      refine le_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
      have hterm : ∀ k, (F k (φ m) t) ^ 2 =
          ‖⟪unitIntervalSineHilbertBasis k, (hu (φ m) t.1 t.2).1.toLp (u (φ m) t.1)⟫_ℝ‖ ^ 2 :=
        fun k ↦ by
          rw [← HilbertBasis.repr_apply_apply, repr_toLp_Ioo, Real.norm_eq_abs, sq_abs]; rfl
      simp_rw [hterm]
      exact (unitIntervalSineHilbertBasis.orthonormal.sum_inner_products_le _).trans
        (by rw [norm_sq_toLp_Ioo]; exact (hu (φ m) t.1 t.2).2)
    have hsumm : Summable (fun k ↦ (g k t) ^ 2) := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
    exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩
  have hmem_l2 : ∀ t : Icc (0 : ℝ) T, Memℓp (fun k ↦ g k t) 2 := fun t ↦ by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa [Real.norm_eq_abs] using (hsum_sq t).1
  let V : Icc (0 : ℝ) T → Lp ℝ 2 μ := fun t ↦
    unitIntervalSineHilbertBasis.repr.symm ⟨fun k ↦ g k t, hmem_l2 t⟩
  have hV_norm : ∀ t : Icc (0 : ℝ) T, ‖V t‖ ≤ R := fun t ↦ by
    have hsq : ‖V t‖ ^ 2 ≤ R ^ 2 := by
      change ‖unitIntervalSineHilbertBasis.repr.symm ⟨fun k ↦ g k t, hmem_l2 t⟩‖ ^ 2 ≤ R ^ 2
      rw [LinearIsometryEquiv.norm_map,
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
      exact (hsum_sq t).2
    nlinarith [norm_nonneg (V t)]
  have hV_repr : ∀ t : Icc (0 : ℝ) T, ∀ k : ℕ, unitIntervalSineHilbertBasis.repr (V t) k = g k t :=
    fun t k ↦ by simp only [V, LinearIsometryEquiv.apply_symm_apply]
  classical
  let uLim : ℝ → ℝ → ℝ := fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then (V ⟨t, ht⟩ : ℝ → ℝ) else 0
  have huLim_mem : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      MemLp (uLim t) 2 μ ∧ (∫ x in (0 : ℝ)..1, (uLim t x) ^ 2) ≤ R ^ 2 := fun t ht ↦ by
    have heq : uLim t = ⇑(V ⟨t, ht⟩) := dite_eq_left ht
    refine ⟨by rw [heq]; exact Lp.memLp (V ⟨t, ht⟩), ?_⟩
    have hsq : ∫ x in (0 : ℝ)..1, (uLim t x) ^ 2 = ‖V ⟨t, ht⟩‖ ^ 2 := by
      rw [heq, ← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    rw [hsq]; nlinarith [hV_norm ⟨t, ht⟩, norm_nonneg (V ⟨t, ht⟩)]
  refine ⟨φ, uLim, hφ_mono, huLim_mem, fun G hG ↦ ?_⟩
  let GLp : Lp ℝ 2 μ := hG.toLp G
  let c : ℕ → ℝ := fun k ↦ unitIntervalSineHilbertBasis.repr GLp k
  let P : ℕ → Lp ℝ 2 μ := fun N ↦ ∑ k ∈ Finset.range N, c k • unitIntervalSineHilbertBasis k
  have hinner_uLim : ∀ (t : Icc (0 : ℝ) T),
      ⟪GLp, V t⟫_ℝ = ∫ x in (0 : ℝ)..1, G x * uLim t.1 x := fun t ↦ by
    rw [L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
    refine integral_congr_ae (hG.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only [uLim]; rw [RCLike.inner_apply, conj_trivial, hx, dite_eq_left t.2, mul_comm]
  have happrox : ∀ η > 0, ∃ N : ℕ, ‖GLp - P N‖ < η := fun η hη ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      (unitIntervalSineHilbertBasis.hasSum_repr GLp).tendsto_sum_nat η hη
    exact ⟨N, by simpa [P, c, dist_eq_norm, norm_sub_rev] using hN N le_rfl⟩
  have hsplit_bound : ∀ {N : ℕ} {x y : Lp ℝ 2 μ} {η₁ η₂ : ℝ},
      ‖GLp - P N‖ < η₁ / (2 * R + 1) → ‖x‖ ≤ R → ‖y‖ ≤ R →
      |⟪P N, x⟫_ℝ - ⟪P N, y⟫_ℝ| < η₂ → |⟪GLp, x⟫_ℝ - ⟪GLp, y⟫_ℝ| < η₁ + η₂ := by
    intro N x y η₁ η₂ hN hx hy hhead
    have hpos : 0 < 2 * R + 1 := by linarith
    have htail : |⟪GLp - P N, x - y⟫_ℝ| < η₁ := calc
      |⟪GLp - P N, x - y⟫_ℝ| ≤ ‖GLp - P N‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖GLp - P N‖ * (2 * R + 1) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _)
      _ < (η₁ / (2 * R + 1)) * (2 * R + 1) := mul_lt_mul_of_pos_right hN hpos
      _ = η₁ := div_mul_cancel₀ η₁ hpos.ne'
    rw [show ⟪GLp, x⟫_ℝ - ⟪GLp, y⟫_ℝ = ⟪GLp - P N, x - y⟫_ℝ + (⟪P N, x⟫_ℝ - ⟪P N, y⟫_ℝ) by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring]
    linarith [abs_add_le ⟪GLp - P N, x - y⟫_ℝ (⟪P N, x⟫_ℝ - ⟪P N, y⟫_ℝ)]
  have hPV : ∀ (N : ℕ) (p : Icc (0 : ℝ) T), ⟪P N, V p⟫_ℝ = ∑ k ∈ Finset.range N, c k * g k p :=
    fun N p ↦ by
      simp only [P, sum_inner, real_inner_smul_left]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← HilbertBasis.repr_apply_apply, hV_repr]
  refine ⟨?_, ?_⟩
  · rw [Metric.continuousOn_iff]; intro t ht ε hε
    obtain ⟨N, hN⟩ := happrox (ε / 2 / (2 * R + 1)) (by positivity)
    have hPcont : Continuous (fun s : Icc (0 : ℝ) T ↦ ∑ k ∈ Finset.range N, c k * g k s) := by
      fun_prop
    obtain ⟨δ, hδ, hδP⟩ := Metric.continuous_iff.1 hPcont ⟨t, ht⟩ (ε / 2) (by positivity)
    refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq, ← hinner_uLim ⟨s, hs⟩, ← hinner_uLim ⟨t, ht⟩]
    have := hsplit_bound hN (hV_norm ⟨s, hs⟩) (hV_norm ⟨t, ht⟩) (by
      rw [hPV N ⟨s, hs⟩, hPV N ⟨t, ht⟩]; exact hδP ⟨s, hs⟩ (by simpa [Subtype.dist_eq] using hst))
    linarith
  · intro ε hε
    obtain ⟨N, hN⟩ := happrox (ε / 2 / (2 * R + 1)) (by positivity)
    set S : ℝ := (∑ k ∈ Finset.range N, |c k|) + 1
    have hS_pos : 0 < S := by
      have : 0 ≤ ∑ k ∈ Finset.range N, |c k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith
    have hfin_lim : ∀ᶠ m : ℕ in atTop,
        ∀ k ∈ Finset.range N, dist (F k (φ m)) (g k) < ε / (2 * S) := by
      rw [eventually_all_finset]; intro k _
      exact eventually_atTop.2 (Metric.tendsto_atTop.1 (hg_lim k) (ε / (2 * S)) (by positivity))
    filter_upwards [hfin_lim] with m hm t ht
    let ts : Icc (0 : ℝ) T := ⟨t, ht⟩; let Um : Lp ℝ 2 μ := (hu (φ m) t ht).1.toLp (u (φ m) t)
    rw [← inner_toLp_Ioo hG (hu (φ m) t ht).1, ← hinner_uLim ts]
    have hhead : |⟪P N, Um⟫_ℝ - ⟪P N, V ts⟫_ℝ| < ε / 2 := by
      have hPN_eq : ⟪P N, Um⟫_ℝ - ⟪P N, V ts⟫_ℝ =
          ∑ k ∈ Finset.range N, c k * (F k (φ m) ts - g k ts) := by
        simp only [P, sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply, hV_repr]
        dsimp only [Um]; rw [repr_toLp_Ioo]; rfl
      rw [hPN_eq]
      calc |∑ k ∈ Finset.range N, c k * (F k (φ m) ts - g k ts)|
          ≤ ∑ k ∈ Finset.range N, |c k| * (ε / (2 * S)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left
                ((BoundedContinuousFunction.dist_coe_le_dist ts).trans_lt (hm k hk)).le
                (abs_nonneg _))
        _ = (∑ k ∈ Finset.range N, |c k|) * (ε / (2 * S)) := (Finset.sum_mul _ _ _).symm
        _ < S * (ε / (2 * S)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε / 2 := by field_simp [hS_pos.ne']
    linarith [hsplit_bound hN (hU_norm (φ m) ts) (hV_norm ts) hhead]

end WeakL2Compactness

/-! ### Weak solutions to the 1D inhomogeneous Dirichlet heat equation -/

section WeakDirichletHeat

/-- Time-slice weak solution of the 1D inhomogeneous Dirichlet heat equation
$\partial_t r = \kappa \partial_u^2 r$ on $[0, T] \times [0, 1]$ with initial datum $r_0$ and
boundary traces $g_0(t)$ at $u = 0$ and $g_1(t)$ at $u = 1$. -/
def IsWeakDirichletHeatSol (κ T : ℝ) (g₀ g₁ : ℝ → ℝ) (r₀ : ℝ → ℝ) (r : ℝ → ℝ → ℝ) : Prop :=
  IntegrableOn r₀ (Ioo (0 : ℝ) 1) volume ∧
  (∀ t ∈ Icc (0 : ℝ) T, MemLp (r t) 2 (volume.restrict (Ioo (0 : ℝ) 1))) ∧
  ∀ G : ℝ → ℝ, IsDirichletTestFun G →
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..1, G u * r s u) (Icc (0 : ℝ) T) ∧
    ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..1, deriv (deriv G) u * r s u) (Icc (0 : ℝ) T) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      (∫ u in (0 : ℝ)..1, G u * (r t u - r₀ u)) =
        κ * (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1, deriv (deriv G) u * r s u) +
        κ * (∫ s in (0 : ℝ)..t, (deriv G 0 * g₀ s - deriv G 1 * g₁ s))

/-- Characterization of `TauCeti.PDE.IsWeakDirichletHeatSol`. -/
@[simp, grind =]
theorem isWeakDirichletHeatSol_iff (κ T : ℝ) (g₀ g₁ : ℝ → ℝ) (r₀ : ℝ → ℝ) (r : ℝ → ℝ → ℝ) :
    IsWeakDirichletHeatSol κ T g₀ g₁ r₀ r ↔
      IntegrableOn r₀ (Ioo (0 : ℝ) 1) volume ∧
      (∀ t ∈ Icc (0 : ℝ) T, MemLp (r t) 2 (volume.restrict (Ioo (0 : ℝ) 1))) ∧
      ∀ G : ℝ → ℝ, IsDirichletTestFun G →
        ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..1, G u * r s u) (Icc (0 : ℝ) T) ∧
        ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..1, deriv (deriv G) u * r s u) (Icc (0 : ℝ) T) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          (∫ u in (0 : ℝ)..1, G u * (r t u - r₀ u)) =
            κ * (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1, deriv (deriv G) u * r s u) +
            κ * (∫ s in (0 : ℝ)..t, (deriv G 0 * g₀ s - deriv G 1 * g₁ s)) := Iff.rfl

private lemma eq_zero_of_eq_neg_mul_integral {d : ℝ → ℝ} {T c : ℝ}
    (hd : ContinuousOn d (Icc (0 : ℝ) T))
    (heq : ∀ t ∈ Icc (0 : ℝ) T, d t = -c * ∫ s in (0 : ℝ)..t, d s) :
    ∀ t ∈ Icc (0 : ℝ) T, d t = 0 := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [heq 0 ht, intervalIntegral.integral_same, mul_zero]
  · let D : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, d τ
    have hd_i : IntervalIntegrable d volume 0 t :=
      (hd.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hD_cont : ContinuousOn D (Icc (0 : ℝ) t) := by
      simpa [D, uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval' hd_i
        (by rw [uIcc_of_le ht.1]; exact ⟨le_rfl, ht.1⟩)
    have hD_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt D (d s) s := fun s hs ↦
      intervalIntegral.integral_hasDerivAt_right
        (hd_i.mono_set (uIcc_subset_uIcc_left
          (by rw [uIcc_of_le ht.1]; exact Ioo_subset_Icc_self hs)))
        ((hd.mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc_right ht.2))).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        ((hd.mono (Icc_subset_Icc_right ht.2)).continuousAt (Icc_mem_nhds hs.1 hs.2))
    let E : ℝ → ℝ := fun s ↦ Real.exp (c * s) * D s
    have hE_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt E 0 s := fun s hs ↦ by
      have h1 : HasDerivAt (fun τ ↦ Real.exp (c * τ)) (Real.exp (c * s) * c) s :=
        (Real.hasDerivAt_exp (c * s)).comp s (by simpa using (hasDerivAt_id s).const_mul c)
      refine (h1.mul (hD_deriv s hs)).congr_deriv ?_
      rw [heq s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
      change Real.exp (c * s) * c * D s + Real.exp (c * s) * (-c * D s) = 0; ring
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) ht_pos
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hD_cont)
      hE_deriv
    rw [show E 0 = 0 by simp [E, D], sub_zero, sub_zero] at hslope
    have hDt : D t = 0 :=
      (mul_eq_zero.1 ((div_eq_zero_iff.1 hslope.symm).resolve_right ht_pos.ne')).resolve_left
        (Real.exp_pos _).ne'
    rw [heq t ht]; change -c * D t = 0; rw [hDt, mul_zero]

/-- Uniqueness of time-slice weak solutions to the 1D inhomogeneous Dirichlet heat equation
(valid for every diffusivity $\kappa \in \mathbb{R}$ and horizon $T \in \mathbb{R}$). -/
theorem ae_eq_of_isWeakDirichletHeatSol {κ T : ℝ} {g₀ g₁ r₀ : ℝ → ℝ} {r₁ r₂ : ℝ → ℝ → ℝ}
    (h₁ : IsWeakDirichletHeatSol κ T g₀ g₁ r₀ r₁)
    (h₂ : IsWeakDirichletHeatSol κ T g₀ g₁ r₀ r₂) :
    ∀ t ∈ Icc (0 : ℝ) T, r₁ t =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] r₂ t := by
  have := isFiniteMeasure_Ioo_zero_one
  have hint_sin : ∀ k (f : ℝ → ℝ), IntegrableOn f (Ioo (0 : ℝ) 1) volume →
      IntervalIntegrable (fun u ↦ dirichletSineMode k u * f u) volume 0 1 := fun k f hf ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact hf.bdd_mul (isDirichletTestFun_dirichletSineMode k).1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, dirichletSineMode_apply]; exact Real.abs_sin_le_one _)
  have hmode : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      ∫ u in (0 : ℝ)..1, dirichletSineMode k u * (r₁ t u - r₂ t u) = 0 := fun k ↦ by
    have hGk := isDirichletTestFun_dirichletSineMode k; set eig : ℝ := (((k : ℝ) + 1) * π) ^ 2
    let d : ℝ → ℝ := fun s ↦
      (∫ u in (0 : ℝ)..1, dirichletSineMode k u * r₁ s u) -
      (∫ u in (0 : ℝ)..1, dirichletSineMode k u * r₂ s u)
    have hd_eq : ∀ t ∈ Icc (0 : ℝ) T, d t = -(κ * eig) * ∫ s in (0 : ℝ)..t, d s := fun t ht ↦ by
      have heq1 := (h₁.2.2 _ hGk).2.2 t ht; have heq2 := (h₂.2.2 _ hGk).2.2 t ht
      simp_rw [mul_sub] at heq1 heq2
      rw [intervalIntegral.integral_sub (hint_sin k _ ((h₁.2.1 t ht).integrable one_le_two))
        (hint_sin k _ h₁.1)] at heq1
      rw [intervalIntegral.integral_sub (hint_sin k _ ((h₂.2.1 t ht).integrable one_le_two))
        (hint_sin k _ h₂.1)] at heq2
      simp_rw [deriv_deriv_dirichletSineMode, mul_assoc, intervalIntegral.integral_const_mul]
        at heq1 heq2
      have hsub : d t =
          κ * (-eig * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1, dirichletSineMode k u * r₁ s u) -
          κ * (-eig * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1, dirichletSineMode k u * r₂ s u) := by
        dsimp only [d]; linarith
      rw [hsub, show ∫ s in (0 : ℝ)..t, d s =
          (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1, dirichletSineMode k u * r₁ s u) -
          (∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..1, dirichletSineMode k u * r₂ s u) from
          intervalIntegral.integral_sub
            (((h₁.2.2 _ hGk).1.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
            (((h₂.2.2 _ hGk).1.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)]
      ring
    have hd0 := eq_zero_of_eq_neg_mul_integral ((h₁.2.2 _ hGk).1.sub (h₂.2.2 _ hGk).1) hd_eq
    intro t ht; simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (hint_sin k _ ((h₁.2.1 t ht).integrable one_le_two))
      (hint_sin k _ ((h₂.2.1 t ht).integrable one_le_two))]
    exact hd0 t ht
  intro t ht
  filter_upwards [ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero
    ((h₁.2.1 t ht).sub (h₂.2.1 t ht)) (fun k ↦ hmode k t ht)] with u hu
  exact sub_eq_zero.1 hu

/-- Smooth space-time test functions on $[0, T] \times [0, 1]$ vanishing on the lateral Dirichlet
boundaries $u \in \{0, 1\}$ and identically for $s \ge T$. -/
def IsSpaceTimeDirichletTestFun (T : ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry G) ∧ (∀ s : ℝ, G s 0 = 0 ∧ G s 1 = 0) ∧
    (∀ s ≥ T, ∀ u : ℝ, G s u = 0)

/-- Characterization of `TauCeti.PDE.IsSpaceTimeDirichletTestFun`. -/
@[simp, grind =]
theorem isSpaceTimeDirichletTestFun_iff (T : ℝ) (G : ℝ → ℝ → ℝ) :
    IsSpaceTimeDirichletTestFun T G ↔
      ContDiff ℝ ∞ (Function.uncurry G) ∧ (∀ s : ℝ, G s 0 = 0 ∧ G s 1 = 0) ∧
      (∀ s ≥ T, ∀ u : ℝ, G s u = 0) := Iff.rfl

/-- Space-time weak solution of the 1D inhomogeneous Dirichlet heat equation with source term $S$,
boundary fluxes $b_0, b_1$, and initial datum $e_0$ on $(0, T) \times (0, 1)$. -/
def IsSpaceTimeWeakDirichletHeatSol (κ T : ℝ) (S : ℝ → ℝ → ℝ) (b₀ b₁ : ℝ → ℝ)
    (e₀ : ℝ → ℝ) (e : ℝ → ℝ → ℝ) : Prop :=
  IntegrableOn (Function.uncurry e) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume ∧
  ∀ G : ℝ → ℝ → ℝ, IsSpaceTimeDirichletTestFun T G →
    0 = (∫ u in (0 : ℝ)..1, G 0 u * e₀ u) +
      (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1,
        (deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u) * e s u) +
      (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, deriv (deriv (G s)) u * S s u) -
      ∫ s in (0 : ℝ)..T, (deriv (G s) 1 * b₁ s - deriv (G s) 0 * b₀ s)

/-- Characterization of `TauCeti.PDE.IsSpaceTimeWeakDirichletHeatSol`. -/
@[simp, grind =]
theorem isSpaceTimeWeakDirichletHeatSol_iff (κ T : ℝ) (S : ℝ → ℝ → ℝ) (b₀ b₁ : ℝ → ℝ)
    (e₀ : ℝ → ℝ) (e : ℝ → ℝ → ℝ) :
    IsSpaceTimeWeakDirichletHeatSol κ T S b₀ b₁ e₀ e ↔
      IntegrableOn (Function.uncurry e) (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) volume ∧
      ∀ G : ℝ → ℝ → ℝ, IsSpaceTimeDirichletTestFun T G →
        0 = (∫ u in (0 : ℝ)..1, G 0 u * e₀ u) +
          (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1,
            (deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u) * e s u) +
          (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, deriv (deriv (G s)) u * S s u) -
          ∫ s in (0 : ℝ)..T, (deriv (G s) 1 * b₁ s - deriv (G s) 0 * b₀ s) := Iff.rfl

/-- Existence of a space-time Dirichlet test function solving the modal backward heat equation:
for any $\kappa, T \in \mathbb{R}$, mode $k \in \mathbb{N}$, and smooth $\varphi$ with
$\mathrm{supp}(\varphi) \subseteq (0, T)$, there exists $G$ satisfying
`TauCeti.PDE.IsSpaceTimeDirichletTestFun T G` such that
$\partial_s G(s, u) + \kappa \partial_{uu}^2 G(s, u) = -\varphi(s) \sin((k + 1)\pi u)$ for all
$s, u \in \mathbb{R}$. -/
theorem exists_backwardHeat_testFun (κ T : ℝ) (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Ioo (0 : ℝ) T) :
    ∃ G : ℝ → ℝ → ℝ, IsSpaceTimeDirichletTestFun T G ∧
      ∀ s u, deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u =
        -φ s * dirichletSineMode k u := by
  set eig : ℝ := (((k : ℝ) + 1) * π) ^ 2
  have hφ_out : ∀ τ ∉ Ioo (0 : ℝ) T, φ τ = 0 := fun τ hτ ↦ by
    by_contra hne; exact hτ (hφs (subset_tsupport φ hne))
  let h : ℝ → ℝ := fun τ ↦ Real.exp (-(κ * eig) * τ) * φ τ
  have hh_smooth : ContDiff ℝ ∞ h :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hφ
  let P : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, h τ
  have hP_deriv : ∀ s, HasDerivAt P (h s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hh_smooth.continuous.intervalIntegrable 0 s)
      (hh_smooth.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
      hh_smooth.continuous.continuousAt
  have hP_smooth : ContDiff ℝ ∞ P := contDiff_infty_iff_deriv.2
    ⟨fun s ↦ (hP_deriv s).differentiableAt,
      by rw [show deriv P = h from funext fun s ↦ (hP_deriv s).deriv]; exact hh_smooth⟩
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (κ * eig * s) * (P T - P s)
  have hψ_deriv : ∀ s, HasDerivAt ψ (κ * eig * ψ s - φ s) s := fun s ↦ by
    have h1 := (Real.hasDerivAt_exp (κ * eig * s)).comp s
      (by simpa using (hasDerivAt_id s).const_mul (κ * eig))
    refine (h1.mul ((hP_deriv s).const_sub (P T))).congr_deriv ?_
    simp only [ψ, h, Function.comp_apply]
    have hexp : Real.exp (κ * eig * s) * Real.exp (-(κ * eig) * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    linear_combination -φ s * hexp
  have hψ_geT : ∀ s ≥ T, ψ s = 0 := fun s hs ↦ by
    have hdiff : P T - P s = -(∫ τ in T..s, h τ) := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hh_smooth.continuous.intervalIntegrable (μ := volume) 0 T)
        (hh_smooth.continuous.intervalIntegrable (μ := volume) T s)
      dsimp only [P]; linarith
    have hzero : ∫ τ in T..s, h τ = 0 := by
      rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        simp [h, hφ_out τ (fun hmem ↦ (not_lt.2 hτ.1.le) hmem.2)]
    rw [show ψ s = Real.exp (κ * eig * s) * (P T - P s) from rfl, hdiff, hzero, neg_zero, mul_zero]
  refine ⟨fun s u ↦ ψ s * dirichletSineMode k u, ⟨?_, fun s ↦ ?_, fun s hs u ↦ by
      simp [hψ_geT s hs]⟩, fun s u ↦ ?_⟩
  · have hψ_smooth : ContDiff ℝ ∞ ψ :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul (contDiff_const.sub hP_smooth)
    exact (hψ_smooth.comp contDiff_fst).mul
      ((by rw [dirichletSineMode_def]; fun_prop : ContDiff ℝ ∞ (dirichletSineMode k)).comp
        contDiff_snd)
  · refine ⟨by simp [dirichletSineMode_apply], ?_⟩
    dsimp only; rw [dirichletSineMode_apply, mul_one,
      show Real.sin (((k : ℝ) + 1) * π) = 0 by exact_mod_cast Real.sin_nat_mul_pi (k + 1), mul_zero]
  · have hdt := ((hψ_deriv s).mul_const (dirichletSineMode k u)).deriv
    have hdu1 : deriv (fun v ↦ ψ s * dirichletSineMode k v) =
        fun v ↦ ψ s * deriv (dirichletSineMode k) v := funext fun v ↦
      ((hasDerivAt_deriv_iff.2 ((isDirichletTestFun_dirichletSineMode k).1.differentiable
        (by norm_num) v)).const_mul (ψ s)).deriv
    have hdu2 : deriv (deriv (fun v ↦ ψ s * dirichletSineMode k v)) u =
        ψ s * (-eig * dirichletSineMode k u) := by
      rw [hdu1, ((hasDerivAt_deriv_iff.2
        ((isDirichletTestFun_dirichletSineMode k).1.differentiable_deriv_two u)).const_mul
        (ψ s)).deriv, deriv_deriv_dirichletSineMode]
    rw [hdt, hdu2]; ring

/-- Uniqueness of space-time weak solutions to the 1D inhomogeneous Dirichlet heat equation
on $(0, T) \times (0, 1)$ (valid for every $\kappa, T \in \mathbb{R}$). -/
theorem ae_eq_of_isSpaceTimeWeakDirichletHeatSol {κ T : ℝ} {S : ℝ → ℝ → ℝ}
    {b₀ b₁ e₀ : ℝ → ℝ} {e₁ e₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSpaceTimeWeakDirichletHeatSol κ T S b₀ b₁ e₀ e₁)
    (h₂ : IsSpaceTimeWeakDirichletHeatSol κ T S b₀ b₁ e₀ e₂) :
    Function.uncurry e₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1)]
      Function.uncurry e₂ := by
  by_cases hT : 0 < T
  · let d : ℝ → ℝ → ℝ := fun s u ↦ e₁ s u - e₂ s u
    have hprod_meas : volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) =
        (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    let μp := (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioo (0 : ℝ) 1))
    have he₁_int : Integrable (Function.uncurry e₁) μp := by
      simpa [IntegrableOn, hprod_meas, μp] using h₁.1
    have he₂_int : Integrable (Function.uncurry e₂) μp := by
      simpa [IntegrableOn, hprod_meas, μp] using h₂.1
    have hd_int : Integrable (Function.uncurry d) μp := he₁_int.sub he₂_int
    have hmode_ae : ∀ k : ℕ, ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
        ∫ u in (0 : ℝ)..1, dirichletSineMode k u * d s u = 0 := fun k ↦ by
      let fk : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..1, dirichletSineMode k u * d s u
      have hfk_int : IntegrableOn fk (Ioo (0 : ℝ) T) volume :=
        (hd_int.bdd_mul ((isDirichletTestFun_dirichletSineMode k).1.continuous.comp
            continuous_snd).aestronglyMeasurable
          (Eventually.of_forall fun p ↦ by
            dsimp only [Function.comp_apply]
            rw [Real.norm_eq_abs, dirichletSineMode_apply]; exact Real.abs_sin_le_one _)
        ).integral_prod_left.congr (Eventually.of_forall fun s ↦ by
          dsimp only [fk, Function.comp_apply, Function.uncurry]
          rw [intervalIntegral_zero_one_eq_Ioo])
      have hae_k := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        hfk_int.locallyIntegrableOn fun φ hφ hφc hφs ↦ by
        obtain ⟨G, hG_test, hLG⟩ := exists_backwardHeat_testFun κ T k hφ hφs
        obtain ⟨Mφ, hMφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
        have hprod_int : ∀ {e : ℝ → ℝ → ℝ}, Integrable (Function.uncurry e) μp →
            Integrable (fun p : ℝ × ℝ ↦ (-φ p.1 * dirichletSineMode k p.2) * e p.1 p.2) μp :=
          fun he ↦ he.bdd_mul (((hφ.continuous.neg.comp continuous_fst).mul
              ((isDirichletTestFun_dirichletSineMode k).1.continuous.comp
                continuous_snd)).aestronglyMeasurable)
            (Eventually.of_forall fun p ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_neg, dirichletSineMode_apply]
              exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
                (by simpa [Real.norm_eq_abs] using hMφ p.1))
        have hFub_e : ∀ {e : ℝ → ℝ → ℝ}, Integrable (Function.uncurry e) μp →
            ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, (-φ s * dirichletSineMode k u) * e s u =
              ∫ p, (-φ p.1 * dirichletSineMode k p.2) * e p.1 p.2 ∂μp := fun he ↦ by
          rw [MeasureTheory.integral_prod _ (hprod_int he),
            intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ intervalIntegral_zero_one_eq_Ioo _
        have heq1 := h₁.2 G hG_test; have heq2 := h₂.2 G hG_test; simp_rw [hLG] at heq1 heq2
        have hd_zero : ∫ p, (-φ p.1 * dirichletSineMode k p.2) * d p.1 p.2 ∂μp = 0 := by
          have hsub : (∫ p, (-φ p.1 * dirichletSineMode k p.2) * e₁ p.1 p.2 ∂μp) -
              (∫ p, (-φ p.1 * dirichletSineMode k p.2) * e₂ p.1 p.2 ∂μp) = 0 := by
            rw [← hFub_e he₁_int, ← hFub_e he₂_int]; linarith
          rw [← hsub, ← integral_sub (hprod_int he₁_int) (hprod_int he₂_int)]
          congr 1 with p; simp only [d]; ring
        rw [MeasureTheory.integral_prod _ (hprod_int hd_int)] at hd_zero
        have hφ_out : ∀ τ ∉ Ioo (0 : ℝ) T, φ τ = 0 := fun τ hτ ↦ by
          by_contra hne; exact hτ (hφs (subset_tsupport φ hne))
        have houter : ∫ s in Ioo (0 : ℝ) T,
            ∫ u in Ioo (0 : ℝ) 1, (-φ s * dirichletSineMode k u) * d s u = -(∫ s, φ s • fk s) := by
          rw [setIntegral_congr_fun measurableSet_Ioo (fun s _ ↦ by
                simp_rw [mul_assoc, integral_const_mul, fk,
                  intervalIntegral_zero_one_eq_Ioo, neg_mul] :
                ∀ s ∈ Ioo (0 : ℝ) T,
                  ∫ u in Ioo (0 : ℝ) 1, (-φ s * dirichletSineMode k u) * d s u = -(φ s * fk s)),
            integral_neg, ← integral_indicator measurableSet_Ioo]
          congr 1; congr 1 with s; by_cases hs : s ∈ Ioo (0 : ℝ) T <;> simp [hs, hφ_out]
        linarith
      rwa [ae_restrict_iff' measurableSet_Ioo]
    have hslice_zero : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) T),
        ∫ u in Ioo (0 : ℝ) 1, |d s u| = 0 := by
      filter_upwards [hd_int.prod_right_ae, ae_all_iff.2 hmode_ae] with s hs_int hs_mode
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero_of_integrableOn
        hs_int hs_mode] with u hu
      change |d s u| = 0; rw [abs_eq_zero]; exact hu
    have htot : ∫ p, |Function.uncurry d p| ∂μp = 0 := by
      rw [MeasureTheory.integral_prod _ hd_int.abs]; exact integral_eq_zero_of_ae hslice_zero
    rw [hprod_meas]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hd_int.abs).1 htot]
      with p hp
    exact sub_eq_zero.1 (abs_eq_zero.1 hp)
  · simp [Ioo_eq_empty hT, Filter.EventuallyEq]

/-! ### Positive and negative witnesses -/

private lemma integral_deriv_deriv_mul_affine {G : ℝ → ℝ} (hG : IsDirichletTestFun G) (a b : ℝ) :
    ∫ u in (0 : ℝ)..1, deriv (deriv G) u * (a * u + b) =
      deriv G 1 * (a + b) - deriv G 0 * b := by
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun u ↦ a * u + b) (v := deriv G) (u' := fun _ ↦ a) (v' := deriv (deriv G))
    (a := 0) (b := 1)
    (fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul a).add_const b)
    (fun u _ ↦ (hG.1.differentiable_deriv_two u).hasDerivAt)
    intervalIntegrable_const (hG.1.deriv'.continuous_deriv_one.intervalIntegrable 0 1)
  have hintG' : ∫ u in (0 : ℝ)..1, a * deriv G u = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hG.1.differentiable (by norm_num) u).hasDerivAt)
        ((hG.1.continuous_deriv (by norm_num)).intervalIntegrable 0 1),
      hG.2.1, hG.2.2, sub_self, mul_zero]
  rw [show ∫ u in (0 : ℝ)..1, deriv (deriv G) u * (a * u + b) =
      ∫ u in (0 : ℝ)..1, (a * u + b) * deriv (deriv G) u by congr 1 with u; ring,
    h1, hintG', sub_zero]; ring

private lemma integral_dirichletSineMode_zero :
    ∫ u in (0 : ℝ)..1, dirichletSineMode 0 u = 2 / π := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x ↦ -Real.cos (π * x) / π) (dirichletSineMode 0 u) u := fun u _ ↦
    (((Real.hasDerivAt_cos (π * u)).comp u
      (by simpa using (hasDerivAt_id u).const_mul π)).neg.div_const π).congr_deriv (by
        rw [dirichletSineMode_apply, Nat.cast_zero, zero_add, one_mul]
        field_simp [Real.pi_ne_zero])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((isDirichletTestFun_dirichletSineMode 0).1.continuous.intervalIntegrable 0 1)]
  simp [Real.cos_pi, Real.cos_zero]; ring

/-- Positive witness: every stationary affine profile $r(t, u) = a u + b$ is a time-slice weak
solution of the 1D inhomogeneous Dirichlet heat equation with boundary values $g_0 \equiv b$ and
$g_1 \equiv a + b$. -/
theorem isWeakDirichletHeatSol_affine (κ T a b : ℝ) :
    IsWeakDirichletHeatSol κ T (fun _ ↦ b) (fun _ ↦ a + b)
      (fun u ↦ a * u + b) (fun _ u ↦ a * u + b) := by
  have hcont : Continuous (fun u : ℝ ↦ a * u + b) := by fun_prop
  refine ⟨hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self,
    fun _ _ ↦ memLp_two_Ioo_of_continuousOn hcont.continuousOn, fun G hG ↦ ?_⟩
  refine ⟨continuousOn_const, continuousOn_const, fun t _ ↦ ?_⟩
  simp_rw [sub_self, mul_zero, intervalIntegral.integral_zero,
    integral_deriv_deriv_mul_affine hG a b, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Negative witness: the nonzero constant profile $r \equiv 1$ fails to be a time-slice weak
solution for homogeneous Dirichlet boundary conditions $g_0 = g_1 = 0$ on $[0, 1]$. -/
theorem not_isWeakDirichletHeatSol_const_one_zero_bc :
    ¬ IsWeakDirichletHeatSol 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ _ ↦ 1) := by
  intro hsol
  have heq := (hsol.2.2 (dirichletSineMode 0) (isDirichletTestFun_dirichletSineMode 0)).2.2
    1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_self, mul_zero, intervalIntegral.integral_zero, one_mul, add_zero, mul_one] at heq
  simp_rw [deriv_deriv_dirichletSineMode, intervalIntegral.integral_const_mul,
    integral_dirichletSineMode_zero, intervalIntegral.integral_const, smul_eq_mul] at heq
  have hpos : 0 < (((0 : ℕ) : ℝ) + 1) ^ 2 * π ^ 2 * (2 / π) := by have := Real.pi_pos; positivity
  exact (show -(((0 : ℕ) : ℝ) + 1) ^ 2 * π ^ 2 * (2 / π) ≠ 0 by linarith)
    (by simpa [mul_pow] using heq.symm)

private lemma deriv_time_eq_fderiv {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (Function.uncurry G))
    (s u : ℝ) : deriv (fun τ ↦ G τ u) s = fderiv ℝ (Function.uncurry G) (s, u) (1, 0) := by
  simpa [Function.comp_def] using ((hG.differentiable (by simp) (s, u)).hasFDerivAt.comp_hasDerivAt
    s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s u))).deriv

private lemma deriv_space_eq_fderiv {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (Function.uncurry G))
    (s u : ℝ) : deriv (G s) u = fderiv ℝ (Function.uncurry G) (s, u) (0, 1) := by
  simpa [Function.comp_def] using ((hG.differentiable (by simp) (s, u)).hasFDerivAt.comp_hasDerivAt
    u (HasDerivAt.prodMk (hasDerivAt_const u s) (hasDerivAt_id u))).deriv

private lemma intervalIntegral_swap_zero_one {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, f s u = ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..T, f s u := by
  have hswap : ∀ (x₁ x₂ : ℝ), x₁ ≤ x₂ →
      ∫ s in x₁..x₂, ∫ u in (0 : ℝ)..1, f s u = ∫ u in (0 : ℝ)..1, ∫ s in x₁..x₂, f s u := by
    intro x₁ x₂ hx
    simp_rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.integral_integral_swap (by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  rcases le_total 0 T with hT | hT
  · exact hswap 0 T hT
  · rw [intervalIntegral.integral_symm T 0]
    simp_rw [intervalIntegral.integral_symm T 0, intervalIntegral.integral_neg]
    exact congrArg Neg.neg (hswap T 0 hT)

private lemma continuous_deriv_time {G : ℝ → ℝ → ℝ} (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ G τ p.2) p.1) :=
  ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).congr
    fun ⟨s, u⟩ ↦ (deriv_time_eq_fderiv hG s u).symm

private lemma continuous_deriv_deriv_space {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ ∞ (Function.uncurry G)) :
    Continuous (fun p : ℝ × ℝ ↦ deriv (deriv (G p.1)) p.2) := by
  let Gu : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ (Function.uncurry G) p (0, 1)
  have hGu_sm : ContDiff ℝ ∞ Gu := (hG.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((hGu_sm.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun ⟨s, u⟩ ↦ by
    rw [show deriv (G s) = fun v ↦ Gu (s, v) from funext fun v ↦ deriv_space_eq_fderiv hG s v]
    simpa [Function.comp_def] using ((hGu_sm.differentiable (by simp)
      (s, u)).hasFDerivAt.comp_hasDerivAt u
      (HasDerivAt.prodMk (hasDerivAt_const u s) (hasDerivAt_id u))).deriv.symm

private lemma isDirichletTestFun_slice {T : ℝ} {G : ℝ → ℝ → ℝ}
    (hG : IsSpaceTimeDirichletTestFun T G) (s : ℝ) : IsDirichletTestFun (G s) :=
  ⟨(hG.1.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp), hG.2.1 s⟩

private lemma spaceTime_time_ibp {T : ℝ} {G P Pt : ℝ → ℝ → ℝ}
    (hG : IsSpaceTimeDirichletTestFun T G) (hP_c : Continuous (Function.uncurry P))
    (hPt_c : Continuous (Function.uncurry Pt))
    (hderiv : ∀ s u, HasDerivAt (fun τ ↦ P τ u) (Pt s u) s) :
    ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, deriv (fun τ ↦ G τ u) s * P s u =
      -(∫ u in (0 : ℝ)..1, G 0 u * P 0 u) -
        ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, G s u * Pt s u := by
  rw [intervalIntegral_swap_zero_one (f := fun s u ↦ deriv (fun τ ↦ G τ u) s * P s u)
        ((continuous_deriv_time hG.1).mul hP_c) T,
    intervalIntegral_swap_zero_one (f := fun s u ↦ G s u * Pt s u) (hG.1.continuous.mul hPt_c) T]
  have hinner : ∀ u : ℝ, ∫ s in (0 : ℝ)..T, deriv (fun τ ↦ G τ u) s * P s u =
      -(G 0 u * P 0 u) - ∫ s in (0 : ℝ)..T, G s u * Pt s u := fun u ↦ by
    have hGu : ContDiff ℝ ∞ (fun τ ↦ G τ u) := hG.1.comp (contDiff_id.prodMk contDiff_const)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
      (fun s _ ↦ hderiv s u) (fun s _ ↦ (hGu.differentiable (by simp) s).hasDerivAt)
      ((hPt_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 T)
      ((hGu.continuous_deriv (by simp)).intervalIntegrable 0 T)
    rw [hG.2.2 T le_rfl u, mul_zero, zero_sub] at hibp
    rw [show ∫ s in (0 : ℝ)..T, deriv (fun τ ↦ G τ u) s * P s u =
          ∫ s in (0 : ℝ)..T, P s u * deriv (fun τ ↦ G τ u) s by congr 1 with s; ring, hibp,
      show ∫ s in (0 : ℝ)..T, Pt s u * G s u = ∫ s in (0 : ℝ)..T, G s u * Pt s u by
        congr 1 with s; ring]; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_sub
      ((show Continuous fun u ↦ -(G 0 u * P 0 u) from
        ((hG.1.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (hP_c.comp (continuous_const.prodMk continuous_id))).neg).intervalIntegrable 0 1)
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (show Continuous (Function.uncurry fun u s ↦ G s u * Pt s u) from
          (hG.1.continuous.mul hPt_c).comp continuous_swap) 0 T).intervalIntegrable 0 1),
    intervalIntegral.integral_neg]

private lemma affine_lifting_weak_identity {κ T : ℝ} {b₀ b₁ : ℝ → ℝ}
    (hb₀ : ContDiff ℝ 1 b₀) (hb₁ : ContDiff ℝ 1 b₁) {G : ℝ → ℝ → ℝ}
    (hG : IsSpaceTimeDirichletTestFun T G) :
    let w : ℝ → ℝ → ℝ := fun s u ↦ (1 - u) * b₀ s + u * b₁ s
    let h : ℝ → ℝ → ℝ := fun s u ↦ -((1 - u) * deriv b₀ s + u * deriv b₁ s)
    (∫ u in (0 : ℝ)..1, G 0 u * w 0 u) +
      (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1,
        (deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u) * w s u) -
      (∫ s in (0 : ℝ)..T, (deriv (G s) 1 * (κ * b₁ s) - deriv (G s) 0 * (κ * b₀ s))) =
      ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, G s u * h s u := by
  intro w h
  have hw_c : Continuous (Function.uncurry w) := by
    have := hb₀.continuous; have := hb₁.continuous; unfold Function.uncurry w; fun_prop
  have hh_c : Continuous (Function.uncurry h) := by
    have := hb₀.continuous_deriv le_rfl; have := hb₁.continuous_deriv le_rfl
    unfold Function.uncurry h; fun_prop
  have hdt := continuous_deriv_time hG.1; have hdu2 := continuous_deriv_deriv_space hG.1
  have htime := spaceTime_time_ibp hG hw_c (Pt := fun s u ↦ -h s u) hh_c.neg fun s u ↦
    ((((hb₀.differentiable one_ne_zero s).hasDerivAt.const_mul (1 - u)).add
      ((hb₁.differentiable one_ne_zero s).hasDerivAt.const_mul u)).congr_deriv (by simp [h]))
  simp_rw [mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add] at htime
  have hsplit : ∀ s : ℝ, ∫ u in (0 : ℝ)..1,
        (deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u) * w s u =
      (∫ u in (0 : ℝ)..1, deriv (fun τ ↦ G τ u) s * w s u) +
        (deriv (G s) 1 * (κ * b₁ s) - deriv (G s) 0 * (κ * b₀ s)) := fun s ↦ by
    simp_rw [add_mul]
    rw [intervalIntegral.integral_add
      ((show Continuous fun u ↦ deriv (fun τ ↦ G τ u) s * w s u from
        (hdt.mul hw_c).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
      ((show Continuous fun u ↦ κ * deriv (deriv (G s)) u * w s u from
        ((hdu2.const_mul κ).mul hw_c).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)]
    congr 1
    rw [show (fun u ↦ κ * deriv (deriv (G s)) u * w s u) =
          fun u ↦ κ * (deriv (deriv (G s)) u * ((b₁ s - b₀ s) * u + b₀ s)) by
        ext u; simp only [w]; ring, intervalIntegral.integral_const_mul,
      integral_deriv_deriv_mul_affine (isDirichletTestFun_slice hG s) (b₁ s - b₀ s) (b₀ s)]; ring
  have hds : ∀ u, Continuous (fun s ↦ deriv (G s) u) := fun u ↦
    (((hG.1.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const).congr
      fun s ↦ (deriv_space_eq_fderiv hG.1 s u).symm
  have hbc : Continuous (fun s ↦ deriv (G s) 1 * (κ * b₁ s) - deriv (G s) 0 * (κ * b₀ s)) :=
    ((hds 1).mul (hb₁.continuous.const_mul κ)).sub ((hds 0).mul (hb₀.continuous.const_mul κ))
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hdt.mul hw_c) 0 1).intervalIntegrable 0 T) (hbc.intervalIntegrable 0 T), htime]; ring

/-- Positive witness: every stationary affine profile $e(s, u) = a u + b$ is a space-time weak
solution with zero source $S = 0$ and boundary fluxes $b_0 \equiv \kappa b$,
$b_1 \equiv \kappa (a + b)$. -/
theorem isSpaceTimeWeakDirichletHeatSol_affine (κ T a b : ℝ) :
    IsSpaceTimeWeakDirichletHeatSol κ T (fun _ _ ↦ 0) (fun _ ↦ κ * b) (fun _ ↦ κ * (a + b))
      (fun u ↦ a * u + b) (fun _ u ↦ a * u + b) := by
  refine ⟨((by fun_prop : Continuous fun p : ℝ × ℝ ↦ a * p.2 + b).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self), fun G hG ↦ ?_⟩
  have hw := affine_lifting_weak_identity (κ := κ) (b₀ := fun _ ↦ b) (b₁ := fun _ ↦ a + b)
    contDiff_const contDiff_const hG
  dsimp only at hw; simp_rw [deriv_const, mul_zero, add_zero, neg_zero] at hw
  simp_rw [mul_zero, intervalIntegral.integral_zero] at hw
  have hlin : ∀ u : ℝ, (1 - u) * b + u * (a + b) = a * u + b := fun u ↦ by ring
  simp_rw [hlin] at hw; simp_rw [mul_zero, intervalIntegral.integral_zero, add_zero]; linarith

/-- Negative witness: the nonzero constant profile $e \equiv 1$ fails to be a space-time weak
solution for zero source $S = 0$ and zero boundary fluxes $b_0 = b_1 = 0$ on $(0, 1)^2$. -/
theorem not_isSpaceTimeWeakDirichletHeatSol_const_one_zero_bc :
    ¬ IsSpaceTimeWeakDirichletHeatSol 1 1 (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ _ ↦ 1) := by
  intro hsol
  let B : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let G : ℝ → ℝ → ℝ := fun s u ↦ B s * dirichletSineMode 0 u
  have hB_out : ∀ s, s ∉ Ioo ((1 : ℝ) / 4) (3 / 4) → B s = 0 := fun s hs ↦ by
    refine B.zero_of_le_dist ?_; rw [Real.dist_eq, le_abs]
    by_cases h1 : s ≤ 1 / 4
    · right; linarith
    · left; by_contra hlt; exact hs ⟨by linarith, by linarith⟩
  have hB_sm : ContDiff ℝ ∞ B := B.contDiff
  have hG_test : IsSpaceTimeDirichletTestFun 1 G := ⟨(hB_sm.comp contDiff_fst).mul
      ((by rw [dirichletSineMode_def]; fun_prop : ContDiff ℝ ∞ (dirichletSineMode 0)).comp
        contDiff_snd), fun s ↦ by simp [G, dirichletSineMode_apply, Real.sin_pi],
    fun s hs u ↦ by simp [G, hB_out s (fun h ↦ by linarith [h.2])]⟩
  have hB0 : B 0 = 0 := hB_out 0 (fun h ↦ by linarith [h.1])
  have hB1 : B 1 = 0 := hB_out 1 (fun h ↦ by linarith [h.2])
  have hterm : ∀ s u, deriv (fun τ ↦ G τ u) s + 1 * deriv (deriv (G s)) u =
      (deriv B s - π ^ 2 * B s) * dirichletSineMode 0 u := fun s u ↦ by
    have hdt := ((hB_sm.differentiable (by simp) s).hasDerivAt.mul_const
      (dirichletSineMode 0 u)).deriv
    have hdu1 : deriv (G s) = fun v ↦ B s * deriv (dirichletSineMode 0) v := funext fun v ↦
      ((hasDerivAt_deriv_iff.2 ((isDirichletTestFun_dirichletSineMode 0).1.differentiable
        (by norm_num) v)).const_mul (B s)).deriv
    have hdu2 : deriv (deriv (G s)) u = B s * (-π ^ 2 * dirichletSineMode 0 u) := by
      rw [hdu1, ((hasDerivAt_deriv_iff.2
        ((isDirichletTestFun_dirichletSineMode 0).1.differentiable_deriv_two u)).const_mul
        (B s)).deriv, deriv_deriv_dirichletSineMode]; simp
    rw [show deriv (fun τ ↦ G τ u) s = _ from hdt, hdu2]; ring
  have heq := hsol.2 G hG_test
  simp_rw [hterm, mul_one, mul_zero, intervalIntegral.integral_zero, sub_zero, add_zero,
    show ∀ u, G 0 u = 0 from fun u ↦ by simp [G, hB0], intervalIntegral.integral_zero, zero_add,
    intervalIntegral.integral_const_mul, integral_dirichletSineMode_zero,
    intervalIntegral.integral_mul_const] at heq
  have hderivB : ∫ s in (0 : ℝ)..1, deriv B s = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hB_sm.differentiable (by simp) s).hasDerivAt)
      ((hB_sm.continuous_deriv (by simp)).intervalIntegrable 0 1), hB1, hB0, sub_self]
  rw [intervalIntegral.integral_sub ((hB_sm.continuous_deriv (by simp)).intervalIntegrable 0 1)
    ((B.continuous.const_mul (π ^ 2)).intervalIntegrable 0 1),
    hderivB, zero_sub, intervalIntegral.integral_const_mul] at heq
  have hB_pos : 0 < ∫ s in (0 : ℝ)..1, B s := by
    rw [intervalIntegral_zero_one_eq_Ioo]
    have hsub : Ioo ((3 : ℝ) / 8) (5 / 8) ⊆ Ioo (0 : ℝ) 1 := fun _ hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmono := setIntegral_mono_set (μ := volume)
      (B.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ B.nonneg) (Eventually.of_forall hsub)
    have hone : ∫ s in Ioo ((3 : ℝ) / 8) (5 / 8), B s = 1 / 4 := by
      rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ B.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hs.1, hs.2]),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo]; norm_num
    linarith
  have hpi := Real.pi_pos
  nlinarith [show 0 < π ^ 2 * ∫ s in (0 : ℝ)..1, B s by positivity, show 0 < 2 / π by positivity]

/-! ### Existence of space-time weak Dirichlet heat solutions (zero source) -/

private lemma summable_inv_dirichletEig :
    Summable (fun k : ℕ ↦ ((((k : ℝ) + 1) * π) ^ 2)⁻¹) := by
  have h1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num))
  exact (h1.mul_left (π ^ 2)⁻¹).congr fun k ↦ by push_cast; rw [mul_pow, mul_inv, one_div]; ring

private lemma abs_mul_dirichletSineMode_le (k : ℕ) (x u : ℝ) :
    |x * dirichletSineMode k u| ≤ |x| := by
  rw [abs_mul, dirichletSineMode_apply]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hF : ∀ k, Integrable (F k) μ)
    (hsum : Summable fun k ↦ ∫ a, ‖F k a‖ ∂μ) :
    Integrable (fun a ↦ ∑' k, F k a) μ := by
  have htop : ∑' k, ∫⁻ a, ‖F k a‖ₑ ∂μ ≠ ⊤ := by
    have heq : ∀ k, ∫⁻ a, ‖F k a‖ₑ ∂μ = (‖∫ a, ‖F k a‖ ∂μ‖₊ : ℝ≥0∞) := fun k ↦ by
      dsimp only [eNorm]; rw [lintegral_coe_eq_integral _ (hF k).norm, ENNReal.coe_nnreal_eq,
        coe_nnNorm, Real.norm_of_nonneg (integral_nonneg fun a ↦ norm_nonneg (F k a))]
      simp only [coe_nnNorm]
    simp_rw [heq]; exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hsum.abs)
  have hfin : ∫⁻ a, ∑' k, ‖F k a‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hF k).aestronglyMeasurable.eNorm]; exact lt_top_iff_ne_top.2 htop
  have hae := (ae_lt_top' (AEMeasurable.tsum fun k ↦ (hF k).aestronglyMeasurable.eNorm)
    hfin.ne).mono fun a ha ↦ Summable.of_eNorm ha.ne
  exact ⟨aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hF k).aestronglyMeasurable)
      (hae.mono fun a ha ↦ ha.hasSum.tendsto_sum_nat),
    (lintegral_mono fun a ↦ eNorm_tsum_le_tsum_eNorm).trans_lt hfin⟩

private lemma integrable_prod_Ioo_of_continuous (T : ℝ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Integrable f ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

private lemma setIntegral_Ioo_abs_le_const {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hC : ∀ x ∈ Ioo a b, |f x| ≤ C) :
    ∫ x in Ioo a b, |f x| ≤ (b - a) * C := by
  have hmono := setIntegral_mono_on (hf.abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (integrableOn_const (C := C) (s := Ioo a b)
      (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) measurableSet_Ioo hC
  simpa [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.2 hab)] using hmono

private lemma intervalIntegral_exp_const {α a : ℝ} (hα : α ≠ 0) :
    ∫ s in (0 : ℝ)..a, Real.exp (α * s) = (Real.exp (α * a) - 1) / α := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ ↦ Real.exp (α * τ) / α)
    (fun s _ ↦ (((Real.hasDerivAt_exp (α * s)).comp s
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul α)).div_const α
      ).congr_deriv (by field_simp [hα]))
    ((by fun_prop : Continuous fun s ↦ Real.exp (α * s)).intervalIntegrable 0 a)]
  simp [sub_div]

private lemma two_mul_integral_dirichletSineMode_mul (m k : ℕ) :
    2 * ∫ u in (0 : ℝ)..1, dirichletSineMode m u * dirichletSineMode k u =
      if m = k then 1 else 0 := by
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((k : ℝ) + 1) * θ)
  rw [show (fun u : ℝ ↦ dirichletSineMode m u * dirichletSineMode k u) = fun u ↦ g (π * u) by
        ext u; simp only [g, dirichletSineMode_apply]; congr 2 <;> ring,
    intervalIntegral.integral_comp_mul_left g Real.pi_ne_zero, mul_zero, mul_one, smul_eq_mul,
    show ∫ θ in (0 : ℝ)..π, g θ = if m = k then π / 2 else 0 by
      simpa [g, Nat.cast_succ] using TauCeti.integral_sin_succ_mul_sin_succ m k]
  by_cases hmk : m = k; · subst hmk; simp only [↓reduceIte]; field_simp [Real.pi_ne_zero]
  · simp [hmk]

private lemma integral_deriv_deriv_mul_dirichletSineMode {H : ℝ → ℝ}
    (hH : IsDirichletTestFun H) (k : ℕ) :
    ∫ u in (0 : ℝ)..1, deriv (deriv H) u * dirichletSineMode k u =
      -(((k : ℝ) + 1) * π) ^ 2 * ∫ u in (0 : ℝ)..1, H u * dirichletSineMode k u := by
  have hsk := isDirichletTestFun_dirichletSineMode k
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun u _ ↦ (hsk.1.differentiable (by norm_num) u).hasDerivAt)
    (fun u _ ↦ (hH.1.differentiable_deriv_two u).hasDerivAt)
    ((hsk.1.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
    (hH.1.deriv'.continuous_deriv_one.intervalIntegrable 0 1)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun u _ ↦ (hsk.1.differentiable_deriv_two u).hasDerivAt)
    (fun u _ ↦ (hH.1.differentiable (by norm_num) u).hasDerivAt)
    (hsk.1.deriv'.continuous_deriv_one.intervalIntegrable 0 1)
    ((hH.1.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
  rw [hsk.2.1, hsk.2.2, zero_mul, zero_mul, sub_self, zero_sub] at h1
  rw [hH.2.1, hH.2.2, mul_zero, mul_zero, sub_self, zero_sub] at h2
  rw [show ∫ u in (0 : ℝ)..1, deriv (deriv H) u * dirichletSineMode k u =
        ∫ u in (0 : ℝ)..1, dirichletSineMode k u * deriv (deriv H) u by congr 1 with u; ring,
    h1, h2, neg_neg, ← intervalIntegral.integral_const_mul]
  congr 1 with u; rw [deriv_deriv_dirichletSineMode]; ring

private lemma abs_integral_mul_dirichletSineMode_le {H : ℝ → ℝ} (hH : IsDirichletTestFun H)
    {M : ℝ} (hM : ∀ u ∈ Icc (0 : ℝ) 1, |deriv (deriv H) u| ≤ M) (k : ℕ) :
    |∫ u in (0 : ℝ)..1, H u * dirichletSineMode k u| ≤ M / (((k : ℝ) + 1) * π) ^ 2 := by
  have heig : 0 < (((k : ℝ) + 1) * π) ^ 2 := by have := Real.pi_pos; positivity
  refine (le_div_iff₀' heig).2 ?_
  rw [← abs_of_pos heig, ← abs_neg ((((k : ℝ) + 1) * π) ^ 2), ← abs_mul,
    ← integral_deriv_deriv_mul_dirichletSineMode hH k, intervalIntegral_zero_one_eq_Ioo]
  exact abs_integral_le_integral_abs.trans ((setIntegral_Ioo_abs_le_const zero_le_one
    (hH.1.deriv'.continuous_deriv_one.mul (isDirichletTestFun_dirichletSineMode k).1.continuous)
    fun u hu ↦ (abs_mul_dirichletSineMode_le k _ u).trans
      (hM u (Ioo_subset_Icc_self hu))).trans_eq (by ring))

private lemma fourierSine_parseval_L1 {H φ : ℝ → ℝ} (hH : IsDirichletTestFun H)
    (hφ : IntegrableOn φ (Ioo (0 : ℝ) 1) volume) :
    (∑' k : ℕ, (2 * ∫ u in (0 : ℝ)..1, dirichletSineMode k u * φ u) *
        (∫ u in (0 : ℝ)..1, H u * dirichletSineMode k u) = ∫ u in (0 : ℝ)..1, H u * φ u) ∧
      Summable fun k ↦ (2 * ∫ u in (0 : ℝ)..1, dirichletSineMode k u * φ u) *
        (∫ u in (0 : ℝ)..1, H u * dirichletSineMode k u) := by
  have := isFiniteMeasure_Ioo_zero_one
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    hH.1.deriv'.continuous_deriv_one.continuousOn
  let g : ℕ → ℝ := fun k ↦ ∫ y in (0 : ℝ)..1, H y * dirichletSineMode k y
  have hg_sum : Summable (fun k ↦ |2 * g k|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      rw [abs_mul, abs_of_pos two_pos, mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (abs_integral_mul_dirichletSineMode_le hH
        (fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu) k) zero_le_two)
      (summable_inv_dirichletEig.mul_left (2 * M))
  let S : ℝ → ℝ := fun u ↦ ∑' k : ℕ, 2 * g k * dirichletSineMode k u
  have hS_ae : S =ᵐ[μ] H := by
    have hS_summ : ∀ u, Summable (fun k ↦ ‖2 * g k * dirichletSineMode k u‖) := fun u ↦
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_mul_dirichletSineMode_le k _ u) hg_sum
    have hS_lp : MemLp S 2 μ := MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          (continuous_const.mul
            (isDirichletTestFun_dirichletSineMode k).1.continuous).aestronglyMeasurable)
        (Eventually.of_forall fun u ↦ (hS_summ u).of_norm.hasSum.tendsto_sum_nat))
      (∑' k, |2 * g k|) (Eventually.of_forall fun u ↦
        (norm_tsum_le_tsum_norm (hS_summ u)).trans ((hS_summ u).tsum_le_tsum
          (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_mul_dirichletSineMode_le k _ u) hg_sum))
    have horth : ∀ m : ℕ, ∫ u in (0 : ℝ)..1, dirichletSineMode m u * (S u - H u) = 0 := fun m ↦ by
      let q : ℕ → ℝ → ℝ := fun k u ↦ dirichletSineMode m u * (2 * g k * dirichletSineMode k u)
      have hsm := (isDirichletTestFun_dirichletSineMode m).1.continuous
      have hFc : ∀ k, Continuous (q k) := fun k ↦
        hsm.mul (continuous_const.mul (isDirichletTestFun_dirichletSineMode k).1.continuous)
      have hFi : ∀ k, Integrable (q k) μ := fun k ↦
        (hFc k).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hFs : Summable fun k ↦ ∫ u, ‖q k u‖ ∂μ :=
        Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
          (setIntegral_Ioo_abs_le_const zero_le_one (hFc k) fun u _ ↦ by
            dsimp only [q]; rw [mul_comm (dirichletSineMode m u)]
            exact (abs_mul_dirichletSineMode_le m _ u).trans
              (abs_mul_dirichletSineMode_le k _ u)).trans_eq (by ring)) hg_sum
      have hS_int : ∫ u in (0 : ℝ)..1, dirichletSineMode m u * S u = g m := by
        rw [intervalIntegral_zero_one_eq_Ioo,
          show (fun u ↦ dirichletSineMode m u * S u) = fun u ↦ ∑' k, q k u by
            ext u; exact tsum_mul_left.symm,
          ← integral_tsum_of_summable_integral_norm hFi hFs,
          tsum_congr fun k ↦ by
            change ∫ u in Ioo (0 : ℝ) 1, _ = if k = m then g m else 0
            rw [show q k = fun u ↦ g k * (2 * (dirichletSineMode m u * dirichletSineMode k u)) by
                  ext u; simp only [q]; ring,
              integral_const_mul, integral_const_mul, ← intervalIntegral_zero_one_eq_Ioo,
              two_mul_integral_dirichletSineMode_mul]
            by_cases hmk : k = m; · subst hmk; simp
            · simp [hmk, Ne.symm hmk], tsum_ite_eq]
      have h1 : IntervalIntegrable (fun u ↦ dirichletSineMode m u * S u) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
          ((memLp_two_Ioo_of_continuousOn hsm.continuousOn).integrable_mul hS_lp)
      have h2 : IntervalIntegrable (fun u ↦ dirichletSineMode m u * H u) volume 0 1 :=
        (show Continuous fun u ↦ dirichletSineMode m u * H u from
          hsm.mul hH.1.continuous).intervalIntegrable 0 1
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub h1 h2, hS_int,
        show ∫ u in (0 : ℝ)..1, dirichletSineMode m u * H u = g m by
          simp only [g]; congr 1 with u; ring, sub_self]
    filter_upwards [ae_eq_zero_of_forall_integral_dirichletSineMode_eq_zero
      (hS_lp.sub (memLp_two_Ioo_of_continuousOn hH.1.continuous.continuousOn)) horth] with u hu
    exact sub_eq_zero.1 hu
  let A : ℕ → ℝ → ℝ := fun k u ↦ (2 * g k * dirichletSineMode k u) * φ u
  have hA_int : ∀ k, Integrable (A k) μ := fun k ↦
    hφ.bdd_mul ((isDirichletTestFun_dirichletSineMode k).1.continuous.const_mul
      _).aestronglyMeasurable (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_dirichletSineMode_le k _ u)
  have hA_sum : Summable fun k ↦ ∫ u, ‖A k u‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [← integral_const_mul]
      exact setIntegral_mono_on (hA_int k).norm (hφ.abs.const_mul _) measurableSet_Ioo fun u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_mul_dirichletSineMode_le k _ u) (abs_nonneg _))
      (hg_sum.mul_right (∫ u in Ioo (0 : ℝ) 1, |φ u|))
  simp_rw [show ∀ k, (2 * ∫ u in (0 : ℝ)..1, dirichletSineMode k u * φ u) *
      (∫ u in (0 : ℝ)..1, H u * dirichletSineMode k u) = ∫ u, A k u ∂μ from fun k ↦ by
    dsimp only [A, μ]; rw [intervalIntegral_zero_one_eq_Ioo,
      mul_comm (2 * ∫ u in Ioo (0 : ℝ) 1, dirichletSineMode k u * φ u), ← mul_assoc,
      ← integral_const_mul]; congr 1 with u; ring]
  refine ⟨?_, hA_sum.of_norm_bounded fun k ↦ norm_integral_le_integral_norm _⟩
  rw [integral_tsum_of_summable_integral_norm hA_int hA_sum, intervalIntegral_zero_one_eq_Ioo]
  exact integral_congr_ae (hS_ae.mono fun u hu ↦ by
    dsimp only [A]; rw [tsum_mul_right]; exact congrArg (· * φ u) hu)

private lemma modal_ode_sol_spec {α T a₀ Bf : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (hBf : 0 ≤ Bf)
    {f₀ : ℝ → ℝ} (hf₀ : Continuous f₀) (hf_le : ∀ s ∈ Icc (0 : ℝ) T, |f₀ s| ≤ Bf) :
    let c₀ : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (a₀ + ∫ τ in (0 : ℝ)..s, Real.exp (α * τ) * f₀ τ)
    (∀ s, HasDerivAt c₀ (-α * c₀ s + f₀ s) s) ∧
      ∫ s in Ioo (0 : ℝ) T, |c₀ s| ≤ (|a₀| + Bf * T) / α := by
  intro c₀
  have hderiv : ∀ s, HasDerivAt c₀ (-α * c₀ s + f₀ s) s := fun s ↦ by
    have hc : Continuous (fun τ ↦ Real.exp (α * τ) * f₀ τ) := by fun_prop
    have hP := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter volume (𝓝 s)) hc.continuousAt).const_add a₀
    have hE := (Real.hasDerivAt_exp (-α * s)).comp s
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-α))
    refine (hE.mul hP).congr_deriv ?_
    have hmul : Real.exp (-α * s) * Real.exp (α * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    dsimp only [c₀, Function.comp_apply]; linear_combination f₀ s * hmul
  refine ⟨hderiv, ?_⟩
  have hpt : ∀ s ∈ Icc (0 : ℝ) T, |c₀ s| ≤ Real.exp (-α * s) * |a₀| + Bf / α := fun s hs ↦ by
    have hsub : |∫ τ in (0 : ℝ)..s, Real.exp (α * τ) * f₀ τ| ≤
        Bf * ((Real.exp (α * s) - 1) / α) := by
      rw [← intervalIntegral_exp_const hα.ne', ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
        ((by fun_prop : Continuous fun τ ↦ Real.exp (α * τ) * f₀ τ).abs.integrableOn_Icc
          (μ := volume) |>.mono_set Ioc_subset_Icc_self)
        ((by fun_prop : Continuous fun τ ↦ Bf * Real.exp (α * τ)).integrableOn_Icc
          (μ := volume) |>.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun τ hτ ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm Bf]
      exact mul_le_mul_of_nonneg_left (hf_le τ ⟨hτ.1.le, hτ.2.trans hs.2⟩) (Real.exp_pos _).le
    have hstep : |c₀ s| ≤ Real.exp (-α * s) * (|a₀| + Bf * ((Real.exp (α * s) - 1) / α)) := by
      dsimp only [c₀]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add le_rfl hsub)) (Real.exp_pos _).le
    have hm : Real.exp (-α * s) * Real.exp (α * s) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hle1 : Real.exp (-α * s) * (Bf * ((Real.exp (α * s) - 1) / α)) ≤ Bf / α := by
      rw [show Real.exp (-α * s) * (Bf * ((Real.exp (α * s) - 1) / α)) =
          (Bf / α) * (1 - Real.exp (-α * s)) by linear_combination (Bf / α) * hm]
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-α * s)])
    linarith
  have hmono := setIntegral_mono_on
    ((continuous_iff_continuousAt.2 fun s ↦ (hderiv s).continuousAt).abs.integrableOn_Icc
      (μ := volume) |>.mono_set Ioo_subset_Icc_self)
    ((by fun_prop : Continuous fun s ↦ Real.exp (-α * s) * |a₀| + Bf / α).integrableOn_Icc
      (μ := volume) |>.mono_set Ioo_subset_Icc_self)
    measurableSet_Ioo fun s hs ↦ hpt s (Ioo_subset_Icc_self hs)
  have hE_int : ∫ s in Ioo (0 : ℝ) T, (Real.exp (-α * s) * |a₀| + Bf / α) =
      (|a₀| / α) * (1 - Real.exp (-α * T)) + (Bf / α) * T := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun s ↦ Real.exp (-α * s) * |a₀|).intervalIntegrable 0 T)
        intervalIntegrable_const, intervalIntegral.integral_mul_const,
      intervalIntegral_exp_const (neg_ne_zero.2 hα.ne'),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hα.ne']; ring
  have h1 : (|a₀| / α) * (1 - Real.exp (-α * T)) ≤ |a₀| / α :=
    mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-α * T)])
  linarith [hmono, hE_int, h1, show (|a₀| + Bf * T) / α = |a₀| / α + (Bf / α) * T by ring]

private lemma modal_spaceTime_ibp {κ T : ℝ} {G : ℝ → ℝ → ℝ} (hG : IsSpaceTimeDirichletTestFun T G)
    (k : ℕ) {c₀ f₀ : ℝ → ℝ} (hf₀ : Continuous f₀)
    (hc₀ : ∀ s, HasDerivAt c₀ (-(κ * (((k : ℝ) + 1) * π) ^ 2) * c₀ s + f₀ s) s) :
    ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1,
        (deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u) * (c₀ s * dirichletSineMode k u) =
      -c₀ 0 * (∫ u in (0 : ℝ)..1, G 0 u * dirichletSineMode k u) -
        ∫ s in (0 : ℝ)..T, f₀ s * (∫ u in (0 : ℝ)..1, G s u * dirichletSineMode k u) := by
  set eig : ℝ := (((k : ℝ) + 1) * π) ^ 2
  have hc_c : Continuous c₀ := continuous_iff_continuousAt.2 fun s ↦ (hc₀ s).continuousAt
  let c' : ℝ → ℝ := fun s ↦ -(κ * eig) * c₀ s + f₀ s; have hc'_c : Continuous c' := by fun_prop
  have hdt := continuous_deriv_time hG.1; have hdu2 := continuous_deriv_deriv_space hG.1
  have hsk_c := (isDirichletTestFun_dirichletSineMode k).1.continuous
  have hF : Continuous (Function.uncurry fun s u ↦ c₀ s * dirichletSineMode k u) :=
    (hc_c.comp continuous_fst).mul (hsk_c.comp continuous_snd)
  let gHat : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..1, G s u * dirichletSineMode k u
  have hgHat_c : Continuous gHat :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hG.1.continuous.mul (hsk_c.comp continuous_snd)) 0 1
  have hsplit : ∀ s : ℝ, ∫ u in (0 : ℝ)..1,
        (deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u) * (c₀ s * dirichletSineMode k u) =
      (∫ u in (0 : ℝ)..1, deriv (fun τ ↦ G τ u) s * (c₀ s * dirichletSineMode k u)) +
      (-(κ * eig) * (c₀ s * gHat s)) := fun s ↦ by
    simp_rw [add_mul]
    rw [intervalIntegral.integral_add
        ((show Continuous fun u ↦ deriv (fun τ ↦ G τ u) s * (c₀ s * dirichletSineMode k u) from
          (hdt.mul hF).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)
        ((show Continuous fun u ↦ κ * deriv (deriv (G s)) u * (c₀ s * dirichletSineMode k u) from
          ((hdu2.const_mul κ).mul hF).comp
            (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1)]
    congr 1
    rw [show (fun u ↦ κ * deriv (deriv (G s)) u * (c₀ s * dirichletSineMode k u)) =
          fun u ↦ (κ * c₀ s) * (deriv (deriv (G s)) u * dirichletSineMode k u) by ext u; ring,
      intervalIntegral.integral_const_mul,
      integral_deriv_deriv_mul_dirichletSineMode (isDirichletTestFun_slice hG s) k]
    simp only [gHat, eig]; ring
  have htime := spaceTime_time_ibp hG hF (Pt := fun s u ↦ c' s * dirichletSineMode k u)
    ((hc'_c.comp continuous_fst).mul (hsk_c.comp continuous_snd))
    (fun s u ↦ (hc₀ s).mul_const (dirichletSineMode k u))
  simp_rw [show ∀ (a : ℝ) (s : ℝ), ∫ u in (0 : ℝ)..1, G s u * (a * dirichletSineMode k u) =
      a * gHat s from fun a s ↦ by
    rw [show (fun u ↦ G s u * (a * dirichletSineMode k u)) =
          fun u ↦ a * (G s u * dirichletSineMode k u) by ext u; ring,
      intervalIntegral.integral_const_mul]] at htime
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hdt.mul hF) 0 1).intervalIntegrable 0 T)
    ((by fun_prop : Continuous fun s ↦ -(κ * eig) * (c₀ s * gHat s)).intervalIntegrable 0 T), htime]
  have hcomb : (∫ s in (0 : ℝ)..T, -(κ * eig) * (c₀ s * gHat s)) -
      (∫ s in (0 : ℝ)..T, c' s * gHat s) = -(∫ s in (0 : ℝ)..T, f₀ s * gHat s) := by
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s ↦ -(κ * eig) * (c₀ s * gHat s)).intervalIntegrable 0 T)
      ((by fun_prop : Continuous fun s ↦ c' s * gHat s).intervalIntegrable 0 T),
      ← intervalIntegral.integral_neg]; congr 1 with s; simp only [c']; ring
  linarith

/-- Existence of a space-time weak solution to the 1D inhomogeneous Dirichlet heat equation
$\partial_s e = \kappa \partial_{uu}^2 e$ with zero source $S = 0$, $C^1$ boundary fluxes
$b_0, b_1$, and integrable initial datum $e_0 \in L^1((0, 1))$ for $\kappa > 0$ and $T \ge 0$. -/
theorem exists_isSpaceTimeWeakDirichletHeatSol_zero_source {κ T : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T)
    {b₀ b₁ e₀ : ℝ → ℝ} (hb₀ : ContDiff ℝ 1 b₀) (hb₁ : ContDiff ℝ 1 b₁)
    (he₀ : IntegrableOn e₀ (Ioo (0 : ℝ) 1) volume) :
    ∃ e : ℝ → ℝ → ℝ, IsSpaceTimeWeakDirichletHeatSol κ T (fun _ _ ↦ 0) b₀ b₁ e₀ e := by
  let w : ℝ → ℝ → ℝ := fun s u ↦ (1 - u) * (b₀ s / κ) + u * (b₁ s / κ)
  let h : ℝ → ℝ → ℝ := fun s u ↦ -((1 - u) * (deriv b₀ s / κ) + u * (deriv b₁ s / κ))
  let v₀ : ℝ → ℝ := fun u ↦ e₀ u - w 0 u
  have hw_c : Continuous (Function.uncurry w) := by
    have := hb₀.continuous; have := hb₁.continuous; unfold Function.uncurry w; fun_prop
  have hh_c : Continuous (Function.uncurry h) := by
    have := hb₀.continuous_deriv le_rfl; have := hb₁.continuous_deriv le_rfl
    unfold Function.uncurry h; fun_prop
  have hv₀_int : IntegrableOn v₀ (Ioo (0 : ℝ) 1) volume := he₀.sub
    ((hw_c.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self)
  obtain ⟨Mh, hMh⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hh_c.continuousOn
  have hMh_nn : 0 ≤ Mh :=
    (norm_nonneg _).trans (hMh (0, 0) ⟨⟨le_rfl, hT⟩, ⟨le_rfl, zero_le_one⟩⟩)
  let eig : ℕ → ℝ := fun k ↦ (((k : ℝ) + 1) * π) ^ 2
  have heig_pos : ∀ k, 0 < eig k := fun k ↦ by have := Real.pi_pos; positivity
  let a : ℕ → ℝ := fun k ↦ 2 * ∫ u in (0 : ℝ)..1, dirichletSineMode k u * v₀ u
  let f : ℕ → ℝ → ℝ := fun k s ↦ 2 * ∫ u in (0 : ℝ)..1, dirichletSineMode k u * h s u
  let c : ℕ → ℝ → ℝ := fun k s ↦
    Real.exp (-(κ * eig k) * s) * (a k + ∫ τ in (0 : ℝ)..s, Real.exp ((κ * eig k) * τ) * f k τ)
  have hf_c : ∀ k, Continuous (f k) := fun k ↦
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((isDirichletTestFun_dirichletSineMode k).1.continuous.comp continuous_snd).mul hh_c) 0 1)
  set Ba : ℝ := 2 * ∫ u in Ioo (0 : ℝ) 1, |v₀ u|
  have ha_le : ∀ k, |a k| ≤ Ba := fun k ↦ by
    rw [abs_mul, abs_of_pos two_pos, intervalIntegral_zero_one_eq_Ioo]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans (setIntegral_mono_on
      ((hv₀_int.bdd_mul (isDirichletTestFun_dirichletSineMode k).1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_eq_abs, dirichletSineMode_apply]; exact Real.abs_sin_le_one _)).abs)
      hv₀_int.abs measurableSet_Ioo fun u _ ↦ by
        rw [mul_comm]; exact abs_mul_dirichletSineMode_le k _ u)) zero_le_two
  have hf_le : ∀ k, ∀ s ∈ Icc (0 : ℝ) T, |f k s| ≤ 2 * Mh := fun k s hs ↦ by
    rw [abs_mul, abs_of_pos two_pos, intervalIntegral_zero_one_eq_Ioo]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
      ((setIntegral_Ioo_abs_le_const zero_le_one
        ((isDirichletTestFun_dirichletSineMode k).1.continuous.mul
          (hh_c.comp (continuous_const.prodMk continuous_id))) fun u hu ↦ by
          rw [mul_comm]; exact (abs_mul_dirichletSineMode_le k _ u).trans
            (by simpa [Real.norm_eq_abs] using hMh (s, u) ⟨hs, Ioo_subset_Icc_self hu⟩)
        ).trans_eq (by ring))) zero_le_two
  have hc_spec : ∀ k, (∀ s, HasDerivAt (c k) (-(κ * eig k) * c k s + f k s) s) ∧
      ∫ s in Ioo (0 : ℝ) T, |c k s| ≤ (Ba + 2 * Mh * T) / (κ * eig k) := fun k ↦ by
    obtain ⟨hd, hbd⟩ := modal_ode_sol_spec (mul_pos hκ (heig_pos k)) hT (by positivity)
      (hf_c k) (hf_le k) (a₀ := a k)
    exact ⟨hd, hbd.trans (div_le_div_of_nonneg_right (by linarith [ha_le k])
      (mul_pos hκ (heig_pos k)).le)⟩
  have hc_c : ∀ k, Continuous (c k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ ((hc_spec k).1 s).continuousAt
  have hprod_meas : volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) =
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  let μp := (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioo (0 : ℝ) 1))
  let F : ℕ → ℝ × ℝ → ℝ := fun k p ↦ c k p.1 * dirichletSineMode k p.2
  have hF_int : ∀ k, Integrable (F k) μp := fun k ↦ integrable_prod_Ioo_of_continuous T
    (((hc_c k).comp continuous_fst).mul
      ((isDirichletTestFun_dirichletSineMode k).1.continuous.comp continuous_snd))
  have hF_sum : Summable fun k ↦ ∫ p, ‖F k p‖ ∂μp :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [MeasureTheory.integral_prod _ (hF_int k).norm]
      exact ((setIntegral_mono_on (hF_int k).norm.integral_prod_left
        ((hc_c k).abs.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo
        fun s _ ↦ (setIntegral_Ioo_abs_le_const zero_le_one
          ((isDirichletTestFun_dirichletSineMode k).1.continuous.const_mul (c k s))
          fun u _ ↦ abs_mul_dirichletSineMode_le k _ u).trans_eq (by ring)).trans
        (hc_spec k).2).trans_eq (by simp only [eig, div_eq_mul_inv, mul_inv]; ring))
      (summable_inv_dirichletEig.mul_left ((Ba + 2 * Mh * T) / κ))
  let v : ℝ → ℝ → ℝ := fun s u ↦ ∑' k : ℕ, c k s * dirichletSineMode k u
  let e : ℝ → ℝ → ℝ := fun s u ↦ w s u + v s u
  have hv_int : Integrable (Function.uncurry v) μp :=
    integrable_tsum_of_summable_integral_norm hF_int hF_sum
  have hw_int : Integrable (Function.uncurry w) μp := integrable_prod_Ioo_of_continuous T hw_c
  refine ⟨e, by rw [IntegrableOn, hprod_meas]; exact hw_int.add hv_int, fun G hG ↦ ?_⟩
  let LG : ℝ → ℝ → ℝ := fun s u ↦ deriv (fun τ ↦ G τ u) s + κ * deriv (deriv (G s)) u
  have hLG_c : Continuous (Function.uncurry LG) :=
    (continuous_deriv_time hG.1).add ((continuous_deriv_deriv_space hG.1).const_mul κ)
  obtain ⟨ML, hML⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hLG_c.continuousOn
  obtain ⟨MG, hMG⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
    (continuous_deriv_deriv_space hG.1).continuousOn
  have hLG_bdd : ∀ᵐ p ∂μp, ‖Function.uncurry LG p‖ ≤ ML := by
    rw [show μp = volume.restrict (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1) from hprod_meas.symm]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    exact hML p (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)
  have hLGv_int : Integrable (fun p : ℝ × ℝ ↦ LG p.1 p.2 * v p.1 p.2) μp :=
    hv_int.bdd_mul hLG_c.aestronglyMeasurable hLG_bdd
  have hLGw_int : Integrable (fun p : ℝ × ℝ ↦ LG p.1 p.2 * w p.1 p.2) μp :=
    hw_int.bdd_mul hLG_c.aestronglyMeasurable hLG_bdd
  have hLG_F_int : ∀ k, Integrable (fun p : ℝ × ℝ ↦ LG p.1 p.2 * F k p) μp := fun k ↦
    (hF_int k).bdd_mul hLG_c.aestronglyMeasurable hLG_bdd
  have hLG_F_sum : Summable fun k ↦ ∫ p, ‖LG p.1 p.2 * F k p‖ ∂μp :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [← integral_const_mul]
      refine integral_mono_ae (hLG_F_int k).norm ((hF_int k).norm.const_mul ML) ?_
      filter_upwards [hLG_bdd] with p hp
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (hF_sum.mul_left ML)
  have hFub : ∀ {q : ℝ × ℝ → ℝ}, Integrable q μp →
      ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, q (s, u) = ∫ p, q p ∂μp := fun hq ↦ by
    rw [MeasureTheory.integral_prod _ hq, intervalIntegral.integral_of_le hT,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ intervalIntegral_zero_one_eq_Ioo _
  have hsplit_e : ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * e s u =
      (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * w s u) +
      (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * v s u) := by
    rw [hFub (q := fun p ↦ LG p.1 p.2 * e p.1 p.2) ((hLGw_int.add hLGv_int).congr
          (Eventually.of_forall fun p ↦ by simp only [e, Pi.add_apply]; ring)),
      hFub hLGw_int, hFub hLGv_int, ← integral_add hLGw_int hLGv_int]
    congr 1 with p; simp only [e]; ring
  have hv_tsum : ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * v s u =
      ∑' k : ℕ, ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * F k (s, u) := by
    rw [hFub hLGv_int, show (fun p : ℝ × ℝ ↦ LG p.1 p.2 * v p.1 p.2) =
          fun p ↦ ∑' k, LG p.1 p.2 * F k p by ext p; exact tsum_mul_left.symm,
      ← integral_tsum_of_summable_integral_norm hLG_F_int hLG_F_sum]
    exact tsum_congr fun k ↦ (hFub (hLG_F_int k)).symm
  let gHat : ℕ → ℝ → ℝ := fun k s ↦ ∫ u in (0 : ℝ)..1, G s u * dirichletSineMode k u
  have hgHat_c : ∀ k, Continuous (gHat k) := fun k ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hG.1.continuous.mul ((isDirichletTestFun_dirichletSineMode k).1.continuous.comp
        continuous_snd)) 0 1
  have hsum_a := fourierSine_parseval_L1 (isDirichletTestFun_slice hG 0) hv₀_int
  have hsum_f : (∑' k : ℕ, ∫ s in (0 : ℝ)..T, f k s * gHat k s =
      ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, G s u * h s u) ∧
      Summable (fun k ↦ ∫ s in (0 : ℝ)..T, f k s * gHat k s) := by
    let μT : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
    have hB_int : ∀ k, Integrable (fun s ↦ f k s * gHat k s) μT := fun k ↦
      ((hf_c k).mul (hgHat_c k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hB_sum : Summable fun k ↦ ∫ s, ‖f k s * gHat k s‖ ∂μT :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦
        (setIntegral_Ioo_abs_le_const hT (show Continuous fun s ↦ f k s * gHat k s from
          (hf_c k).mul (hgHat_c k)) fun s hs ↦ by
          rw [abs_mul]
          exact mul_le_mul (hf_le k s (Ioo_subset_Icc_self hs))
            (abs_integral_mul_dirichletSineMode_le (isDirichletTestFun_slice hG s)
              (fun u hu ↦ by simpa [Real.norm_eq_abs] using hMG (s, u) ⟨Ioo_subset_Icc_self hs, hu⟩)
              k) (abs_nonneg _) (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring))
        (summable_inv_dirichletEig.mul_left (2 * Mh * MG * T))
    simp_rw [show ∀ k, ∫ s in (0 : ℝ)..T, f k s * gHat k s = ∫ s, f k s * gHat k s ∂μT from
      fun _ ↦ by rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]]
    refine ⟨?_, hB_sum.of_norm_bounded fun k ↦ norm_integral_le_integral_norm _⟩
    rw [integral_tsum_of_summable_integral_norm hB_int hB_sum,
      intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      (fourierSine_parseval_L1 (isDirichletTestFun_slice hG s)
        ((hh_c.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)).1
  have hv_weak : ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * v s u =
      -(∫ u in (0 : ℝ)..1, G 0 u * v₀ u) -
        ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, G s u * h s u := by
    have hmode : ∀ k, ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * F k (s, u) =
        -(a k * gHat k 0) - ∫ s in (0 : ℝ)..T, f k s * gHat k s := fun k ↦ by
      have hm := modal_spaceTime_ibp hG k (hf_c k) (hc_spec k).1
      rw [show c k 0 = a k by simp [c]] at hm; simpa only [LG, F, gHat, neg_mul] using hm
    rw [hv_tsum]; simp_rw [hmode]; rw [hsum_a.2.neg.tsum_sub hsum_f.2, tsum_neg, hsum_a.1, hsum_f.1]
  have he₀_split : ∫ u in (0 : ℝ)..1, G 0 u * e₀ u =
      (∫ u in (0 : ℝ)..1, G 0 u * w 0 u) + (∫ u in (0 : ℝ)..1, G 0 u * v₀ u) := by
    have hG0 : Continuous (fun u ↦ G 0 u) :=
      hG.1.continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hG0.continuousOn
    rw [← intervalIntegral.integral_add
      ((show Continuous fun u ↦ G 0 u * w 0 u from
        hG0.mul (hw_c.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 1)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (hv₀_int.bdd_mul hG0.aestronglyMeasurable
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
              exact hM0 u (Ioo_subset_Icc_self hu))))]
    congr 1 with u; simp only [v₀]; ring
  have hw_weak := affine_lifting_weak_identity (κ := κ) (hb₀.div_const κ) (hb₁.div_const κ) hG
  dsimp only at hw_weak
  simp_rw [show ∀ s, deriv (fun x ↦ b₀ x / κ) s = deriv b₀ s / κ from fun s ↦
      ((hb₀.differentiable one_ne_zero s).hasDerivAt.div_const κ).deriv,
    show ∀ s, deriv (fun x ↦ b₁ x / κ) s = deriv b₁ s / κ from fun s ↦
      ((hb₁.differentiable one_ne_zero s).hasDerivAt.div_const κ).deriv,
    show ∀ s, κ * (b₀ s / κ) = b₀ s from fun _ ↦ mul_div_cancel₀ _ hκ.ne',
    show ∀ s, κ * (b₁ s / κ) = b₁ s from fun _ ↦ mul_div_cancel₀ _ hκ.ne'] at hw_weak
  simp_rw [mul_zero, intervalIntegral.integral_zero, add_zero]
  change 0 = (∫ u in (0 : ℝ)..1, G 0 u * e₀ u) +
      (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..1, LG s u * e s u) -
      ∫ s in (0 : ℝ)..T, (deriv (G s) 1 * b₁ s - deriv (G s) 0 * b₀ s)
  rw [he₀_split, hsplit_e, hv_weak]; linarith

end WeakDirichletHeat
end TauCeti.PDE
