/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianStability
public import PaperLib.Analysis.NonlinearPotentialPDE.KSubharmonicMollification

/-!
# Local $L^1$ Compactness and Smooth $k$-Hessian Continuity

This module develops the analytic bridge from smooth $k$-Hessian stability estimates to the
Trudinger–Wang $k$-Hessian measure operator:

1. **Shifted Mollifications**: basic invariance and $L^1$ contraction properties for mollifying
   $u \in \Phi^k(\Omega)$ on precompact open sets $V \Subset \Omega$.
2. **Local $L^1$ Convergence** (`TauCeti.PDE.tendsto_L1_on_compact_of_ae_tendsto`): any locally
   uniformly upper-bounded sequence $(u_m) \subset \Phi^k(\Omega)$ converging a.e. to
   $u \in \Phi^k(\Omega)$ converges in $L^1_{\mathrm{loc}}(\Omega)$ with uniform local $L^1$
   bounds, via the ball mean-value inequality, Moser's $L^{k+\varepsilon_0}$ estimate, Fatou's
   lemma, and truncation-dominated convergence.
3. **Uniform $L^1$-to-$S_k$ Continuity & Partition of Unity**
   (`TauCeti.PDE.smooth_kHessian_uniform_L1_continuity`,
   `TauCeti.PDE.exists_telescoping_partition_of_unity`): combines `truncation_kHessian_error` and
   `bounded_L1_kHessian_stability` with a division-free telescoping $C^2$ partition of unity.

## Main declarations

* `TauCeti.PDE.toReal_le_of_le_coe_of_nonneg`: upper bound on `EReal.toReal` below a nonnegative
  real threshold.
* `TauCeti.PDE.hessianMatrix_sub_const`, `TauCeti.PDE.kHessianOp_sub_const`: invariance of
  `euclidHessian` and `kHessianOp` under subtraction of a constant.
* `TauCeti.PDE.mollify_eq_on_of_eqOn`, `TauCeti.PDE.mollify_const_sub_eq`,
  `TauCeti.PDE.kHessianOp_mollify_eq_of_eqOn`: locality and affine-shift identities for
  mollifications and their $k$-Hessians.
* `TauCeti.PDE.smoothTrunc_lipschitz`: $1$-Lipschitz bound for `smoothTrunc M` ($M \ge 2$).
* `TauCeti.PDE.shifted_mollify_on_ball_props`: smooth $k$-admissibility, negative shift, and $L^1$
  contraction of shifted mollifications of $u \in \Phi^k(\Omega)$.
* `TauCeti.PDE.setIntegral_finset_biUnion_le_sum`: finite subadditivity of Bochner set integrals
  for nonnegative integrable functions.
* `TauCeti.PDE.tendsto_L1_on_compact_of_ae_tendsto`: uniform local $L^1$ bounds and $L^1(K)$
  convergence from locally uniformly upper-bounded a.e. convergence in $\Phi^k(\Omega)$.
* `TauCeti.PDE.smooth_kHessian_uniform_L1_continuity`: uniform $L^1$-to-$F_k$ continuity on balls
  for negative $C^3$ $k$-admissible functions with uniform $L^1$ bounds.
* `TauCeti.PDE.exists_telescoping_partition_of_unity`: division-free $C^2$ partition of unity on a
  compact subset of an open set, subordinate to balls with fourfold closures inside the open set.
* `TauCeti.PDE.exists_precompact_open_between`,
  `TauCeti.PDE.integrable_indicator_toReal_of_phiKSubharmonic`: precompact open neighborhoods of
  compacts and global integrability of truncated real parts $1_V u_{\mathbb{R}}$.
-/

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

namespace TauCeti.PDE

section TrudingerWangCompactness

open PaperLib.Analysis.NonlinearPotentialPDE

variable {N : ℕ}

/-! ### 1. Basic EReal, Hessian Shift, Mollification, and Lipschitz Helpers -/

/-- If an `EReal` value is `< ⊤` and `≤ (C : EReal)` with `0 ≤ C`, then its `toReal` is `≤ C`. -/
public theorem toReal_le_of_le_coe_of_nonneg {a : EReal} {C : ℝ}
    (ha_top : a < ⊤) (ha_le : a ≤ (C : EReal)) (hC : 0 ≤ C) : a.toReal ≤ C := by
  cases a with
  | bot => simpa using hC
  | top => exact absurd ha_top (lt_irrefl ⊤)
  | coe r => simpa using ha_le

/-- Subtracting a constant does not change the Hessian matrix. -/
public theorem hessianMatrix_sub_const (f : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    euclidHessian (fun y ↦ f y - c) x = euclidHessian f x := by
  have hfd : ∀ y, fderiv ℝ (fun z ↦ f z - c) y = fderiv ℝ f y := fun y ↦ by
    simp [sub_eq_add_neg]
  ext i j
  rw [euclidHessian_apply, euclidHessian_apply]
  have heq : (fun y ↦ fderiv ℝ (fun z ↦ f z - c) y (EuclideanSpace.single j 1)) =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) := funext fun y ↦ by rw [hfd y]
  rw [heq]

/-- Subtracting a constant does not change the $k$-Hessian operator. -/
public theorem kHessianOp_sub_const (k : ℕ) (f : EuclideanSpace ℝ (Fin N) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    kHessianOp k (fun y ↦ f y - c) x = kHessianOp k f x := by
  rw [kHessianOp_def, kHessianOp_def, hessianMatrix_sub_const]

/-- Mollification at `x` depends only on values inside `ball x ε`. -/
public theorem mollify_eq_on_of_eqOn {ε : ℝ} (hε : 0 < ε)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) {x : EuclideanSpace ℝ (Fin N)}
    (heq : ∀ y ∈ Metric.ball x ε, f y = g y) :
    mollify ε hε f x = mollify ε hε g x := by
  have hle : mollify ε hε (fun y ↦ f y - g y) x ≤ 0 :=
    mollify_le_const hε (hf.sub hg) fun y hy ↦ by
      change f y - g y ≤ 0; rw [heq y hy, sub_self]
  have hge : 0 ≤ mollify ε hε (fun y ↦ f y - g y) x :=
    const_le_mollify hε (hf.sub hg) fun y hy ↦ by
      change 0 ≤ f y - g y; rw [heq y hy, sub_self]
  rw [mollify_sub hε hf hg x] at hle hge
  linarith

/-- Mollification of `C - f` on `ball x ε` equals `C - mollify ε hε f x`. -/
public theorem mollify_const_sub_eq {ε : ℝ} (hε : 0 < ε)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) {x : EuclideanSpace ℝ (Fin N)} {C : ℝ}
    (heq : ∀ y ∈ Metric.ball x ε, g y = C - f y) :
    mollify ε hε g x = C - mollify ε hε f x := by
  have hloc_sub : LocallyIntegrable (fun y ↦ C - f y) volume := (locallyIntegrable_const C).sub hf
  have heq' : mollify ε hε g x = mollify ε hε (fun y ↦ C - f y) x :=
    mollify_eq_on_of_eqOn hε hg hloc_sub heq
  have hconst : mollify ε hε (fun _ : EuclideanSpace ℝ (Fin N) ↦ C) x = C :=
    le_antisymm (mollify_le_const hε (locallyIntegrable_const C) fun _ _ ↦ le_rfl)
      (const_le_mollify hε (locallyIntegrable_const C) fun _ _ ↦ le_rfl)
  rw [heq', mollify_sub hε (locallyIntegrable_const C) hf x, hconst]

/-- If `f = g` on `ball x (ε + δ)` with `0 < δ`, then their mollifications agree in a neighborhood
of `x`, hence have the same Hessian and $k$-Hessian at `x`. -/
public theorem kHessianOp_mollify_eq_of_eqOn {k : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) {x : EuclideanSpace ℝ (Fin N)}
    (heq : ∀ y ∈ Metric.ball x (ε + δ), f y = g y) :
    kHessianOp k (mollify ε hε f) x = kHessianOp k (mollify ε hε g) x := by
  have hnhds : mollify ε hε f =ᶠ[𝓝 x] mollify ε hε g := by
    filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
    refine mollify_eq_on_of_eqOn hε hf hg fun y hy ↦ heq y ?_
    rw [Metric.mem_ball] at hy hz ⊢
    exact (dist_triangle y z x).trans_lt (by linarith)
  have hfd_nhds : fderiv ℝ (mollify ε hε f) =ᶠ[𝓝 x] fderiv ℝ (mollify ε hε g) :=
    hnhds.fderiv
  have hhess : euclidHessian (mollify ε hε f) x = euclidHessian (mollify ε hε g) x := by
    ext i j
    rw [euclidHessian_apply, euclidHessian_apply]
    have hcomp : (fun y ↦ fderiv ℝ (mollify ε hε f) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        (fun y ↦ fderiv ℝ (mollify ε hε g) y (EuclideanSpace.single j 1)) :=
      hfd_nhds.mono fun y hy ↦ by dsimp only; rw [hy]
    rw [hcomp.fderiv_eq]
  rw [kHessianOp_def, kHessianOp_def, hhess]

/-- `smoothTrunc M` is 1-Lipschitz on $\mathbb{R}$ for every $M \ge 2$. -/
public theorem smoothTrunc_lipschitz {M : ℝ} (hM : 2 ≤ M) (s t : ℝ) :
    |smoothTrunc M s - smoothTrunc M t| ≤ |s - t| := by
  obtain ⟨hcd, hd1, _, _, _⟩ := smoothTrunc_props hM
  have hdiff : Differentiable ℝ (smoothTrunc M) := hcd.differentiable (by norm_num)
  have hmono1 : Monotone (smoothTrunc M) :=
    monotone_of_deriv_nonneg hdiff fun x ↦ (hd1 x).1
  have hmono2 : Monotone (fun x ↦ x - smoothTrunc M x) :=
    monotone_of_deriv_nonneg (differentiable_id.sub hdiff) fun x ↦ by
      have h1 : HasDerivAt (fun y ↦ y - smoothTrunc M y) (1 - deriv (smoothTrunc M) x) x :=
        (hasDerivAt_id x).sub (hdiff x).hasDerivAt
      rw [h1.deriv]; linarith [(hd1 x).2]
  rcases le_total s t with hst | hts
  · have h1 : smoothTrunc M s ≤ smoothTrunc M t := hmono1 hst
    have h2 : s - smoothTrunc M s ≤ t - smoothTrunc M t := hmono2 hst
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h1 : smoothTrunc M t ≤ smoothTrunc M s := hmono1 hts
    have h2 : t - smoothTrunc M t ≤ s - smoothTrunc M s := hmono2 hts
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- Elementary pointwise truncation bound for Vitali $L^1$ convergence: for $a, b \ge 0$,
$T \ge 1$, and $p > 1$, $|a - b| \le |\min(a, T) - \min(b, T)| + a^p / T^{p-1} + b^p / T^{p-1}$. -/
private lemma abs_sub_le_trunc_add_rpow {a b T p : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 1 ≤ T) (hp : 1 < p) :
    |a - b| ≤ |min a T - min b T| + a ^ p / T ^ (p - 1) + b ^ p / T ^ (p - 1) := by
  have hT_pos : 0 < T := by linarith
  have htail : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - min x T ∧ x - min x T ≤ x ^ p / T ^ (p - 1) := by
    intro x hx
    refine ⟨sub_nonneg.mpr (min_le_left x T), ?_⟩
    by_cases hxT : x ≤ T
    · rw [min_eq_left hxT, sub_self]
      exact div_nonneg (Real.rpow_nonneg hx p) (Real.rpow_nonneg hT_pos.le (p - 1))
    · have hTx : T < x := not_le.mp hxT
      have hx_pos : 0 < x := hT_pos.trans hTx
      rw [min_eq_right hTx.le, le_div_iff₀ (Real.rpow_pos_of_pos hT_pos (p - 1))]
      have hpow_le : T ^ (p - 1) ≤ x ^ (p - 1) :=
        Real.rpow_le_rpow hT_pos.le hTx.le (by linarith)
      have hxp : x * x ^ (p - 1) = x ^ p := by
        rw [← Real.rpow_one_add' hx_pos.le (by linarith)]
        congr 1; ring
      have h1 : (x - T) * T ^ (p - 1) ≤ x * T ^ (p - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hT_pos.le (p - 1))
      have h2 : x * T ^ (p - 1) ≤ x * x ^ (p - 1) :=
        mul_le_mul_of_nonneg_left hpow_le hx_pos.le
      linarith
  obtain ⟨ha1, ha2⟩ := htail a ha
  obtain ⟨hb1, hb2⟩ := htail b hb
  have hsplit : a - b = (min a T - min b T) + ((a - min a T) - (b - min b T)) := by ring
  rw [hsplit]
  have htri1 := abs_add_le (min a T - min b T) ((a - min a T) - (b - min b T))
  have htri2 : |(a - min a T) - (b - min b T)| ≤ (a - min a T) + (b - min b T) := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-! ### 2. Shifted Mollification Bounds and Local $L^1$ Convergence -/

/-- Uniform $L^1$ contraction and smooth $k$-admissibility of shifted mollifications of
$u \in \Phi^k(\Omega)$ on a precompact open set $V \Subset \Omega$. -/
public theorem shifted_mollify_on_ball_props {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω V : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_open : IsOpen V) (hV_comp : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω)
    {C : ℝ} (hC_nn : 0 ≤ C) (hC_ub : ∀ x ∈ closure V, u x ≤ (C : EReal))
    {x₀ : EuclideanSpace ℝ (Fin N)} {R ε : ℝ} (hε : 0 < ε)
    (hball_V : Metric.closedBall x₀ (R + ε) ⊆ V) :
    let w : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ mollify ε hε (V.indicator fun y ↦ (u y).toReal) x - (C + 1)
    ContDiffOn ℝ 3 w (Metric.ball x₀ R) ∧
    (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian w x)) ∧
    (∀ x ∈ Metric.ball x₀ R, w x ≤ -1) ∧
    IntegrableOn (fun x ↦ -w x) (Metric.ball x₀ R) volume ∧
    IntegrableOn (fun x ↦ C + 1 - (u x).toReal) V volume ∧
    ∫ x in Metric.ball x₀ R, (-w x) ∂volume ≤
      ∫ x in V, (C + 1 - (u x).toReal) ∂volume := by
  intro w
  obtain ⟨_, hloc_u⟩ :=
    ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu
  have hu_ksh : IsKSubharmonicOn k Ω u := ((mem_phiKSubharmonic_iff u).mp hu).1
  have hu_intV : IntegrableOn (fun y ↦ (u y).toReal) V volume :=
    (hloc_u.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure
  have hf_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
    (integrable_indicator_iff hV_open.measurableSet).mpr hu_intV
  have hV_fin : volume V ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hV_comp.measure_lt_top).ne
  have hsub_intV : IntegrableOn (fun y ↦ C + 1 - (u y).toReal) V volume :=
    (integrableOn_const (hs := hV_fin)).sub hu_intV
  have hcd_w : ContDiff ℝ (⊤ : ℕ∞) w :=
    (contDiff_mollify hε hf_int.locallyIntegrable).sub contDiff_const
  have hcd3 : ContDiffOn ℝ 3 w (Metric.ball x₀ R) := (hcd_w.of_le (by simp)).contDiffOn
  have hball_eps : ∀ x ∈ Metric.ball x₀ R, Metric.closedBall x ε ⊆ V := fun x hx y hy ↦ by
    refine hball_V ?_
    rw [Metric.mem_closedBall] at hy ⊢
    rw [Metric.mem_ball] at hx
    exact (dist_triangle y x x₀).trans (by linarith)
  have hadm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian w x) := fun x hx ↦ by
    dsimp only [w]
    rw [hessianMatrix_sub_const]
    exact isKAdmissibleMatrix_hessianMatrix_mollify hk1 hkN hΩ_open hΩ_conn
      hV_open hV_comp hV_sub hu hε (hball_eps x hx)
  have hle_neg1 : ∀ x ∈ Metric.ball x₀ R, w x ≤ -1 := fun x hx ↦ by
    have hpt : ∀ y ∈ Metric.ball x ε, (V.indicator fun z ↦ (u z).toReal) y ≤ C := fun y hy ↦ by
      have hyV : y ∈ V := hball_eps x hx (Metric.ball_subset_closedBall hy)
      rw [indicator_of_mem hyV]
      exact toReal_le_of_le_coe_of_nonneg (hu_ksh.lt_top (hV_sub (subset_closure hyV)))
        (hC_ub y (subset_closure hyV)) hC_nn
    have hm := mollify_le_const hε hf_int.locallyIntegrable hpt
    dsimp only [w]; linarith
  have hw_int : IntegrableOn (fun x ↦ -w x) (Metric.ball x₀ R) volume :=
    (hcd_w.continuous.neg.continuousOn.integrableOn_compact
      (isCompact_closedBall x₀ R)).mono_set Metric.ball_subset_closedBall
  let g : EuclideanSpace ℝ (Fin N) → ℝ := V.indicator fun y ↦ C + 1 - (u y).toReal
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff hV_open.measurableSet).mpr hsub_intV
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    by_cases hy : y ∈ V
    · rw [show g y = C + 1 - (u y).toReal from indicator_of_mem hy _]
      have hle := toReal_le_of_le_coe_of_nonneg (hu_ksh.lt_top (hV_sub (subset_closure hy)))
        (hC_ub y (subset_closure hy)) hC_nn
      linarith
    · rw [show g y = 0 from indicator_of_notMem hy _]
  have hnegw_eq : ∀ x ∈ Metric.ball x₀ R, -w x = mollify ε hε g x := fun x hx ↦ by
    have hEq : ∀ y ∈ Metric.ball x ε,
        g y = (C + 1) - (V.indicator fun z ↦ (u z).toReal) y := fun y hy ↦ by
      have hyV : y ∈ V := hball_eps x hx (Metric.ball_subset_closedBall hy)
      simp [g, indicator_of_mem hyV]
    rw [mollify_const_sub_eq hε hf_int.locallyIntegrable hg_int.locallyIntegrable hEq]
    dsimp only [w]; ring
  have hL1_le : ∫ x in Metric.ball x₀ R, (-w x) ∂volume ≤
      ∫ x in V, (C + 1 - (u x).toReal) ∂volume := by
    have hstep1 : ∫ x in Metric.ball x₀ R, (-w x) ∂volume =
        ∫ x in Metric.ball x₀ R, ‖mollify ε hε g x‖ ∂volume := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hpos : 0 ≤ -w x := by linarith [hle_neg1 x hx]
      rw [hnegw_eq x hx] at hpos ⊢
      rw [Real.norm_of_nonneg hpos]
    have hstep2 : ∫ x in Metric.ball x₀ R, ‖mollify ε hε g x‖ ∂volume ≤
        ∫ x, ‖mollify ε hε g x‖ ∂volume :=
      setIntegral_le_integral (integrable_mollify hε hg_int).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
    have hstep3 : ∫ x, ‖mollify ε hε g x‖ ∂volume ≤ ∫ x, ‖g x‖ ∂volume :=
      integral_norm_mollify_le hε hg_int
    have hstep4 : ∫ x, ‖g x‖ ∂volume = ∫ x in V, (C + 1 - (u x).toReal) ∂volume := by
      have heq : (fun x ↦ ‖g x‖) = g := funext fun x ↦ Real.norm_of_nonneg (hg_nn x)
      rw [heq]
      exact integral_indicator hV_open.measurableSet
    linarith
  exact ⟨hcd3, hadm, hle_neg1, hw_int, hsub_intV, hL1_le⟩

/-- Fatou $L^{k+\varepsilon_0}$ bound on a ball for any $u \in \Phi^k(\Omega)$ bounded above by
$C \ge 0$ on $\overline{B}_{2 r_0}(x_0) \subseteq \Omega$. -/
private lemma lintegral_rpow_ball_le_of_phiKSubharmonic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball : Metric.closedBall x₀ (2 * r₀) ⊆ Ω) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ CM : ℝ, 0 ≤ CM ∧
      ∀ {u : EuclideanSpace ℝ (Fin N) → EReal} {C : ℝ},
        u ∈ PhiKSubharmonic k Ω → 0 ≤ C →
        (∀ x ∈ Metric.closedBall x₀ (2 * r₀), u x ≤ (C : EReal)) →
        ∫⁻ x in Metric.ball x₀ r₀,
            ENNReal.ofReal ((C + 1 - (u x).toReal) ^ ((k : ℝ) + ε₀)) ∂volume ≤
          ENNReal.ofReal (CM *
            (∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (u x).toReal) ∂volume) ^
              ((k : ℝ) + ε₀)) := by
  obtain ⟨ε₀, hε₀_pos, CM, hCM_nn, hMoser⟩ :=
    moser_Lp_bound (N := N) hk1 hkN x₀ hr₀ (show r₀ < 3 / 2 * r₀ by linarith)
  refine ⟨ε₀, hε₀_pos, CM, hCM_nn, fun {u C} hu hC_nn hC_ub ↦ ?_⟩
  set p : ℝ := (k : ℝ) + ε₀
  have hp_pos : 0 < p := by positivity
  let V : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ (2 * r₀)
  have hV_cl : closure V ⊆ Metric.closedBall x₀ (2 * r₀) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hV_comp : IsCompact (closure V) :=
    (isCompact_closedBall x₀ (2 * r₀)).of_isClosed_subset isClosed_closure hV_cl
  have hV_sub : closure V ⊆ Ω := hV_cl.trans hball
  obtain ⟨_, hloc_u⟩ :=
    ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu
  have hu_ksh : IsKSubharmonicOn k Ω u := ((mem_phiKSubharmonic_iff u).mp hu).1
  have hu_intV : IntegrableOn (fun y ↦ (u y).toReal) V volume :=
    (hloc_u.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure
  have hf_int : Integrable (V.indicator fun y ↦ (u y).toReal) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr hu_intV
  let ε : ℕ → ℝ := fun n ↦ r₀ / (4 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have heq : ε = fun n : ℕ ↦ (r₀ / 4) * ((n : ℝ) + 1)⁻¹ := funext fun n ↦ by
      dsimp only [ε]; rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    rw [heq]
    simpa using h1.const_mul (r₀ / 4)
  let w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    mollify (ε n) (hε_pos n) (V.indicator fun y ↦ (u y).toReal) x - (C + 1)
  set I_u : ℝ := ∫ x in V, (C + 1 - (u x).toReal) ∂volume
  have hIu_nn : 0 ≤ I_u := by
    refine setIntegral_nonneg measurableSet_ball fun x hx ↦ ?_
    have hle := toReal_le_of_le_coe_of_nonneg
      (hu_ksh.lt_top (hball (Metric.ball_subset_closedBall hx)))
      (hC_ub x (Metric.ball_subset_closedBall hx)) hC_nn
    linarith
  have hbound_n : ∀ n : ℕ,
      ∫⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal ((-w n x) ^ p) ∂volume ≤
        ENNReal.ofReal (CM * I_u ^ p) := fun n ↦ by
    have hε_lt : ε n < r₀ / 2 := by
      dsimp only [ε]
      have hden : (2 : ℝ) < 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h4 : (0 : ℝ) < 4 * ((n : ℝ) + 1) := by positivity
      rw [div_lt_div_iff₀ h4 zero_lt_two]
      nlinarith
    have hball_V : Metric.closedBall x₀ (3 / 2 * r₀ + ε n) ⊆ V :=
      Metric.closedBall_subset_ball (by linarith)
    have hprops := shifted_mollify_on_ball_props hk1 hkN hΩ_open hΩ_conn
      isOpen_ball hV_comp hV_sub hu hC_nn (fun x hx ↦ hC_ub x (hV_cl hx))
      (hε_pos n) hball_V
    obtain ⟨hcd3, hadm, hle_neg1, hw_int, _, hL1_le⟩ := hprops
    have hw_neg : ∀ x ∈ Metric.ball x₀ (3 / 2 * r₀), w n x < 0 := fun x hx ↦ by
      linarith [hle_neg1 x hx]
    have hmos := hMoser hcd3 hadm hw_neg hw_int
    have hI_nn : 0 ≤ ∫ x in Metric.ball x₀ (3 / 2 * r₀), (-w n x) ∂volume :=
      setIntegral_nonneg measurableSet_ball fun x hx ↦ by linarith [hle_neg1 x hx]
    have hpow_le : (∫ x in Metric.ball x₀ (3 / 2 * r₀), (-w n x) ∂volume) ^ p ≤ I_u ^ p :=
      Real.rpow_le_rpow hI_nn hL1_le hp_pos.le
    have hreal_le : ∫ x in Metric.ball x₀ r₀, (-w n x) ^ p ∂volume ≤ CM * I_u ^ p :=
      hmos.trans (mul_le_mul_of_nonneg_left hpow_le hCM_nn)
    have hwn_cont : Continuous (w n) :=
      ((contDiff_mollify (hε_pos n) hf_int.locallyIntegrable).sub contDiff_const).continuous
    have hp_int : IntegrableOn (fun x ↦ (-w n x) ^ p) (Metric.ball x₀ r₀) volume :=
      ((hwn_cont.neg.rpow_const fun _ ↦ Or.inr hp_pos.le).continuousOn.integrableOn_compact
        (isCompact_closedBall x₀ r₀)).mono_set Metric.ball_subset_closedBall
    have hnn_ae : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)), 0 ≤ (-w n x) ^ p := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact Real.rpow_nonneg (by linarith [hle_neg1 x (Metric.ball_subset_ball (by linarith) hx)]) p
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int hnn_ae]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hae_moll := mollify_tendsto_ae hf_int.locallyIntegrable hε_pos hε_tend
  have hae_ball : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)),
      Tendsto (fun n ↦ ENNReal.ofReal ((-w n x) ^ p)) atTop
        (𝓝 (ENNReal.ofReal ((C + 1 - (u x).toReal) ^ p))) := by
    have hae_r : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)),
        Tendsto (fun n ↦ mollify (ε n) (hε_pos n) (V.indicator fun y ↦ (u y).toReal) x)
          atTop (𝓝 ((V.indicator fun y ↦ (u y).toReal) x)) :=
      ae_restrict_of_ae hae_moll
    filter_upwards [ae_restrict_mem measurableSet_ball, hae_r] with x hx htend
    have hxV : x ∈ V := Metric.ball_subset_ball (by linarith) hx
    rw [indicator_of_mem hxV] at htend
    have hsub : Tendsto (fun n ↦ -w n x) atTop (𝓝 (C + 1 - (u x).toReal)) := by
      have h1 : Tendsto (fun n ↦ (C + 1) -
          mollify (ε n) (hε_pos n) (V.indicator fun y ↦ (u y).toReal) x)
          atTop (𝓝 ((C + 1) - (u x).toReal)) := tendsto_const_nhds.sub htend
      simpa [w] using h1
    have hpow : Tendsto (fun n ↦ (-w n x) ^ p) atTop (𝓝 ((C + 1 - (u x).toReal) ^ p)) :=
      hsub.rpow_const (Or.inr hp_pos.le)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hpow
  have hmeas_n : ∀ n, AEMeasurable (fun x ↦ ENNReal.ofReal ((-w n x) ^ p))
      (volume.restrict (Metric.ball x₀ r₀)) := fun n ↦
    ((((contDiff_mollify (hε_pos n) hf_int.locallyIntegrable).sub
      contDiff_const).continuous.neg.rpow_const fun _ ↦
        Or.inr hp_pos.le).measurable.aemeasurable.ennreal_ofReal)
  have hfatou :=
    lintegral_liminf_le' (μ := volume.restrict (Metric.ball x₀ r₀)) (u := atTop) hmeas_n
  have hlhs_eq : ∫⁻ x in Metric.ball x₀ r₀,
      ENNReal.ofReal ((C + 1 - (u x).toReal) ^ p) ∂volume =
      ∫⁻ x in Metric.ball x₀ r₀,
        liminf (fun n ↦ ENNReal.ofReal ((-w n x) ^ p)) atTop ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ball] with x hx
    exact hx.liminf_eq.symm
  rw [hlhs_eq]
  exact hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hbound_n).frequently)

/-- Local ball $L^1$ convergence and uniform $L^1$ bound for a locally uniformly upper-bounded
a.e.-convergent sequence in $\Phi^k(\Omega)$. -/
private lemma tendsto_L1_ball_of_ae_tendsto {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ m, uSeq m ∈ PhiKSubharmonic k Ω) (hu : u ∈ PhiKSubharmonic k Ω)
    (hupper : ∀ K, IsCompact K → K ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ K, uSeq m x ≤ (C : EReal))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x)))
    {x₀ : EuclideanSpace ℝ (Fin N)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hball4 : Metric.closedBall x₀ (4 * r₀) ⊆ Ω) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ m, ∫ x in Metric.ball x₀ r₀, |(uSeq m x).toReal| ∂volume ≤ B) ∧
      Tendsto (fun m ↦ ∫ x in Metric.ball x₀ r₀, |(uSeq m x).toReal - (u x).toReal| ∂volume)
        atTop (𝓝 0) := by
  have hu_ksh : IsKSubharmonicOn k Ω u := ((mem_phiKSubharmonic_iff u).mp hu).1
  have huSeq_ksh : ∀ m, IsKSubharmonicOn k Ω (uSeq m) := fun m ↦
    ((mem_phiKSubharmonic_iff (uSeq m)).mp (huSeq m)).1
  obtain ⟨hae_u_fin, hloc_u⟩ :=
    ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu
  have hloc_seq : ∀ m, LocallyIntegrableOn (fun x ↦ (uSeq m x).toReal) Ω volume := fun m ↦
    (ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn (huSeq m)).2
  obtain ⟨C₀, hC₀⟩ := hupper (Metric.closedBall x₀ (4 * r₀)) (isCompact_closedBall _ _) hball4
  obtain ⟨C₁, hC₁⟩ := exists_upper_bound_on_compact_of_isKSubharmonicOn hu_ksh
    (isCompact_closedBall x₀ (4 * r₀)) hball4
  set C : ℝ := max (max C₀ C₁) 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hC_seq : ∀ m, ∀ x ∈ Metric.closedBall x₀ (4 * r₀), uSeq m x ≤ (C : EReal) :=
    fun m x hx ↦ (hC₀ m x hx).trans (EReal.coe_le_coe_iff.mpr
      ((le_max_left C₀ C₁).trans (le_max_left _ 0)))
  have hC_u : ∀ x ∈ Metric.closedBall x₀ (4 * r₀), u x ≤ (C : EReal) :=
    fun x hx ↦ (hC₁ x hx).trans (EReal.coe_le_coe_iff.mpr
      ((le_max_right C₀ C₁).trans (le_max_left _ 0)))
  -- Pick one good point y₀ ∈ ball x₀ r₀ where u y₀ ≠ ⊥ and uSeq m y₀ → u y₀
  have hball1_sub : Metric.ball x₀ r₀ ⊆ Ω :=
    (Metric.ball_subset_ball (by linarith)).trans (Metric.ball_subset_closedBall.trans hball4)
  have hae_ball1 : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r₀)),
      y ∈ Metric.ball x₀ r₀ ∧ u y ≠ ⊥ ∧ Tendsto (fun m ↦ uSeq m y) atTop (𝓝 (u y)) := by
    have h1 := ae_restrict_mem (μ := volume) (s := Metric.ball x₀ r₀) measurableSet_ball
    have h2 := ae_restrict_of_ae_restrict_of_subset hball1_sub hae_u_fin
    have h3 := ae_restrict_of_ae_restrict_of_subset hball1_sub hae
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    exact ⟨hy1, hy2, hy3⟩
  have hne_meas : (volume.restrict (Metric.ball x₀ r₀)) ≠ 0 := by
    intro h0
    have hpos := measure_ball_pos volume x₀ hr₀
    have heq : volume (Metric.ball x₀ r₀) = 0 := by
      have := congrArg (fun μ ↦ μ (Metric.ball x₀ r₀)) h0
      simpa [Measure.restrict_apply_self] using this
    exact hpos.ne' heq
  have hneBot : (ae (volume.restrict (Metric.ball x₀ r₀))).NeBot :=
    ae_neBot.mpr hne_meas
  obtain ⟨y₀, hy₀_ball, hy₀_fin, hy₀_tend⟩ :=
    (@Filter.Eventually.exists _ _ _ hneBot hae_ball1)
  have hy₀_top : u y₀ < ⊤ := hu_ksh.lt_top (hball1_sub hy₀_ball)
  have hy₀_eq : u y₀ = ((u y₀).toReal : EReal) :=
    (EReal.coe_toReal hy₀_top.ne hy₀_fin).symm
  have hlt_coe : (((u y₀).toReal - 1 : ℝ) : EReal) < u y₀ := by
    conv_rhs => rw [hy₀_eq]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hlt_open : Set.Ioi (((u y₀).toReal - 1 : ℝ) : EReal) ∈ 𝓝 (u y₀) :=
    Ioi_mem_nhds hlt_coe
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hy₀_tend hlt_open)
  have hball3_y₀ : Metric.closedBall y₀ (3 * r₀) ⊆ Metric.closedBall x₀ (4 * r₀) := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz ⊢
    rw [Metric.mem_ball] at hy₀_ball
    exact (dist_triangle z y₀ x₀).trans (by linarith)
  have hball2_sub_y₀ : Metric.ball x₀ (2 * r₀) ⊆ Metric.ball y₀ (3 * r₀) := fun z hz ↦ by
    rw [Metric.mem_ball] at hz hy₀_ball ⊢
    exact (dist_triangle z x₀ y₀).trans_lt (by rw [dist_comm x₀ y₀]; linarith)
  have hball2_sub_4 : Metric.closedBall x₀ (2 * r₀) ⊆ Metric.closedBall x₀ (4 * r₀) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hvol_y₀ : 0 ≤ volume.real (Metric.ball y₀ (3 * r₀)) := measureReal_nonneg
  set B_tail : ℝ := max (volume.real (Metric.ball y₀ (3 * r₀)) * (C + 2 - (u y₀).toReal)) 0
  have htail_bound : ∀ m ≥ M₀,
      ∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume ≤ B_tail := by
    intro m hm
    have hgt : (((u y₀).toReal - 1 : ℝ) : EReal) < uSeq m y₀ := hM₀ m hm
    have hm_ne_bot : uSeq m y₀ ≠ ⊥ := by
      intro hbot; rw [hbot] at hgt; exact not_lt_bot hgt
    have hm_top : uSeq m y₀ < ⊤ := (huSeq_ksh m).lt_top (hball1_sub hy₀_ball)
    have hm_val : (u y₀).toReal - 1 ≤ (uSeq m y₀).toReal := by
      have hcoe : (((u y₀).toReal - 1 : ℝ) : EReal) < ((uSeq m y₀).toReal : EReal) := by
        rwa [EReal.coe_toReal hm_top.ne hm_ne_bot]
      exact (EReal.coe_lt_coe_iff.mp hcoe).le
    obtain ⟨hint_y₀, hmv⟩ := ball_meanValue_toReal hk1 hkN (huSeq_ksh m)
      (show 0 < 3 * r₀ by linarith) (hball3_y₀.trans hball4) hm_ne_bot
    have hvol_pos : 0 < volume.real (Metric.ball y₀ (3 * r₀)) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume y₀ (by linarith)).ne' measure_ball_lt_top.ne
    have hint_ge : volume.real (Metric.ball y₀ (3 * r₀)) * ((u y₀).toReal - 1) ≤
        ∫ x in Metric.ball y₀ (3 * r₀), (uSeq m x).toReal ∂volume := by
      rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, le_div_iff₀' hvol_pos] at hmv
      nlinarith
    have hsub_int : IntegrableOn (fun x ↦ C + 1 - (uSeq m x).toReal)
        (Metric.ball y₀ (3 * r₀)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).sub hint_y₀
    have hnn_y₀ : ∀ x ∈ Metric.ball y₀ (3 * r₀), 0 ≤ C + 1 - (uSeq m x).toReal := fun x hx ↦ by
      have hx4 : x ∈ Metric.closedBall x₀ (4 * r₀) := hball3_y₀ (Metric.ball_subset_closedBall hx)
      have hle := toReal_le_of_le_coe_of_nonneg ((huSeq_ksh m).lt_top (hball4 hx4))
        (hC_seq m x hx4) hC_nn
      linarith
    have hmono : ∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume ≤
        ∫ x in Metric.ball y₀ (3 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume :=
      setIntegral_mono_set hsub_int
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hnn_y₀ x hx)
        (Eventually.of_forall hball2_sub_y₀)
    have hcalc : ∫ x in Metric.ball y₀ (3 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume =
        volume.real (Metric.ball y₀ (3 * r₀)) * (C + 1) -
          ∫ x in Metric.ball y₀ (3 * r₀), (uSeq m x).toReal ∂volume := by
      rw [integral_sub (integrableOn_const (hs := measure_ball_lt_top.ne)) hint_y₀,
        setIntegral_const, smul_eq_mul]
    have hle_tail : volume.real (Metric.ball y₀ (3 * r₀)) * (C + 1) -
        ∫ x in Metric.ball y₀ (3 * r₀), (uSeq m x).toReal ∂volume ≤
        volume.real (Metric.ball y₀ (3 * r₀)) * (C + 2 - (u y₀).toReal) := by linarith
    exact (hmono.trans (hcalc ▸ hle_tail)).trans (le_max_left _ 0)
  -- Combine tail bound with finitely many indices m < M₀ and u
  set B_head : ℝ := (Finset.range M₀).sum fun m ↦
    |∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume|
  set I_u : ℝ := ∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (u x).toReal) ∂volume
  set B₁ : ℝ := max (max B_tail B_head) (max I_u 0)
  have hB₁_nn : 0 ≤ B₁ := (le_max_right I_u 0).trans (le_max_right _ _)
  have hIu_le : I_u ≤ B₁ := (le_max_left I_u 0).trans (le_max_right _ _)
  have hL1_unif :
      ∀ m, ∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume ≤ B₁ := by
    intro m
    by_cases hm : M₀ ≤ m
    · exact (htail_bound m hm).trans ((le_max_left B_tail B_head).trans (le_max_left _ _))
    · have hmem : m ∈ Finset.range M₀ := Finset.mem_range.mpr (not_le.mp hm)
      have hle_sum : |∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume| ≤
          B_head := Finset.single_le_sum
        (f := fun j ↦ |∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq j x).toReal) ∂volume|)
        (fun j _ ↦ abs_nonneg _) hmem
      exact (le_abs_self _).trans
        (hle_sum.trans ((le_max_right B_tail B_head).trans (le_max_left _ _)))
  -- Uniform L^1 bound on ball x₀ r₀
  have hball1_sub2 : Metric.ball x₀ r₀ ⊆ Metric.ball x₀ (2 * r₀) :=
    Metric.ball_subset_ball (by linarith)
  have hball1_unif : ∃ B : ℝ, 0 ≤ B ∧
      ∀ m, ∫ x in Metric.ball x₀ r₀, |(uSeq m x).toReal| ∂volume ≤ B := by
    refine ⟨B₁ + (C + 1) * volume.real (Metric.ball x₀ r₀), by positivity, fun m ↦ ?_⟩
    have hint_m : IntegrableOn (fun x ↦ (uSeq m x).toReal) (Metric.ball x₀ (2 * r₀)) volume :=
      ((hloc_seq m).integrableOn_compact_subset (hball2_sub_4.trans hball4)
        (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    have hsub_int : IntegrableOn (fun x ↦ C + 1 - (uSeq m x).toReal)
        (Metric.ball x₀ (2 * r₀)) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).sub hint_m
    have hpt_abs : ∀ x ∈ Metric.ball x₀ r₀,
        |(uSeq m x).toReal| ≤ (C + 1 - (uSeq m x).toReal) + (C + 1) := fun x hx ↦ by
      have hx4 : x ∈ Metric.closedBall x₀ (4 * r₀) :=
        hball2_sub_4 (Metric.ball_subset_closedBall (hball1_sub2 hx))
      have hle := toReal_le_of_le_coe_of_nonneg ((huSeq_ksh m).lt_top (hball4 hx4))
        (hC_seq m x hx4) hC_nn
      rw [abs_le]; constructor <;> linarith
    have h1 : ∫ x in Metric.ball x₀ r₀, |(uSeq m x).toReal| ∂volume ≤
        ∫ x in Metric.ball x₀ r₀, ((C + 1 - (uSeq m x).toReal) + (C + 1)) ∂volume :=
      setIntegral_mono_on (hint_m.mono_set hball1_sub2).abs
        ((hsub_int.mono_set hball1_sub2).add (integrableOn_const (hs := measure_ball_lt_top.ne)))
        measurableSet_ball hpt_abs
    rw [integral_add (hsub_int.mono_set hball1_sub2)
      (integrableOn_const (hs := measure_ball_lt_top.ne)), setIntegral_const, smul_eq_mul] at h1
    have h2 : ∫ x in Metric.ball x₀ r₀, (C + 1 - (uSeq m x).toReal) ∂volume ≤
        ∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume :=
      setIntegral_mono_set hsub_int
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          have hx4 := hball2_sub_4 (Metric.ball_subset_closedBall hx)
          have hle := toReal_le_of_le_coe_of_nonneg ((huSeq_ksh m).lt_top (hball4 hx4))
            (hC_seq m x hx4) hC_nn
          change (0 : ℝ) ≤ C + 1 - (uSeq m x).toReal
          linarith)
        (Eventually.of_forall hball1_sub2)
    have h3 := hL1_unif m
    linarith
  refine ⟨hball1_unif, ?_⟩
  -- Uniform L^p bound via Fatou + Moser on ball x₀ r₀
  obtain ⟨ε₀, hε₀_pos, CM, hCM_nn, hFatou⟩ :=
    lintegral_rpow_ball_le_of_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn x₀ hr₀
      (hball2_sub_4.trans hball4)
  set p : ℝ := (k : ℝ) + ε₀
  have hp_gt1 : 1 < p := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp only [p]; linarith
  set B₂ : ℝ := CM * B₁ ^ p
  have hB₂_nn : 0 ≤ B₂ := mul_nonneg hCM_nn (Real.rpow_nonneg hB₁_nn p)
  let fm : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun m x ↦ C + 1 - (uSeq m x).toReal
  let f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ C + 1 - (u x).toReal
  have hfm_nn : ∀ m, ∀ x ∈ Metric.ball x₀ r₀, 0 ≤ fm m x := fun m x hx ↦ by
    have hx4 := hball2_sub_4 (Metric.ball_subset_closedBall (hball1_sub2 hx))
    have hle := toReal_le_of_le_coe_of_nonneg ((huSeq_ksh m).lt_top (hball4 hx4))
      (hC_seq m x hx4) hC_nn
    dsimp only [fm]; linarith
  have hf_nn : ∀ x ∈ Metric.ball x₀ r₀, 0 ≤ f x := fun x hx ↦ by
    have hx4 := hball2_sub_4 (Metric.ball_subset_closedBall (hball1_sub2 hx))
    have hle := toReal_le_of_le_coe_of_nonneg (hu_ksh.lt_top (hball4 hx4))
      (hC_u x hx4) hC_nn
    dsimp only [f]; linarith
  have hfm_int : ∀ m, IntegrableOn (fm m) (Metric.ball x₀ r₀) volume := fun m ↦
    (integrableOn_const (hs := measure_ball_lt_top.ne)).sub
      (((hloc_seq m).integrableOn_compact_subset (hball2_sub_4.trans hball4)
        (isCompact_closedBall _ _)).mono_set (hball1_sub2.trans Metric.ball_subset_closedBall))
  have hf_int : IntegrableOn f (Metric.ball x₀ r₀) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).sub
      ((hloc_u.integrableOn_compact_subset (hball2_sub_4.trans hball4)
        (isCompact_closedBall _ _)).mono_set (hball1_sub2.trans Metric.ball_subset_closedBall))
  have hfm_Lp : ∀ m, IntegrableOn (fun x ↦ (fm m x) ^ p) (Metric.ball x₀ r₀) volume ∧
      ∫ x in Metric.ball x₀ r₀, (fm m x) ^ p ∂volume ≤ B₂ := fun m ↦ by
    have hlint := hFatou (huSeq m) hC_nn (fun x hx ↦ hC_seq m x (hball2_sub_4 hx))
    have hIm_nn : 0 ≤ ∫ x in Metric.ball x₀ (2 * r₀), (C + 1 - (uSeq m x).toReal) ∂volume :=
      setIntegral_nonneg measurableSet_ball fun x hx ↦ by
        have hx4 := hball2_sub_4 (Metric.ball_subset_closedBall hx)
        have hle := toReal_le_of_le_coe_of_nonneg ((huSeq_ksh m).lt_top (hball4 hx4))
          (hC_seq m x hx4) hC_nn
        linarith
    have hle_B₂ : ∫⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal ((fm m x) ^ p) ∂volume ≤
        ENNReal.ofReal B₂ := hlint.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hIm_nn (hL1_unif m) (by linarith)) hCM_nn))
    have hmeas : AEStronglyMeasurable (fun x ↦ (fm m x) ^ p)
        (volume.restrict (Metric.ball x₀ r₀)) :=
      ((hfm_int m).aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
    have hfin : HasFiniteIntegral (fun x ↦ (fm m x) ^ p)
        (volume.restrict (Metric.ball x₀ r₀)) := by
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_ball).mono
        fun x hx ↦ Real.rpow_nonneg (hfm_nn m x hx) p)]
      exact hle_B₂.trans_lt ENNReal.ofReal_lt_top
    have hint_p : IntegrableOn (fun x ↦ (fm m x) ^ p) (Metric.ball x₀ r₀) volume :=
      ⟨hmeas, hfin⟩
    refine ⟨hint_p, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hB₂_nn,
      ofReal_integral_eq_lintegral_ofReal hint_p ((ae_restrict_mem measurableSet_ball).mono
        fun x hx ↦ Real.rpow_nonneg (hfm_nn m x hx) p)]
    exact hle_B₂
  have hf_Lp : IntegrableOn (fun x ↦ (f x) ^ p) (Metric.ball x₀ r₀) volume ∧
      ∫ x in Metric.ball x₀ r₀, (f x) ^ p ∂volume ≤ B₂ := by
    have hlint := hFatou hu hC_nn (fun x hx ↦ hC_u x (hball2_sub_4 hx))
    have hIu_nn : 0 ≤ I_u := setIntegral_nonneg measurableSet_ball fun x hx ↦ by
      have hx4 := hball2_sub_4 (Metric.ball_subset_closedBall hx)
      have hle := toReal_le_of_le_coe_of_nonneg (hu_ksh.lt_top (hball4 hx4)) (hC_u x hx4) hC_nn
      linarith
    have hle_B₂ : ∫⁻ x in Metric.ball x₀ r₀, ENNReal.ofReal ((f x) ^ p) ∂volume ≤
        ENNReal.ofReal B₂ := hlint.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hIu_nn hIu_le (by linarith)) hCM_nn))
    have hmeas : AEStronglyMeasurable (fun x ↦ (f x) ^ p)
        (volume.restrict (Metric.ball x₀ r₀)) :=
      (hf_int.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable
    have hfin : HasFiniteIntegral (fun x ↦ (f x) ^ p) (volume.restrict (Metric.ball x₀ r₀)) := by
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_ball).mono
        fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) p)]
      exact hle_B₂.trans_lt ENNReal.ofReal_lt_top
    have hint_p : IntegrableOn (fun x ↦ (f x) ^ p) (Metric.ball x₀ r₀) volume := ⟨hmeas, hfin⟩
    refine ⟨hint_p, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff hB₂_nn,
      ofReal_integral_eq_lintegral_ofReal hint_p ((ae_restrict_mem measurableSet_ball).mono
        fun x hx ↦ Real.rpow_nonneg (hf_nn x hx) p)]
    exact hle_B₂
  -- Truncation + dominated convergence
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpm1_pos : 0 < p - 1 := by linarith
  set T : ℝ := max 1 ((4 * (B₂ + 1) / δ) ^ ((p - 1)⁻¹))
  have hT_ge1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have htail_small : 2 * B₂ / T ^ (p - 1) < δ / 2 := by
    have hbase_nn : 0 ≤ 4 * (B₂ + 1) / δ := by positivity
    have hT_ge : (4 * (B₂ + 1) / δ) ^ ((p - 1)⁻¹) ≤ T := le_max_right _ _
    have hpow : 4 * (B₂ + 1) / δ ≤ T ^ (p - 1) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hT_ge hpm1_pos.le
      rwa [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ hpm1_pos.ne', Real.rpow_one] at h1
    have hTp_pos : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT_pos (p - 1)
    rw [div_lt_iff₀ hTp_pos]
    have hmul : 4 * (B₂ + 1) ≤ δ * T ^ (p - 1) := by
      rw [div_le_iff₀ hδ] at hpow
      linarith
    linarith
  have hae_fm : ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ r₀)),
      Tendsto (fun m ↦ |min (fm m x) T - min (f x) T|) atTop (𝓝 0) := by
    filter_upwards [hae_ball1] with x ⟨hxB, hx_fin, hx_tend⟩
    have hx_top : u x ≠ ⊤ := (hu_ksh.lt_top (hball1_sub hxB)).ne
    have htoReal : Tendsto (fun m ↦ (uSeq m x).toReal) atTop (𝓝 (u x).toReal) :=
      (EReal.tendsto_toReal hx_top hx_fin).comp hx_tend
    have hfm_t : Tendsto (fun m ↦ fm m x) atTop (𝓝 (f x)) := tendsto_const_nhds.sub htoReal
    have hmin_t : Tendsto (fun m ↦ min (fm m x) T) atTop (𝓝 (min (f x) T)) :=
      hfm_t.min tendsto_const_nhds
    simpa [sub_self] using (hmin_t.sub_const (min (f x) T)).abs
  have hdct : Tendsto (fun m ↦ ∫ x in Metric.ball x₀ r₀,
      |min (fm m x) T - min (f x) T| ∂volume) atTop (𝓝 0) := by
    have h0 : ∫ _x in Metric.ball x₀ r₀, (0 : ℝ) ∂volume = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ T)
      (fun m ↦ continuous_abs.comp_aestronglyMeasurable
        (((hfm_int m).aestronglyMeasurable.inf aestronglyMeasurable_const).sub
          (hf_int.aestronglyMeasurable.inf aestronglyMeasurable_const)))
      (integrableOn_const (hs := measure_ball_lt_top.ne))
      (fun m ↦ (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ ?_) hae_fm
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : 0 ≤ min (fm m x) T := le_min (hfm_nn m x hx) hT_pos.le
    have h2 : min (fm m x) T ≤ T := min_le_right _ _
    have h3 : 0 ≤ min (f x) T := le_min (hf_nn x hx) hT_pos.le
    have h4 : min (f x) T ≤ T := min_le_right _ _
    rw [abs_le]; constructor <;> linarith
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp hdct (δ / 2) (half_pos hδ)
  refine ⟨M₁, fun m hm ↦ ?_⟩
  have h1_lt : ∫ x in Metric.ball x₀ r₀, |min (fm m x) T - min (f x) T| ∂volume < δ / 2 := by
    have h := hM₁ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _)] at h
    exact h
  have hdiff_eq : ∫ x in Metric.ball x₀ r₀, |(uSeq m x).toReal - (u x).toReal| ∂volume =
      ∫ x in Metric.ball x₀ r₀, |fm m x - f x| ∂volume := by
    refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
    dsimp only [fm, f]
    rw [show C + 1 - (uSeq m x).toReal - (C + 1 - (u x).toReal) =
      -((uSeq m x).toReal - (u x).toReal) by ring, abs_neg]
  have htrunc_int : IntegrableOn (fun x ↦ |min (fm m x) T - min (f x) T|)
      (Metric.ball x₀ r₀) volume := by
    refine (integrableOn_const (C := T) (hs := measure_ball_lt_top.ne)).mono'
      (continuous_abs.comp_aestronglyMeasurable
        (((hfm_int m).aestronglyMeasurable.inf aestronglyMeasurable_const).sub
          (hf_int.aestronglyMeasurable.inf aestronglyMeasurable_const))) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_abs, abs_le]
    have h1 := le_min (hfm_nn m x hx) hT_pos.le
    have h2 := min_le_right (fm m x) T
    have h3 := le_min (hf_nn x hx) hT_pos.le
    have h4 := min_le_right (f x) T
    constructor <;> linarith
  have hle_sum : ∫ x in Metric.ball x₀ r₀, |fm m x - f x| ∂volume ≤
      (∫ x in Metric.ball x₀ r₀, |min (fm m x) T - min (f x) T| ∂volume) +
      (∫ x in Metric.ball x₀ r₀, (fm m x) ^ p ∂volume) / T ^ (p - 1) +
      (∫ x in Metric.ball x₀ r₀, (f x) ^ p ∂volume) / T ^ (p - 1) := by
    have hint_rhs1 : IntegrableOn (fun x ↦ |min (fm m x) T - min (f x) T| +
        (fm m x) ^ p / T ^ (p - 1)) (Metric.ball x₀ r₀) volume :=
      htrunc_int.add ((hfm_Lp m).1.div_const (T ^ (p - 1)))
    have hint_rhs : IntegrableOn (fun x ↦ |min (fm m x) T - min (f x) T| +
        (fm m x) ^ p / T ^ (p - 1) + (f x) ^ p / T ^ (p - 1)) (Metric.ball x₀ r₀) volume :=
      hint_rhs1.add (hf_Lp.1.div_const (T ^ (p - 1)))
    have hmono : ∫ x in Metric.ball x₀ r₀, |fm m x - f x| ∂volume ≤
        ∫ x in Metric.ball x₀ r₀, (|min (fm m x) T - min (f x) T| +
          (fm m x) ^ p / T ^ (p - 1) + (f x) ^ p / T ^ (p - 1)) ∂volume :=
      setIntegral_mono_on ((hfm_int m).sub hf_int).abs hint_rhs measurableSet_ball fun x hx ↦
        abs_sub_le_trunc_add_rpow (hfm_nn m x hx) (hf_nn x hx) hT_ge1 hp_gt1
    rw [integral_add hint_rhs1 (hf_Lp.1.div_const _),
      integral_add htrunc_int ((hfm_Lp m).1.div_const _), integral_div, integral_div] at hmono
    exact hmono
  have htail_le : (∫ x in Metric.ball x₀ r₀, (fm m x) ^ p ∂volume) / T ^ (p - 1) +
      (∫ x in Metric.ball x₀ r₀, (f x) ^ p ∂volume) / T ^ (p - 1) ≤ 2 * B₂ / T ^ (p - 1) := by
    have hTp_pos : 0 < T ^ (p - 1) := Real.rpow_pos_of_pos hT_pos (p - 1)
    have h1 := div_le_div_of_nonneg_right (hfm_Lp m).2 hTp_pos.le
    have h2 := div_le_div_of_nonneg_right hf_Lp.2 hTp_pos.le
    linarith [show B₂ / T ^ (p - 1) + B₂ / T ^ (p - 1) = 2 * B₂ / T ^ (p - 1) by ring]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _), hdiff_eq]
  linarith

/-- Finite subadditivity of the Bochner set integral for nonnegative integrable functions. -/
public theorem setIntegral_finset_biUnion_le_sum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {t : ι → Set α} {f : α → ℝ}
    (hf_int : ∀ i ∈ s, IntegrableOn f (t i) μ) (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x in ⋃ i ∈ s, t i, f x ∂μ ≤ ∑ i ∈ s, ∫ x in t i, f x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    have hbiU : (⋃ i ∈ Finset.cons a s' ha, t i) = t a ∪ ⋃ i ∈ s', t i := by
      ext x; simp [Finset.mem_cons]
    rw [hbiU, Finset.sum_cons]
    have hint_a : IntegrableOn f (t a) μ := hf_int a (Finset.mem_cons_self a s')
    have hint_s' : IntegrableOn f (⋃ i ∈ s', t i) μ :=
      integrableOn_finset_iUnion.mpr fun i hi ↦ hf_int i (Finset.mem_cons_of_mem hi)
    have hstep : ∫ x in t a ∪ ⋃ i ∈ s', t i, f x ∂μ ≤
        (∫ x in t a, f x ∂μ) + ∫ x in ⋃ i ∈ s', t i, f x ∂μ := by
      rw [← integral_add_measure hint_a hint_s']
      exact integral_mono_measure (Measure.restrict_union_le _ _)
        (Eventually.of_forall hf_nn) (Integrable.add_measure hint_a hint_s')
    exact hstep.trans (add_le_add le_rfl
      (ih fun i hi ↦ hf_int i (Finset.mem_cons_of_mem hi)))

/-- **Local $L^1$ Compactness in $\Phi^k(\Omega)$**: for every compact $K \subseteq \Omega$, any
locally uniformly upper-bounded sequence $(u_m) \subset \Phi^k(\Omega)$ converging a.e. to
$u \in \Phi^k(\Omega)$ satisfies uniform $L^1(K)$ bounds and converges to $u$ in $L^1(K)$. -/
public theorem tendsto_L1_on_compact_of_ae_tendsto {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ m, uSeq m ∈ PhiKSubharmonic k Ω) (hu : u ∈ PhiKSubharmonic k Ω)
    (hupper : ∀ L, IsCompact L → L ⊆ Ω → ∃ C : ℝ, ∀ m, ∀ x ∈ L, uSeq m x ≤ (C : EReal))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun m ↦ uSeq m x) atTop (𝓝 (u x))) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ m, ∫ x in K, |(uSeq m x).toReal| ∂volume ≤ B) ∧
      Tendsto (fun m ↦ ∫ x in K, |(uSeq m x).toReal - (u x).toReal| ∂volume) atTop (𝓝 0) := by
  have hcover_ex : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (4 * r) ⊆ Ω := fun x hx ↦ by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ_open x (hK_sub hx)
    exact ⟨R / 5, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose rad hrad_pos hrad_sub using hcover_ex
  have hopen_cov : K ⊆ ⋃ x : K, Metric.ball x.1 (rad x.1 x.2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos x hx)⟩
  obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (rad x.1 x.2))
    (fun _ ↦ isOpen_ball) hopen_cov
  have hball_res : ∀ x : K,
      (∃ B : ℝ, 0 ≤ B ∧ ∀ m, ∫ y in Metric.ball x.1 (rad x.1 x.2),
        |(uSeq m y).toReal| ∂volume ≤ B) ∧
      Tendsto (fun m ↦ ∫ y in Metric.ball x.1 (rad x.1 x.2),
        |(uSeq m y).toReal - (u y).toReal| ∂volume) atTop (𝓝 0) := fun x ↦
    tendsto_L1_ball_of_ae_tendsto hk1 hkN hΩ_open hΩ_conn huSeq hu hupper hae
      (hrad_pos x.1 x.2) (hrad_sub x.1 x.2)
  choose Bball hBball_nn hBball_le using fun x : K ↦ (hball_res x).1
  have hloc_u :=
    (ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu).2
  have hloc_seq : ∀ m, LocallyIntegrableOn (fun y ↦ (uSeq m y).toReal) Ω volume := fun m ↦
    (ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn (huSeq m)).2
  have hsum_bound : ∀ {f : EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ x ∈ s, IntegrableOn f (Metric.ball x.1 (rad x.1 x.2)) volume) →
      (∀ y, 0 ≤ f y) →
      ∫ y in K, f y ∂volume ≤ ∑ x ∈ s, ∫ y in Metric.ball x.1 (rad x.1 x.2), f y ∂volume := by
    intro f hf_int hf_nn
    have hunion_int : IntegrableOn f (⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2)) volume :=
      integrableOn_finset_iUnion.mpr hf_int
    have h1 : ∫ y in K, f y ∂volume ≤
        ∫ y in ⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2), f y ∂volume :=
      setIntegral_mono_set hunion_int (Eventually.of_forall hf_nn) (Eventually.of_forall hs)
    have h2 : ∫ y in ⋃ x ∈ s, Metric.ball x.1 (rad x.1 x.2), f y ∂volume ≤
        ∑ x ∈ s, ∫ y in Metric.ball x.1 (rad x.1 x.2), f y ∂volume :=
      setIntegral_finset_biUnion_le_sum s hf_int hf_nn
    exact h1.trans h2
  constructor
  · refine ⟨∑ x ∈ s, Bball x, Finset.sum_nonneg fun x _ ↦ hBball_nn x, fun m ↦ ?_⟩
    have hint : ∀ x ∈ s, IntegrableOn (fun y ↦ |(uSeq m y).toReal|)
        (Metric.ball x.1 (rad x.1 x.2)) volume := fun x _ ↦
      (((hloc_seq m).integrableOn_compact_subset
        ((Metric.closedBall_subset_closedBall (by linarith [hrad_pos x.1 x.2])).trans
          (hrad_sub x.1 x.2)) (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall).abs
    exact (hsum_bound hint fun _ ↦ abs_nonneg _).trans
      (Finset.sum_le_sum fun x _ ↦ hBball_le x m)
  · have hsum_tend : Tendsto (fun m ↦ ∑ x ∈ s,
        ∫ y in Metric.ball x.1 (rad x.1 x.2),
          |(uSeq m y).toReal - (u y).toReal| ∂volume) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum s fun x _ ↦ (hball_res x).2
    refine squeeze_zero (fun m ↦ setIntegral_nonneg hK_comp.measurableSet fun _ _ ↦ abs_nonneg _)
      (fun m ↦ ?_) hsum_tend
    refine hsum_bound (fun x _ ↦ ?_) fun _ ↦ abs_nonneg _
    have hsub_cl : Metric.closedBall x.1 (rad x.1 x.2) ⊆ Ω :=
      (Metric.closedBall_subset_closedBall (by linarith [hrad_pos x.1 x.2])).trans
        (hrad_sub x.1 x.2)
    have hm_int := ((hloc_seq m).integrableOn_compact_subset hsub_cl
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    have hu_int := (hloc_u.integrableOn_compact_subset hsub_cl
      (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    exact (hm_int.sub hu_int).abs

/-! ### 3. Uniform Smooth $L^1$-to-$S_k$ Continuity and Telescoping Partition of Unity -/

/-- **Uniform Smooth $L^1$-to-$S_k$ Continuity**: combining `truncation_kHessian_error` and
`bounded_L1_kHessian_stability`, for every $B_r(x_0) \Subset B_R(x_0)$, $A \ge 0$, and $\delta > 0$,
there exists $\eta > 0$ such that any two $C^3$ $k$-admissible $u, v < 0$ on $B_R(x_0)$ with
$\int_{B_R}(-u), \int_{B_R}(-v) \le A$ and $\int_{B_R}|u - v| < \eta$ satisfy
$|\int \varphi (F_k[u] - F_k[v])| \le \delta B$ for every $\varphi \in C_c^2(B_r(x_0))$ with
$|D^2\varphi_{ij}| \le B$ ($B \ge 0$). -/
public theorem smooth_kHessian_uniform_L1_continuity {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    (x₀ : EuclideanSpace ℝ (Fin N)) {r R A δ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {u v φ : EuclideanSpace ℝ (Fin N) → ℝ} {B : ℝ},
        ContDiffOn ℝ 3 u (Metric.ball x₀ R) →
        ContDiffOn ℝ 3 v (Metric.ball x₀ R) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian u x)) →
        (∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian v x)) →
        (∀ x ∈ Metric.ball x₀ R, u x < 0) →
        (∀ x ∈ Metric.ball x₀ R, v x < 0) →
        IntegrableOn (fun x ↦ -u x) (Metric.ball x₀ R) volume →
        IntegrableOn (fun x ↦ -v x) (Metric.ball x₀ R) volume →
        ∫ x in Metric.ball x₀ R, (-u x) ∂volume ≤ A →
        ∫ x in Metric.ball x₀ R, (-v x) ∂volume ≤ A →
        ∫ x in Metric.ball x₀ R, |u x - v x| ∂volume < η →
        ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball x₀ r →
        0 ≤ B → (∀ x i j, |euclidHessian φ x i j| ≤ B) →
        |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume| ≤ δ * B := by
  obtain ⟨ε₁, hε₁_pos, CT, hCT_nn, hTrunc⟩ := truncation_kHessian_error (N := N) hk1 hkN x₀ hr hrR
  set K_tail : ℝ := 2 * CT * A ^ ((k : ℝ) + ε₁)
  have hK_nn : 0 ≤ K_tail := by positivity
  set M : ℝ := max 2 (1 + (4 * (K_tail + 1) / δ) ^ (ε₁⁻¹))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM1_pos : 0 < M - 1 := by linarith
  have htail_small : 2 * CT * (M - 1) ^ (-ε₁) * A ^ ((k : ℝ) + ε₁) ≤ δ / 2 := by
    have hbase_nn : 0 ≤ 4 * (K_tail + 1) / δ := by positivity
    have hM_ge : (4 * (K_tail + 1) / δ) ^ (ε₁⁻¹) ≤ M - 1 := by
      have := le_max_right (2 : ℝ) (1 + (4 * (K_tail + 1) / δ) ^ (ε₁⁻¹))
      linarith
    have hpow : 4 * (K_tail + 1) / δ ≤ (M - 1) ^ ε₁ := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hM_ge hε₁_pos.le
      rwa [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ hε₁_pos.ne', Real.rpow_one] at h1
    have hMp_pos : 0 < (M - 1) ^ ε₁ := Real.rpow_pos_of_pos hM1_pos ε₁
    have hrew : 2 * CT * (M - 1) ^ (-ε₁) * A ^ ((k : ℝ) + ε₁) = K_tail / (M - 1) ^ ε₁ := by
      dsimp only [K_tail]
      rw [Real.rpow_neg hM1_pos.le, div_eq_mul_inv]; ring
    rw [hrew, div_le_iff₀ hMp_pos]
    have hmul : 4 * (K_tail + 1) ≤ δ * (M - 1) ^ ε₁ := by
      rw [div_le_iff₀ hδ] at hpow; linarith
    linarith
  obtain ⟨CS, hCS_nn, hStab⟩ :=
    bounded_L1_kHessian_stability (N := N) hk1 hkN x₀ hr hrR (by linarith : 1 ≤ M)
  set α : ℝ := (1 / 3 : ℝ) ^ (k - 1)
  have hα_pos : 0 < α := by positivity
  set η : ℝ := (δ / (2 * (CS + 1))) ^ (α⁻¹)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨η, hη_pos, fun {u v φ B} hu hv hu_adm hv_adm hu_neg hv_neg hu_int hv_int
      hu_A hv_A huv_lt hφ hφ_supp hφ_sub hB hhess ↦ ?_⟩
  obtain ⟨hγ_cd, hγ_d1, hγ_d2, hγ_bnd, hγ_neg⟩ := smoothTrunc_props hM2
  let uM : EuclideanSpace ℝ (Fin N) → ℝ := smoothTrunc M ∘ u
  let vM : EuclideanSpace ℝ (Fin N) → ℝ := smoothTrunc M ∘ v
  have huM_cd : ContDiffOn ℝ 3 uM (Metric.ball x₀ R) := hγ_cd.comp_contDiffOn hu
  have hvM_cd : ContDiffOn ℝ 3 vM (Metric.ball x₀ R) := hγ_cd.comp_contDiffOn hv
  have huM_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian uM x) := fun x hx ↦
    isKAdmissibleMatrix_hessianMatrix_comp_real hk1 hkN (hγ_cd.of_le (by norm_num))
      (hγ_d1 (u x)).1 (hγ_d2 (u x))
      ((hu.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)) (hu_adm x hx)
  have hvM_adm : ∀ x ∈ Metric.ball x₀ R, IsKAdmissibleMatrix k (euclidHessian vM x) := fun x hx ↦
    isKAdmissibleMatrix_hessianMatrix_comp_real hk1 hkN (hγ_cd.of_le (by norm_num))
      (hγ_d1 (v x)).1 (hγ_d2 (v x))
      ((hv.of_le (by norm_num)).contDiffAt (isOpen_ball.mem_nhds hx)) (hv_adm x hx)
  have huM_bnd : ∀ x ∈ Metric.ball x₀ R, -M ≤ uM x ∧ uM x ≤ 0 := fun x hx ↦
    ⟨(hγ_bnd (u x)).1, (hγ_neg (u x) (hu_neg x hx)).le⟩
  have hvM_bnd : ∀ x ∈ Metric.ball x₀ R, -M ≤ vM x ∧ vM x ≤ 0 := fun x hx ↦
    ⟨(hγ_bnd (v x)).1, (hγ_neg (v x) (hv_neg x hx)).le⟩
  have htr_u := hTrunc hu hu_adm hu_neg hu_int hM2 hφ hφ_supp hφ_sub hB hhess
  have htr_v := hTrunc hv hv_adm hv_neg hv_int hM2 hφ hφ_supp hφ_sub hB hhess
  have hst := hStab huM_cd hvM_cd huM_adm hvM_adm huM_bnd hvM_bnd hφ hφ_supp hφ_sub hB hhess
  have hcont_Sk : ∀ {w : EuclideanSpace ℝ (Fin N) → ℝ}, ContDiffOn ℝ 3 w (Metric.ball x₀ R) →
      IntegrableOn (fun x ↦ φ x * kHessianOp k w x) (tsupport φ) volume := fun {w} hw ↦ by
    have hSk_eq : kHessianOp k w = fun y ↦ elemSymmMatrix k (euclidHessian w y) :=
      funext fun y ↦ kHessianOp_def k w y
    refine (hφ.continuous.continuousOn.mul ?_).integrableOn_compact hφ_supp
    rw [hSk_eq]
    intro x hx
    exact (contDiffAt_elemSymmMatrix_hessianMatrix
      (hw.contDiffAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball hrR.le (hφ_sub hx))))
      k).continuousAt.continuousWithinAt
  have hsplit : ∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume =
      (∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k uM x) ∂volume) +
      (∫ x in tsupport φ, φ x * (kHessianOp k uM x - kHessianOp k vM x) ∂volume) -
      (∫ x in tsupport φ, φ x * (kHessianOp k v x - kHessianOp k vM x) ∂volume) := by
    have h1 : ∀ {a b : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffOn ℝ 3 a (Metric.ball x₀ R) → ContDiffOn ℝ 3 b (Metric.ball x₀ R) →
        ∫ x in tsupport φ, φ x * (kHessianOp k a x - kHessianOp k b x) ∂volume =
          (∫ x in tsupport φ, φ x * kHessianOp k a x ∂volume) -
          (∫ x in tsupport φ, φ x * kHessianOp k b x ∂volume) := fun {a b} ha hb ↦ by
      have heq : (fun x ↦ φ x * (kHessianOp k a x - kHessianOp k b x)) =
          fun x ↦ φ x * kHessianOp k a x - φ x * kHessianOp k b x := funext fun _ ↦ mul_sub _ _ _
      rw [heq, integral_sub (hcont_Sk ha) (hcont_Sk hb)]
    rw [h1 hu hv, h1 hu huM_cd, h1 huM_cd hvM_cd, h1 hv hvM_cd]; ring
  have htri : |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k v x) ∂volume| ≤
      |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k uM x) ∂volume| +
      |∫ x in tsupport φ, φ x * (kHessianOp k uM x - kHessianOp k vM x) ∂volume| +
      |∫ x in tsupport φ, φ x * (kHessianOp k v x - kHessianOp k vM x) ∂volume| := by
    rw [hsplit]
    have h1 := abs_sub
      ((∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k uM x) ∂volume) +
        (∫ x in tsupport φ, φ x * (kHessianOp k uM x - kHessianOp k vM x) ∂volume))
      (∫ x in tsupport φ, φ x * (kHessianOp k v x - kHessianOp k vM x) ∂volume)
    have h2 := abs_add_le
      (∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k uM x) ∂volume)
      (∫ x in tsupport φ, φ x * (kHessianOp k uM x - kHessianOp k vM x) ∂volume)
    linarith
  have hu_nn : 0 ≤ ∫ x in Metric.ball x₀ R, (-u x) ∂volume :=
    setIntegral_nonneg measurableSet_ball fun x hx ↦ by linarith [hu_neg x hx]
  have hv_nn : 0 ≤ ∫ x in Metric.ball x₀ R, (-v x) ∂volume :=
    setIntegral_nonneg measurableSet_ball fun x hx ↦ by linarith [hv_neg x hx]
  have hu_pow := Real.rpow_le_rpow hu_nn hu_A (by positivity : (0 : ℝ) ≤ (k : ℝ) + ε₁)
  have hv_pow := Real.rpow_le_rpow hv_nn hv_A (by positivity : (0 : ℝ) ≤ (k : ℝ) + ε₁)
  have htr_u' : |∫ x in tsupport φ, φ x * (kHessianOp k u x - kHessianOp k uM x) ∂volume| ≤
      CT * B * (M - 1) ^ (-ε₁) * A ^ ((k : ℝ) + ε₁) :=
    htr_u.trans (mul_le_mul_of_nonneg_left hu_pow (by positivity))
  have htr_v' : |∫ x in tsupport φ, φ x * (kHessianOp k v x - kHessianOp k vM x) ∂volume| ≤
      CT * B * (M - 1) ^ (-ε₁) * A ^ ((k : ℝ) + ε₁) :=
    htr_v.trans (mul_le_mul_of_nonneg_left hv_pow (by positivity))
  have hL1_lip : ∫ x in Metric.ball x₀ R, |uM x - vM x| ∂volume ≤
      ∫ x in Metric.ball x₀ R, |u x - v x| ∂volume := by
    have huv_int : IntegrableOn (fun x ↦ |u x - v x|) (Metric.ball x₀ R) volume := by
      have h1 : IntegrableOn (fun x ↦ (-v x) - (-u x)) (Metric.ball x₀ R) volume :=
        hv_int.sub hu_int
      have heq : (fun x ↦ |(-v x) - (-u x)|) = fun x ↦ |u x - v x| := funext fun x ↦ by
        congr 1; ring
      exact heq ▸ h1.abs
    have huMvM_int : IntegrableOn (fun x ↦ |uM x - vM x|) (Metric.ball x₀ R) volume := by
      refine huv_int.mono'
        ((huM_cd.continuousOn.sub hvM_cd.continuousOn).abs.aestronglyMeasurable measurableSet_ball)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact smoothTrunc_lipschitz hM2 (u x) (v x)
    exact setIntegral_mono_on huMvM_int huv_int measurableSet_ball fun x _ ↦
      smoothTrunc_lipschitz hM2 (u x) (v x)
  have hL1_nn : 0 ≤ ∫ x in Metric.ball x₀ R, |uM x - vM x| ∂volume :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _
  have hst_pow : (∫ x in Metric.ball x₀ R, |uM x - vM x| ∂volume) ^ α ≤
      δ / (2 * (CS + 1)) := by
    have h1 := Real.rpow_le_rpow hL1_nn (hL1_lip.trans huv_lt.le) hα_pos.le
    have h2 : η ^ α = δ / (2 * (CS + 1)) := by
      dsimp only [η]
      rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ δ / (2 * (CS + 1))),
        inv_mul_cancel₀ hα_pos.ne', Real.rpow_one]
    rwa [h2] at h1
  have hst' : |∫ x in tsupport φ, φ x * (kHessianOp k uM x - kHessianOp k vM x) ∂volume| ≤
      δ / 2 * B := by
    have h1 := hst.trans (mul_le_mul_of_nonneg_left hst_pow (by positivity))
    have hCS_le : CS * (δ / (2 * (CS + 1))) ≤ δ / 2 := by
      have hfrac : CS / (CS + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have heq : CS * (δ / (2 * (CS + 1))) = (CS / (CS + 1)) * (δ / 2) := by
        field_simp [show CS + 1 ≠ 0 by linarith]
      rw [heq]; nlinarith
    have h2 : CS * B * (δ / (2 * (CS + 1))) ≤ δ / 2 * B := by
      have heq : CS * B * (δ / (2 * (CS + 1))) = (CS * (δ / (2 * (CS + 1)))) * B := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hCS_le hB
    exact h1.trans h2
  have htail_B : 2 * (CT * B * (M - 1) ^ (-ε₁) * A ^ ((k : ℝ) + ε₁)) ≤ δ / 2 * B := by
    have heq : 2 * (CT * B * (M - 1) ^ (-ε₁) * A ^ ((k : ℝ) + ε₁)) =
        (2 * CT * (M - 1) ^ (-ε₁) * A ^ ((k : ℝ) + ε₁)) * B := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right htail_small hB
  linarith

/-- Telescoping finite-sum identity:
$1 - \sum_{j < m} \bigl(\prod_{l < j} (1 - a_l)\bigr) a_j = \prod_{j < m} (1 - a_j)$. -/
private lemma one_sub_sum_telescoping (m : ℕ) (a : ℕ → ℝ) :
    1 - ∑ j ∈ Finset.range m, (∏ l ∈ Finset.range j, (1 - a l)) * a j =
      ∏ j ∈ Finset.range m, (1 - a j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    linarith

/-- Division-free $C^2$ partition of unity on a compact set $K$ inside an open set $V$, subordinate
to balls $B_{r_j}(c_j)$ with $\overline{B}_{4 r_j}(c_j) \subseteq V$. -/
public theorem exists_telescoping_partition_of_unity
    {V K : Set (EuclideanSpace ℝ (Fin N))} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ (m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin N)) (r : Fin m → ℝ)
      (ψ : Fin m → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ j, 0 < r j ∧ Metric.closedBall (c j) (4 * r j) ⊆ V) ∧
      (∀ j, ContDiff ℝ 2 (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ Metric.ball (c j) (r j)) ∧
      (∀ j x, 0 ≤ ψ j x ∧ ψ j x ≤ 1) ∧
      (∀ x ∈ K, ∑ j : Fin m, ψ j x = 1) := by
  have hcov : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x (4 * r) ⊆ V := fun x hx ↦ by
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hV x (hKV hx)
    exact ⟨R / 5, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  choose rad hrad_pos hrad_sub using hcov
  have hopen_cov : K ⊆ ⋃ x : K, Metric.ball x.1 (rad x.1 x.2 / 2) := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrad_pos x hx))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (rad x.1 x.2 / 2))
    (fun _ ↦ isOpen_ball) hopen_cov
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let c : Fin s.card → EuclideanSpace ℝ (Fin N) := fun j ↦ (e j).1.1
  let r : Fin s.card → ℝ := fun j ↦ rad (e j).1.1 (e j).1.2
  have hr_pos : ∀ j, 0 < r j := fun j ↦ hrad_pos (e j).1.1 (e j).1.2
  have hr_sub : ∀ j, Metric.closedBall (c j) (4 * r j) ⊆ V := fun j ↦ hrad_sub (e j).1.1 (e j).1.2
  have hcut : ∀ j : Fin s.card, ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ 2 χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Metric.closedBall (c j) (r j / 2), χ x = 1) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ Metric.ball (c j) (r j) := fun j ↦ by
    obtain ⟨χ, _, hcd, hrng, hone, hsupp, hsub, _, _, _⟩ :=
      exists_smooth_cutoff_ball (c j) (half_pos (hr_pos j)) (half_lt_self (hr_pos j))
    exact ⟨χ, hcd, hrng, hone, hsupp, hsub⟩
  choose χ hχ_cd hχ_rng hχ_one hχ_supp hχ_sub using hcut
  let χNat : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    if h : n < s.card then χ ⟨n, h⟩ x else 0
  let ψ : Fin s.card → EuclideanSpace ℝ (Fin N) → ℝ := fun j x ↦
    (∏ l ∈ Finset.range j.1, (1 - χNat l x)) * χ j x
  refine ⟨s.card, c, r, ψ, fun j ↦ ⟨hr_pos j, hr_sub j⟩, fun j ↦ ?_, fun j x ↦ ?_, fun x hx ↦ ?_⟩
  · have hprod_cd : ContDiff ℝ 2 (fun x ↦ ∏ l ∈ Finset.range j.1, (1 - χNat l x)) := by
      refine contDiff_prod fun l hl ↦ ?_
      have hl' : l < s.card := (Finset.mem_range.mp hl).trans j.2
      have heq : (fun x ↦ 1 - χNat l x) = fun x ↦ 1 - χ ⟨l, hl'⟩ x := funext fun x ↦ by
        simp [χNat, hl']
      rw [heq]
      exact contDiff_const.sub (hχ_cd ⟨l, hl'⟩)
    have hψ_cd : ContDiff ℝ 2 (ψ j) := hprod_cd.mul (hχ_cd j)
    have htsupp_sub : tsupport (ψ j) ⊆ tsupport (χ j) := tsupport_mul_subset_right
    have hψ_supp : HasCompactSupport (ψ j) :=
      (hχ_supp j).of_isClosed_subset (isClosed_tsupport (ψ j)) htsupp_sub
    exact ⟨hψ_cd, hψ_supp, htsupp_sub.trans (hχ_sub j)⟩
  · have hprod_rng : 0 ≤ (∏ l ∈ Finset.range j.1, (1 - χNat l x)) ∧
        (∏ l ∈ Finset.range j.1, (1 - χNat l x)) ≤ 1 := by
      refine ⟨Finset.prod_nonneg fun l hl ↦ ?_,
        Finset.prod_le_one₀ (fun l hl ↦ ?_) (fun l hl ↦ ?_)⟩
      · have hl' : l < s.card := (Finset.mem_range.mp hl).trans j.2
        simp [χNat, hl']; linarith [(hχ_rng ⟨l, hl'⟩ x).2]
      · have hl' : l < s.card := (Finset.mem_range.mp hl).trans j.2
        simp [χNat, hl']; linarith [(hχ_rng ⟨l, hl'⟩ x).2]
      · have hl' : l < s.card := (Finset.mem_range.mp hl).trans j.2
        simp [χNat, hl']; linarith [(hχ_rng ⟨l, hl'⟩ x).1]
    exact ⟨mul_nonneg hprod_rng.1 (hχ_rng j x).1,
      (mul_le_mul hprod_rng.2 (hχ_rng j x).2 (hχ_rng j x).1 zero_le_one).trans_eq (mul_one 1)⟩
  · have hmem := hs hx
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hy_s, hx_ball⟩ := hmem
    set j₀ : Fin s.card := e.symm ⟨y, hy_s⟩
    have hj₀_eq : e j₀ = ⟨y, hy_s⟩ := e.apply_symm_apply ⟨y, hy_s⟩
    have hx_cl : x ∈ Metric.closedBall (c j₀) (r j₀ / 2) := by
      dsimp only [c, r]
      rw [hj₀_eq]
      exact Metric.ball_subset_closedBall hx_ball
    have hχ0 : χNat j₀.1 x = 1 := by
      simp only [χNat, j₀.2, ↓reduceDIte]
      exact hχ_one j₀ x hx_cl
    have hprod0 : ∏ l ∈ Finset.range s.card, (1 - χNat l x) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr j₀.2) (by rw [hχ0, sub_self])
    have htele := one_sub_sum_telescoping s.card (fun l ↦ χNat l x)
    rw [hprod0] at htele
    have hsum_eq : ∑ j : Fin s.card, ψ j x =
        ∑ j ∈ Finset.range s.card, (∏ l ∈ Finset.range j, (1 - χNat l x)) * χNat j x := by
      trans (∑ j : Fin s.card, (∏ l ∈ Finset.range j.1, (1 - χNat l x)) * χNat j.1 x)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [ψ, χNat]
        simp [j.2]
      · exact Fin.sum_univ_eq_sum_range
          (fun j ↦ (∏ l ∈ Finset.range j, (1 - χNat l x)) * χNat j x) s.card
    linarith

/-! ### 4. Precompact Open Neighborhoods and Indicator Integrability -/

/-- Every compact subset $K$ of an open set $\Omega$ admits a precompact open intermediate set
$K \subseteq V \Subset \Omega$. -/
public theorem exists_precompact_open_between {Ω K : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ V : Set (EuclideanSpace ℝ (Fin N)),
      IsOpen V ∧ K ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ Ω := by
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  refine ⟨Metric.thickening (r₀ / 2) K, Metric.isOpen_thickening,
    Metric.self_subset_thickening (half_pos hr₀_pos) K, ?_, ?_⟩
  · have hcl_sub : closure (Metric.thickening (r₀ / 2) K) ⊆ Metric.cthickening (r₀ / 2) K :=
      closure_minimal (Metric.thickening_subset_cthickening (r₀ / 2) K) Metric.isClosed_cthickening
    exact hK.cthickening.of_isClosed_subset isClosed_closure hcl_sub
  · exact (closure_minimal (Metric.thickening_subset_cthickening (r₀ / 2) K)
      Metric.isClosed_cthickening).trans
      ((Metric.cthickening_subset_thickening' hr₀_pos (half_lt_self hr₀_pos) K).trans hr₀_sub)

/-- For $u \in \Phi^k(\Omega)$ and a precompact open set $V \Subset \Omega$, the indicator
$1_V u_{\mathbb{R}}$ is globally integrable on $\mathbb{R}^N$. -/
public theorem integrable_indicator_toReal_of_phiKSubharmonic {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {Ω V : Set (EuclideanSpace ℝ (Fin N))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    (hV_open : IsOpen V) (hV_comp : IsCompact (closure V)) (hV_sub : closure V ⊆ Ω)
    {u : EuclideanSpace ℝ (Fin N) → EReal} (hu : u ∈ PhiKSubharmonic k Ω) :
    Integrable (V.indicator fun y ↦ (u y).toReal) volume := by
  obtain ⟨_, hloc_u⟩ :=
    ae_ne_bot_and_locallyIntegrableOn_of_mem_phiKSubharmonic hk1 hkN hΩ_open hΩ_conn hu
  exact (integrable_indicator_iff hV_open.measurableSet).mpr
    ((hloc_u.integrableOn_compact_subset hV_sub hV_comp).mono_set subset_closure)

end TrudingerWangCompactness

end TauCeti.PDE
