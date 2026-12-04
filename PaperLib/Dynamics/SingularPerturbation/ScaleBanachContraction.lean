module

public import PaperLib.Dynamics.SingularPerturbation.ExpWeightedSuperposition

import PaperLib.Dynamics.CenterManifoldReduction.LyapunovPerron
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Vanderbauwhede--van Gils Scale-of-Banach-Spaces Smooth Fixed-Point Theory

Higher-order $C^m$ Fréchet smoothness of parameterized contractions on finite Banach ladders and
continuous Banach scales following Vanderbauwhede and van Gils (1987, *J. Funct. Anal.* 72,
209--224), specialized to two-sided exponentially weighted curve spaces `Dynamics.ExpWeightedMap`
for Fenichel geometric singular perturbation persistence and invariant manifold theory.

## Main declarations

* `Dynamics.contDiff_rungFixedPoint`: Vanderbauwhede--van Gils $C^m$ (`1 ≤ m`) fixed-point theorem
  on a finite ladder of `4 * 2 ^ (m - 1)` Banach spaces with step-$C^m$ contractions and
  step-$C^{m-1}$ partial derivative operators.
* `Dynamics.contDiff_scaleFixedPoint`: continuous-interval Banach-scale $C^m$ fixed-point theorem
  on `Set.Icc η_min η_max` when `((m + 1 : ℝ)) ^ (3 * 2 ^ m) * η_min ≤ η_max`.
* `Dynamics.expWeightedScaleFixedPoint`, `Dynamics.expWeightedScaleFixedPoint_eq`,
  `Dynamics.contDiff_expWeightedFixedPoint`: ready-to-call $C^m$ smoothness of fixed points and
  time-`0` evaluations for `ExpWeightedMap` contractions
  `Φ η p γ = T_lin η p + K_lin η (nemytskiiExpWeighted F (p, γ))`.
* `Dynamics.exists_nontrivial_contDiff_expWeightedFixedPoint_witness`,
  `Dynamics.not_exists_fixedPoint_when_contraction_one_of_nontrivial`: positive and
  contraction-sharpness `[Nontrivial]` witnesses under standard Lean axioms.
-/

@[expose] public section

namespace Dynamics

open Filter Set Topology Metric
open scoped NNReal

/-! ### Part 1: Vanderbauwhede--van Gils scale-of-Banach-spaces $C^m$ fixed-point theorem -/

section ScaleFixedPoint

private lemma contractingWith_of_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] {Φ : E → E} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hlip : ∀ y₁ y₂ : E, ‖Φ y₁ - Φ y₂‖ ≤ κ * ‖y₁ - y₂‖) :
    ContractingWith (Real.toNNReal κ) Φ := by
  refine ⟨by exact_mod_cast (Real.coe_toNNReal κ hκ0).symm ▸ hκ1,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.coe_toNNReal κ hκ0, dist_eq_norm, dist_eq_norm]
  exact hlip y₁ y₂

private noncomputable def oneSubInvCLM
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) {κ : ℝ} (hL : ‖L‖ ≤ κ) (hκ1 : κ < 1) : E →L[ℝ] E :=
  ↑(Units.oneSub L (hL.trans_lt hκ1))⁻¹

private lemma norm_oneSubInvCLM_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) {κ : ℝ} (hL : ‖L‖ ≤ κ) (hκ1 : κ < 1) :
    ‖oneSubInvCLM L hL hκ1‖ ≤ (1 - κ)⁻¹ := by
  set u := oneSubInvCLM L hL hκ1
  have hu : (1 - L) * u = 1 := (Units.oneSub L (hL.trans_lt hκ1)).val_inv
  have hu_eq : u = 1 + L * u := eq_add_of_sub_eq (by simpa [sub_mul] using hu)
  have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnorm : ‖u‖ ≤ 1 + κ * ‖u‖ := by
    calc ‖u‖ = ‖1 + L * u‖ := congrArg norm hu_eq
      _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖L * u‖ := norm_add_le _ _
      _ ≤ 1 + ‖L‖ * ‖u‖ := add_le_add h1 (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + κ * ‖u‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  exact (le_inv_mul_iff₀ (sub_pos.2 hκ1)).2 (by linarith) |>.trans_eq (mul_one _)

private lemma oneSubInvCLM_sub_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) {κ : ℝ} (hL : ‖L‖ ≤ κ) (hκ1 : κ < 1) (w : E) :
    oneSubInvCLM L hL hκ1 w - L (oneSubInvCLM L hL hκ1 w) = w :=
  DFunLike.congr_fun (Units.oneSub L (hL.trans_lt hκ1)).val_inv w

private lemma oneSubInvCLM_left_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (L : E →L[ℝ] E) {κ : ℝ} (hL : ‖L‖ ≤ κ) (hκ1 : κ < 1) (w : E) :
    oneSubInvCLM L hL hκ1 (w - L w) = w :=
  DFunLike.congr_fun (Units.oneSub L (hL.trans_lt hκ1)).inv_val w

private lemma fderiv_clm_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (L ∘ f) x = L.comp (fderiv ℝ f x) :=
  (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private noncomputable def postcompCLM
    (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    (F →L[ℝ] G) →L[ℝ] ((E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G)) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ LinearMap.mkContinuous
        { toFun := fun B ↦ A.comp B
          map_add' := fun _ _ ↦ ContinuousLinearMap.comp_add A _ _
          map_smul' := fun _ _ ↦ ContinuousLinearMap.comp_smul A _ _ }
        ‖A‖ (fun B ↦ ContinuousLinearMap.opNorm_comp_le A B)
      map_add' := fun _ _ ↦
        ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦
        ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
    1 (fun A ↦ by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun B ↦
        ContinuousLinearMap.opNorm_comp_le A B)

private noncomputable def precompCLM
    {E F : Type*} (G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F) :
    (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A.comp B
      map_add' := fun _ _ ↦ ContinuousLinearMap.add_comp _ _ B
      map_smul' := fun _ _ ↦ ContinuousLinearMap.smul_comp _ _ B }
    ‖B‖ (fun A ↦ (ContinuousLinearMap.opNorm_comp_le A B).trans_eq (mul_comm _ _))

private lemma hasFDerivAt_intertwined_fixedPoint
    {P E₁ E₂ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    {J₁₂ : E₁ →L[ℝ] E₂} {Φ₁ : P → E₁ → E₁}
    {y₁ : P → E₁} {y₂ : P → E₂}
    (hfix₁ : ∀ p, Φ₁ p (y₁ p) = y₁ p)
    (hcast : ∀ p, J₁₂ (y₁ p) = y₂ p)
    {p₀ : P} (hlip₁ : ∃ C ≥ 0, ∀ᶠ p in 𝓝 p₀, ‖y₁ p - y₁ p₀‖ ≤ C * ‖p - p₀‖)
    {D₁₂ : (P × E₁) →L[ℝ] E₂}
    (hD₁₂ : HasFDerivAt (fun q : P × E₁ ↦ J₁₂ (Φ₁ q.1 q.2)) D₁₂ (p₀, y₁ p₀))
    {L₂ : E₂ →L[ℝ] E₂} {κ : ℝ} (hL₂ : ‖L₂‖ ≤ κ) (hκ1 : κ < 1)
    (hD_inr : ∀ dy₁ : E₁, D₁₂ (0, dy₁) = L₂ (J₁₂ dy₁))
    {W₀ : P →L[ℝ] E₂} (hW₀ : ∀ dp : P, W₀ dp - L₂ (W₀ dp) = D₁₂ (dp, 0)) :
    HasFDerivAt y₂ W₀ p₀ := by
  let F₁₂ : P × E₁ → E₂ := fun q ↦ J₁₂ (Φ₁ q.1 q.2)
  let rem : P × E₁ → E₂ := fun dq ↦ F₁₂ ((p₀, y₁ p₀) + dq) - F₁₂ (p₀, y₁ p₀) - D₁₂ dq
  have hrem_o : rem =o[𝓝 0] (fun dq : P × E₁ ↦ dq) :=
    hasFDerivAt_iff_isLittleO_nhds_zero.1 hD₁₂
  have hy₂_eq : ∀ p, y₂ p = F₁₂ (p, y₁ p) := fun p ↦ by
    dsimp only [F₁₂]
    rw [hfix₁ p, hcast p]
  have hid : ∀ dp : P, y₂ (p₀ + dp) - y₂ p₀ - W₀ dp =
      oneSubInvCLM L₂ hL₂ hκ1 (rem (dp, y₁ (p₀ + dp) - y₁ p₀)) := fun dp ↦ by
    have hsub : (y₂ (p₀ + dp) - y₂ p₀ - W₀ dp) - L₂ (y₂ (p₀ + dp) - y₂ p₀ - W₀ dp) =
        rem (dp, y₁ (p₀ + dp) - y₁ p₀) := by
      have hJ_diff : J₁₂ (y₁ (p₀ + dp) - y₁ p₀) = y₂ (p₀ + dp) - y₂ p₀ := by
        rw [map_sub, hcast, hcast]
      have hD_split : D₁₂ (dp, y₁ (p₀ + dp) - y₁ p₀) =
          D₁₂ (dp, 0) + L₂ (y₂ (p₀ + dp) - y₂ p₀) := by
        have hpair : (dp, y₁ (p₀ + dp) - y₁ p₀) = (dp, 0) + (0, y₁ (p₀ + dp) - y₁ p₀) := by
          ext
          · simp
          · simp
        rw [hpair, map_add, hD_inr, hJ_diff]
      have hlin : (y₂ (p₀ + dp) - y₂ p₀ - W₀ dp) - L₂ (y₂ (p₀ + dp) - y₂ p₀ - W₀ dp) =
          (y₂ (p₀ + dp) - y₂ p₀) - L₂ (y₂ (p₀ + dp) - y₂ p₀) - (W₀ dp - L₂ (W₀ dp)) := by
        rw [map_sub]
        abel
      rw [hlin, hW₀ dp]
      dsimp only [rem]
      have hp_eq : (p₀, y₁ p₀) + (dp, y₁ (p₀ + dp) - y₁ p₀) = (p₀ + dp, y₁ (p₀ + dp)) := by
        ext
        · rfl
        · simp
      rw [hp_eq, ← hy₂_eq (p₀ + dp), ← hy₂_eq p₀, hD_split]
      abel
    have h := congrArg (oneSubInvCLM L₂ hL₂ hκ1) hsub
    rwa [oneSubInvCLM_left_apply] at h
  obtain ⟨C, _, hlip_ev⟩ := hlip₁
  have hshift_ev : ∀ᶠ dp in 𝓝 (0 : P), ‖y₁ (p₀ + dp) - y₁ p₀‖ ≤ C * ‖dp‖ := by
    have hcont : ContinuousAt (fun dp : P ↦ p₀ + dp) 0 :=
      continuous_const.add continuous_id |>.continuousAt
    have h0 : p₀ + (0 : P) = p₀ := add_zero p₀
    have hev := hcont.eventually (h0 ▸ hlip_ev)
    refine hev.mono fun dp hdp ↦ ?_
    simpa [add_sub_cancel_left] using hdp
  let g : P → P × E₁ := fun dp ↦ (dp, y₁ (p₀ + dp) - y₁ p₀)
  have hg_O : g =O[𝓝 0] (fun dp : P ↦ dp) := by
    refine Asymptotics.isBigO_iff.2 ⟨max 1 C, hshift_ev.mono fun dp hdp ↦ ?_⟩
    dsimp only [g]
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · calc ‖dp‖ = 1 * ‖dp‖ := (one_mul _).symm
        _ ≤ max 1 C * ‖dp‖ := mul_le_mul_of_nonneg_right (le_max_left 1 C) (norm_nonneg dp)
    · exact hdp.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (norm_nonneg dp))
  have hg_tendsto : Tendsto g (𝓝 0) (𝓝 0) := by
    have h0_o : (fun dp : P ↦ dp) =o[𝓝 0] (fun _ : P ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      exact continuousAt_id
    exact (Asymptotics.isLittleO_one_iff ℝ).1 (hg_O.trans_isLittleO h0_o)
  have hrem_comp : (fun dp : P ↦ rem (g dp)) =o[𝓝 0] (fun dp : P ↦ dp) :=
    (hrem_o.comp_tendsto hg_tendsto).trans_isBigO hg_O
  have hu_comp : (fun dp : P ↦ oneSubInvCLM L₂ hL₂ hκ1 (rem (g dp))) =o[𝓝 0] (fun dp : P ↦ dp) :=
    ((oneSubInvCLM L₂ hL₂ hκ1).isBigO_comp (fun dp ↦ rem (g dp)) (𝓝 0)).trans_isLittleO hrem_comp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  exact hu_comp.congr' (Filter.Eventually.of_forall fun dp ↦ (hid dp).symm) EventuallyEq.rfl

private lemma exists_local_lipschitz_of_differentiableAt
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : P → E} {p₀ : P} (hf : DifferentiableAt ℝ f p₀) :
    ∃ C ≥ 0, ∀ᶠ p in 𝓝 p₀, ‖f p - f p₀‖ ≤ C * ‖p - p₀‖ := by
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.1 hf.hasFDerivAt.isBigO_sub
  refine ⟨max 0 C, le_max_left 0 C, hC_ev.mono fun p hp ↦ ?_⟩
  exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (norm_nonneg _))

private lemma contDiff_rungFixedPoint_base.{uP, uY}
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Y : Fin 4 → Type (max uP uY)}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {J : ∀ {i j : Fin 4}, i ≤ j → Y i →L[ℝ] Y j}
    (hJ_refl : ∀ i : Fin 4, J (le_refl i) = ContinuousLinearMap.id ℝ (Y i))
    (hJ_comp : ∀ {i j l : Fin 4} (hij : i ≤ j) (hjl : j ≤ l),
      (J hjl).comp (J hij) = J (hij.trans hjl))
    {Φ : ∀ i : Fin 4, P → Y i → Y i} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hΦ_lip : ∀ (i : Fin 4) (p : P) (y₁ y₂ : Y i), ‖Φ i p y₁ - Φ i p y₂‖ ≤ κ * ‖y₁ - y₂‖)
    (hΦ_comm : ∀ {i j : Fin 4} (hij : i ≤ j) (p : P) (y : Y i),
      J hij (Φ i p y) = Φ j p (J hij y))
    (hΦ_smooth : ∀ {i j : Fin 4} (hij : i < j),
      ContDiff ℝ 1 (fun q : P × Y i ↦ J hij.le (Φ i q.1 q.2)))
    {L : ∀ {a j : Fin 4}, a ≤ j → P → Y a → (Y j →L[ℝ] Y j)}
    (hL_norm : ∀ {a j : Fin 4} (haj : a ≤ j) (p : P) (ya : Y a), ‖L haj p ya‖ ≤ κ)
    (hL_comm : ∀ {a i j : Fin 4} (hai : a ≤ i) (hij : i ≤ j) (p : P) (ya : Y a),
      (J hij).comp (L hai p ya) = (L (hai.trans hij) p ya).comp (J hij))
    (hΦ_fderiv_y : ∀ {a i j : Fin 4} (hai : a ≤ i) (hij : i < j) (p : P) (ya : Y a),
      (fderiv ℝ (fun q : P × Y i ↦ J hij.le (Φ i q.1 q.2)) (p, J hai ya)).comp
        (ContinuousLinearMap.inr ℝ P (Y i)) = (J hij.le).comp (L hai p ya))
    (hL_smooth : ∀ {a i j : Fin 4} (hai : a ≤ i) (hij : i < j),
      Continuous (fun q : P × Y a ↦ (J hij.le).comp (L hai q.1 q.2))) :
    let yStar : ∀ i : Fin 4, P → Y i := fun i p ↦
      (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ_lip i p)).fixedPoint (Φ i p)
    ContDiff ℝ 1 (yStar ⟨3, by omega⟩) := by
  intro yStar
  have hy_fix : ∀ (i : Fin 4) (p : P), Φ i p (yStar i p) = yStar i p := fun i p ↦
    (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ_lip i p)).fixedPoint_isFixedPt
  have hy_cast : ∀ {i j : Fin 4} (hij : i ≤ j) (p : P), J hij (yStar i p) = yStar j p :=
    fun {i j} hij p ↦
      (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ_lip j p)).fixedPoint_unique <|
        show Φ j p (J hij (yStar i p)) = J hij (yStar i p) by
          rw [← hΦ_comm hij p (yStar i p), hy_fix i p]
  let i₀ : Fin 4 := ⟨0, by omega⟩
  let i₁ : Fin 4 := ⟨1, by omega⟩
  let i₂ : Fin 4 := ⟨2, by omega⟩
  let i₃ : Fin 4 := ⟨3, by omega⟩
  have h01 : i₀ < i₁ := by decide
  have h12 : i₁ < i₂ := by decide
  have h13 : i₁ < i₃ := by decide
  have h23 : i₂ < i₃ := by decide
  have hy₁_lip : ∀ p₀ : P, ∃ C ≥ 0, ∀ᶠ p in 𝓝 p₀, ‖yStar i₁ p - yStar i₁ p₀‖ ≤ C * ‖p - p₀‖ := by
    intro p₀
    let g : P → Y i₁ := fun p ↦ J h01.le (Φ i₀ p (yStar i₀ p₀))
    have hg_c1 : ContDiff ℝ 1 g :=
      (hΦ_smooth h01).comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨Cg, hCg, hCg_ev⟩ :=
      exists_local_lipschitz_of_differentiableAt (hg_c1.differentiable one_ne_zero p₀)
    have h1κ_pos : 0 < 1 - κ := sub_pos.2 hκ1
    refine ⟨(1 - κ)⁻¹ * Cg, by positivity, hCg_ev.mono fun p hp ↦ ?_⟩
    have hid1 : yStar i₁ p - yStar i₁ p₀ =
        (Φ i₁ p (yStar i₁ p) - Φ i₁ p (yStar i₁ p₀)) + (g p - g p₀) := by
      have hg_q : ∀ q : P, g q = Φ i₁ q (yStar i₁ p₀) := fun q ↦ by
        dsimp only [g]
        rw [hΦ_comm h01.le q (yStar i₀ p₀), hy_cast h01.le p₀]
      have hg_p0 : g p₀ = yStar i₁ p₀ := by
        rw [hg_q p₀, hy_fix i₁ p₀]
      rw [hg_q p, hg_p0, hy_fix i₁ p]
      abel
    have hnorm : ‖yStar i₁ p - yStar i₁ p₀‖ ≤
        κ * ‖yStar i₁ p - yStar i₁ p₀‖ + ‖g p - g p₀‖ := by
      calc ‖yStar i₁ p - yStar i₁ p₀‖
          = ‖(Φ i₁ p (yStar i₁ p) - Φ i₁ p (yStar i₁ p₀)) + (g p - g p₀)‖ := congrArg norm hid1
        _ ≤ ‖Φ i₁ p (yStar i₁ p) - Φ i₁ p (yStar i₁ p₀)‖ + ‖g p - g p₀‖ := norm_add_le _ _
        _ ≤ κ * ‖yStar i₁ p - yStar i₁ p₀‖ + ‖g p - g p₀‖ :=
            add_le_add (hΦ_lip i₁ p _ _) le_rfl
    have hsub_le : (1 - κ) * ‖yStar i₁ p - yStar i₁ p₀‖ ≤ Cg * ‖p - p₀‖ := by linarith
    exact ((le_inv_mul_iff₀ h1κ_pos).2 hsub_le).trans_eq (by ring)
  have hy₁_cont : Continuous (yStar i₁) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨C, _, hC_ev⟩ := hy₁_lip p₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.eventually_nhds_iff.1 hC_ev
    set δ := min δ₁ (ε / (|C| + 1))
    refine ⟨δ, lt_min hδ₁ (by positivity), fun {p} hp ↦ ?_⟩
    have hp_lt : ‖p - p₀‖ < δ := by simpa [dist_eq_norm] using hp
    have hle := hball (by simpa [dist_eq_norm] using hp_lt.trans_le (min_le_left _ _))
    rw [dist_eq_norm]
    have hC_le : C ≤ |C| + 1 := by linarith [le_abs_self C]
    calc ‖yStar i₁ p - yStar i₁ p₀‖ ≤ C * ‖p - p₀‖ := hle
      _ ≤ (|C| + 1) * ‖p - p₀‖ := mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)
      _ < (|C| + 1) * (ε / (|C| + 1)) :=
          mul_lt_mul_of_pos_left (hp_lt.trans_le (min_le_right _ _)) (by positivity)
      _ = ε := by field_simp [(by positivity : (0 : ℝ) < |C| + 1).ne']
  let A₂ : P → P →L[ℝ] Y i₂ := fun p ↦
    (fderiv ℝ (fun q : P × Y i₁ ↦ J h12.le (Φ i₁ q.1 q.2)) (p, yStar i₁ p)).comp
      (ContinuousLinearMap.inl ℝ P (Y i₁))
  let A₃ : P → P →L[ℝ] Y i₃ := fun p ↦
    (fderiv ℝ (fun q : P × Y i₁ ↦ J h13.le (Φ i₁ q.1 q.2)) (p, yStar i₁ p)).comp
      (ContinuousLinearMap.inl ℝ P (Y i₁))
  let W₂ : P → P →L[ℝ] Y i₂ := fun p ↦
    (oneSubInvCLM (L h12.le p (yStar i₁ p)) (hL_norm h12.le p (yStar i₁ p)) hκ1).comp (A₂ p)
  let W₃ : P → P →L[ℝ] Y i₃ := fun p ↦
    (oneSubInvCLM (L h13.le p (yStar i₁ p)) (hL_norm h13.le p (yStar i₁ p)) hκ1).comp (A₃ p)
  have hhas₃ : ∀ p₀ : P, HasFDerivAt (yStar i₃) (W₃ p₀) p₀ := fun p₀ ↦ by
    have hF13_diff := (hΦ_smooth h13).differentiable one_ne_zero (p₀, yStar i₁ p₀)
    refine hasFDerivAt_intertwined_fixedPoint (J₁₂ := J h13.le)
      (hy_fix i₁) (hy_cast h13.le) (hy₁_lip p₀) hF13_diff.hasFDerivAt
      (hL_norm h13.le p₀ (yStar i₁ p₀)) hκ1 (fun dy₁ ↦ ?_) (fun dp ↦ ?_)
    · have hinr := hΦ_fderiv_y (le_refl i₁) h13 p₀ (yStar i₁ p₀)
      rw [hJ_refl i₁, ContinuousLinearMap.id_apply] at hinr
      have happ := DFunLike.congr_fun hinr dy₁
      have hcomm := DFunLike.congr_fun (hL_comm (le_refl i₁) h13.le p₀ (yStar i₁ p₀)) dy₁
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
        happ.trans hcomm
    · exact oneSubInvCLM_sub_apply (L h13.le p₀ (yStar i₁ p₀))
        (hL_norm h13.le p₀ (yStar i₁ p₀)) hκ1 (A₃ p₀ dp)
  have hW_cast : ∀ p : P, (J h23.le).comp (W₂ p) = W₃ p := fun p ↦ by
    ext dp
    have hA_eq : (J h23.le).comp (A₂ p) = A₃ p := by
      have hF_eq : (fun q : P × Y i₁ ↦ J h13.le (Φ i₁ q.1 q.2)) =
          (J h23.le) ∘ (fun q : P × Y i₁ ↦ J h12.le (Φ i₁ q.1 q.2)) := by
        ext1 q
        have hc := DFunLike.congr_fun (hJ_comp h12.le h23.le) (Φ i₁ q.1 q.2)
        exact hc.symm
      have hdiff12 := (hΦ_smooth h12).differentiable one_ne_zero (p, yStar i₁ p)
      dsimp only [A₂, A₃]
      rw [hF_eq, fderiv_clm_comp (J h23.le) hdiff12, ContinuousLinearMap.comp_assoc]
    have hsub₂ := oneSubInvCLM_sub_apply (L h12.le p (yStar i₁ p))
      (hL_norm h12.le p (yStar i₁ p)) hκ1 (A₂ p dp)
    have happly := congrArg (J h23.le) hsub₂
    rw [map_sub] at happly
    have hcomm := DFunLike.congr_fun (hL_comm h12.le h23.le p (yStar i₁ p)) (W₂ p dp)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    have hstep : J h23.le (W₂ p dp) - L h13.le p (yStar i₁ p) (J h23.le (W₂ p dp)) = A₃ p dp := by
      rw [← hcomm, ← hA_eq]
      exact happly
    have hinv := congrArg
      (oneSubInvCLM (L h13.le p (yStar i₁ p)) (hL_norm h13.le p (yStar i₁ p)) hκ1) hstep
    rw [oneSubInvCLM_left_apply] at hinv
    exact hinv
  have hA₃_cont : Continuous A₃ := by
    let compInl : ((P × Y i₁) →L[ℝ] Y i₃) →L[ℝ] (P →L[ℝ] Y i₃) :=
      (ContinuousLinearMap.compL ℝ P (P × Y i₁) (Y i₃)).flip (ContinuousLinearMap.inl ℝ P (Y i₁))
    exact compInl.continuous.comp
      (((hΦ_smooth h13).continuous_fderiv one_ne_zero).comp (continuous_id.prodMk hy₁_cont))
  have hJL_cont : Continuous (fun p : P ↦ (J h23.le).comp (L h12.le p (yStar i₁ p))) :=
    (hL_smooth h12.le h23).comp (continuous_id.prodMk hy₁_cont)
  have hW₃_cont : Continuous W₃ := by
    rw [continuous_iff_continuousAt]
    intro p₀
    let R_map : P → (P →L[ℝ] Y i₃) := fun p ↦
      (A₃ p - A₃ p₀) +
        ((J h23.le).comp (L h12.le p (yStar i₁ p)) -
          (J h23.le).comp (L h12.le p₀ (yStar i₁ p₀))).comp (W₂ p₀)
    have hR_cont : Continuous R_map := by
      let postW : (Y i₂ →L[ℝ] Y i₃) →L[ℝ] (P →L[ℝ] Y i₃) :=
        (ContinuousLinearMap.compL ℝ P (Y i₂) (Y i₃)).flip (W₂ p₀)
      exact (hA₃_cont.sub continuous_const).add
        (postW.continuous.comp (hJL_cont.sub continuous_const))
    have hR0 : R_map p₀ = 0 := by simp [R_map]
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hε' : 0 < (1 - κ) * ε := mul_pos (sub_pos.2 hκ1) hε
    obtain ⟨δ, hδ, hR_ball⟩ := Metric.continuousAt_iff.1 hR_cont.continuousAt ((1 - κ) * ε) hε'
    refine ⟨δ, hδ, fun {p} hp ↦ ?_⟩
    have hR_lt : ‖R_map p‖ < (1 - κ) * ε := by
      simpa [hR0, dist_zero_right] using hR_ball hp
    have hW_diff : W₃ p - W₃ p₀ =
        (oneSubInvCLM (L h13.le p (yStar i₁ p)) (hL_norm h13.le p (yStar i₁ p)) hκ1).comp
          (R_map p) := by
      ext dp
      have h1 := oneSubInvCLM_sub_apply (L h13.le p (yStar i₁ p))
        (hL_norm h13.le p (yStar i₁ p)) hκ1 (A₃ p dp)
      have h0 := oneSubInvCLM_sub_apply (L h13.le p₀ (yStar i₁ p₀))
        (hL_norm h13.le p₀ (yStar i₁ p₀)) hκ1 (A₃ p₀ dp)
      change W₃ p dp - L h13.le p (yStar i₁ p) (W₃ p dp) = A₃ p dp at h1
      change W₃ p₀ dp - L h13.le p₀ (yStar i₁ p₀) (W₃ p₀ dp) = A₃ p₀ dp at h0
      have hcomm_p := DFunLike.congr_fun (hL_comm h12.le h23.le p (yStar i₁ p)) (W₂ p₀ dp)
      have hcomm_0 := DFunLike.congr_fun (hL_comm h12.le h23.le p₀ (yStar i₁ p₀)) (W₂ p₀ dp)
      have hcast_0 := DFunLike.congr_fun (hW_cast p₀) dp
      simp only [ContinuousLinearMap.comp_apply] at hcomm_p hcomm_0 hcast_0
      rw [hcast_0] at hcomm_p hcomm_0
      have hsub : (W₃ p dp - W₃ p₀ dp) - L h13.le p (yStar i₁ p) (W₃ p dp - W₃ p₀ dp) =
          R_map p dp := by
        dsimp only [R_map]
        simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
        rw [hcomm_p, hcomm_0, ← h1, ← h0, map_sub]
        abel
      have hinv := congrArg
        (oneSubInvCLM (L h13.le p (yStar i₁ p)) (hL_norm h13.le p (yStar i₁ p)) hκ1) hsub
      rw [oneSubInvCLM_left_apply] at hinv
      exact hinv
    rw [dist_eq_norm, hW_diff]
    have hop : ‖(oneSubInvCLM (L h13.le p (yStar i₁ p))
        (hL_norm h13.le p (yStar i₁ p)) hκ1).comp (R_map p)‖ ≤
        (1 - κ)⁻¹ * ‖R_map p‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right
          (norm_oneSubInvCLM_le (L h13.le p (yStar i₁ p)) (hL_norm h13.le p (yStar i₁ p)) hκ1)
          (norm_nonneg _))
    calc ‖(oneSubInvCLM (L h13.le p (yStar i₁ p))
            (hL_norm h13.le p (yStar i₁ p)) hκ1).comp (R_map p)‖
        ≤ (1 - κ)⁻¹ * ‖R_map p‖ := hop
      _ < (1 - κ)⁻¹ * ((1 - κ) * ε) :=
          mul_lt_mul_of_pos_left hR_lt (inv_pos.2 (sub_pos.2 hκ1))
      _ = ε := inv_mul_cancel_left₀ (sub_pos.2 hκ1).ne' ε
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hhas₃ p).differentiableAt, ?_⟩
  rwa [show fderiv ℝ (yStar i₃) = W₃ from funext fun p ↦ (hhas₃ p).fderiv]

private lemma contDiff_rungFixedPoint_aux.{uP, uY}
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ∀ (k : ℕ)
      {Y : Fin (4 * 2 ^ k) → Type (max uP uY)}
      [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
      {J : ∀ {i j : Fin (4 * 2 ^ k)}, i ≤ j → Y i →L[ℝ] Y j}
      (_hJ_refl : ∀ i : Fin (4 * 2 ^ k), J (le_refl i) = ContinuousLinearMap.id ℝ (Y i))
      (_hJ_comp : ∀ {i j l : Fin (4 * 2 ^ k)} (hij : i ≤ j) (hjl : j ≤ l),
        (J hjl).comp (J hij) = J (hij.trans hjl))
      {Φ : ∀ i : Fin (4 * 2 ^ k), P → Y i → Y i} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
      (hΦ_lip : ∀ (i : Fin (4 * 2 ^ k)) (p : P) (y₁ y₂ : Y i),
        ‖Φ i p y₁ - Φ i p y₂‖ ≤ κ * ‖y₁ - y₂‖)
      (_hΦ_comm : ∀ {i j : Fin (4 * 2 ^ k)} (hij : i ≤ j) (p : P) (y : Y i),
        J hij (Φ i p y) = Φ j p (J hij y))
      (_hΦ_smooth : ∀ {i j : Fin (4 * 2 ^ k)} (hij : i < j),
        ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun q : P × Y i ↦ J hij.le (Φ i q.1 q.2)))
      {L : ∀ {a j : Fin (4 * 2 ^ k)}, a ≤ j → P → Y a → (Y j →L[ℝ] Y j)}
      (_hL_norm : ∀ {a j : Fin (4 * 2 ^ k)} (haj : a ≤ j) (p : P) (ya : Y a),
        ‖L haj p ya‖ ≤ κ)
      (_hL_comm : ∀ {a i j : Fin (4 * 2 ^ k)} (hai : a ≤ i) (hij : i ≤ j) (p : P) (ya : Y a),
        (J hij).comp (L hai p ya) = (L (hai.trans hij) p ya).comp (J hij))
      (_hΦ_fderiv_y : ∀ {a i j : Fin (4 * 2 ^ k)} (hai : a ≤ i) (hij : i < j) (p : P) (ya : Y a),
        (fderiv ℝ (fun q : P × Y i ↦ J hij.le (Φ i q.1 q.2)) (p, J hai ya)).comp
          (ContinuousLinearMap.inr ℝ P (Y i)) = (J hij.le).comp (L hai p ya))
      (_hL_smooth : ∀ {a i j : Fin (4 * 2 ^ k)} (hai : a ≤ i) (hij : i < j),
        ContDiff ℝ ((k : ℕ) : WithTop ℕ∞)
          (fun q : P × Y a ↦ (J hij.le).comp (L hai q.1 q.2))),
      let yStar : ∀ i : Fin (4 * 2 ^ k), P → Y i := fun i p ↦
        (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ_lip i p)).fixedPoint (Φ i p)
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (yStar ⟨4 * 2 ^ k - 1, Nat.sub_lt (by positivity) one_pos⟩)
  | 0, Y, _, _, _, J, hJ_refl, hJ_comp, Φ, κ, hκ0, hκ1, hΦ_lip, hΦ_comm, hΦ_smooth, L,
      hL_norm, hL_comm, hΦ_fderiv_y, hL_smooth => by
      intro yStar
      have hL_cont : ∀ {a i j : Fin 4} (hai : a ≤ i) (hij : i < j),
          Continuous (fun q : P × Y a ↦ (J hij.le).comp (L hai q.1 q.2)) := fun hai hij ↦ by
        simpa [contDiff_zero] using hL_smooth hai hij
      simpa using contDiff_rungFixedPoint_base hJ_refl hJ_comp hκ0 hκ1 hΦ_lip hΦ_comm
        (fun hij ↦ by simpa using hΦ_smooth hij) hL_norm hL_comm hΦ_fderiv_y hL_cont
  | n + 1, Y, _, _, _, J, hJ_refl, hJ_comp, Φ, κ, hκ0, hκ1, hΦ_lip, hΦ_comm, hΦ_smooth, L,
      hL_norm, hL_comm, hΦ_fderiv_y, hL_smooth => by
      intro yStar
      set R : ℕ := 4 * 2 ^ n
      have hR_pos : 0 < R := by positivity
      have hN_eq : 4 * 2 ^ (n + 1) = 2 * R := by
        dsimp only [R]
        ring
      have hy_fix : ∀ (i : Fin (4 * 2 ^ (n + 1))) (p : P), Φ i p (yStar i p) = yStar i p :=
        fun i p ↦ (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ_lip i p)).fixedPoint_isFixedPt
      have hy_cast : ∀ {i j : Fin (4 * 2 ^ (n + 1))} (hij : i ≤ j) (p : P),
          J hij (yStar i p) = yStar j p :=
        fun {i j} hij p ↦
          (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ_lip j p)).fixedPoint_unique <|
            show Φ j p (J hij (yStar i p)) = J hij (yStar i p) by
              rw [← hΦ_comm hij p (yStar i p), hy_fix i p]
      let embLow : Fin R → Fin (4 * 2 ^ (n + 1)) := fun r ↦ ⟨r.val, by omega⟩
      have hembLow_mono : ∀ {r s : Fin R}, r ≤ s → embLow r ≤ embLow s := fun h ↦ h
      have hembLow_strict : ∀ {r s : Fin R}, r < s → embLow r < embLow s := fun h ↦ h
      let Y_low : Fin R → Type (max uP uY) := fun r ↦ Y (embLow r)
      have ih_low := contDiff_rungFixedPoint_aux n (Y := Y_low)
        (J := fun {r s} hrs ↦ J (hembLow_mono hrs))
        (fun r ↦ hJ_refl (embLow r))
        (fun hrs hst ↦ hJ_comp (hembLow_mono hrs) (hembLow_mono hst))
        (Φ := fun r ↦ Φ (embLow r)) hκ0 hκ1
        (fun r ↦ hΦ_lip (embLow r))
        (fun hrs ↦ hΦ_comm (hembLow_mono hrs))
        (fun hrs ↦ (hΦ_smooth (hembLow_strict hrs)).of_le
          (by exact_mod_cast Nat.le_succ (n + 1)))
        (L := fun {a r} har ↦ L (hembLow_mono har))
        (fun har ↦ hL_norm (hembLow_mono har))
        (fun har hrs ↦ hL_comm (hembLow_mono har) (hembLow_mono hrs))
        (fun har hrs ↦ hΦ_fderiv_y (hembLow_mono har) (hembLow_strict hrs))
        (fun har hrs ↦ (hL_smooth (hembLow_mono har) (hembLow_strict hrs)).of_le
          (by exact_mod_cast Nat.le_succ n))
      let i_mid : Fin (4 * 2 ^ (n + 1)) := embLow ⟨R - 1, Nat.sub_lt hR_pos one_pos⟩
      let y_mid : P → Y i_mid := yStar i_mid
      have hy_mid_smooth : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) y_mid := ih_low
      let embHigh : Fin R → Fin (4 * 2 ^ (n + 1)) := fun r ↦ ⟨R + r.val, by omega⟩
      have hembHigh_mono : ∀ {r s : Fin R}, r ≤ s → embHigh r ≤ embHigh s := fun h ↦
        Nat.add_le_add_left h R
      have hembHigh_strict : ∀ {r s : Fin R}, r < s → embHigh r < embHigh s := fun h ↦
        Nat.add_lt_add_left h R
      have hmid_lt_high : ∀ r : Fin R, i_mid < embHigh r := fun r ↦ by
        change R - 1 < R + r.val
        omega
      let Z : Fin R → Type (max uP uY) := fun r ↦ P →L[ℝ] Y (embHigh r)
      let JZ : ∀ {r s : Fin R}, r ≤ s → Z r →L[ℝ] Z s := fun {r s} hrs ↦
        postcompCLM P (Y (embHigh r)) (Y (embHigh s)) (J (hembHigh_mono hrs))
      let Fp : ∀ r : Fin R, P → Z r := fun r p ↦
        (fderiv ℝ (fun q : P × Y i_mid ↦ J (hmid_lt_high r).le (Φ i_mid q.1 q.2))
          (p, y_mid p)).comp (ContinuousLinearMap.inl ℝ P (Y i_mid))
      let Ψ : ∀ r : Fin R, P → Z r → Z r := fun r p W ↦
        Fp r p + (L (hmid_lt_high r).le p (y_mid p)).comp W
      let LZ : ∀ {a r : Fin R}, a ≤ r → P → Z a → (Z r →L[ℝ] Z r) := fun {a r} _ p _ ↦
        postcompCLM P (Y (embHigh r)) (Y (embHigh r)) (L (hmid_lt_high r).le p (y_mid p))
      have hJZ_refl : ∀ r : Fin R, JZ (le_refl r) = ContinuousLinearMap.id ℝ (Z r) := fun r ↦ by
        refine ContinuousLinearMap.ext fun W ↦ ContinuousLinearMap.ext fun dp ↦ ?_
        change J (le_refl (embHigh r)) (W dp) = W dp
        rw [hJ_refl, ContinuousLinearMap.id_apply]
      have hJZ_comp : ∀ {r s t : Fin R} (hrs : r ≤ s) (hst : s ≤ t),
          (JZ hst).comp (JZ hrs) = JZ (hrs.trans hst) := fun hrs hst ↦
        ContinuousLinearMap.ext fun W ↦ ContinuousLinearMap.ext fun dp ↦
          DFunLike.congr_fun (hJ_comp (hembHigh_mono hrs) (hembHigh_mono hst)) (W dp)
      have hΨ_lip : ∀ (r : Fin R) (p : P) (W₁ W₂ : Z r), ‖Ψ r p W₁ - Ψ r p W₂‖ ≤ κ * ‖W₁ - W₂‖ :=
        fun r p W₁ W₂ ↦ by
          have hsub : Ψ r p W₁ - Ψ r p W₂ =
              (L (hmid_lt_high r).le p (y_mid p)).comp (W₁ - W₂) := by
            refine ContinuousLinearMap.ext fun dp ↦ ?_
            dsimp only [Ψ]
            simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub]
            abel
          rw [hsub]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hL_norm (hmid_lt_high r).le p (y_mid p))
              (norm_nonneg _))
      have hFp_comm : ∀ {r s : Fin R} (hrs : r ≤ s) (p : P),
          (J (hembHigh_mono hrs)).comp (Fp r p) = Fp s p := fun {r s} hrs p ↦ by
        have hF_eq : (fun q : P × Y i_mid ↦ J (hmid_lt_high s).le (Φ i_mid q.1 q.2)) =
            (J (hembHigh_mono hrs)) ∘
              (fun q : P × Y i_mid ↦ J (hmid_lt_high r).le (Φ i_mid q.1 q.2)) := by
          ext1 q
          exact (DFunLike.congr_fun
            (hJ_comp (hmid_lt_high r).le (hembHigh_mono hrs)) (Φ i_mid q.1 q.2)).symm
        have hdiff := (hΦ_smooth (hmid_lt_high r)).differentiable
          (by positivity) (p, y_mid p)
        dsimp only [Fp]
        rw [hF_eq, fderiv_clm_comp (J (hembHigh_mono hrs)) hdiff, ContinuousLinearMap.comp_assoc]
      have hΨ_comm : ∀ {r s : Fin R} (hrs : r ≤ s) (p : P) (W : Z r),
          JZ hrs (Ψ r p W) = Ψ s p (JZ hrs W) := fun {r s} hrs p W ↦ by
        refine ContinuousLinearMap.ext fun dp ↦ ?_
        have hfp := DFunLike.congr_fun (hFp_comm hrs p) dp
        have hlc := DFunLike.congr_fun
          (hL_comm (hmid_lt_high r).le (hembHigh_mono hrs) p (y_mid p)) (W dp)
        simp only [ContinuousLinearMap.comp_apply] at hfp hlc
        change J (hembHigh_mono hrs) (Fp r p dp + L (hmid_lt_high r).le p (y_mid p) (W dp)) =
          Fp s p dp + L (hmid_lt_high s).le p (y_mid p) (J (hembHigh_mono hrs) (W dp))
        rw [map_add, hfp, hlc]
      have hFp_smooth : ∀ s : Fin R, ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Fp s) := fun s ↦ by
        let compInl : ((P × Y i_mid) →L[ℝ] Y (embHigh s)) →L[ℝ] Z s :=
          precompCLM (Y (embHigh s)) (ContinuousLinearMap.inl ℝ P (Y i_mid))
        have hfderiv_cd : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
            (fderiv ℝ (fun q : P × Y i_mid ↦ J (hmid_lt_high s).le (Φ i_mid q.1 q.2))) :=
          (hΦ_smooth (hmid_lt_high s)).fderiv_right (m := (n + 1 : ℕ)) (by exact_mod_cast le_rfl)
        exact compInl.contDiff.comp (hfderiv_cd.comp (contDiff_id.prodMk hy_mid_smooth))
      have hJL_smooth_high : ∀ {r s : Fin R} (hrs : r < s),
          ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
            (fun p : P ↦ (J (hembHigh_strict hrs).le).comp (L (hmid_lt_high r).le p (y_mid p))) :=
        fun {r s} hrs ↦
          (hL_smooth (hmid_lt_high r).le (hembHigh_strict hrs)).comp
            (contDiff_id.prodMk hy_mid_smooth)
      have hΨ_smooth : ∀ {r s : Fin R} (hrs : r < s),
          ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞)
            (fun q : P × Z r ↦ JZ hrs.le (Ψ r q.1 q.2)) := fun {r s} hrs ↦ by
        have heq : (fun q : P × Z r ↦ JZ hrs.le (Ψ r q.1 q.2)) =
            fun q : P × Z r ↦
              Fp s q.1 +
                ((J (hembHigh_strict hrs).le).comp (L (hmid_lt_high r).le q.1 (y_mid q.1))).comp
                  q.2 := by
          refine funext fun q ↦ ContinuousLinearMap.ext fun dp ↦ ?_
          have hfp := DFunLike.congr_fun (hFp_comm hrs.le q.1) dp
          simp only [ContinuousLinearMap.comp_apply] at hfp
          change J (hembHigh_mono hrs.le)
              (Fp r q.1 dp + L (hmid_lt_high r).le q.1 (y_mid q.1) (q.2 dp)) =
            Fp s q.1 dp +
              J (hembHigh_strict hrs).le (L (hmid_lt_high r).le q.1 (y_mid q.1) (q.2 dp))
          rw [map_add, hfp]
        rw [heq]
        exact ((hFp_smooth s).comp contDiff_fst).add
          (((hJL_smooth_high hrs).comp contDiff_fst).clm_comp contDiff_snd)
      have hLZ_norm : ∀ {a r : Fin R} (har : a ≤ r) (p : P) (Wa : Z a), ‖LZ har p Wa‖ ≤ κ :=
        fun {a r} har p Wa ↦
          ContinuousLinearMap.opNorm_le_bound _ hκ0 fun W ↦
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hL_norm (hmid_lt_high r).le p (y_mid p))
                (norm_nonneg W))
      have hLZ_comm : ∀ {a r s : Fin R} (har : a ≤ r) (hrs : r ≤ s) (p : P) (Wa : Z a),
          (JZ hrs).comp (LZ har p Wa) = (LZ (har.trans hrs) p Wa).comp (JZ hrs) :=
        fun {a r s} har hrs p Wa ↦
          ContinuousLinearMap.ext fun W ↦ ContinuousLinearMap.ext fun dp ↦
            DFunLike.congr_fun
              (hL_comm (hmid_lt_high r).le (hembHigh_mono hrs) p (y_mid p)) (W dp)
      have hΨ_fderiv_y : ∀ {a r s : Fin R} (har : a ≤ r) (hrs : r < s) (p : P) (Wa : Z a),
          (fderiv ℝ (fun q : P × Z r ↦ JZ hrs.le (Ψ r q.1 q.2)) (p, JZ har Wa)).comp
            (ContinuousLinearMap.inr ℝ P (Z r)) = (JZ hrs.le).comp (LZ har p Wa) :=
        fun {a r s} har hrs p Wa ↦ by
          let B : Z r →L[ℝ] Z s := (JZ hrs.le).comp (LZ har p Wa)
          have hslice_eq : (fun W : Z r ↦ JZ hrs.le (Ψ r p W)) = fun W : Z r ↦ Fp s p + B W := by
            refine funext fun W ↦ ContinuousLinearMap.ext fun dp ↦ ?_
            have hfp := DFunLike.congr_fun (hFp_comm hrs.le p) dp
            simp only [ContinuousLinearMap.comp_apply] at hfp
            change J (hembHigh_mono hrs.le)
                (Fp r p dp + L (hmid_lt_high r).le p (y_mid p) (W dp)) =
              Fp s p dp + J (hembHigh_mono hrs.le) (L (hmid_lt_high r).le p (y_mid p) (W dp))
            rw [map_add, hfp]
          have hdiff_q := (hΨ_smooth hrs).differentiable (by positivity) (p, JZ har Wa)
          have hcomp : HasFDerivAt (fun W : Z r ↦ JZ hrs.le (Ψ r p W))
              ((fderiv ℝ (fun q : P × Z r ↦ JZ hrs.le (Ψ r q.1 q.2)) (p, JZ har Wa)).comp
                (ContinuousLinearMap.inr ℝ P (Z r))) (JZ har Wa) :=
            hdiff_q.hasFDerivAt.comp (JZ har Wa) (hasFDerivAt_prodMk_right p (JZ har Wa))
          have haff : HasFDerivAt (fun W : Z r ↦ Fp s p + B W) B (JZ har Wa) := by
            simpa using (B.hasFDerivAt (x := JZ har Wa)).const_add (Fp s p)
          rw [hslice_eq] at hcomp
          exact hcomp.unique haff
      have hLZ_smooth : ∀ {a r s : Fin R} (har : a ≤ r) (hrs : r < s),
          ContDiff ℝ ((n : ℕ) : WithTop ℕ∞)
            (fun q : P × Z a ↦ (JZ hrs.le).comp (LZ har q.1 q.2)) :=
        fun {a r s} har hrs ↦ by
          let postComp : (Y (embHigh r) →L[ℝ] Y (embHigh s)) →L[ℝ] (Z r →L[ℝ] Z s) :=
            postcompCLM P (Y (embHigh r)) (Y (embHigh s))
          have heq : (fun q : P × Z a ↦ (JZ hrs.le).comp (LZ har q.1 q.2)) =
              fun q : P × Z a ↦
                postComp ((J (hembHigh_strict hrs).le).comp
                  (L (hmid_lt_high r).le q.1 (y_mid q.1))) :=
            funext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
          rw [heq]
          exact (postComp.contDiff.comp
            ((hJL_smooth_high hrs).comp contDiff_fst)).of_le (by exact_mod_cast Nat.le_succ n)
      have ih_Z := contDiff_rungFixedPoint_aux n (Y := Z)
        hJZ_refl hJZ_comp hκ0 hκ1 hΨ_lip hΨ_comm hΨ_smooth hLZ_norm hLZ_comm hΨ_fderiv_y
        hLZ_smooth
      let r_top : Fin R := ⟨R - 1, Nat.sub_lt hR_pos one_pos⟩
      let i_top : Fin (4 * 2 ^ (n + 1)) := ⟨4 * 2 ^ (n + 1) - 1, Nat.sub_lt (by positivity) one_pos⟩
      have htop_eq : embHigh r_top = i_top := by
        ext
        dsimp only [embHigh, r_top, i_top]
        omega
      let W_top : P → Z r_top := fun p ↦
        (contractingWith_of_norm_sub_le hκ0 hκ1 (hΨ_lip r_top p)).fixedPoint (Ψ r_top p)
      have hW_top_smooth : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) W_top := ih_Z
      have hW_top_fix : ∀ p : P, Ψ r_top p (W_top p) = W_top p := fun p ↦
        (contractingWith_of_norm_sub_le hκ0 hκ1 (hΨ_lip r_top p)).fixedPoint_isFixedPt
      have hhas_high : ∀ p₀ : P, HasFDerivAt (yStar (embHigh r_top)) (W_top p₀) p₀ := fun p₀ ↦ by
        have hy_mid_c1 : ContDiff ℝ 1 y_mid :=
          hy_mid_smooth.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
        have hlip_mid :=
          exists_local_lipschitz_of_differentiableAt (hy_mid_c1.differentiable one_ne_zero p₀)
        have hF_diff := (hΦ_smooth (hmid_lt_high r_top)).differentiable
          (by positivity) (p₀, y_mid p₀)
        refine hasFDerivAt_intertwined_fixedPoint (J₁₂ := J (hmid_lt_high r_top).le)
          (hy_fix i_mid) (hy_cast (hmid_lt_high r_top).le) hlip_mid hF_diff.hasFDerivAt
          (hL_norm (hmid_lt_high r_top).le p₀ (y_mid p₀)) hκ1 (fun dy ↦ ?_) (fun dp ↦ ?_)
        · have hinr := hΦ_fderiv_y (le_refl i_mid) (hmid_lt_high r_top) p₀ (y_mid p₀)
          rw [hJ_refl i_mid, ContinuousLinearMap.id_apply] at hinr
          have happ := DFunLike.congr_fun hinr dy
          have hcomm := DFunLike.congr_fun
            (hL_comm (le_refl i_mid) (hmid_lt_high r_top).le p₀ (y_mid p₀)) dy
          simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
            happ.trans hcomm
        · have hfix_p : Fp r_top p₀ dp +
              L (hmid_lt_high r_top).le p₀ (y_mid p₀) (W_top p₀ dp) = W_top p₀ dp :=
            ContinuousLinearMap.ext_iff.1 (hW_top_fix p₀) dp
          exact sub_eq_of_eq_add hfix_p.symm
      have hy_high_smooth : ContDiff ℝ ((n + 1 + 1 : ℕ) : WithTop ℕ∞) (yStar (embHigh r_top)) := by
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
        refine ⟨fun p ↦ (hhas_high p).differentiableAt, fun htop ↦ by simp at htop, ?_⟩
        rwa [show fderiv ℝ (yStar (embHigh r_top)) = W_top from
          funext fun p ↦ (hhas_high p).fderiv]
      rwa [htop_eq] at hy_high_smooth

/-- **Vanderbauwhede--van Gils finite-ladder $C^m$ fixed-point theorem**: on a finite ladder of
`4 * 2 ^ (m - 1)` Banach spaces `Y i` (`1 ≤ m`) with compatible continuous linear embeddings `J`,
uniform `κ`-contractions `Φ i p`, step-$C^m$ regularity of `(p, y) ↦ J (Φ i p y)` across strict
rung gaps `i < j`, and partial `Y`-derivative operators `L` with `‖L‖ ≤ κ` and step-$C^{m-1}$
regularity across `a ≤ i < j`, the unique fixed-point map on the top rung is `ContDiff ℝ m`. -/
theorem contDiff_rungFixedPoint.{uP, uY}
    {P : Type uP} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} (hm : 1 ≤ m)
    {Y : Fin (4 * 2 ^ (m - 1)) → Type uY}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] [∀ i, CompleteSpace (Y i)]
    {J : ∀ {i j : Fin (4 * 2 ^ (m - 1))}, i ≤ j → Y i →L[ℝ] Y j}
    (hJ_refl : ∀ i : Fin (4 * 2 ^ (m - 1)), J (le_refl i) = ContinuousLinearMap.id ℝ (Y i))
    (hJ_comp : ∀ {i j l : Fin (4 * 2 ^ (m - 1))} (hij : i ≤ j) (hjl : j ≤ l),
      (J hjl).comp (J hij) = J (hij.trans hjl))
    {Φ : ∀ i : Fin (4 * 2 ^ (m - 1)), P → Y i → Y i} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hΦ_lip : ∀ (i : Fin (4 * 2 ^ (m - 1))) (p : P) (y₁ y₂ : Y i),
      ‖Φ i p y₁ - Φ i p y₂‖ ≤ κ * ‖y₁ - y₂‖)
    (hΦ_comm : ∀ {i j : Fin (4 * 2 ^ (m - 1))} (hij : i ≤ j) (p : P) (y : Y i),
      J hij (Φ i p y) = Φ j p (J hij y))
    (hΦ_smooth : ∀ {i j : Fin (4 * 2 ^ (m - 1))} (hij : i < j),
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun q : P × Y i ↦ J hij.le (Φ i q.1 q.2)))
    {L : ∀ {a j : Fin (4 * 2 ^ (m - 1))}, a ≤ j → P → Y a → (Y j →L[ℝ] Y j)}
    (hL_norm : ∀ {a j : Fin (4 * 2 ^ (m - 1))} (haj : a ≤ j) (p : P) (ya : Y a),
      ‖L haj p ya‖ ≤ κ)
    (hL_comm : ∀ {a i j : Fin (4 * 2 ^ (m - 1))} (hai : a ≤ i) (hij : i ≤ j) (p : P) (ya : Y a),
      (J hij).comp (L hai p ya) = (L (hai.trans hij) p ya).comp (J hij))
    (hΦ_fderiv_y : ∀ {a i j : Fin (4 * 2 ^ (m - 1))} (hai : a ≤ i) (hij : i < j)
        (p : P) (ya : Y a),
      (fderiv ℝ (fun q : P × Y i ↦ J hij.le (Φ i q.1 q.2)) (p, J hai ya)).comp
        (ContinuousLinearMap.inr ℝ P (Y i)) = (J hij.le).comp (L hai p ya))
    (hL_smooth : ∀ {a i j : Fin (4 * 2 ^ (m - 1))} (hai : a ≤ i) (hij : i < j),
      ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞)
        (fun q : P × Y a ↦ (J hij.le).comp (L hai q.1 q.2)))
    {y_top : P → Y ⟨4 * 2 ^ (m - 1) - 1, Nat.sub_lt (by positivity) one_pos⟩}
    (hy_top : ∀ p : P,
      Φ ⟨4 * 2 ^ (m - 1) - 1, Nat.sub_lt (by positivity) one_pos⟩ p (y_top p) = y_top p) :
    ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) y_top := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let e : ∀ i : Fin (4 * 2 ^ k), ULift.{uP, uY} (Y i) ≃ₗᵢ[ℝ] Y i :=
    fun i ↦ LinearIsometryEquiv.ulift ℝ (Y i)
  let Y' : Fin (4 * 2 ^ k) → Type (max uP uY) := fun i ↦ ULift.{uP, uY} (Y i)
  have _ : ∀ i, CompleteSpace (Y' i) := fun i ↦ (e i).toIsometryEquiv.completeSpace
  let J' : ∀ {i j : Fin (4 * 2 ^ k)}, i ≤ j → Y' i →L[ℝ] Y' j := fun {i j} hij ↦
    (e j).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((J hij).comp (e i).toContinuousLinearEquiv.toContinuousLinearMap)
  let Φ' : ∀ i : Fin (4 * 2 ^ k), P → Y' i → Y' i := fun i p y ↦ (e i).symm (Φ i p (e i y))
  let L' : ∀ {a j : Fin (4 * 2 ^ k)}, a ≤ j → P → Y' a → (Y' j →L[ℝ] Y' j) :=
    fun {a j} haj p ya ↦
      (e j).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((L haj p (e a ya)).comp (e j).toContinuousLinearEquiv.toContinuousLinearMap)
  have hJ'_refl : ∀ i, J' (le_refl i) = ContinuousLinearMap.id ℝ (Y' i) := fun i ↦ by
    ext y
    simp [J', hJ_refl]
  have hJ'_comp : ∀ {i j l : Fin (4 * 2 ^ k)} (hij : i ≤ j) (hjl : j ≤ l),
      (J' hjl).comp (J' hij) = J' (hij.trans hjl) := fun {i j l} hij hjl ↦ by
    ext y
    have hc := DFunLike.congr_fun (hJ_comp hij hjl) (e i y)
    simpa [J'] using congrArg (e l).symm hc
  have hΦ'_lip : ∀ (i : Fin (4 * 2 ^ k)) (p : P) (y₁ y₂ : Y' i),
      ‖Φ' i p y₁ - Φ' i p y₂‖ ≤ κ * ‖y₁ - y₂‖ := fun i p y₁ y₂ ↦ by
    dsimp only [Φ']
    rw [← map_sub, (e i).symm.norm_map, ← (e i).norm_map (y₁ - y₂), map_sub]
    exact hΦ_lip i p (e i y₁) (e i y₂)
  have hΦ'_comm : ∀ {i j : Fin (4 * 2 ^ k)} (hij : i ≤ j) (p : P) (y : Y' i),
      J' hij (Φ' i p y) = Φ' j p (J' hij y) := fun {i j} hij p y ↦ by
    dsimp only [J', Φ']
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.apply_symm_apply]
    rw [hΦ_comm hij p (e i y)]
  have hΦ'_smooth : ∀ {i j : Fin (4 * 2 ^ k)} (hij : i < j),
      ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun q : P × Y' i ↦ J' hij.le (Φ' i q.1 q.2)) :=
    fun {i j} hij ↦ by
      have heq : (fun q : P × Y' i ↦ J' hij.le (Φ' i q.1 q.2)) =
          (e j).symm ∘ (fun q : P × Y i ↦ J hij.le (Φ i q.1 q.2)) ∘
            (fun q : P × Y' i ↦ (q.1, e i q.2)) := by
        ext1 q
        simp [J', Φ']
      rw [heq]
      exact (e j).symm.contDiff.comp
        ((hΦ_smooth hij).comp (contDiff_fst.prodMk ((e i).contDiff.comp contDiff_snd)))
  have hL'_norm : ∀ {a j : Fin (4 * 2 ^ k)} (haj : a ≤ j) (p : P) (ya : Y' a),
      ‖L' haj p ya‖ ≤ κ := fun {a j} haj p ya ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0 fun y ↦ ?_
    dsimp only [L']
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.norm_map]
    exact ((L haj p (e a ya)).le_opNorm (e j y)).trans
      (mul_le_mul (hL_norm haj p (e a ya)) (by rw [(e j).norm_map]) (norm_nonneg _) hκ0)
  have hL'_comm : ∀ {a i j : Fin (4 * 2 ^ k)} (hai : a ≤ i) (hij : i ≤ j) (p : P) (ya : Y' a),
      (J' hij).comp (L' hai p ya) = (L' (hai.trans hij) p ya).comp (J' hij) :=
    fun {a i j} hai hij p ya ↦ by
      ext y
      have hlc := DFunLike.congr_fun (hL_comm hai hij p (e a ya)) (e i y)
      simpa [J', L'] using congrArg (e j).symm hlc
  have hΦ'_fderiv_y : ∀ {a i j : Fin (4 * 2 ^ k)} (hai : a ≤ i) (hij : i < j)
      (p : P) (ya : Y' a),
      (fderiv ℝ (fun q : P × Y' i ↦ J' hij.le (Φ' i q.1 q.2)) (p, J' hai ya)).comp
        (ContinuousLinearMap.inr ℝ P (Y' i)) = (J' hij.le).comp (L' hai p ya) :=
    fun {a i j} hai hij p ya ↦ by
      ext dy
      have hdiff_orig := (hΦ_smooth hij).differentiable (by positivity)
        (p, J hai (e a ya))
      have hdiff_lift := (hΦ'_smooth hij).differentiable (by positivity)
        (p, J' hai ya)
      have h1 : HasFDerivAt (fun y : Y' i ↦ J' hij.le (Φ' i p y))
          ((fderiv ℝ (fun q : P × Y' i ↦ J' hij.le (Φ' i q.1 q.2)) (p, J' hai ya)).comp
            (ContinuousLinearMap.inr ℝ P (Y' i))) (J' hai ya) :=
        hdiff_lift.hasFDerivAt.comp (J' hai ya) (hasFDerivAt_prodMk_right p (J' hai ya))
      have hslice_orig : HasFDerivAt (fun y : Y i ↦ J hij.le (Φ i p y))
          ((J hij.le).comp (L hai p (e a ya))) (J hai (e a ya)) := by
        rw [← hΦ_fderiv_y hai hij p (e a ya)]
        exact hdiff_orig.hasFDerivAt.comp (J hai (e a ya))
          (hasFDerivAt_prodMk_right p (J hai (e a ya)))
      have heJ : e i (J' hai ya) = J hai (e a ya) := by simp [J']
      have h2 : HasFDerivAt
          (fun y : Y' i ↦ (e j).symm (J hij.le (Φ i p (e i y))))
          ((e j).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (((J hij.le).comp (L hai p (e a ya))).comp
              (e i).toContinuousLinearEquiv.toContinuousLinearMap))
          (J' hai ya) := by
        have hslice_at : HasFDerivAt (fun y : Y i ↦ J hij.le (Φ i p y))
            ((J hij.le).comp (L hai p (e a ya))) (e i (J' hai ya)) := by
          rwa [heJ]
        have hinner := hslice_at.comp (J' hai ya)
          (e i).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        exact (e j).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
          (J' hai ya) hinner
      have hfun_slice : (fun y : Y' i ↦ J' hij.le (Φ' i p y)) =
          fun y : Y' i ↦ (e j).symm (J hij.le (Φ i p (e i y))) := by
        ext1 y
        simp [J', Φ']
      rw [hfun_slice] at h1
      have heq_clm := h1.unique h2
      have happ := DFunLike.congr_fun heq_clm dy
      simpa [J', L'] using happ
  have hL'_smooth : ∀ {a i j : Fin (4 * 2 ^ k)} (hai : a ≤ i) (hij : i < j),
      ContDiff ℝ ((k : ℕ) : WithTop ℕ∞)
        (fun q : P × Y' a ↦ (J' hij.le).comp (L' hai q.1 q.2)) :=
    fun {a i j} hai hij ↦ by
      let conj : (Y i →L[ℝ] Y j) →L[ℝ] (Y' i →L[ℝ] Y' j) :=
        (postcompCLM (Y' i) (Y j) (Y' j)
          (e j).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
          (precompCLM (Y j) (e i).toContinuousLinearEquiv.toContinuousLinearMap)
      have heq : (fun q : P × Y' a ↦ (J' hij.le).comp (L' hai q.1 q.2)) =
          conj ∘ (fun q : P × Y a ↦ (J hij.le).comp (L hai q.1 q.2)) ∘
            (fun q : P × Y' a ↦ (q.1, e a q.2)) :=
        funext fun _ ↦ ContinuousLinearMap.ext fun y ↦ by
          dsimp only [conj, postcompCLM, precompCLM, J', L', Function.comp_apply]
          simp
      rw [heq]
      exact conj.contDiff.comp
        ((hL_smooth hai hij).comp (contDiff_fst.prodMk ((e a).contDiff.comp contDiff_snd)))
  let top : Fin (4 * 2 ^ k) := ⟨4 * 2 ^ k - 1, Nat.sub_lt (by positivity) one_pos⟩
  have haux := contDiff_rungFixedPoint_aux k hJ'_refl hJ'_comp hκ0 hκ1 hΦ'_lip hΦ'_comm
    hΦ'_smooth hL'_norm hL'_comm hΦ'_fderiv_y hL'_smooth
  have hy_eq : y_top = (e top) ∘
      (fun p ↦ (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ'_lip top p)).fixedPoint (Φ' top p)) := by
    ext1 p
    have hfix_lift : Φ' top p ((e top).symm (y_top p)) = (e top).symm (y_top p) := by
      dsimp only [Φ']
      rw [(e top).apply_symm_apply]
      exact congrArg (e top).symm (hy_top p)
    have hunique :=
      (contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ'_lip top p)).fixedPoint_unique hfix_lift
    simpa using congrArg (e top) hunique
  rw [hy_eq]
  exact (e top).contDiff.comp haux

/-- **Vanderbauwhede--van Gils continuous-scale $C^m$ fixed-point theorem**: on a Banach scale
`Y η` over `Set.Icc η_min η_max` with `1 ≤ m`, `0 ≤ η_min`, `0 < η_max`, and
`((m + 1 : ℝ)) ^ (3 * 2 ^ m) * η_min ≤ η_max`, if uniform `κ`-contractions `Φ η hη p` are
intertwined by `J` and enjoy step-$C^m$ regularity whenever `(m : ℝ) * η₁ < η₂` and partial
`Y`-derivative operators `L` satisfy `‖L‖ ≤ κ` with step-$C^{m-1}$ regularity whenever
`((m - 1 : ℕ) : ℝ) * η_a + η₁ < η₂`, then the unique fixed-point map at `η_max` is `ContDiff ℝ m`.
-/
theorem contDiff_scaleFixedPoint
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : ℕ} (hm : 1 ≤ m)
    {η_min η_max : ℝ} (hη_min : 0 ≤ η_min) (hη_max : 0 < η_max)
    (hη_scale : ((m + 1 : ℝ)) ^ (3 * 2 ^ m) * η_min ≤ η_max)
    {Y : ℝ → Type*}
    [∀ η, NormedAddCommGroup (Y η)] [∀ η, NormedSpace ℝ (Y η)] [∀ η, CompleteSpace (Y η)]
    {J : ∀ {η₁ η₂ : ℝ}, η₁ ≤ η₂ → Y η₁ →L[ℝ] Y η₂}
    (hJ_refl : ∀ η : ℝ, J (le_refl η) = ContinuousLinearMap.id ℝ (Y η))
    (hJ_comp : ∀ {η₁ η₂ η₃ : ℝ} (h₁₂ : η₁ ≤ η₂) (h₂₃ : η₂ ≤ η₃),
      (J h₂₃).comp (J h₁₂) = J (h₁₂.trans h₂₃))
    {Φ : ∀ η ∈ Icc η_min η_max, P → Y η → Y η} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (hΦ_lip : ∀ η (hη : η ∈ Icc η_min η_max) (p : P) (y₁ y₂ : Y η),
      ‖Φ η hη p y₁ - Φ η hη p y₂‖ ≤ κ * ‖y₁ - y₂‖)
    (hΦ_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc η_min η_max) (h₂ : η₂ ∈ Icc η_min η_max)
      (h₁₂ : η₁ ≤ η₂) (p : P) (y : Y η₁),
      J h₁₂ (Φ η₁ h₁ p y) = Φ η₂ h₂ p (J h₁₂ y))
    (hΦ_smooth : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc η_min η_max) (_h₂ : η₂ ∈ Icc η_min η_max)
      (h₁₂ : η₁ ≤ η₂), (m : ℝ) * η₁ < η₂ →
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun q : P × Y η₁ ↦ J h₁₂ (Φ η₁ h₁ q.1 q.2)))
    {L : ∀ η_a ∈ Icc η_min η_max, ∀ η ∈ Icc η_min η_max, η_a ≤ η → P → Y η_a → (Y η →L[ℝ] Y η)}
    (hL_norm : ∀ η_a (ha : η_a ∈ Icc η_min η_max) η (hη : η ∈ Icc η_min η_max) (haj : η_a ≤ η)
      (p : P) (ya : Y η_a), ‖L η_a ha η hη haj p ya‖ ≤ κ)
    (hL_comm : ∀ {η_a η₁ η₂ : ℝ} (ha : η_a ∈ Icc η_min η_max) (h₁ : η₁ ∈ Icc η_min η_max)
      (h₂ : η₂ ∈ Icc η_min η_max) (ha₁ : η_a ≤ η₁) (h₁₂ : η₁ ≤ η₂) (p : P) (ya : Y η_a),
      (J h₁₂).comp (L η_a ha η₁ h₁ ha₁ p ya) =
        (L η_a ha η₂ h₂ (ha₁.trans h₁₂) p ya).comp (J h₁₂))
    (hΦ_fderiv_y : ∀ {η_a η₁ η₂ : ℝ} (ha : η_a ∈ Icc η_min η_max) (h₁ : η₁ ∈ Icc η_min η_max)
      (_h₂ : η₂ ∈ Icc η_min η_max) (ha₁ : η_a ≤ η₁) (h₁₂ : η₁ ≤ η₂),
      (m : ℝ) * η₁ < η₂ → ∀ (p : P) (ya : Y η_a),
      (fderiv ℝ (fun q : P × Y η₁ ↦ J h₁₂ (Φ η₁ h₁ q.1 q.2)) (p, J ha₁ ya)).comp
        (ContinuousLinearMap.inr ℝ P (Y η₁)) = (J h₁₂).comp (L η_a ha η₁ h₁ ha₁ p ya))
    (hL_smooth : ∀ {η_a η₁ η₂ : ℝ} (ha : η_a ∈ Icc η_min η_max) (h₁ : η₁ ∈ Icc η_min η_max)
      (_h₂ : η₂ ∈ Icc η_min η_max) (ha₁ : η_a ≤ η₁) (h₁₂ : η₁ ≤ η₂),
      ((m - 1 : ℕ) : ℝ) * η_a + η₁ < η₂ →
      ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞)
        (fun q : P × Y η_a ↦ (J h₁₂).comp (L η_a ha η₁ h₁ ha₁ q.1 q.2)))
    {y_top : P → Y η_max}
    (hy_top : ∀ p : P, Φ η_max ⟨by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℝ)) ^ (3 * 2 ^ m) :=
        one_le_pow₀ (by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
      nlinarith, le_rfl⟩ p (y_top p) = y_top p) :
    ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) y_top := by
  set N : ℕ := 4 * 2 ^ (m - 1)
  have hN_pos : 0 < N := by positivity
  have hm1_ge1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by
    linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
  have hN_le_exp : N - 1 ≤ 3 * 2 ^ m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [N, Nat.add_sub_cancel, pow_succ]
    omega
  let η_r : Fin N → ℝ := fun i ↦ η_max / ((m + 1 : ℝ)) ^ (N - 1 - i.val)
  have hη_r_pos : ∀ i : Fin N, 0 < η_r i := fun i ↦
    div_pos hη_max (pow_pos hm1_pos _)
  have hη_r_mono : ∀ {i j : Fin N}, i ≤ j → η_r i ≤ η_r j := fun {i j} hij ↦ by
    dsimp only [η_r]
    have hexp_le : N - 1 - j.val ≤ N - 1 - i.val := Nat.sub_le_sub_left hij (N - 1)
    exact div_le_div_of_nonneg_left hη_max.le (pow_pos hm1_pos _)
      (pow_le_pow_right₀ hm1_ge1 hexp_le)
  have hη_r_gap : ∀ {i j : Fin N}, i < j → (m : ℝ) * η_r i < η_r j := fun {i j} hij ↦ by
    have hij1 : i.val + 1 ≤ j.val := hij
    have hi_lt : i.val < N - 1 := by omega
    have hsub_eq : N - 1 - i.val = (N - 1 - (i.val + 1)) + 1 := by omega
    have hnext : (m + 1 : ℝ) * η_r i = η_max / ((m + 1 : ℝ)) ^ (N - 1 - (i.val + 1)) := by
      dsimp only [η_r]
      rw [hsub_eq, pow_succ]
      field_simp [hm1_pos.ne']
    have hnext_le : η_max / ((m + 1 : ℝ)) ^ (N - 1 - (i.val + 1)) ≤ η_r j := by
      dsimp only [η_r]
      exact div_le_div_of_nonneg_left hη_max.le (pow_pos hm1_pos _)
        (pow_le_pow_right₀ hm1_ge1 (by omega))
    have hlt_m : (m : ℝ) * η_r i < (m + 1 : ℝ) * η_r i := by linarith [hη_r_pos i]
    exact hlt_m.trans_le (hnext.trans_le hnext_le)
  have hη_r_mem : ∀ i : Fin N, η_r i ∈ Icc η_min η_max := fun i ↦ by
    refine ⟨?_, ?_⟩
    · have h0_le : η_min ≤ η_r ⟨0, hN_pos⟩ := by
        dsimp only [η_r]
        rw [Nat.sub_zero, le_div_iff₀ (pow_pos hm1_pos _), mul_comm]
        have hpow_le : ((m + 1 : ℝ)) ^ (N - 1) ≤ ((m + 1 : ℝ)) ^ (3 * 2 ^ m) :=
          pow_le_pow_right₀ hm1_ge1 hN_le_exp
        exact (mul_le_mul_of_nonneg_right hpow_le hη_min).trans hη_scale
      exact h0_le.trans (hη_r_mono (Nat.zero_le i.val))
    · dsimp only [η_r]
      exact div_le_self hη_max.le (one_le_pow₀ hm1_ge1)
  have hL_gap : ∀ {a i j : Fin N}, a ≤ i → i < j →
      ((m - 1 : ℕ) : ℝ) * η_r a + η_r i < η_r j := fun {a i j} hai hij ↦ by
    have hm_sub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    have hle : ((m - 1 : ℕ) : ℝ) * η_r a + η_r i ≤ (m : ℝ) * η_r i := by
      have h1 : ((m - 1 : ℕ) : ℝ) * η_r a ≤ ((m - 1 : ℕ) : ℝ) * η_r i :=
        mul_le_mul_of_nonneg_left (hη_r_mono hai) (Nat.cast_nonneg _)
      calc ((m - 1 : ℕ) : ℝ) * η_r a + η_r i
          ≤ ((m - 1 : ℕ) : ℝ) * η_r i + 1 * η_r i := by linarith [h1]
        _ = (((m - 1 : ℕ) : ℝ) + 1) * η_r i := by ring
        _ = (m : ℝ) * η_r i := by rw [hm_sub]
    exact hle.trans_lt (hη_r_gap hij)
  let top : Fin N := ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩
  let y_rung_top : P → Y (η_r top) := fun p ↦
    (contractingWith_of_norm_sub_le hκ0 hκ1
      (hΦ_lip (η_r top) (hη_r_mem top) p)).fixedPoint (Φ (η_r top) (hη_r_mem top) p)
  have hrung_smooth : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) y_rung_top :=
    contDiff_rungFixedPoint hm (Y := fun i ↦ Y (η_r i))
      (J := fun {i j} hij ↦ J (hη_r_mono hij))
      (fun i ↦ hJ_refl (η_r i))
      (fun hij hjl ↦ hJ_comp (hη_r_mono hij) (hη_r_mono hjl))
      (Φ := fun i ↦ Φ (η_r i) (hη_r_mem i)) hκ0 hκ1
      (fun i ↦ hΦ_lip (η_r i) (hη_r_mem i))
      (fun hij ↦ hΦ_comm (hη_r_mem _) (hη_r_mem _) (hη_r_mono hij))
      (fun hij ↦ hΦ_smooth (hη_r_mem _) (hη_r_mem _) (hη_r_mono hij.le) (hη_r_gap hij))
      (L := fun {a j} haj ↦ L (η_r a) (hη_r_mem a) (η_r j) (hη_r_mem j) (hη_r_mono haj))
      (fun haj ↦ hL_norm (η_r _) (hη_r_mem _) (η_r _) (hη_r_mem _) (hη_r_mono haj))
      (fun hai hij ↦ hL_comm (hη_r_mem _) (hη_r_mem _) (hη_r_mem _)
        (hη_r_mono hai) (hη_r_mono hij))
      (fun hai hij ↦ hΦ_fderiv_y (hη_r_mem _) (hη_r_mem _) (hη_r_mem _)
        (hη_r_mono hai) (hη_r_mono hij.le) (hη_r_gap hij))
      (fun hai hij ↦ hL_smooth (hη_r_mem _) (hη_r_mem _) (hη_r_mem _)
        (hη_r_mono hai) (hη_r_mono hij.le) (hL_gap hai hij))
      (fun p ↦ (contractingWith_of_norm_sub_le hκ0 hκ1
        (hΦ_lip (η_r top) (hη_r_mem top) p)).fixedPoint_isFixedPt)
  have htop_le : η_r top ≤ η_max := (hη_r_mem top).2
  have hmax_mem : η_max ∈ Icc η_min η_max :=
    ⟨(hη_r_mem top).1.trans htop_le, le_rfl⟩
  have hy_top_eq : y_top = (J htop_le) ∘ y_rung_top := by
    ext1 p
    have hfix_cast : Φ η_max hmax_mem p (J htop_le (y_rung_top p)) =
        J htop_le (y_rung_top p) := by
      rw [← hΦ_comm (hη_r_mem top) hmax_mem htop_le p (y_rung_top p),
        (contractingWith_of_norm_sub_le hκ0 hκ1
          (hΦ_lip (η_r top) (hη_r_mem top) p)).fixedPoint_isFixedPt]
    have hc := contractingWith_of_norm_sub_le hκ0 hκ1 (hΦ_lip η_max hmax_mem p)
    exact (hc.fixedPoint_unique (hy_top p)).trans (hc.fixedPoint_unique hfix_cast).symm
  rw [hy_top_eq]
  exact (J htop_le).contDiff.comp hrung_smooth

end ScaleFixedPoint

/-! ### Part 2: `ExpWeightedMap` $C^m$ fixed-point corollary and `[Nontrivial]` witnesses -/

section ExpWeightedFixedPointAndWitnesses

private lemma expWeightedOp_lip
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : P × X → W} (hF_c1 : ContDiff ℝ 1 F)
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    {η : ℝ} (hη₀ : 0 ≤ η)
    (T_η : P →L[ℝ] ExpWeightedMap η X)
    (K_η : ExpWeightedMap η W →L[ℝ] ExpWeightedMap η X)
    {M_K : ℝ} (hK_norm : ‖K_η‖ ≤ M_K)
    (p : P) (γ₁ γ₂ : ExpWeightedMap η X) :
    ‖(T_η p + K_η (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₁))) -
        (T_η p + K_η (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₂)))‖ ≤
      (M_K * M₁) * ‖γ₁ - γ₂‖ := by
  have hsub : (T_η p + K_η (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₁))) -
      (T_η p + K_η (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₂))) =
      K_η (nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₁) -
        nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₂)) := by
    rw [map_sub]
    abel
  rw [hsub]
  have hslice_c1 : ContDiff ℝ 1 (fun x' : X ↦ F (p, x')) :=
    hF_c1.comp (contDiff_const.prodMk contDiff_id)
  have hDf_nn : ∀ x : X, ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ (Real.toNNReal M₁ : ℝ) := fun x ↦ by
    rw [Real.coe_toNNReal M₁ hM₁]
    exact hF_x p x
  have hlip_x := lipschitzWith_of_contDiff_one_norm_fderiv_le hslice_c1 hDf_nn
  have hnem_lip : ‖nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₁) -
      nemytskiiExpWeighted F hF_c1.continuous hF_growth hη₀ le_rfl (p, γ₂)‖ ≤
      M₁ * ‖γ₁ - γ₂‖ :=
    ExpWeightedMap.norm_le.2 fun t ↦ by
      rw [ExpWeightedMap.sub_apply, nemytskiiExpWeighted_apply, nemytskiiExpWeighted_apply]
      have hd := hlip_x.dist_le_mul (γ₁ t) (γ₂ t)
      rw [Real.coe_toNNReal M₁ hM₁, dist_eq_norm, dist_eq_norm, ← ExpWeightedMap.sub_apply] at hd
      calc Real.exp (-η * |t|) * ‖F (p, γ₁ t) - F (p, γ₂ t)‖
          ≤ Real.exp (-η * |t|) * (M₁ * ‖(γ₁ - γ₂) t‖) :=
            mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)
        _ = M₁ * (Real.exp (-η * |t|) * ‖(γ₁ - γ₂) t‖) := by ring
        _ ≤ M₁ * ‖γ₁ - γ₂‖ :=
            mul_le_mul_of_nonneg_left ((γ₁ - γ₂).exp_neg_mul_norm_apply_le t) hM₁
  have hMK0 : 0 ≤ M_K := (norm_nonneg K_η).trans hK_norm
  exact ((K_η.le_opNorm _).trans
    (mul_le_mul hK_norm hnem_lip (norm_nonneg _) hMK0)).trans_eq (by ring)

/-- Unique fixed-point trajectory `yStar η hη p ∈ ExpWeightedMap η X` of the nonlinear operator
`γ ↦ T_lin η hη p + K_lin η hη (nemytskiiExpWeighted F ... (p, γ))` for `η ∈ Set.Icc η_min η_max`.
-/
noncomputable def expWeightedScaleFixedPoint
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η_min η_max : ℝ} (hη_min : 0 ≤ η_min)
    (T_lin : ∀ η ∈ Icc η_min η_max, P →L[ℝ] ExpWeightedMap η X)
    (K_lin : ∀ η ∈ Icc η_min η_max, ExpWeightedMap η W →L[ℝ] ExpWeightedMap η X)
    {M_K M₁ : ℝ} (_hMK : 0 ≤ M_K) (_hM₁ : 0 ≤ M₁) (_hκ : M_K * M₁ < 1)
    (_hK_norm : ∀ η (hη : η ∈ Icc η_min η_max), ‖K_lin η hη‖ ≤ M_K)
    (F : P × X → W) (hF_c1 : ContDiff ℝ 1 F)
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    (_hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    (η : ℝ) (hη : η ∈ Icc η_min η_max) (p : P) : ExpWeightedMap η X :=
  @dite (ExpWeightedMap η X)
    (∃ γ : ExpWeightedMap η X,
      T_lin η hη p + K_lin η hη (nemytskiiExpWeighted F hF_c1.continuous hF_growth
        (hη_min.trans hη.1) le_rfl (p, γ)) = γ)
    (Classical.propDecidable _) (fun hex ↦ Classical.choose hex) (fun _ ↦ 0)

/-- Fixed-point equation satisfied by `Dynamics.expWeightedScaleFixedPoint`. -/
theorem expWeightedScaleFixedPoint_eq
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {η_min η_max : ℝ} (hη_min : 0 ≤ η_min)
    (T_lin : ∀ η ∈ Icc η_min η_max, P →L[ℝ] ExpWeightedMap η X)
    (K_lin : ∀ η ∈ Icc η_min η_max, ExpWeightedMap η W →L[ℝ] ExpWeightedMap η X)
    {M_K M₁ : ℝ} (hMK : 0 ≤ M_K) (hM₁ : 0 ≤ M₁) (hκ : M_K * M₁ < 1)
    (hK_norm : ∀ η (hη : η ∈ Icc η_min η_max), ‖K_lin η hη‖ ≤ M_K)
    (F : P × X → W) (hF_c1 : ContDiff ℝ 1 F)
    (hF_growth : ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ q : P × X, ‖F q‖ ≤ C₀ + C₁ * ‖q‖)
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁)
    (η : ℝ) (hη : η ∈ Icc η_min η_max) (p : P) :
    expWeightedScaleFixedPoint hη_min T_lin K_lin hMK hM₁ hκ hK_norm F hF_c1 hF_growth hF_x
        η hη p =
      T_lin η hη p + K_lin η hη
        (nemytskiiExpWeighted F hF_c1.continuous hF_growth (hη_min.trans hη.1) le_rfl
          (p, expWeightedScaleFixedPoint hη_min T_lin K_lin hMK hM₁ hκ hK_norm F hF_c1
            hF_growth hF_x η hη p)) := by
  have hc := contractingWith_of_norm_sub_le (mul_nonneg hMK hM₁) hκ
    (expWeightedOp_lip hF_c1 hF_growth hM₁ hF_x (hη_min.trans hη.1)
      (T_lin η hη) (K_lin η hη) (hK_norm η hη) p)
  have hex_wit : ∃ γ : ExpWeightedMap η X,
      T_lin η hη p + K_lin η hη (nemytskiiExpWeighted F hF_c1.continuous hF_growth
        (hη_min.trans hη.1) le_rfl (p, γ)) = γ :=
    ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt⟩
  dsimp only [expWeightedScaleFixedPoint]
  split_ifs with hex
  · exact (Classical.choose_spec hex).symm
  · exact False.elim (hex hex_wit)

/-- **$C^m$ smoothness of `ExpWeightedMap` scale contractions and time-`0` evaluation**: for any
contraction family `Φ η hη p γ = T_lin η hη p + K_lin η hη (nemytskiiExpWeighted F ... (p, γ))` on
`Set.Icc η_min η_max` (`1 ≤ m`, `0 ≤ η_min`, `0 < η_max`,
`((m + 1 : ℝ)) ^ (3 * 2 ^ m) * η_min ≤ η_max`) with `M_K * M₁ < 1` and bounded uniformly continuous
iterated derivatives of `F` of orders `1 ≤ k ≤ m`, both `p ↦ yStar η_max p` and
`p ↦ evalZeroCLM η_max X (yStar η_max p)` belong to `ContDiff ℝ m`. -/
theorem contDiff_expWeightedFixedPoint
    {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} (hm : 1 ≤ m)
    {η_min η_max : ℝ} (hη_min : 0 ≤ η_min) (hη_max : 0 < η_max)
    (hη_scale : ((m + 1 : ℝ)) ^ (3 * 2 ^ m) * η_min ≤ η_max)
    {T_lin : ∀ η ∈ Icc η_min η_max, P →L[ℝ] ExpWeightedMap η X}
    (hT_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc η_min η_max) (h₂ : η₂ ∈ Icc η_min η_max)
      (h₁₂ : η₁ ≤ η₂) (p : P), ExpWeightedMap.castLE h₁₂ (T_lin η₁ h₁ p) = T_lin η₂ h₂ p)
    {K_lin : ∀ η ∈ Icc η_min η_max, ExpWeightedMap η W →L[ℝ] ExpWeightedMap η X}
    (hK_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc η_min η_max) (h₂ : η₂ ∈ Icc η_min η_max)
      (h₁₂ : η₁ ≤ η₂) (w : ExpWeightedMap η₁ W),
      ExpWeightedMap.castLE h₁₂ (K_lin η₁ h₁ w) = K_lin η₂ h₂ (ExpWeightedMap.castLE h₁₂ w))
    {M_K M₁ : ℝ} (hMK : 0 ≤ M_K) (hM₁ : 0 ≤ M₁) (hκ : M_K * M₁ < 1)
    (hK_norm : ∀ η (hη : η ∈ Icc η_min η_max), ‖K_lin η hη‖ ≤ M_K)
    {F : P × X → W} (hF : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) F)
    (hbdd_uc : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∃ M ≥ 0, ∀ q : P × X, ‖iteratedFDeriv ℝ k F q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k F))
    (hF_x : ∀ (p : P) (x : X), ‖fderiv ℝ (fun x' ↦ F (p, x')) x‖ ≤ M₁) :
    let hF_c1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hm)
    let hgrowth := exists_linearGrowth_of_contDiff_one_bdd hF_c1 (hbdd_uc 1 le_rfl hm).1
    let hmax_mem : η_max ∈ Icc η_min η_max := ⟨by
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℝ)) ^ (3 * 2 ^ m) :=
        one_le_pow₀ (by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm])
      nlinarith, le_rfl⟩
    let yStar_max : P → ExpWeightedMap η_max X :=
      expWeightedScaleFixedPoint hη_min T_lin K_lin hMK hM₁ hκ hK_norm F hF_c1 hgrowth hF_x
        η_max hmax_mem
    ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) yStar_max ∧
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun p ↦ ExpWeightedMap.evalZeroCLM η_max X (yStar_max p)) := by
  intro hF_c1 hgrowth hmax_mem yStar_max
  let Φ : ∀ η ∈ Icc η_min η_max, P → ExpWeightedMap η X → ExpWeightedMap η X :=
    fun η hη p γ ↦ T_lin η hη p +
      K_lin η hη (nemytskiiExpWeighted F hF_c1.continuous hgrowth (hη_min.trans hη.1) le_rfl (p, γ))
  let L : ∀ η_a ∈ Icc η_min η_max, ∀ η ∈ Icc η_min η_max, η_a ≤ η →
      P → ExpWeightedMap η_a X → (ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X) :=
    fun η_a _ η hη _ p γ_a ↦
      (K_lin η hη).comp (expWeightedMultCLM F hF_c1 hM₁ hF_x p γ_a η)
  have hΦ_comm : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc η_min η_max) (h₂ : η₂ ∈ Icc η_min η_max)
      (h₁₂ : η₁ ≤ η₂) (p : P) (γ : ExpWeightedMap η₁ X),
      ExpWeightedMap.castLE h₁₂ (Φ η₁ h₁ p γ) = Φ η₂ h₂ p (ExpWeightedMap.castLE h₁₂ γ) :=
    fun {η₁ η₂} h₁ h₂ h₁₂ p γ ↦ by
      dsimp only [Φ]
      rw [map_add, hT_comm h₁ h₂ h₁₂ p, hK_comm h₁ h₂ h₁₂]
      congr 2
  have hΦ_smooth : ∀ {η₁ η₂ : ℝ} (h₁ : η₁ ∈ Icc η_min η_max) (h₂ : η₂ ∈ Icc η_min η_max)
      (h₁₂ : η₁ ≤ η₂), (m : ℝ) * η₁ < η₂ →
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun q : P × ExpWeightedMap η₁ X ↦ ExpWeightedMap.castLE h₁₂ (Φ η₁ h₁ q.1 q.2)) :=
    fun {η₁ η₂} h₁ h₂ h₁₂ hgap ↦ by
      have heq : (fun q : P × ExpWeightedMap η₁ X ↦ ExpWeightedMap.castLE h₁₂ (Φ η₁ h₁ q.1 q.2)) =
          fun q : P × ExpWeightedMap η₁ X ↦
            T_lin η₂ h₂ q.1 +
              K_lin η₂ h₂ (nemytskiiExpWeighted F hF.continuous hgrowth
                (hη_min.trans h₁.1) h₁₂ q) := by
        ext1 q
        dsimp only [Φ]
        rw [map_add, hT_comm h₁ h₂ h₁₂ q.1, hK_comm h₁ h₂ h₁₂]
        congr 2
      rw [heq]
      have hnem := contDiff_expWeightedSuperposition_of_pos hm hF hbdd_uc hgrowth
        (hη_min.trans h₁.1) h₁₂ hgap
      exact ((T_lin η₂ h₂).contDiff.comp contDiff_fst).add ((K_lin η₂ h₂).contDiff.comp hnem)
  have hL_norm : ∀ η_a (ha : η_a ∈ Icc η_min η_max) η (hη : η ∈ Icc η_min η_max) (haj : η_a ≤ η)
      (p : P) (γ_a : ExpWeightedMap η_a X), ‖L η_a ha η hη haj p γ_a‖ ≤ M_K * M₁ :=
    fun η_a ha η hη haj p γ_a ↦
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hK_norm η hη) (norm_expWeightedMultCLM_le F hF_c1 hM₁ hF_x p γ_a η)
          (norm_nonneg _) hMK)
  have hL_comm : ∀ {η_a η₁ η₂ : ℝ} (ha : η_a ∈ Icc η_min η_max) (h₁ : η₁ ∈ Icc η_min η_max)
      (h₂ : η₂ ∈ Icc η_min η_max) (ha₁ : η_a ≤ η₁) (h₁₂ : η₁ ≤ η₂)
      (p : P) (γ_a : ExpWeightedMap η_a X),
      (ExpWeightedMap.castLE h₁₂).comp (L η_a ha η₁ h₁ ha₁ p γ_a) =
        (L η_a ha η₂ h₂ (ha₁.trans h₁₂) p γ_a).comp (ExpWeightedMap.castLE h₁₂) :=
    fun {η_a η₁ η₂} ha h₁ h₂ ha₁ h₁₂ p γ_a ↦ by
      ext w
      dsimp only [L]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hK_comm h₁ h₂ h₁₂]
      congr 1
  have hΦ_fderiv_y : ∀ {η_a η₁ η₂ : ℝ} (ha : η_a ∈ Icc η_min η_max) (h₁ : η₁ ∈ Icc η_min η_max)
      (h₂ : η₂ ∈ Icc η_min η_max) (ha₁ : η_a ≤ η₁) (h₁₂ : η₁ ≤ η₂),
      (m : ℝ) * η₁ < η₂ → ∀ (p : P) (γ_a : ExpWeightedMap η_a X),
      (fderiv ℝ (fun q : P × ExpWeightedMap η₁ X ↦ ExpWeightedMap.castLE h₁₂ (Φ η₁ h₁ q.1 q.2))
        (p, ExpWeightedMap.castLE ha₁ γ_a)).comp
        (ContinuousLinearMap.inr ℝ P (ExpWeightedMap η₁ X)) =
        (ExpWeightedMap.castLE h₁₂).comp (L η_a ha η₁ h₁ ha₁ p γ_a) :=
    fun {η_a η₁ η₂} ha h₁ h₂ ha₁ h₁₂ hgap p γ_a ↦ by
      have hη₁_lt : η₁ < η₂ := by
        nlinarith [hη_min.trans h₁.1, show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
      obtain ⟨D_nem, hD_nem, _, hD_inr⟩ := hasFDerivAt_expWeightedSuperposition hF_c1
        (hbdd_uc 1 le_rfl hm) hgrowth hM₁ hF_x (hη_min.trans h₁.1) hη₁_lt
        (p, ExpWeightedMap.castLE ha₁ γ_a)
      have hslice_eq : (fun γ : ExpWeightedMap η₁ X ↦ ExpWeightedMap.castLE h₁₂ (Φ η₁ h₁ p γ)) =
          fun γ : ExpWeightedMap η₁ X ↦
            T_lin η₂ h₂ p +
              K_lin η₂ h₂ (nemytskiiExpWeighted F hF_c1.continuous hgrowth
                (hη_min.trans h₁.1) hη₁_lt.le (p, γ)) := by
        ext1 γ
        dsimp only [Φ]
        rw [map_add, hT_comm h₁ h₂ h₁₂ p, hK_comm h₁ h₂ h₁₂]
        congr 2
      have hdiff_q := (hΦ_smooth h₁ h₂ h₁₂ hgap).differentiable (by positivity)
        (p, ExpWeightedMap.castLE ha₁ γ_a)
      have h1 : HasFDerivAt
          (fun γ : ExpWeightedMap η₁ X ↦ ExpWeightedMap.castLE h₁₂ (Φ η₁ h₁ p γ))
          ((fderiv ℝ
            (fun q : P × ExpWeightedMap η₁ X ↦ ExpWeightedMap.castLE h₁₂ (Φ η₁ h₁ q.1 q.2))
            (p, ExpWeightedMap.castLE ha₁ γ_a)).comp
            (ContinuousLinearMap.inr ℝ P (ExpWeightedMap η₁ X)))
          (ExpWeightedMap.castLE ha₁ γ_a) :=
        hdiff_q.hasFDerivAt.comp (ExpWeightedMap.castLE ha₁ γ_a)
          (hasFDerivAt_prodMk_right p (ExpWeightedMap.castLE ha₁ γ_a))
      have h2 : HasFDerivAt
          (fun γ : ExpWeightedMap η₁ X ↦
            T_lin η₂ h₂ p +
              K_lin η₂ h₂ (nemytskiiExpWeighted F hF_c1.continuous hgrowth
                (hη_min.trans h₁.1) hη₁_lt.le (p, γ)))
          ((K_lin η₂ h₂).comp (D_nem.comp (ContinuousLinearMap.inr ℝ P (ExpWeightedMap η₁ X))))
          (ExpWeightedMap.castLE ha₁ γ_a) := by
        have hinner := hD_nem.comp (ExpWeightedMap.castLE ha₁ γ_a)
          (hasFDerivAt_prodMk_right p (ExpWeightedMap.castLE ha₁ γ_a))
        have hk := (K_lin η₂ h₂).hasFDerivAt.comp (ExpWeightedMap.castLE ha₁ γ_a) hinner
        simpa using hk.const_add (T_lin η₂ h₂ p)
      rw [hslice_eq] at h1
      rw [h1.unique h2, hD_inr]
      ext w
      dsimp only [L]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hK_comm h₁ h₂ h₁₂]
      congr 1
  have hL_smooth : ∀ {η_a η₁ η₂ : ℝ} (ha : η_a ∈ Icc η_min η_max) (h₁ : η₁ ∈ Icc η_min η_max)
      (h₂ : η₂ ∈ Icc η_min η_max) (ha₁ : η_a ≤ η₁) (h₁₂ : η₁ ≤ η₂),
      ((m - 1 : ℕ) : ℝ) * η_a + η₁ < η₂ →
      ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞)
        (fun q : P × ExpWeightedMap η_a X ↦
          (ExpWeightedMap.castLE h₁₂).comp (L η_a ha η₁ h₁ ha₁ q.1 q.2)) :=
    fun {η_a η₁ η₂} ha h₁ h₂ ha₁ h₁₂ hgap ↦ by
      have hmult := contDiff_expWeightedMultCLM hm hF hbdd_uc hM₁ hF_x
        (hη_min.trans ha.1) h₁₂ hgap
      let postK : (ExpWeightedMap η₁ X →L[ℝ] ExpWeightedMap η₂ W) →L[ℝ]
          (ExpWeightedMap η₁ X →L[ℝ] ExpWeightedMap η₂ X) :=
        ContinuousLinearMap.compL ℝ (ExpWeightedMap η₁ X) (ExpWeightedMap η₂ W)
          (ExpWeightedMap η₂ X) (K_lin η₂ h₂)
      have heq : (fun q : P × ExpWeightedMap η_a X ↦
          (ExpWeightedMap.castLE h₁₂).comp (L η_a ha η₁ h₁ ha₁ q.1 q.2)) =
          postK ∘ fun q : P × ExpWeightedMap η_a X ↦
            (ExpWeightedMap.castLE h₁₂).comp
              (expWeightedMultCLM F hF_c1 hM₁ hF_x q.1 q.2 η₁) := by
        ext q w
        dsimp only [L, postK]
        simp only [Function.comp_apply, ContinuousLinearMap.compL_apply,
          ContinuousLinearMap.comp_apply]
        rw [hK_comm h₁ h₂ h₁₂]
      rw [heq]
      exact postK.contDiff.comp hmult
  have hy_smooth : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) yStar_max :=
    contDiff_scaleFixedPoint hm hη_min hη_max hη_scale
      (J := fun {η₁ η₂} h₁₂ ↦ ExpWeightedMap.castLE h₁₂)
      ExpWeightedMap.castLE_refl
      (fun _ _ ↦ by
        ext γ t
        rfl)
      (Φ := Φ) (mul_nonneg hMK hM₁) hκ
      (fun η hη p γ₁ γ₂ ↦ expWeightedOp_lip hF_c1 hgrowth hM₁ hF_x (hη_min.trans hη.1)
        (T_lin η hη) (K_lin η hη) (hK_norm η hη) p γ₁ γ₂)
      hΦ_comm hΦ_smooth (L := L) hL_norm hL_comm hΦ_fderiv_y hL_smooth
      (fun p ↦ (expWeightedScaleFixedPoint_eq hη_min T_lin K_lin hMK hM₁ hκ hK_norm
        F hF_c1 hgrowth hF_x η_max hmax_mem p).symm)
  exact ⟨hy_smooth, (ExpWeightedMap.evalZeroCLM η_max X).contDiff.comp hy_smooth⟩

/-- **Positive `[Nontrivial]` witness**: on any nontrivial real Banach space `X`, for every
`1 ≤ m` and `0 < η_max`, there exists a $C^m$ fixed-point map `yStar : X → ExpWeightedMap η_max X`
constructed via `Dynamics.contDiff_expWeightedFixedPoint` whose time-`0` evaluation map is
`ContDiff ℝ m` and non-vanishing on `X`. -/
theorem exists_nontrivial_contDiff_expWeightedFixedPoint_witness
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    {m : ℕ} (hm : 1 ≤ m) {η_max : ℝ} (hη_max : 0 < η_max) :
    ∃ yStar : X → ExpWeightedMap η_max X,
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) yStar ∧
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) (fun p ↦ ExpWeightedMap.evalZeroCLM η_max X (yStar p)) ∧
      (∀ (p : X) (t : ℝ), yStar p t = p + (1 / 4 : ℝ) • yStar p t) ∧
      ∃ p : X, ExpWeightedMap.evalZeroCLM η_max X (yStar p) ≠ 0 := by
  let constCLM : ∀ η : ℝ, 0 ≤ η → X →L[ℝ] ExpWeightedMap η X := fun η hη ↦
    let hpt : ∀ (p : X) (t : ℝ), Real.exp (-η * |t|) * ‖p‖ ≤ ‖p‖ := fun p t ↦ by
      have hexp1 : Real.exp (-η * |t|) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
      calc Real.exp (-η * |t|) * ‖p‖ ≤ 1 * ‖p‖ :=
            mul_le_mul_of_nonneg_right hexp1 (norm_nonneg p)
        _ = ‖p‖ := one_mul _
    LinearMap.mkContinuous
      { toFun := fun p ↦ ExpWeightedMap.mkOfBound (fun _ ↦ p) continuous_const ‖p‖ (hpt p)
        map_add' := fun _ _ ↦ by
          ext t
          rfl
        map_smul' := fun _ _ ↦ by
          ext t
          rfl }
      1 (fun p ↦ by
        rw [one_mul]
        exact ExpWeightedMap.norm_mkOfBound_le _ _ _ (hpt p))
  let T_lin : ∀ η ∈ Icc (0 : ℝ) η_max, X →L[ℝ] ExpWeightedMap η X := fun η hη ↦ constCLM η hη.1
  let K_lin : ∀ η ∈ Icc (0 : ℝ) η_max, ExpWeightedMap η X →L[ℝ] ExpWeightedMap η X :=
    fun η _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ExpWeightedMap η X)
  let F_lin : (X × X) →L[ℝ] X := (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ X X
  have hK_norm : ∀ η (hη : η ∈ Icc (0 : ℝ) η_max), ‖K_lin η hη‖ ≤ (1 / 2 : ℝ) := fun η _ ↦ by
    dsimp only [K_lin]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)).trans_eq
      (mul_one _)
  have hbdd_uc : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      (∃ M ≥ 0, ∀ q : X × X, ‖iteratedFDeriv ℝ k (⇑F_lin) q‖ ≤ M) ∧
        UniformContinuous (iteratedFDeriv ℝ k (⇑F_lin)) := by
    intro k hk _
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hf_const : fderiv ℝ (⇑F_lin) = fun _ : X × X ↦ F_lin :=
      funext fun _ ↦ F_lin.fderiv
    have hconst_j : ∀ q : X × X,
        iteratedFDeriv ℝ j (fun _ : X × X ↦ F_lin) q =
          iteratedFDeriv ℝ j (fun _ : X × X ↦ F_lin) 0 := by
      cases j with
      | zero =>
          intro q
          exact (continuousMultilinearCurryFin0 ℝ (X × X) ((X × X) →L[ℝ] X)).injective (by simp)
      | succ r =>
          intro q
          have hf0 : fderiv ℝ (fun _ : X × X ↦ F_lin) =
              fun _ : X × X ↦ (0 : (X × X) →L[ℝ] ((X × X) →L[ℝ] X)) :=
            funext fun _ ↦ fderiv_const_apply F_lin
          rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, hf0]
          simp
    have hk_const : iteratedFDeriv ℝ (j + 1) (⇑F_lin) =
        fun _ ↦ iteratedFDeriv ℝ (j + 1) (⇑F_lin) 0 := by
      ext1 q
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, hf_const]
      simp only [Function.comp_apply, hconst_j q]
    rw [hk_const]
    exact ⟨⟨‖iteratedFDeriv ℝ (j + 1) (⇑F_lin) 0‖, norm_nonneg _, fun _ ↦ le_rfl⟩,
      uniformContinuous_const⟩
  have hF_x : ∀ (p : X) (x : X), ‖fderiv ℝ (fun x' ↦ F_lin (p, x')) x‖ ≤ (1 / 2 : ℝ) :=
    fun p x ↦ by
      have hslice : HasFDerivAt (fun x' : X ↦ F_lin (p, x'))
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ X) x := by
        have hfun : (fun x' : X ↦ F_lin (p, x')) = (1 / 2 : ℝ) • (id : X → X) := by
          ext1 x'
          simp [F_lin]
        rw [hfun]
        exact (hasFDerivAt_id x).const_smul (1 / 2 : ℝ)
      rw [hslice.fderiv, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)).trans_eq
        (mul_one _)
  have hmain := contDiff_expWeightedFixedPoint (P := X) (X := X) (W := X) hm
    (η_min := 0) (η_max := η_max) le_rfl hη_max (by simp [hη_max.le])
    (T_lin := T_lin) (fun _ _ _ _ ↦ ExpWeightedMap.ext fun _ ↦ rfl)
    (K_lin := K_lin) (fun _ _ _ _ ↦ ExpWeightedMap.ext fun _ ↦ by simp [K_lin])
    (M_K := 1 / 2) (M₁ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hK_norm
    (F := ⇑F_lin) F_lin.contDiff hbdd_uc hF_x
  set hF_c1 : ContDiff ℝ 1 (⇑F_lin) := F_lin.contDiff
  set hgrowth := exists_linearGrowth_of_contDiff_one_bdd hF_c1 (hbdd_uc 1 le_rfl hm).1
  have hmax_mem : η_max ∈ Icc (0 : ℝ) η_max := ⟨hη_max.le, le_rfl⟩
  set yStar := expWeightedScaleFixedPoint (le_rfl : (0 : ℝ) ≤ 0) T_lin K_lin
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) * (1 / 2) < 1) hK_norm (⇑F_lin) hF_c1 hgrowth hF_x η_max hmax_mem
  have hfix_pt : ∀ (p : X) (t : ℝ), yStar p t = p + (1 / 4 : ℝ) • yStar p t := fun p t ↦ by
    have heq := congrArg (fun γ : ExpWeightedMap η_max X ↦ γ t)
      (expWeightedScaleFixedPoint_eq (le_rfl : (0 : ℝ) ≤ 0) T_lin K_lin
        (by norm_num) (by norm_num) (by norm_num) hK_norm (⇑F_lin) hF_c1 hgrowth hF_x
        η_max hmax_mem p)
    have hT_pt : T_lin η_max hmax_mem p t = p := rfl
    have hK_pt : K_lin η_max hmax_mem (nemytskiiExpWeighted (⇑F_lin) hF_c1.continuous hgrowth
        ((le_rfl : (0 : ℝ) ≤ 0).trans hmax_mem.1) le_rfl (p, yStar p)) t =
        (1 / 2 : ℝ) • ((1 / 2 : ℝ) • yStar p t) := rfl
    refine heq.trans ?_
    rw [ExpWeightedMap.add_apply, hT_pt, hK_pt, smul_smul]
    norm_num
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  refine ⟨yStar, hmain.1, hmain.2, hfix_pt, v₀, ?_⟩
  intro h0
  rw [ExpWeightedMap.evalZeroCLM_apply] at h0
  have hv_eq := hfix_pt v₀ 0
  rw [h0, smul_zero, add_zero] at hv_eq
  exact hv₀ hv_eq.symm

/-- **Hypothesis-sharpness `[Nontrivial]` witness (necessity of strict contraction `κ < 1`)**:
on any nontrivial real normed space `X` and for any `0 ≤ η`, relaxing `M_K * M₁ < 1` to `1` allows
a scale-compatible $C^\infty$ affine operator `Φ : X → ExpWeightedMap η X → ExpWeightedMap η X`
satisfying `‖Φ p γ₁ - Φ p γ₂‖ ≤ 1 * ‖γ₁ - γ₂‖` that admits no fixed point at some `p : X`. -/
theorem not_exists_fixedPoint_when_contraction_one_of_nontrivial
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {η : ℝ} (hη : 0 ≤ η) :
    ∃ Φ : X → ExpWeightedMap η X → ExpWeightedMap η X,
      ContDiff ℝ ⊤ (fun q : X × ExpWeightedMap η X ↦ Φ q.1 q.2) ∧
      (∀ (p : X) (γ₁ γ₂ : ExpWeightedMap η X), ‖Φ p γ₁ - Φ p γ₂‖ ≤ 1 * ‖γ₁ - γ₂‖) ∧
      ∃ p : X, ¬ ∃ γ : ExpWeightedMap η X, Φ p γ = γ := by
  let hpt : ∀ (p : X) (t : ℝ), Real.exp (-η * |t|) * ‖p‖ ≤ ‖p‖ := fun p t ↦ by
    have hexp1 : Real.exp (-η * |t|) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg t])
    calc Real.exp (-η * |t|) * ‖p‖ ≤ 1 * ‖p‖ :=
          mul_le_mul_of_nonneg_right hexp1 (norm_nonneg p)
      _ = ‖p‖ := one_mul _
  let constCLM : X →L[ℝ] ExpWeightedMap η X :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ ExpWeightedMap.mkOfBound (fun _ ↦ p) continuous_const ‖p‖ (hpt p)
        map_add' := fun _ _ ↦ by
          ext t
          rfl
        map_smul' := fun _ _ ↦ by
          ext t
          rfl }
      1 (fun p ↦ by
        rw [one_mul]
        exact ExpWeightedMap.norm_mkOfBound_le _ _ _ (hpt p))
  let Φ : X → ExpWeightedMap η X → ExpWeightedMap η X := fun p γ ↦ constCLM p + γ
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : X)
  refine ⟨Φ, (constCLM.contDiff.comp contDiff_fst).add contDiff_snd, fun p γ₁ γ₂ ↦ ?_, v₀, ?_⟩
  · have hsub : Φ p γ₁ - Φ p γ₂ = γ₁ - γ₂ := by
      dsimp only [Φ]
      abel
    rw [hsub, one_mul]
  · rintro ⟨γ, hγ⟩
    have h0 := congrArg (fun w : ExpWeightedMap η X ↦ w 0) hγ
    simp only [Φ, ExpWeightedMap.add_apply, constCLM, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ExpWeightedMap.mkOfBound_apply] at h0
    have hv0 : v₀ = 0 := by
      have hsub := congrArg (· - γ 0) h0
      simpa using hsub
    exact hv₀ hv0

end ExpWeightedFixedPointAndWitnesses

end Dynamics
