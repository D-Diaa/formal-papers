module

public import PaperLib.Optimization.Control.GeodesicEnergyVariation
public import PaperLib.Optimization.Control.MatrixGeodesicEnergy
public import PaperLib.Optimization.Control.PathIntegralFeedback

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Differential L2-Gain Synthesis and Cascade Composition

Robust virtual control contraction metric (RVCCM) differential $L_2$-gain attenuation theorems via
$3 \times 3$ block LMIs, zero-disturbance quadratic tracking-cost bounds, series and sharp
triangle-inequality cascade $L_2$-gain composition rules (`HasL2GainBoundAt.comp`,
`HasL2GainBoundAt.add_pos`), and non-vacuity / sharpness witnesses under standard Lean axioms.

## Main declarations

- **RVCCM differential $L_2$-gain theorems**:
  `Dynamics.rvccm_l2_gain_of_blockLMI`, `Dynamics.rvccm_zero_disturbance_tracking_cost`,
  `Dynamics.rvccm_l2_gain_of_blockLMI_const_metric`.
- **Cascade and triangle-inequality $L_2$-gain composition**:
  `Dynamics.HasL2GainBoundAt.comp`, `Dynamics.HasL2GainBoundAt.add_pos`,
  `Dynamics.HasL2GainBoundAt.add_pos_of_continuousOn`.
- **Nonlinear trajectory and gain-sharpness witnesses**:
  `Dynamics.rvccm_cubic_bernoulli_witness`, `Dynamics.hasL2GainBoundAt_add_pos_sharp`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Matrix MatrixOrder Topology

namespace Dynamics

private lemma continuousOn_finsetSum {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E} {T : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) T) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a r ha ih =>
    exact ((hf a (Finset.mem_insert_self a r)).add (ih fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi))).congr fun x _ ↦ by simp [Finset.sum_insert ha]

private lemma dotProduct_mulVec_ofLp_eq_sum {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ (M *ᵥ w.ofLp) = ∑ i : Fin n, ∑ j : Fin n, M i j * v i * w j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_ofLp_self_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq (v.ofLp i)).symm

private lemma intervalIntegrable_Icc {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable_of_Icc (μ := volume) hab

private lemma ftc_subinterval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {c : ℝ → E} (hc : ContDiffOn ℝ 1 c (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ s in a..b, derivWithin c (Icc 0 1) s = c b - c a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hc.continuousOn.mono (Icc_subset_Icc ha hb))
    (fun s hs ↦ ((hc.differentiableOn one_ne_zero s
      ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt ha hs.1) (lt_of_lt_of_le hs.2 hb)))
    (intervalIntegrable_Icc hab
      ((hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).mono
        (Icc_subset_Icc ha hb)))

private lemma continuousOn_quad_form {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {S : Set ℝ}
    (hM : ∀ i j, ContinuousOn (fun s ↦ M s i j) S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ (v s).ofLp ⬝ᵥ (M s *ᵥ (v s).ofLp)) S :=
  (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((hM i j).mul ((EuclideanSpace.proj i).continuous.comp_continuousOn hv)).mul
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hv)).congr
    fun _ _ ↦ dotProduct_mulVec_ofLp_eq_sum _ _ _

private lemma clampedIcc_continuous {a b : ℝ} (hab : a ≤ b) {E : Type*}
    [TopologicalSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    Continuous (fun u : ℝ ↦ f (max a (min b u))) :=
  hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc {a b : ℝ} (hab : a ≤ b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ContDiffOn ℝ 1 (fun s ↦ ∫ τ in a..s, f τ) (Icc a b) ∧
      ∀ s ∈ Icc a b, HasDerivWithinAt (fun u ↦ ∫ τ in a..u, f τ) (f s) (Icc a b) s := by
  let f_ext := fun u ↦ f (max a (min b u)); have hf_ext := clampedIcc_continuous hab hf
  have hF_deriv := fun u ↦ (hf_ext.integral_hasStrictDerivAt a u).hasDerivAt
  have hF_c1 := contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hF_deriv u).differentiableAt,
    by simpa only [funext fun u ↦ (hF_deriv u).deriv] using hf_ext⟩
  have heq_f : EqOn f_ext f (Icc a b) := fun u hu ↦ by
    dsimp only [f_ext]; rw [min_eq_right hu.2, max_eq_right hu.1]
  have heq_F : EqOn (fun r ↦ ∫ τ in a..r, f_ext τ) (fun r ↦ ∫ τ in a..r, f τ) (Icc a b) :=
    fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hr.1] at hτ; exact heq_f ⟨hτ.1, hτ.2.trans hr.2⟩
  refine ⟨hF_c1.contDiffOn.congr heq_F.symm, fun s hs ↦ ?_⟩
  rw [← heq_f hs]; exact (hF_deriv s).hasDerivWithinAt.congr heq_F.symm (heq_F hs).symm

private lemma norm_integral_sq_le_integral_norm_sq {k : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin k)} (hf : ContinuousOn f (Icc 0 1)) :
    ‖∫ s in (0 : ℝ)..1, f s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..1, ‖f s‖ ^ 2 := by
  have hn := intervalIntegrable_Icc zero_le_one hf.norm
  have hn2 := intervalIntegrable_Icc zero_le_one (hf.norm.pow 2)
  set I := ∫ s in (0 : ℝ)..1, ‖f s‖ with hI_def
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    ((hn.const_mul (2 * I)).sub (intervalIntegrable_const (c := I ^ 2))) hn2
    fun s _ ↦ by change 2 * I * ‖f s‖ - I ^ 2 ≤ ‖f s‖ ^ 2; nlinarith [sq_nonneg (‖f s‖ - I)]
  rw [intervalIntegral.integral_sub (hn.const_mul (2 * I)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← hI_def] at hmono
  simp only [sub_zero, one_smul] at hmono
  change 2 * I * I - I ^ 2 ≤ ∫ s in (0 : ℝ)..1, ‖f s‖ ^ 2 at hmono
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (intervalIntegral.norm_integral_le_integral_norm zero_le_one) 2).trans (by nlinarith)

private lemma contDiffOn_matrix_inv_entry_det_ne_zero {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ∞ω} {g : E → Matrix (Fin n) (Fin n) ℝ}
    (hg : ∀ i j, ContDiff ℝ m (fun x ↦ g x i j)) :
    IsOpen {x : E | (g x).det ≠ 0} ∧
      ∀ i j, ContDiffOn ℝ m (fun x ↦ (g x)⁻¹ i j) {x : E | (g x).det ≠ 0} := by
  have hdet := ContDiff.matrix_det hg
  refine ⟨isOpen_ne.preimage hdet.continuous, fun i j ↦ ?_⟩
  have hadj : ContDiff ℝ m (fun x ↦ (g x).adjugate i j) := by
    simpa [Matrix.adjugate_apply] using ContDiff.matrix_det fun k l ↦ by
      by_cases hk : k = j
      · subst hk; simpa [Matrix.updateRow_self] using contDiff_const
      · simpa [Matrix.updateRow_ne hk] using hg k l
  rw [show (fun x ↦ (g x)⁻¹ i j) = fun x ↦ ((g x).det)⁻¹ * (g x).adjugate i j from
    funext fun x ↦ by simp [Matrix.inv_def]]
  exact (hdet.contDiffOn.inv fun _ hx ↦ hx).mul hadj.contDiffOn

private lemma rvccm_chain_rule_aux {k n m p : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin k)}
    (hG_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ G x.1 x.2.1 x.2.2))
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ν : ℝ → EuclideanSpace ℝ (Fin m)}
    {δ : ℝ → EuclideanSpace ℝ (Fin p)}
    {dγ : EuclideanSpace ℝ (Fin n)} {dν : EuclideanSpace ℝ (Fin m)} {dδ : EuclideanSpace ℝ (Fin p)}
    {s : ℝ} (hγ : HasDerivWithinAt γ dγ (Icc 0 1) s) (hν : HasDerivWithinAt ν dν (Icc 0 1) s)
    (hδ : HasDerivWithinAt δ dδ (Icc 0 1) s) :
    HasDerivWithinAt (fun τ ↦ G (γ τ) (ν τ) (δ τ))
      (WithLp.toLp 2
        (coordJacobian (fun x ↦ G x (ν s) (δ s)) (γ s) *ᵥ dγ.ofLp +
          coordJacobian (fun u ↦ G (γ s) u (δ s)) (ν s) *ᵥ dν.ofLp +
          coordJacobian (fun w ↦ G (γ s) (ν s) w) (δ s) *ᵥ dδ.ofLp)) (Icc 0 1) s := by
  let X := EuclideanSpace ℝ (Fin n); let U := EuclideanSpace ℝ (Fin m)
  let D := EuclideanSpace ℝ (Fin p); let Z := EuclideanSpace ℝ (Fin k)
  let Gp : X × U × D → Z := fun x ↦ G x.1 x.2.1 x.2.2
  have hfd : HasFDerivAt Gp (fderiv ℝ Gp (γ s, ν s, δ s)) (γ s, ν s, δ s) :=
    (hG_c1.differentiable one_ne_zero (γ s, ν s, δ s)).hasFDerivAt
  let in1 : X →L[ℝ] X × U × D := ContinuousLinearMap.inl ℝ X (U × D)
  let in2 : U →L[ℝ] X × U × D := (ContinuousLinearMap.inr ℝ X (U × D)).comp
    (ContinuousLinearMap.inl ℝ U D)
  let in3 : D →L[ℝ] X × U × D := (ContinuousLinearMap.inr ℝ X (U × D)).comp
    (ContinuousLinearMap.inr ℝ U D)
  have h1 : fderiv ℝ (fun x ↦ G x (ν s) (δ s)) (γ s) = (fderiv ℝ Gp (γ s, ν s, δ s)).comp in1 :=
    (HasFDerivAt.comp (f := fun x ↦ (x, ν s, δ s)) (γ s) hfd
      ((hasFDerivAt_id (γ s)).prodMk
        ((hasFDerivAt_const (ν s) (γ s)).prodMk (hasFDerivAt_const (δ s) (γ s))))).fderiv
  have h2 : fderiv ℝ (fun u ↦ G (γ s) u (δ s)) (ν s) = (fderiv ℝ Gp (γ s, ν s, δ s)).comp in2 :=
    (HasFDerivAt.comp (f := fun u ↦ (γ s, u, δ s)) (ν s) hfd
      ((hasFDerivAt_const (γ s) (ν s)).prodMk
        ((hasFDerivAt_id (ν s)).prodMk (hasFDerivAt_const (δ s) (ν s))))).fderiv
  have h3 : fderiv ℝ (fun w ↦ G (γ s) (ν s) w) (δ s) = (fderiv ℝ Gp (γ s, ν s, δ s)).comp in3 :=
    (HasFDerivAt.comp (f := fun w ↦ (γ s, ν s, w)) (δ s) hfd
      ((hasFDerivAt_const (γ s) (δ s)).prodMk
        ((hasFDerivAt_const (ν s) (δ s)).prodMk (hasFDerivAt_id (δ s))))).fderiv
  have hpair : HasDerivWithinAt (fun τ ↦ (γ τ, ν τ, δ τ)) (dγ, dν, dδ) (Icc 0 1) s :=
    (hγ.hasFDerivWithinAt.prodMk (hν.hasFDerivWithinAt.prodMk hδ.hasFDerivWithinAt)
      ).hasDerivWithinAt.congr_deriv (by simp)
  have hcomp := hfd.comp_hasDerivWithinAt s hpair
  have hlin : (fderiv ℝ Gp (γ s, ν s, δ s)) (dγ, dν, dδ) =
      fderiv ℝ (fun x ↦ G x (ν s) (δ s)) (γ s) dγ +
      fderiv ℝ (fun u ↦ G (γ s) u (δ s)) (ν s) dν +
      fderiv ℝ (fun w ↦ G (γ s) (ν s) w) (δ s) dδ := by
    rw [h1, h2, h3]
    simp only [ContinuousLinearMap.comp_apply, in1, in2, in3, ← map_add]
    congr 1
    simp only [X, U, D, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add]
  refine hcomp.congr_deriv ?_
  ext i
  rw [hlin, WithLp.ofLp_add, WithLp.ofLp_add,
    coordJacobian_mulVec_ofLp (fun x ↦ G x (ν s) (δ s)) (γ s) dγ,
    coordJacobian_mulVec_ofLp (fun u ↦ G (γ s) u (δ s)) (ν s) dν,
    coordJacobian_mulVec_ofLp (fun w ↦ G (γ s) (ν s) w) (δ s) dδ]

private lemma rvccm_path_integral_variational_deriv {n m p q : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hF_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ F x.1 x.2.1 x.2.2))
    (hH_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ H x.1 x.2.1 x.2.2))
    {K : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ} (hK_cont : Continuous K)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : ContDiffOn ℝ 1 γ (Icc 0 1))
    (μStar : EuclideanSpace ℝ (Fin m)) (dStar d : EuclideanSpace ℝ (Fin p)) :
    let ν := pathIntegralControlPath K γ μStar
    let δ : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦ dStar + s • (d - dStar)
    let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ F (γ s) (ν s) (δ s)
    let ζ : ℝ → EuclideanSpace ℝ (Fin q) := fun s ↦ H (γ s) (ν s) (δ s)
    ContDiffOn ℝ 1 v (Icc 0 1) ∧ ContDiffOn ℝ 1 ζ (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (derivWithin v (Icc 0 1) s).ofLp =
          (coordJacobian (fun x ↦ F x (ν s) (δ s)) (γ s) +
            coordJacobian (fun u ↦ F (γ s) u (δ s)) (ν s) * K (γ s)) *ᵥ
              (derivWithin γ (Icc 0 1) s).ofLp +
          coordJacobian (fun w ↦ F (γ s) (ν s) w) (δ s) *ᵥ (d - dStar).ofLp ∧
        (derivWithin ζ (Icc 0 1) s).ofLp =
          (coordJacobian (fun x ↦ H x (ν s) (δ s)) (γ s) +
            coordJacobian (fun u ↦ H (γ s) u (δ s)) (ν s) * K (γ s)) *ᵥ
              (derivWithin γ (Icc 0 1) s).ofLp +
          coordJacobian (fun w ↦ H (γ s) (ν s) w) (δ s) *ᵥ (d - dStar).ofLp := by
  intro ν δ v ζ
  have hδ_c1 : ContDiffOn ℝ 1 δ (Icc 0 1) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  have hpair_c1 : ContDiffOn ℝ 1 (fun s ↦ (γ s, ν s, δ s)) (Icc 0 1) :=
    hγ.prodMk ((contDiffOn_pathIntegralControlPath hK_cont hγ μStar).prodMk hδ_c1)
  refine ⟨hF_c1.comp_contDiffOn hpair_c1, hH_c1.comp_contDiffOn hpair_c1, fun s hs ↦ ?_⟩
  have hγ_d := (hγ.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hν_d := hasDerivWithinAt_pathIntegralControlPath hK_cont hγ μStar hs
  have hδ_d : HasDerivWithinAt δ (d - dStar) (Icc 0 1) s :=
    (((((hasFDerivAt_id s).smul_const (d - dStar)).const_add dStar).hasDerivAt).congr_deriv
      (by simp)).hasDerivWithinAt
  have hv_d := rvccm_chain_rule_aux hF_c1 hγ_d hν_d hδ_d
  have hζ_d := rvccm_chain_rule_aux hH_c1 hγ_d hν_d hδ_d
  refine ⟨?_, ?_⟩
  · rw [hv_d.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]; rfl
  · rw [hζ_d.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]; rfl

private lemma rvccm_pointwise_integrand_le {n m p q : ℕ}
    {W₀ W' A₀ : Matrix (Fin n) (Fin n) ℝ} (hW₀ : W₀.PosDef)
    (B₀ : Matrix (Fin n) (Fin m) ℝ) (Y₀ : Matrix (Fin m) (Fin n) ℝ)
    (Bd₀ : Matrix (Fin n) (Fin p) ℝ) (C₀ : Matrix (Fin q) (Fin n) ℝ)
    (D₀ : Matrix (Fin q) (Fin m) ℝ) (Dd₀ : Matrix (Fin q) (Fin p) ℝ) {α : ℝ} (hα : 0 < α)
    (hLMI : Matrix.fromBlocks
      (Matrix.fromBlocks (-W' + A₀ * W₀ + W₀ * A₀ᵀ + B₀ * Y₀ + Y₀ᵀ * B₀ᵀ)
        Bd₀ Bd₀ᵀ (-α • (1 : Matrix (Fin p) (Fin p) ℝ)))
      (Matrix.fromRows ((C₀ * W₀ + D₀ * Y₀)ᵀ) Dd₀ᵀ)
      (Matrix.fromRows ((C₀ * W₀ + D₀ * Y₀)ᵀ) Dd₀ᵀ)ᵀ
      (-α • (1 : Matrix (Fin q) (Fin q) ℝ)) ≤ 0)
    (u : EuclideanSpace ℝ (Fin n)) (δd : EuclideanSpace ℝ (Fin p)) :
    let M₀ := W₀⁻¹; let K₀ := Y₀ * M₀
    let A_c := A₀ + B₀ * K₀; let C_c := C₀ + D₀ * K₀
    let z' := WithLp.toLp 2 (C_c *ᵥ u.ofLp + Dd₀ *ᵥ δd.ofLp)
    2 * (u.ofLp ⬝ᵥ (M₀ *ᵥ (A_c *ᵥ u.ofLp + Bd₀ *ᵥ δd.ofLp))) +
        u.ofLp ⬝ᵥ ((-M₀ * W' * M₀) *ᵥ u.ofLp) ≤
      -(1 / α) * ‖z'‖ ^ 2 + α * ‖δd‖ ^ 2 := by
  intro M₀ K₀ A_c C_c z'
  have hdis := rvccm_lmi_implies_differential_dissipation hW₀ W' A₀ B₀ Y₀ Bd₀ C₀ D₀ Dd₀ hα hLMI
    u.ofLp δd.ofLp
  dsimp only at hdis
  have hsymM : M₀ᵀ = M₀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hW₀.inv.isHermitian.eq
  have hsym : u.ofLp ⬝ᵥ ((A_cᵀ * M₀) *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M₀ *ᵥ (A_c *ᵥ u.ofLp)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    conv_rhs => rw [Matrix.dotProduct_mulVec, ← hsymM, Matrix.vecMul_transpose]
  have hz' : ‖z'‖ ^ 2 = (C_c *ᵥ u.ofLp + Dd₀ *ᵥ δd.ofLp) ⬝ᵥ (C_c *ᵥ u.ofLp + Dd₀ *ᵥ δd.ofLp) := by
    rw [← dotProduct_ofLp_self_eq_norm_sq]
  rw [← hz'] at hdis
  rw [dotProduct_ofLp_self_eq_norm_sq δd] at hdis
  simp only [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_add] at hdis ⊢
  rw [← Matrix.mulVec_mulVec (M := M₀) (N := A_c), hsym] at hdis
  linarith

/-- **Robust Virtual Control Contraction Metric (RVCCM) Differential $L_2$-Gain Theorem**:
under `C¹` augmented nonlinear dynamics `(F, H)`, a smooth uniformly bounded dual metric `W`
(`0 < b₁ ≤ W ≤ b₂`), continuous feedback multiplier `Y`, and the $3 \times 3$ RVCCM block LMI
with gain `α > 0`, any forward controlled trajectory `(χ, μ, d)` driven by the path-integral
control law satisfies `HasL2GainBoundAt ζ ζStar d dStar (χ 0) (χStar 0) α (fun x₁ x₂ ↦ α *
minGeodesicEnergy (fun z ↦ (W 0 z)⁻¹) x₂ x₁)`. -/
theorem rvccm_l2_gain_of_blockLMI {n m p q : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ F t x.1 x.2.1 x.2.2))
    (hH_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ H t x.1 x.2.1 x.2.2))
    {W : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : ℝ}
    (hW_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ W t x i j))
    (hW_c1 : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2 i j))
    (hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (W t) Set.univ b₁ b₂)
    {Y : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (hY_cont : ∀ t ≥ 0, Continuous (Y t))
    {α : ℝ} (hα : 0 < α)
    (hLMI : ∀ t ≥ 0, ∀ z μ d,
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (-matrixTotalDeriv W t z (F t z μ d) +
            coordJacobian (fun x ↦ F t x μ d) z * W t z +
            W t z * (coordJacobian (fun x ↦ F t x μ d) z)ᵀ +
            coordJacobian (fun u ↦ F t z u d) μ * Y t z +
            (Y t z)ᵀ * (coordJacobian (fun u ↦ F t z u d) μ)ᵀ)
          (coordJacobian (fun w ↦ F t z μ w) d)
          (coordJacobian (fun w ↦ F t z μ w) d)ᵀ (-α • (1 : Matrix (Fin p) (Fin p) ℝ)))
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x μ d) z * W t z +
            coordJacobian (fun u ↦ H t z u d) μ * Y t z)ᵀ)
          (coordJacobian (fun w ↦ H t z μ w) d)ᵀ)
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x μ d) z * W t z +
            coordJacobian (fun u ↦ H t z u d) μ * Y t z)ᵀ)
          (coordJacobian (fun w ↦ H t z μ w) d)ᵀ)ᵀ
        (-α • (1 : Matrix (Fin q) (Fin q) ℝ)) ≤ 0)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)} {μStar μ : ℝ → EuclideanSpace ℝ (Fin m)}
    {dStar d : ℝ → EuclideanSpace ℝ (Fin p)}
    (hdStar : ContinuousOn dStar (Ici 0)) (hd : ContinuousOn d (Ici 0))
    (hχStar : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt χStar (F t (χStar t) (μStar t) (dStar t)) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ (F t (χ t) (μ t) (d t)) (Ici 0) t)
    {ζStar ζ : ℝ → EuclideanSpace ℝ (Fin q)}
    (hζStar : ContinuousOn ζStar (Ici 0)) (hζ : ContinuousOn ζ (Ici 0))
    (hζStar_eq : ∀ t ∈ Ici (0 : ℝ), ζStar t = H t (χStar t) (μStar t) (dStar t))
    (hζ_eq : ∀ t ∈ Ici (0 : ℝ), ζ t = H t (χ t) (μ t) (d t))
    (hμ : ∀ t ∈ Ici (0 : ℝ), ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsMinimizingMatrixGeodesic (fun z ↦ (W t z)⁻¹) (χStar t) (χ t) γ ∧
      μ t = pathIntegralControlPath (fun z ↦ Y t z * (W t z)⁻¹) γ (μStar t) 1) :
    HasL2GainBoundAt ζ ζStar d dStar (χ 0) (χStar 0) α
      (fun x₁ x₂ ↦ α * minGeodesicEnergy (fun z ↦ (W 0 z)⁻¹) x₂ x₁) := by
  let M : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun t z ↦ (W t z)⁻¹
  have hM_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (M t) Set.univ b₂⁻¹ b₁⁻¹ := fun t ht ↦
    (hW_bdd t ht).inv
  have hM_pos : ∀ t ≥ 0, ∀ x, (M t x).PosDef := fun t ht x ↦
    (hM_bdd t ht).posDef (mem_univ x)
  have hM_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ M t x i j) := fun t ht i j ↦
    TauCeti.Manifold.contDiff_matrix_inv_entry (hW_smooth t ht)
      (fun x ↦ ((hW_bdd t ht).posDef (mem_univ x)).det_pos.ne') i j
  obtain ⟨hΩ_open, hM_on⟩ := contDiffOn_matrix_inv_entry_det_ne_zero
    (g := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2) hW_c1
  have hM_cont : ∀ i j, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ M p.1 p.2 i j) (Ici 0 ×ˢ univ) := fun i j ↦
    (hM_on i j).continuousOn.mono fun p hp ↦ ((hW_bdd p.1 (mem_Ici.mp hp.1)).posDef
      (mem_univ p.2)).det_pos.ne'
  have hχStar_c : ContinuousOn χStar (Ici 0) := fun t ht ↦ (hχStar t ht).continuousWithinAt
  have hχ_c : ContinuousOn χ (Ici 0) := fun t ht ↦ (hχ t ht).continuousWithinAt
  have hE_cont := continuousOn_minGeodesicEnergy hM_smooth hM_cont hM_bdd hχStar_c hχ_c
  let g_d : ℝ → ℝ := fun t ↦ -(1 / α) * ‖ζ t - ζStar t‖ ^ 2 + α * ‖d t - dStar t‖ ^ 2
  have hg_cont : ContinuousOn g_d (Ici 0) :=
    (((hζ.sub hζStar).norm.pow 2).const_mul (-(1 / α))).add
      (((hd.sub hdStar).norm.pow 2).const_mul α)
  rw [hasL2GainBoundAt_iff]
  refine ⟨hα.le, fun x ↦ ?_,
    fun x₁ x₂ ↦ mul_nonneg hα.le (minGeodesicEnergy_nonneg
      (fun z ↦ (hM_pos 0 le_rfl z).posSemidef) x₂ x₁), fun T hT ↦ ?_⟩
  · rw [show (fun z ↦ (W 0 z)⁻¹) = M 0 from rfl,
      minGeodesicEnergy_self (fun z ↦ (hM_pos 0 le_rfl z).posSemidef), mul_zero]
  have hz_int : IntervalIntegrable (fun t ↦ ‖ζ t - ζStar t‖ ^ 2) volume 0 T :=
    intervalIntegrable_Icc hT.le (((hζ.sub hζStar).norm.pow 2).mono Icc_subset_Ici_self)
  have hd_int : IntervalIntegrable (fun t ↦ ‖d t - dStar t‖ ^ 2) volume 0 T :=
    intervalIntegrable_Icc hT.le (((hd.sub hdStar).norm.pow 2).mono Icc_subset_Ici_self)
  refine ⟨hz_int, hd_int, ?_⟩
  let I_d : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g_d s
  let V : ℝ → ℝ := fun t ↦ minGeodesicEnergy (M t) (χStar t) (χ t) - I_d t
  have hI_c1 := (hasDerivWithinAt_integral_of_continuousOn_Icc hT.le
    (hg_cont.mono Icc_subset_Ici_self)).1
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    (hE_cont.mono Icc_subset_Ici_self).sub hI_c1.continuousOn
  have hI_deriv : ∀ t₀ ∈ Ico (0 : ℝ) T, HasDerivWithinAt I_d (g_d t₀) (Ici t₀) t₀ := fun t₀ ht₀ ↦ by
    have := intervalIntegral.FTCFilter.nhdsRight t₀
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (intervalIntegrable_Icc ht₀.1 (hg_cont.mono Icc_subset_Ici_self))
      ((hg_cont.mono (Set.Ioi_subset_Ici ht₀.1)).stronglyMeasurableAtFilter_nhdsWithin
        measurableSet_Ioi t₀)
      ((hg_cont t₀ ht₀.1).mono (Set.Ioi_subset_Ici ht₀.1))
  have hE_slope : ∀ t₀ ∈ Ici (0 : ℝ), ∀ r : ℝ, g_d t₀ < r →
      ∀ᶠ t in 𝓝[>] t₀,
        (t - t₀)⁻¹ * (minGeodesicEnergy (M t) (χStar t) (χ t) -
          minGeodesicEnergy (M t₀) (χStar t₀) (χ t₀)) < r := by
    intro t₀ ht₀ r hr
    obtain ⟨γ₀, hγ₀, hμ_eq⟩ := hμ t₀ ht₀
    have hγ₀_data := isMinimizingMatrixGeodesic_iff.mp hγ₀
    have hγ₁ : ContDiffOn ℝ 1 γ₀ (Icc 0 1) := hγ₀_data.1.of_le one_le_two
    have hM_inv_cont : Continuous (M t₀) := continuous_matrix fun i j ↦
      ((hM_smooth t₀ ht₀ i j).continuous).comp (by fun_prop)
    have hK_cont : Continuous (fun z ↦ Y t₀ z * M t₀ z) := (hY_cont t₀ ht₀).matrix_mul hM_inv_cont
    let ν₀ := pathIntegralControlPath (fun z ↦ Y t₀ z * M t₀ z) γ₀ (μStar t₀)
    let δ₀ : ℝ → EuclideanSpace ℝ (Fin p) := fun s ↦ dStar t₀ + s • (d t₀ - dStar t₀)
    let v₀ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ F t₀ (γ₀ s) (ν₀ s) (δ₀ s)
    let ζ₀ : ℝ → EuclideanSpace ℝ (Fin q) := fun s ↦ H t₀ (γ₀ s) (ν₀ s) (δ₀ s)
    obtain ⟨hv_c1, hζ_c1, hder_s⟩ := rvccm_path_integral_variational_deriv
      (hF_c1 t₀ ht₀) (hH_c1 t₀ ht₀) hK_cont hγ₁ (μStar t₀) (dStar t₀) (d t₀)
    have hv0 : v₀ 0 = F t₀ (χStar t₀) (μStar t₀) (dStar t₀) := by
      simp [v₀, ν₀, δ₀, hγ₀_data.2.1]
    have hv1 : v₀ 1 = F t₀ (χ t₀) (μ t₀) (d t₀) := by
      simp [v₀, ν₀, δ₀, hγ₀_data.2.2.1, hμ_eq, M]
    have hζ_ftc : ζ t₀ - ζStar t₀ = ∫ s in (0 : ℝ)..1, derivWithin ζ₀ (Icc 0 1) s := by
      have hftc := ftc_subinterval hζ_c1 le_rfl zero_le_one le_rfl
      rw [hζ_eq t₀ ht₀, hζStar_eq t₀ ht₀]
      simpa [ζ₀, ν₀, δ₀, hγ₀_data.2.1, hγ₀_data.2.2.1, hμ_eq, M] using hftc.symm
    have hζ_norm_le : ‖ζ t₀ - ζStar t₀‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..1, ‖derivWithin ζ₀ (Icc 0 1) s‖ ^ 2 := by
      rw [hζ_ftc]
      exact norm_integral_sq_le_integral_norm_sq
        (hζ_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
    have hdγ_c := hγ₁.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hdv_c := hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hdζ_c := hζ_c1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hM_c1_s : ∀ i j, ContinuousOn (fun s ↦ M t₀ (γ₀ s) i j) (Icc 0 1) := fun i j ↦
      (hM_smooth t₀ ht₀ i j).continuous.continuousOn.comp hγ₁.continuousOn (fun _ _ ↦ mem_univ _)
    have hdot_c : ContinuousOn (fun s ↦ (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
        (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp)) (Icc 0 1) :=
      (continuousOn_finsetSum Finset.univ fun i _ ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
        ((hM_c1_s i j).mul ((EuclideanSpace.proj i).continuous.comp_continuousOn hdγ_c)).mul
          ((EuclideanSpace.proj j).continuous.comp_continuousOn hdv_c)).congr fun _ _ ↦
            dotProduct_mulVec_ofLp_eq_sum _ _ _
    have hMdot_c : ∀ i j, ContinuousOn (fun s ↦ matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) i j)
        (Icc 0 1) :=
      continuousOn_matrixTotalDeriv_comp (M := M) hΩ_open hM_on hγ₁.continuousOn
        hv_c1.continuousOn fun _ _ ↦ ((hW_bdd t₀ ht₀).posDef (mem_univ _)).det_pos.ne'
    have hint1 : IntervalIntegrable (fun s ↦
        2 * ((derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp)) +
          (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp))
        volume 0 1 :=
      intervalIntegrable_Icc zero_le_one
        ((hdot_c.const_mul 2).add (continuousOn_quad_form hMdot_c hdγ_c))
    have hint2 : IntervalIntegrable (fun s ↦
        -(1 / α) * ‖derivWithin ζ₀ (Icc 0 1) s‖ ^ 2 + α * ‖d t₀ - dStar t₀‖ ^ 2) volume 0 1 :=
      ((intervalIntegrable_Icc zero_le_one (hdζ_c.norm.pow 2)).const_mul _).add
        intervalIntegrable_const
    have hE_int_le : ∫ s in (0 : ℝ)..1,
        (2 * ((derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp)) +
          (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp)) ≤
        ∫ s in (0 : ℝ)..1,
          (-(1 / α) * ‖derivWithin ζ₀ (Icc 0 1) s‖ ^ 2 + α * ‖d t₀ - dStar t₀‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one hint1 hint2 fun s hs ↦ ?_
      have hWpos_s := (hW_bdd t₀ ht₀).posDef (mem_univ (γ₀ s))
      rw [show matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) =
          -(M t₀ (γ₀ s) * matrixTotalDeriv W t₀ (γ₀ s) (v₀ s) * M t₀ (γ₀ s)) from
        matrixTotalDeriv_inv hW_c1 hWpos_s (v₀ s)]
      obtain ⟨hdv_s, hdζ_s⟩ := hder_s s hs
      have hle := rvccm_pointwise_integrand_le hWpos_s
        (coordJacobian (fun u ↦ F t₀ (γ₀ s) u (δ₀ s)) (ν₀ s)) (Y t₀ (γ₀ s))
        (coordJacobian (fun w ↦ F t₀ (γ₀ s) (ν₀ s) w) (δ₀ s))
        (coordJacobian (fun x ↦ H t₀ x (ν₀ s) (δ₀ s)) (γ₀ s))
        (coordJacobian (fun u ↦ H t₀ (γ₀ s) u (δ₀ s)) (ν₀ s))
        (coordJacobian (fun w ↦ H t₀ (γ₀ s) (ν₀ s) w) (δ₀ s))
        hα (hLMI t₀ ht₀ (γ₀ s) (ν₀ s) (δ₀ s)) (derivWithin γ₀ (Icc 0 1) s) (d t₀ - dStar t₀)
      dsimp only at hle
      have hdv_eq : (derivWithin v₀ (Icc 0 1) s).ofLp =
          (coordJacobian (fun x ↦ F t₀ x (ν₀ s) (δ₀ s)) (γ₀ s) +
            coordJacobian (fun u ↦ F t₀ (γ₀ s) u (δ₀ s)) (ν₀ s) *
              (Y t₀ (γ₀ s) * (W t₀ (γ₀ s))⁻¹)) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp +
          coordJacobian (fun w ↦ F t₀ (γ₀ s) (ν₀ s) w) (δ₀ s) *ᵥ (d t₀ - dStar t₀).ofLp := hdv_s
      have hdζ_eq : derivWithin ζ₀ (Icc 0 1) s = WithLp.toLp 2
          ((coordJacobian (fun x ↦ H t₀ x (ν₀ s) (δ₀ s)) (γ₀ s) +
            coordJacobian (fun u ↦ H t₀ (γ₀ s) u (δ₀ s)) (ν₀ s) *
              (Y t₀ (γ₀ s) * (W t₀ (γ₀ s))⁻¹)) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp +
          coordJacobian (fun w ↦ H t₀ (γ₀ s) (ν₀ s) w) (δ₀ s) *ᵥ (d t₀ - dStar t₀).ofLp) := by
        ext i; exact congrFun hdζ_s i
      rw [← hdv_eq, ← hdζ_eq] at hle
      simpa only [M, Matrix.neg_mul] using hle
    have hE_le_gd : ∫ s in (0 : ℝ)..1,
        (2 * ((derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (M t₀ (γ₀ s) *ᵥ (derivWithin v₀ (Icc 0 1) s).ofLp)) +
          (derivWithin γ₀ (Icc 0 1) s).ofLp ⬝ᵥ
            (matrixTotalDeriv M t₀ (γ₀ s) (v₀ s) *ᵥ (derivWithin γ₀ (Icc 0 1) s).ofLp)) ≤
        g_d t₀ := by
      refine hE_int_le.trans ?_
      have hint_z : IntervalIntegrable
          (fun s ↦ -(1 / α) * ‖derivWithin ζ₀ (Icc 0 1) s‖ ^ 2) volume 0 1 :=
        (intervalIntegrable_Icc zero_le_one (hdζ_c.norm.pow 2)).const_mul _
      rw [intervalIntegral.integral_add hint_z intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
      have h1a : 0 ≤ 1 / α := div_nonneg zero_le_one hα.le
      nlinarith [mul_le_mul_of_nonneg_left hζ_norm_le h1a]
    exact eventually_slope_minGeodesicEnergy_lt hΩ_open hM_on hM_pos ht₀
      (fun x ↦ ((hW_bdd t₀ ht₀).posDef (mem_univ x)).det_pos.ne')
      (hχStar t₀ ht₀) (hχ t₀ ht₀) hγ₀ hv_c1 hv0 hv1 (hE_le_gd.trans_lt hr)
  have hV_slope : ∀ s ∈ Ico (0 : ℝ) T, ∀ r : ℝ, 0 < r →
      ∃ᶠ t in 𝓝[>] s, (t - s)⁻¹ * (V t - V s) < r := fun s hs r hr ↦ by
    have hE_ev := hE_slope s hs.1 (g_d s + r / 2) (by linarith)
    have hI_ev := ((hasDerivWithinAt_iff_tendsto_slope'
      (fun h : s ∈ Ioi s ↦ lt_irrefl s h)).mp
        ((hI_deriv s hs).mono Ioi_subset_Ici_self)).eventually
        (lt_mem_nhds (show g_d s - r / 2 < g_d s by linarith))
    have := nhdsGT_neBot s
    refine (hE_ev.and hI_ev).frequently.mono fun t ⟨htE, htI⟩ ↦ ?_
    have hId_lt : g_d s - r / 2 < (t - s)⁻¹ * (I_d t - I_d s) := by
      simpa only [slope_def_module, smul_eq_mul] using htI
    dsimp only [V]
    rw [show minGeodesicEnergy (M t) (χStar t) (χ t) - I_d t -
        (minGeodesicEnergy (M s) (χStar s) (χ s) - I_d s) =
        (minGeodesicEnergy (M t) (χStar t) (χ t) - minGeodesicEnergy (M s) (χStar s) (χ s)) -
          (I_d t - I_d s) from by ring, mul_sub]
    linarith
  have hV_T := le_gronwallBound_of_liminf_deriv_right_le
    (f := V) (f' := fun _ ↦ 0) (δ := minGeodesicEnergy (M 0) (χStar 0) (χ 0))
    (K := 0) (ε := 0) (a := 0) (b := T) hV_cont hV_slope
    (by simp [V, I_d]) (fun x _ ↦ by simp) T ⟨hT.le, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, zero_mul, Real.exp_zero, mul_one] at hV_T
  have hV_T_nonneg : 0 ≤ minGeodesicEnergy (M T) (χStar T) (χ T) :=
    minGeodesicEnergy_nonneg (fun z ↦ (hM_pos T hT.le z).posSemidef) _ _
  have hId_le : -minGeodesicEnergy (M 0) (χStar 0) (χ 0) ≤ I_d T := by
    dsimp only [V] at hV_T; linarith
  have hId_eq : I_d T = -(1 / α) * (∫ t in (0 : ℝ)..T, ‖ζ t - ζStar t‖ ^ 2) +
      α * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) := by
    dsimp only [I_d, g_d]
    rw [intervalIntegral.integral_add (hz_int.const_mul _) (hd_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hId_eq] at hId_le
  have hscale := mul_le_mul_of_nonneg_left hId_le hα.le
  have hcalc : α * (-(1 / α) * (∫ t in (0 : ℝ)..T, ‖ζ t - ζStar t‖ ^ 2) +
      α * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2)) =
      -(∫ t in (0 : ℝ)..T, ‖ζ t - ζStar t‖ ^ 2) +
        α ^ 2 * (∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2) := by
    field_simp [hα.ne']
  rw [hcalc] at hscale
  linarith

/-- **RVCCM Zero-Disturbance Tracking Cost Bound**: under the RVCCM assumptions, when `d = dStar`
every horizon `T ≥ 0` satisfies `∫ t in 0..T, ‖ζ t - ζStar t‖^2 ≤ α * E₀`. -/
theorem rvccm_zero_disturbance_tracking_cost {n m p q : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ F t x.1 x.2.1 x.2.2))
    (hH_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ H t x.1 x.2.1 x.2.2))
    {W : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : ℝ}
    (hW_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun x ↦ W t x i j))
    (hW_c1 : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W p.1 p.2 i j))
    (hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (W t) Set.univ b₁ b₂)
    {Y : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (hY_cont : ∀ t ≥ 0, Continuous (Y t))
    {α : ℝ} (hα : 0 < α)
    (hLMI : ∀ t ≥ 0, ∀ z μ d,
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (-matrixTotalDeriv W t z (F t z μ d) +
            coordJacobian (fun x ↦ F t x μ d) z * W t z +
            W t z * (coordJacobian (fun x ↦ F t x μ d) z)ᵀ +
            coordJacobian (fun u ↦ F t z u d) μ * Y t z +
            (Y t z)ᵀ * (coordJacobian (fun u ↦ F t z u d) μ)ᵀ)
          (coordJacobian (fun w ↦ F t z μ w) d)
          (coordJacobian (fun w ↦ F t z μ w) d)ᵀ (-α • (1 : Matrix (Fin p) (Fin p) ℝ)))
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x μ d) z * W t z +
            coordJacobian (fun u ↦ H t z u d) μ * Y t z)ᵀ)
          (coordJacobian (fun w ↦ H t z μ w) d)ᵀ)
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x μ d) z * W t z +
            coordJacobian (fun u ↦ H t z u d) μ * Y t z)ᵀ)
          (coordJacobian (fun w ↦ H t z μ w) d)ᵀ)ᵀ
        (-α • (1 : Matrix (Fin q) (Fin q) ℝ)) ≤ 0)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)} {μStar μ : ℝ → EuclideanSpace ℝ (Fin m)}
    {dStar : ℝ → EuclideanSpace ℝ (Fin p)} (hdStar : ContinuousOn dStar (Ici 0))
    (hχStar : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt χStar (F t (χStar t) (μStar t) (dStar t)) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ (F t (χ t) (μ t) (dStar t)) (Ici 0) t)
    {ζStar ζ : ℝ → EuclideanSpace ℝ (Fin q)}
    (hζStar : ContinuousOn ζStar (Ici 0)) (hζ : ContinuousOn ζ (Ici 0))
    (hζStar_eq : ∀ t ∈ Ici (0 : ℝ), ζStar t = H t (χStar t) (μStar t) (dStar t))
    (hζ_eq : ∀ t ∈ Ici (0 : ℝ), ζ t = H t (χ t) (μ t) (dStar t))
    (hμ : ∀ t ∈ Ici (0 : ℝ), ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      IsMinimizingMatrixGeodesic (fun z ↦ (W t z)⁻¹) (χStar t) (χ t) γ ∧
      μ t = pathIntegralControlPath (fun z ↦ Y t z * (W t z)⁻¹) γ (μStar t) 1)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, ‖ζ t - ζStar t‖ ^ 2 ≤
      α * minGeodesicEnergy (fun z ↦ (W 0 z)⁻¹) (χStar 0) (χ 0) := by
  have hg := (rvccm_l2_gain_of_blockLMI hF_c1 hH_c1 hW_smooth hW_c1 hW_bdd hY_cont hα hLMI
    hdStar hdStar hχStar hχ hζStar hζ hζStar_eq hζ_eq hμ).integral_le_of_nonneg hT
  simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, mul_zero, zero_add] using hg

/-- **State-Independent Dual-Metric RVCCM $L_2$-Gain Theorem**: when `W₀ : ℝ → Matrix (Fin n)
(Fin n) ℝ` depends only on `t` (`C¹`), straight-line path-integral feedback yields
`HasL2GainBoundAt ζ ζStar d dStar (χ 0) (χStar 0) α ...`. -/
theorem rvccm_l2_gain_of_blockLMI_const_metric {n m p q : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {H : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    (hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ F t x.1 x.2.1 x.2.2))
    (hH_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin p) ↦ H t x.1 x.2.1 x.2.2))
    {W₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} {b₁ b₂ : ℝ}
    (hW_c1 : ∀ i j, ContDiff ℝ 1 (fun t : ℝ ↦ W₀ t i j))
    (hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField (fun _ : EuclideanSpace ℝ (Fin n) ↦ W₀ t)
      Set.univ b₁ b₂)
    {Y : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ}
    (hY_cont : ∀ t ≥ 0, Continuous (Y t))
    {α : ℝ} (hα : 0 < α)
    (hLMI : ∀ t ≥ 0, ∀ z μ d,
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (-(Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t) +
            coordJacobian (fun x ↦ F t x μ d) z * W₀ t +
            W₀ t * (coordJacobian (fun x ↦ F t x μ d) z)ᵀ +
            coordJacobian (fun u ↦ F t z u d) μ * Y t z +
            (Y t z)ᵀ * (coordJacobian (fun u ↦ F t z u d) μ)ᵀ)
          (coordJacobian (fun w ↦ F t z μ w) d)
          (coordJacobian (fun w ↦ F t z μ w) d)ᵀ (-α • (1 : Matrix (Fin p) (Fin p) ℝ)))
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x μ d) z * W₀ t +
            coordJacobian (fun u ↦ H t z u d) μ * Y t z)ᵀ)
          (coordJacobian (fun w ↦ H t z μ w) d)ᵀ)
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x μ d) z * W₀ t +
            coordJacobian (fun u ↦ H t z u d) μ * Y t z)ᵀ)
          (coordJacobian (fun w ↦ H t z μ w) d)ᵀ)ᵀ
        (-α • (1 : Matrix (Fin q) (Fin q) ℝ)) ≤ 0)
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin n)} {μStar μ : ℝ → EuclideanSpace ℝ (Fin m)}
    {dStar d : ℝ → EuclideanSpace ℝ (Fin p)}
    (hdStar : ContinuousOn dStar (Ici 0)) (hd : ContinuousOn d (Ici 0))
    (hχStar : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt χStar (F t (χStar t) (μStar t) (dStar t)) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ (F t (χ t) (μ t) (d t)) (Ici 0) t)
    {ζStar ζ : ℝ → EuclideanSpace ℝ (Fin q)}
    (hζStar : ContinuousOn ζStar (Ici 0)) (hζ : ContinuousOn ζ (Ici 0))
    (hζStar_eq : ∀ t ∈ Ici (0 : ℝ), ζStar t = H t (χStar t) (μStar t) (dStar t))
    (hζ_eq : ∀ t ∈ Ici (0 : ℝ), ζ t = H t (χ t) (μ t) (d t))
    (hμ : ∀ t ∈ Ici (0 : ℝ),
      μ t = μStar t + straightLineFeedback (fun z ↦ Y t z * (W₀ t)⁻¹) (χStar t) (χ t)) :
    HasL2GainBoundAt ζ ζStar d dStar (χ 0) (χStar 0) α
      (fun x₁ x₂ ↦ α * ((x₁ - x₂).ofLp ⬝ᵥ ((W₀ 0)⁻¹ *ᵥ (x₁ - x₂).ofLp))) := by
  let W : ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun t _ ↦ W₀ t
  have hW_smooth : ∀ t ≥ 0, ∀ i j, ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) ↦ W₀ t i j) :=
    fun _ _ _ _ ↦ contDiff_const
  have hW_joint : ∀ i j, ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W₀ p.1 i j) :=
    fun i j ↦ (hW_c1 i j).comp contDiff_fst
  have hderiv_eq : ∀ t x v, matrixTotalDeriv W t x v =
      Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t := fun t x v ↦ by
    ext i j; simp only [matrixTotalDeriv_def, Matrix.of_apply, W]
    have h1d : HasDerivAt (fun s ↦ W₀ s i j) (deriv (fun s ↦ W₀ s i j) t) t :=
      ((hW_c1 i j).differentiable one_ne_zero t).hasDerivAt
    have hfd := h1d.comp_hasFDerivAt (t, x)
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin n)))
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ W₀ p.1 i j) =
      (fun s ↦ W₀ s i j) ∘ Prod.fst from rfl, hfd.fderiv]; simp [smul_apply]
  have hres := rvccm_l2_gain_of_blockLMI hF_c1 hH_c1 hW_smooth hW_joint hW_bdd hY_cont hα
    (fun t ht z μ d ↦ by
      have h := hLMI t ht z μ d; rwa [← hderiv_eq t z (F t z μ d)] at h)
    hdStar hd hχStar hχ hζStar hζ hζStar_eq hζ_eq fun t ht ↦
      ⟨fun s ↦ χStar t + s • (χ t - χStar t),
        (isMinimizingMatrixGeodesic_lineMap_of_const ((hW_bdd t ht).posDef (mem_univ 0)).inv
          (χStar t) (χ t)).1,
        by rw [hμ t ht, pathIntegralControlPath_lineMap_one
          ((hY_cont t ht).matrix_mul continuous_const)]⟩
  simpa only [W, minGeodesicEnergy_const_posDef ((hW_bdd 0 le_rfl).posDef (mem_univ 0)).inv]
    using hres

/-- **Series Cascade $L_2$-Gain Composition**: if subsystem 1 maps `d - dStar` to `d' - d'Star`
with gain `α₁` and penalty `β₁`, and subsystem 2 maps `d' - d'Star` to `z - zStar` with gain `α₂`
and penalty `β₂`, then the cascade maps `d - dStar` to `z - zStar` with gain `α₁ * α₂` and
penalty `fun p₁ p₂ ↦ α₂ ^ 2 * β₁ p₁.1 p₂.1 + β₂ p₁.2 p₂.2`. -/
theorem HasL2GainBoundAt.comp {X Y D D' Z : Type*}
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup D'] [SeminormedAddCommGroup Z]
    {d dStar : ℝ → D} {d' d'Star : ℝ → D'} {z zStar : ℝ → Z}
    {x0 xStar0 : X} {y0 yStar0 : Y} {α₁ α₂ : ℝ} {β₁ : X → X → ℝ} {β₂ : Y → Y → ℝ}
    (h₁ : HasL2GainBoundAt d' d'Star d dStar x0 xStar0 α₁ β₁)
    (h₂ : HasL2GainBoundAt z zStar d' d'Star y0 yStar0 α₂ β₂) :
    HasL2GainBoundAt z zStar d dStar (x0, y0) (xStar0, yStar0) (α₁ * α₂)
      (fun p₁ p₂ ↦ α₂ ^ 2 * β₁ p₁.1 p₂.1 + β₂ p₁.2 p₂.2) := by
  rw [hasL2GainBoundAt_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hα₁, hβ₁_d, hβ₁_nn, h₁⟩
  rcases h₂ with ⟨hα₂, hβ₂_d, hβ₂_nn, h₂⟩
  refine ⟨mul_nonneg hα₁ hα₂, fun p ↦ by simp [hβ₁_d, hβ₂_d],
    fun p₁ p₂ ↦ add_nonneg (mul_nonneg (sq_nonneg _) (hβ₁_nn _ _)) (hβ₂_nn _ _), fun T hT ↦ ?_⟩
  rcases h₁ T hT with ⟨_, hd_int, hbd₁⟩
  rcases h₂ T hT with ⟨hz_int, _, hbd₂⟩
  refine ⟨hz_int, hd_int, hbd₂.trans ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hbd₁ (sq_nonneg α₂)
  linarith

/-- **Exact Triangle-Inequality Sum for $L_2$-Gain Bounds (`α > 0`, `γ > 0`)**:
if `z - ζStar` and `ζStar - zStar` have $L_2$ gains `α > 0` and `γ > 0` with penalties `β₁`, `β₂`
from the same disturbance `d - dStar`, and `‖z t - zStar t‖ ^ 2` is interval-integrable on every
`[0, T]` (`T > 0`), then `z - zStar` has exact $L_2$ gain `α + γ` with penalty
`fun x₁ x₂ ↦ ((α + γ) / α) * β₁ x₁ x₂ + ((α + γ) / γ) * β₂ x₁ x₂` (no `ε > 0` slack needed). -/
theorem HasL2GainBoundAt.add_pos {X D Z : Type*}
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    {z ζStar zStar : ℝ → Z} {d dStar : ℝ → D} {x0 xStar0 : X} {α γ : ℝ}
    {β₁ β₂ : X → X → ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (h₁ : HasL2GainBoundAt z ζStar d dStar x0 xStar0 α β₁)
    (h₂ : HasL2GainBoundAt ζStar zStar d dStar x0 xStar0 γ β₂)
    (hz_int : ∀ T > 0, IntervalIntegrable (fun t ↦ ‖z t - zStar t‖ ^ 2) volume 0 T) :
    HasL2GainBoundAt z zStar d dStar x0 xStar0 (α + γ)
      (fun x₁ x₂ ↦ ((α + γ) / α) * β₁ x₁ x₂ + ((α + γ) / γ) * β₂ x₁ x₂) := by
  rw [hasL2GainBoundAt_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨_, hβ₁_d, hβ₁_nn, h₁⟩
  rcases h₂ with ⟨_, hβ₂_d, hβ₂_nn, h₂⟩
  have hc1 : 0 ≤ (α + γ) / α := by positivity
  have hc2 : 0 ≤ (α + γ) / γ := by positivity
  refine ⟨by linarith, fun x ↦ by simp [hβ₁_d, hβ₂_d],
    fun x₁ x₂ ↦ add_nonneg (mul_nonneg hc1 (hβ₁_nn _ _)) (mul_nonneg hc2 (hβ₂_nn _ _)),
    fun T hT ↦ ?_⟩
  rcases h₁ T hT with ⟨hz₁_int, hd_int, hbd₁⟩
  rcases h₂ T hT with ⟨hz₂_int, _, hbd₂⟩
  refine ⟨hz_int T hT, hd_int, ?_⟩
  let w₁ := (α + γ) / α; let w₂ := (α + γ) / γ
  have hpoint : ∀ t : ℝ, ‖z t - zStar t‖ ^ 2 ≤
      w₁ * ‖z t - ζStar t‖ ^ 2 + w₂ * ‖ζStar t - zStar t‖ ^ 2 := fun t ↦ by
    have htri : ‖z t - zStar t‖ ≤ ‖z t - ζStar t‖ + ‖ζStar t - zStar t‖ :=
      norm_sub_le_norm_sub_add_norm_sub (z t) (ζStar t) (zStar t)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : (‖z t - ζStar t‖ + ‖ζStar t - zStar t‖) ^ 2 ≤
        w₁ * ‖z t - ζStar t‖ ^ 2 + w₂ * ‖ζStar t - zStar t‖ ^ 2 := by
      have hdiff : w₁ * ‖z t - ζStar t‖ ^ 2 + w₂ * ‖ζStar t - zStar t‖ ^ 2 -
          (‖z t - ζStar t‖ + ‖ζStar t - zStar t‖) ^ 2 =
          (Real.sqrt (γ / α) * ‖z t - ζStar t‖ - Real.sqrt (α / γ) * ‖ζStar t - zStar t‖) ^ 2 := by
        dsimp only [w₁, w₂]
        have hr1 : Real.sqrt (γ / α) ^ 2 = γ / α := Real.sq_sqrt (div_pos hγ hα).le
        have hr2 : Real.sqrt (α / γ) ^ 2 = α / γ := Real.sq_sqrt (div_pos hα hγ).le
        have hr12 : Real.sqrt (γ / α) * Real.sqrt (α / γ) = 1 := by
          rw [← Real.sqrt_mul (div_pos hγ hα).le,
            show (γ / α) * (α / γ) = 1 from by field_simp [hα.ne', hγ.ne'], Real.sqrt_one]
        calc ((α + γ) / α * ‖z t - ζStar t‖ ^ 2 + (α + γ) / γ * ‖ζStar t - zStar t‖ ^ 2 -
              (‖z t - ζStar t‖ + ‖ζStar t - zStar t‖) ^ 2)
            = (γ / α) * ‖z t - ζStar t‖ ^ 2 - 2 * ‖z t - ζStar t‖ * ‖ζStar t - zStar t‖ +
                (α / γ) * ‖ζStar t - zStar t‖ ^ 2 := by
              field_simp [hα.ne', hγ.ne']; ring
          _ = Real.sqrt (γ / α) ^ 2 * ‖z t - ζStar t‖ ^ 2 -
                2 * (Real.sqrt (γ / α) * Real.sqrt (α / γ)) *
                  ‖z t - ζStar t‖ * ‖ζStar t - zStar t‖ +
                Real.sqrt (α / γ) ^ 2 * ‖ζStar t - zStar t‖ ^ 2 := by rw [hr1, hr2, hr12]; ring
          _ = (Real.sqrt (γ / α) * ‖z t - ζStar t‖ -
                Real.sqrt (α / γ) * ‖ζStar t - zStar t‖) ^ 2 := by ring
      linarith [sq_nonneg (Real.sqrt (γ / α) * ‖z t - ζStar t‖ -
        Real.sqrt (α / γ) * ‖ζStar t - zStar t‖)]
    exact hsq.trans hquad
  have hmono := intervalIntegral.integral_mono_on hT.le (hz_int T hT)
    ((hz₁_int.const_mul w₁).add (hz₂_int.const_mul w₂)) fun t _ ↦ hpoint t
  rw [intervalIntegral.integral_add (hz₁_int.const_mul w₁) (hz₂_int.const_mul w₂),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  set Id := ∫ t in (0 : ℝ)..T, ‖d t - dStar t‖ ^ 2
  have hcomb : w₁ * (α ^ 2 * Id + β₁ x0 xStar0) + w₂ * (γ ^ 2 * Id + β₂ x0 xStar0) =
      (α + γ) ^ 2 * Id + (w₁ * β₁ x0 xStar0 + w₂ * β₂ x0 xStar0) := by
    dsimp only [w₁, w₂]; field_simp [hα.ne', hγ.ne']; ring
  have hbd1' := mul_le_mul_of_nonneg_left hbd₁ hc1
  have hbd2' := mul_le_mul_of_nonneg_left hbd₂ hc2
  dsimp only [w₁, w₂] at hmono hcomb
  linarith

/-- Continuity-backed specialization of `HasL2GainBoundAt.add_pos` requiring no separate
interval-integrability proof. -/
theorem HasL2GainBoundAt.add_pos_of_continuousOn {X D Z : Type*}
    [SeminormedAddCommGroup D] [SeminormedAddCommGroup Z]
    {z ζStar zStar : ℝ → Z} {d dStar : ℝ → D} {x0 xStar0 : X} {α γ : ℝ}
    {β₁ β₂ : X → X → ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hz : ContinuousOn z (Ici 0)) (hzStar : ContinuousOn zStar (Ici 0))
    (h₁ : HasL2GainBoundAt z ζStar d dStar x0 xStar0 α β₁)
    (h₂ : HasL2GainBoundAt ζStar zStar d dStar x0 xStar0 γ β₂) :
    HasL2GainBoundAt z zStar d dStar x0 xStar0 (α + γ)
      (fun x₁ x₂ ↦ ((α + γ) / α) * β₁ x₁ x₂ + ((α + γ) / γ) * β₂ x₁ x₂) :=
  HasL2GainBoundAt.add_pos hα hγ h₁ h₂ fun _ hT ↦
    intervalIntegrable_Icc hT.le (((hz.sub hzStar).norm.pow 2).mono Icc_subset_Ici_self)

private lemma contDiff_cubic_fin1 :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun i : Fin 1 ↦ (x i) ^ 3)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff).comp
    (contDiff_pi.mpr fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) i).contDiff).pow 3)

private lemma hasFDerivAt_cubic_fin1 (z : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 (fun i : Fin 1 ↦ (x i) ^ 3))
      ((3 * (z 0) ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) z := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hs : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      WithLp.toLp 2 (fun i : Fin 1 ↦ (x i) ^ 3)) = fun x ↦ ((x 0) ^ 3) • e₀ := by
    ext x i; fin_cases i; simp [e₀]
  rw [hs]
  have hscalar := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt (x := z)).pow 3
  refine (hscalar.smul_const e₀).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  ext i; fin_cases i; simp [e₀, smul_apply]

/-- Nonlinear 1D cubic RVCCM differential $L_2$-gain witness (`x' = -x - x^3 + μ + d`, `z = x`)
with `W = 1`, `Y = 0`, `α = 1`. -/
theorem rvccm_cubic_bernoulli_witness
    {χStar χ : ℝ → EuclideanSpace ℝ (Fin 1)} {μStar μ dStar d : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hdStar : ContinuousOn dStar (Ici 0)) (hd : ContinuousOn d (Ici 0))
    (hχStar : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χStar
      (-χStar t - WithLp.toLp 2 (fun i ↦ (χStar t i) ^ 3) + μStar t + dStar t) (Ici 0) t)
    (hχ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt χ
      (-χ t - WithLp.toLp 2 (fun i ↦ (χ t i) ^ 3) + μ t + d t) (Ici 0) t)
    (hμ : ∀ t ∈ Ici (0 : ℝ), μ t = μStar t) :
    HasL2GainBoundAt χ χStar d dStar (χ 0) (χStar 0) 1
      (fun x₁ x₂ ↦ ‖x₁ - x₂‖ ^ 2) := by
  let F : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x u w ↦ -x - WithLp.toLp 2 (fun i ↦ (x i) ^ 3) + u + w
  let H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ x _ _ ↦ x
  let W₀ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let Y : ℝ → EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  have hF_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ F t x.1 x.2.1 x.2.2) :=
    fun _ _ ↦ ((contDiff_fst.neg.sub (contDiff_cubic_fin1.comp contDiff_fst)).add
      (contDiff_fst.comp contDiff_snd)).add (contDiff_snd.comp contDiff_snd)
  have hH_c1 : ∀ t ≥ 0, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ×
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ H t x.1 x.2.1 x.2.2) :=
    fun _ _ ↦ contDiff_fst
  have hW_bdd : ∀ t ≥ 0, IsUniformlyBoundedMatrixField
      (fun _ : EuclideanSpace ℝ (Fin 1) ↦ W₀ t) Set.univ 1 1 := fun _ _ ↦ by
    rw [isUniformlyBoundedMatrixField_iff]
    exact ⟨zero_lt_one, le_rfl, fun _ _ ↦ ⟨Matrix.isSymm_one, fun v ↦ by
      simp only [W₀, Matrix.one_mulVec, one_mul, le_refl, and_self]⟩⟩
  have hLMI : ∀ t ≥ 0, ∀ z u w,
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (-(Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t) +
            coordJacobian (fun x ↦ F t x u w) z * W₀ t +
            W₀ t * (coordJacobian (fun x ↦ F t x u w) z)ᵀ +
            coordJacobian (fun v ↦ F t z v w) u * Y t z +
            (Y t z)ᵀ * (coordJacobian (fun v ↦ F t z v w) u)ᵀ)
          (coordJacobian (fun v ↦ F t z u v) w)
          (coordJacobian (fun v ↦ F t z u v) w)ᵀ (-(1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x u w) z * W₀ t +
            coordJacobian (fun v ↦ H t z v w) u * Y t z)ᵀ)
          (coordJacobian (fun v ↦ H t z u v) w)ᵀ)
        (Matrix.fromRows
          ((coordJacobian (fun x ↦ H t x u w) z * W₀ t +
            coordJacobian (fun v ↦ H t z v w) u * Y t z)ᵀ)
          (coordJacobian (fun v ↦ H t z u v) w)ᵀ)ᵀ
        (-(1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤ 0 := by
    intro t _ z u w
    have hder : (Matrix.of fun i j ↦ deriv (fun s ↦ W₀ s i j) t) = 0 := by ext i j; simp [W₀]
    have hFx : coordJacobian (fun x ↦ F t x u w) z =
        Matrix.of fun _ _ ↦ -(1 + 3 * (z 0) ^ 2) := by
      have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ F t x u w) _ z :=
        (((hasFDerivAt_id z).neg.sub (hasFDerivAt_cubic_fin1 z)).add
          (hasFDerivAt_const u z)).add (hasFDerivAt_const w z)
      ext i j; fin_cases i; fin_cases j
      rw [coordJacobian_def, hf.fderiv]
      simp [sub_apply, neg_apply, smul_apply, PiLp.single_apply]
      ring
    have hFw : coordJacobian (fun v ↦ F t z u v) w = 1 := by
      have hf : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ F t z u v)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) w := by
        simpa using (hasFDerivAt_id w).const_add (-z - WithLp.toLp 2 (fun i ↦ (z i) ^ 3) + u)
      ext i j; fin_cases i; fin_cases j; simp [coordJacobian_def, hf.fderiv, PiLp.single_apply]
    have hHx : coordJacobian (fun x ↦ H t x u w) z = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [H, coordJacobian_def, PiLp.single_apply]
    have hHw : coordJacobian (fun v ↦ H t z u v) w = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [H, coordJacobian_def]
    rw [hder, hFx, hFw, hHx, hHw]
    have h1pos : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
      simpa only [one_smul] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
    have h1inv : ((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = 1 := by simp
    have hL' : Matrix.fromBlocks
        (Matrix.fromBlocks
          ((-0 + (Matrix.of fun _ _ ↦ -(1 + 3 * z 0 ^ 2)) * W₀ t +
            W₀ t * (Matrix.of fun _ _ ↦ -(1 + 3 * z 0 ^ 2))ᵀ +
            coordJacobian (fun v ↦ F t z v w) u * Y t z +
            (Y t z)ᵀ * (coordJacobian (fun v ↦ F t z v w) u)ᵀ))
          1 1ᵀ (-((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))))
        (Matrix.fromRows ((1 * W₀ t + coordJacobian (fun v ↦ H t z v w) u * Y t z)ᵀ) 0ᵀ)
        (Matrix.fromRows ((1 * W₀ t + coordJacobian (fun v ↦ H t z v w) u * Y t z)ᵀ) 0ᵀ)ᵀ
        (-((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ≤ 0 := by
      rw [Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ h1pos, h1inv]
      have hschur1 :
          Matrix.fromBlocks
            ((-0 + (Matrix.of fun _ _ ↦ -(1 + 3 * z 0 ^ 2)) * W₀ t +
              W₀ t * (Matrix.of fun _ _ ↦ -(1 + 3 * z 0 ^ 2))ᵀ +
              coordJacobian (fun v ↦ F t z v w) u * Y t z +
              (Y t z)ᵀ * (coordJacobian (fun v ↦ F t z v w) u)ᵀ))
            1 1ᵀ (-((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) +
          Matrix.fromRows ((1 * W₀ t + coordJacobian (fun v ↦ H t z v w) u * Y t z)ᵀ) 0ᵀ *
            (1 : Matrix (Fin 1) (Fin 1) ℝ) * (Matrix.fromRows
              ((1 * W₀ t + coordJacobian (fun v ↦ H t z v w) u * Y t z)ᵀ) 0ᵀ)ᵀ =
          Matrix.fromBlocks ((-1 - 6 * (z 0) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 1 1ᵀ
            (-((1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
        simp only [Matrix.mul_one, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
        ext (a | a) (b | b) <;> fin_cases a <;> fin_cases b <;> simp [W₀, Y] ; ring
      rw [hschur1, Matrix.fromBlocks_le_zero_iff_of_posDef₂₂ _ _ h1pos, h1inv]
      have hschur2 : (-1 - 6 * (z 0) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) +
          (1 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
            (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ =
          (-6 * (z 0) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b; fin_cases a; fin_cases b; simp; ring
      rw [hschur2, Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
      refine ⟨Matrix.isSymm_one.smul _, fun v ↦ ?_⟩
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, dotProduct,
        Fin.sum_univ_one]
      nlinarith [sq_nonneg (z 0 * v 0)]
    simpa only [neg_smul] using hL'
  have hχStar_c : ContinuousOn χStar (Ici 0) := fun t ht ↦ (hχStar t ht).continuousWithinAt
  have hχ_c : ContinuousOn χ (Ici 0) := fun t ht ↦ (hχ t ht).continuousWithinAt
  have hμ' : ∀ t ∈ Ici (0 : ℝ),
      μ t = μStar t + straightLineFeedback (fun z ↦ Y t z * (W₀ t)⁻¹) (χStar t) (χ t) :=
    fun t ht ↦ by ext i; simp [Y, straightLineFeedback_def, hμ t ht, Matrix.mulVec]
  have hres := rvccm_l2_gain_of_blockLMI_const_metric (F := F) (H := H) hF_c1 hH_c1
    (W₀ := W₀) (fun _ _ ↦ contDiff_const) hW_bdd (Y := Y) (fun _ _ ↦ continuous_const)
    zero_lt_one hLMI hdStar hd hχStar hχ hχStar_c hχ_c (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hμ'
  have hβ : (fun x₁ x₂ : EuclideanSpace ℝ (Fin 1) ↦
      (1 : ℝ) * ((x₁ - x₂).ofLp ⬝ᵥ ((W₀ 0)⁻¹ *ᵥ (x₁ - x₂).ofLp))) =
      fun x₁ x₂ ↦ ‖x₁ - x₂‖ ^ 2 := by
    ext x₁ x₂
    rw [show (W₀ 0)⁻¹ = 1 from by simp [W₀], Matrix.one_mulVec, dotProduct_ofLp_self_eq_norm_sq,
      one_mul]
  rwa [hβ] at hres

/-- Sharpness witness for `HasL2GainBoundAt.add_pos`: the cascade/additive bound `α + γ` cannot
be sharpened to `Real.sqrt (α ^ 2 + γ ^ 2)` for any `α > 0`, `γ > 0`. -/
theorem hasL2GainBoundAt_add_pos_sharp {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∃ (z ζStar zStar d dStar : ℝ → ℝ) (β : ℝ → ℝ → ℝ),
      HasL2GainBoundAt z ζStar d dStar 0 0 α β ∧
      HasL2GainBoundAt ζStar zStar d dStar 0 0 γ β ∧
      ¬ HasL2GainBoundAt z zStar d dStar 0 0 (Real.sqrt (α ^ 2 + γ ^ 2)) β := by
  refine ⟨fun _ ↦ α + γ, fun _ ↦ γ, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0,
    ?_, ?_, ?_⟩
  · rw [hasL2GainBoundAt_iff]
    refine ⟨hα.le, fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun T hT ↦
      ⟨intervalIntegrable_const, intervalIntegrable_const, ?_⟩⟩
    simp only [sub_zero, add_sub_cancel_right, Real.norm_eq_abs, abs_of_pos hα, abs_one,
      one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_zero]
    ring_nf; exact le_rfl
  · rw [hasL2GainBoundAt_iff]
    refine ⟨hγ.le, fun _ ↦ rfl, fun _ _ ↦ le_rfl, fun T hT ↦
      ⟨intervalIntegrable_const, intervalIntegrable_const, ?_⟩⟩
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos hγ, abs_one, one_pow,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, add_zero]
    ring_nf; exact le_rfl
  · rw [hasL2GainBoundAt_iff]
    rintro ⟨_, _, _, h⟩
    have h1 := (h 1 zero_lt_one).2.2
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos (add_pos hα hγ), abs_one, one_pow,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, add_zero,
      Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + γ ^ 2)] at h1
    nlinarith [mul_pos hα hγ]

end Dynamics

end
