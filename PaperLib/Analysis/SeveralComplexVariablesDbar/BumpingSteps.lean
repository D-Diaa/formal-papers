module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingCalculus
public import PaperLib.Analysis.SeveralComplexVariablesDbar.AnalyticLojasiewicz
public import PaperLib.Analysis.SeveralComplexVariablesDbar.RegularLocus
public import PaperLib.Analysis.SeveralComplexVariablesDbar.ModelReduction

/-!
# Diederich–Fornæss Core Outward Bumping Perturbation

This module proves `core_bump_perturbation`: given a real-analytic graph `φ` and sums of squares
`G = ∑ F_ℓ^2 ≤ S = ∑ H_i^2` with `S(0) = 0` and `M ≥ 3`, the outward bumping function
`B = bumpFun M S G` vanishes to order `4 * M` at `0`, and for every `ε ∈ [0, 1]` the perturbed
graph `φ₁ = φ - ε * B` satisfies both a global outer-zone Levi lower bound
`redLevi φ₁ ≥ redLevi φ - C_out * ε * S^(2M) * ‖v'‖^2` and an inner-zone (`G ≤ (1/20) S^4`) Levi
lower bound `redLevi φ₁ ≥ redLevi φ + (1/4) * ε * S^(2M+4) * Q_F - C_in * ε * S^(2M+6) * ‖v'‖^2`.
-/

namespace Complex

open scoped Topology ComplexConjugate
open Set Filter Metric

@[expose] public section

section BumpingStepsSec

/-- Real part of the diagonal Levi form of a product `f * g`. -/
private lemma re_leviForm_mul_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f g : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : V) :
    (TauCeti.leviForm (fun y ↦ f y * g y) x v v).re =
      f x * (TauCeti.leviForm g x v v).re + g x * (TauCeti.leviForm f x v v).re +
      (1 / 2) * (conj (cdiff f x v) * cdiff g x v).re := by
  have h := TauCeti.leviForm_mul_apply hf hg v v
  change (TauCeti.leviForm (f * g) x v v).re = _
  rw [h]
  change (↑(f x) * TauCeti.leviForm g x v v + ↑(g x) * TauCeti.leviForm f x v v +
      (4 : ℂ)⁻¹ * (conj (cdiff f x v) * cdiff g x v + conj (cdiff g x v) * cdiff f x v)).re = _
  have hconj : (conj (cdiff g x v) * cdiff f x v).re = (conj (cdiff f x v) * cdiff g x v).re := by
    have : conj (conj (cdiff f x v) * cdiff g x v) = conj (cdiff g x v) * cdiff f x v := by
      rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    rw [← this, Complex.conj_re]
  have hsum : (conj (cdiff f x v) * cdiff g x v + conj (cdiff g x v) * cdiff f x v).re =
      2 * (conj (cdiff f x v) * cdiff g x v).re := by
    rw [Complex.add_re, hconj]; ring
  have h4re : ((4 : ℂ)⁻¹).re = 1 / 4 := by norm_num [Complex.inv_re]
  have h4im : ((4 : ℂ)⁻¹).im = 0 := by norm_num [Complex.inv_im]
  rw [Complex.add_re, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
    h4re, h4im, hsum]
  ring

/-- Square-root-free AM–GM inequality: if `t^2 ≤ u * v` with `0 ≤ u, v`, then
`t ≤ (1 / 4) * u + v`. -/
private lemma le_quarter_add_of_sq_le_mul {t u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : t ^ 2 ≤ u * v) : t ≤ (1 / 4) * u + v := by
  nlinarith [sq_nonneg ((1 / 4) * u - v), sq_nonneg (t - ((1 / 4) * u + v))]

/-- Uniform operator-norm bounds on `cdiff` and `TauCeti.leviForm` of a real-analytic function on a
strictly smaller ball. -/
private lemma exists_cdiff_leviForm_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℝ V] {ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    {f : V → ℝ} (hf : AnalyticOnNhd ℝ f (ball (0 : V) ρ)) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ w ∈ closedBall (0 : V) r, ∀ u : V, ‖cdiff f w u‖ ≤ K * ‖u‖) ∧
      (∀ w ∈ closedBall (0 : V) r, ∀ u v : V, ‖TauCeti.leviForm f w u v‖ ≤ K * ‖u‖ * ‖v‖) := by
  have hcomp : IsCompact (closedBall (0 : V) r) := isCompact_closedBall 0 r
  have hne : (closedBall (0 : V) r).Nonempty := ⟨0, mem_closedBall_self hr.le⟩
  have hsub : closedBall (0 : V) r ⊆ ball (0 : V) ρ := closedBall_subset_ball hrρ
  have hcont1 : ContinuousOn (fun w ↦ ‖fderiv ℝ f w‖) (closedBall (0 : V) r) :=
    fun w hw ↦ (hf w (hsub hw)).fderiv.continuousAt.norm.continuousWithinAt
  have hcont2 : ContinuousOn (fun w ↦ ‖fderiv ℝ (fderiv ℝ f) w‖) (closedBall (0 : V) r) :=
    fun w hw ↦ (hf w (hsub hw)).fderiv.fderiv.continuousAt.norm.continuousWithinAt
  obtain ⟨w₁, -, hw₁⟩ := hcomp.exists_isMaxOn hne hcont1
  obtain ⟨w₂, -, hw₂⟩ := hcomp.exists_isMaxOn hne hcont2
  let K : ℝ := 2 * ‖fderiv ℝ f w₁‖ + 4 * ‖fderiv ℝ (fderiv ℝ f) w₂‖
  refine ⟨K, by positivity, fun w hw u ↦ ?_, fun w hw u v ↦ ?_⟩
  · have h1 : ‖fderiv ℝ f w‖ ≤ ‖fderiv ℝ f w₁‖ := hw₁ hw
    have hcd := norm_cdiff_le f w u
    have hK : 2 * ‖fderiv ℝ f w‖ ≤ K := by
      dsimp only [K]; linarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) w₂)]
    exact hcd.trans (mul_le_mul_of_nonneg_right hK (norm_nonneg u))
  · have h2 : ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ ‖fderiv ℝ (fderiv ℝ f) w₂‖ := hw₂ hw
    let H := fderiv ℝ (fderiv ℝ f) w
    have hHnn : 0 ≤ ‖H‖ * ‖u‖ * ‖v‖ := by positivity
    have hH : ∀ a b : V, |H a b| ≤ ‖H‖ * ‖a‖ * ‖b‖ := fun a b ↦ by
      calc |H a b| = ‖(H a) b‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H a‖ * ‖b‖ := (H a).le_opNorm b
        _ ≤ (‖H‖ * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right (H.le_opNorm a) (norm_nonneg b)
    have hre : |(TauCeti.leviForm f w u v).re| ≤ ‖H‖ * ‖u‖ * ‖v‖ := by
      have heq : (TauCeti.leviForm f w u v).re = (1 / 4) * (H u v + H (I • u) (I • v)) := by
        simp [TauCeti.leviForm_def, LinearMap.BilinForm.leviForm_apply, H]
      rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
      have htri := abs_add_le (H u v) (H (I • u) (I • v))
      have h1 := hH u v
      have h2' : |H (I • u) (I • v)| ≤ ‖H‖ * ‖u‖ * ‖v‖ := by
        simpa [norm_smul, norm_I] using hH (I • u) (I • v)
      linarith
    have him : |(TauCeti.leviForm f w u v).im| ≤ ‖H‖ * ‖u‖ * ‖v‖ := by
      have heq : (TauCeti.leviForm f w u v).im = (1 / 4) * (H (I • u) v - H u (I • v)) := by
        simp [TauCeti.leviForm_def, LinearMap.BilinForm.leviForm_apply, H]
      rw [heq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 4)]
      have htri := abs_sub (H (I • u) v) (H u (I • v))
      have h1 : |H (I • u) v| ≤ ‖H‖ * ‖u‖ * ‖v‖ := by
        simpa [norm_smul, norm_I] using hH (I • u) v
      have h2' : |H u (I • v)| ≤ ‖H‖ * ‖u‖ * ‖v‖ := by
        simpa [norm_smul, norm_I] using hH u (I • v)
      linarith
    have hcn : ‖TauCeti.leviForm f w u v‖ ≤
        |(TauCeti.leviForm f w u v).re| + |(TauCeti.leviForm f w u v).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    have hK : 2 * ‖H‖ ≤ K := by
      dsimp only [K, H]
      linarith [h2, norm_nonneg (fderiv ℝ f w₁), norm_nonneg (fderiv ℝ (fderiv ℝ f) w₂)]
    have huv : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc ‖TauCeti.leviForm f w u v‖ ≤ 2 * ‖H‖ * (‖u‖ * ‖v‖) := by linarith
      _ ≤ K * (‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hK huv
      _ = K * ‖u‖ * ‖v‖ := by ring

/-- Exact tangent-lift shift formula for a perturbed graph `φ₁ = φ - ε * B`:
`tangLift φ₁ q v' = tangLift φ q v' + δ • single 0 1` where
`δ = ε * (normalCoeff φ₁ q)⁻¹ * cdiff (B ∘ imTailCLM m) (liftZeroCLM m q) (tangLift φ q v')`. -/
private lemma tangLift_sub_eq_smul_single_zero {m : ℕ} {ρ : ℝ}
    {φ B : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hB : AnalyticOnNhd ℝ B (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (ε : ℝ) {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))}
    (hq : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2))
    (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    let φ₁ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun p ↦ φ p - ε * B p
    let δ : ℂ := (ε : ℂ) * (normalCoeff φ₁ q)⁻¹ *
      cdiff (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v')
    tangLift φ₁ q v' = tangLift φ q v' + δ • EuclideanSpace.single 0 1 := by
  intro φ₁ δ
  have hφ₁ : AnalyticOnNhd ℝ φ₁ (ball 0 ρ) := fun p hp ↦
    (hφ p hp).sub (analyticAt_const.mul (hB p hp))
  have ha1 : normalCoeff φ₁ q ≠ 0 := by
    intro hz
    have := one_le_norm_normalCoeff hφ₁ hq
    rw [hz, norm_zero] at this; linarith
  have hw : liftZeroCLM m q ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ :=
    liftZeroCLM_mem_ball hq
  have hr_diff : DifferentiableAt ℝ (graphDefFn φ) (liftZeroCLM m q) :=
    (analyticOnNhd_graphDefFn hφ _ hw).differentiableAt
  have hq_ρ : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ := by
    rw [mem_ball_zero_iff] at hq ⊢; linarith [norm_nonneg q]
  have hBt_diff : DifferentiableAt ℝ (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) :=
    ((hB q hq_ρ).comp_of_eq ((imTailCLM m).analyticAt _)
      (imTailCLM_liftZeroCLM m q)).differentiableAt
  have hgr1 : graphDefFn φ₁ = fun z ↦ graphDefFn φ z - ε * B (imTailCLM m z) := by
    funext z; simp only [graphDefFn_apply, φ₁, imTailCLM_apply]; ring
  have hcd1 : ∀ u : EuclideanSpace ℂ (Fin (m + 2)),
      cdiff (graphDefFn φ₁) (liftZeroCLM m q) u =
        cdiff (graphDefFn φ) (liftZeroCLM m q) u -
          (ε : ℂ) * cdiff (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) u := fun u ↦ by
    have hfd : fderiv ℝ (graphDefFn φ₁) (liftZeroCLM m q) =
        fderiv ℝ (graphDefFn φ) (liftZeroCLM m q) -
          ε • fderiv ℝ (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) := by
      rw [hgr1]
      exact (hr_diff.hasFDerivAt.sub (hBt_diff.hasFDerivAt.const_mul ε)).fderiv
    simp only [cdiff_apply, hfd, sub_apply, smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hcd_tang : cdiff (graphDefFn φ) (liftZeroCLM m q) (tangLift φ q v') = 0 := by
    have h := cdiff_graphDefFn_tangLift hφ (w := liftZeroCLM m q)
      (by simpa [imTailCLM_liftZeroCLM] using hq) v'
    rwa [imTailCLM_liftZeroCLM] at h
  have hcd_sum : cdiff (graphDefFn φ₁) (liftZeroCLM m q)
      (tangLift φ q v' + δ • EuclideanSpace.single 0 1) = 0 := by
    rw [map_add, map_smul, smul_eq_mul, hcd1 (tangLift φ q v'), hcd_tang, zero_sub]
    change -((ε : ℂ) * cdiff (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v')) +
      δ * normalCoeff φ₁ q = 0
    dsimp only [δ]
    calc -((ε : ℂ) * cdiff (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v')) +
          (ε : ℂ) * (normalCoeff φ₁ q)⁻¹ *
            cdiff (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v') *
            normalCoeff φ₁ q
        = -((ε : ℂ) * cdiff (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v')) +
          (ε : ℂ) * cdiff (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) (tangLift φ q v') *
            ((normalCoeff φ₁ q)⁻¹ * normalCoeff φ₁ q) := by ring
      _ = 0 := by rw [inv_mul_cancel₀ ha1, mul_one]; ring
  have htail : euclideanTail (tangLift φ q v' + δ • EuclideanSpace.single 0 1) = v' := by
    rw [euclideanTail_add, euclideanTail_smul, euclideanTail_single_zero, smul_zero, add_zero,
      tangLift_apply, euclideanTail_sub, euclideanTail_smul, euclideanTail_single_zero,
      smul_zero, sub_zero, euclideanTail_tailEmb]
  have heq := eq_tangLift_of_cdiff_eq_zero hφ₁
    (w := liftZeroCLM m q) (by simpa [imTailCLM_liftZeroCLM] using hq) hcd_sum
  simpa only [imTailCLM_liftZeroCLM, htail] using heq.symm

/-- `IsBigO` bound for a sum of squares vanishing at `0`: `∑ (H i q)^2 = O(‖q‖^2)`. -/
private lemma isBigO_sum_sq_of_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {H : ι → E → ℝ} (hH : ∀ i, AnalyticAt ℝ (H i) 0)
    (h0 : (∑ i : ι, (H i 0) ^ 2) = 0) :
    Asymptotics.IsBigO (𝓝 (0 : E)) (fun q ↦ ∑ i : ι, (H i q) ^ 2) (fun q ↦ ‖q‖ ^ 2) := by
  have hHi0 : ∀ i : ι, H i 0 = 0 := fun i ↦ by
    have hle : (H i 0) ^ 2 ≤ ∑ j : ι, (H j 0) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (H j 0)) (Finset.mem_univ i)
    nlinarith [sq_nonneg (H i 0)]
  have hterm : ∀ i : ι,
      Asymptotics.IsBigO (𝓝 (0 : E)) (fun q ↦ (H i q) ^ 2) (fun q ↦ ‖q‖ ^ 2) := fun i ↦ by
    have h1 : Asymptotics.IsBigO (𝓝 (0 : E)) (fun q ↦ H i q) (fun q ↦ ‖q‖) := by
      have hd := (hH i).differentiableAt.hasFDerivAt.isBigO_sub.norm_right
      simpa [hHi0 i] using hd
    simpa [pow_two] using h1.mul h1
  have hsum := Asymptotics.IsBigO.sum (s := (Finset.univ : Finset ι)) fun i _ ↦ hterm i
  exact hsum.congr_left fun q ↦ Finset.sum_apply q _ _

/-- Quadratic shift bound for `TauCeti.leviForm f w (u + δ • e₀) (u + δ • e₀).re`. -/
private lemma leviForm_shift_diff_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℝ} {w u e₀ : V} {δ : ℂ} {K Ku nv : ℝ}
    (hf2 : ContDiffAt ℝ 2 f w) (hK : 0 ≤ K) (he0 : ‖e₀‖ = 1) (hu : ‖u‖ ≤ Ku * nv)
    (hKf : ∀ a b : V, ‖TauCeti.leviForm f w a b‖ ≤ K * ‖a‖ * ‖b‖) :
    |(TauCeti.leviForm f w (u + δ • e₀) (u + δ • e₀)).re - (TauCeti.leviForm f w u u).re| ≤
      2 * K * Ku * ‖δ‖ * nv + K * ‖δ‖ ^ 2 := by
  have hsymm := TauCeti.isSymm_leviForm hf2
  let L := TauCeti.leviForm f w
  have hLu_e0 : L u e₀ = conj (L e₀ u) := (hsymm.eq e₀ u).symm
  have hself_e0 : L e₀ e₀ = ((L e₀ e₀).re : ℂ) := by
    rw [TauCeti.leviForm_apply_self hf2]; simp
  have hexp : L (u + δ • e₀) (u + δ • e₀) = L u u + δ * conj (L e₀ u) + conj δ * L e₀ u +
      ((‖δ‖ ^ 2 : ℝ) : ℂ) * ((L e₀ e₀).re : ℂ) := by
    have hcd : δ * conj δ = ((‖δ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hadd : L (u + δ • e₀) (u + δ • e₀) =
        L u u + conj δ * L e₀ u + δ * (L u e₀ + conj δ * L e₀ e₀) := by
      simp only [L, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
        RingHom.id_apply, smul_eq_mul]
    rw [hadd, hLu_e0, mul_add, ← mul_assoc, hcd]
    conv_lhs => rw [hself_e0]
    ring
  have hre_sub : (L (u + δ • e₀) (u + δ • e₀)).re - (L u u).re =
      2 * (conj δ * L e₀ u).re + ‖δ‖ ^ 2 * (L e₀ e₀).re := by
    have hconj_eq : (δ * conj (L e₀ u)).re = (conj δ * L e₀ u).re := by
      have : conj (conj δ * L e₀ u) = δ * conj (L e₀ u) := by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [← this, Complex.conj_re]
    rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, hconj_eq, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  rw [show (TauCeti.leviForm f w (u + δ • e₀) (u + δ • e₀)).re - (TauCeti.leviForm f w u u).re =
    (L (u + δ • e₀) (u + δ • e₀)).re - (L u u).re from rfl, hre_sub]
  calc |2 * (conj δ * L e₀ u).re + ‖δ‖ ^ 2 * (L e₀ e₀).re|
      ≤ |2 * (conj δ * L e₀ u).re| + |‖δ‖ ^ 2 * (L e₀ e₀).re| := abs_add_le _ _
    _ = 2 * |(conj δ * L e₀ u).re| + ‖δ‖ ^ 2 * |(L e₀ e₀).re| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_mul, abs_of_nonneg (sq_nonneg ‖δ‖)]
    _ ≤ 2 * ‖conj δ * L e₀ u‖ + ‖δ‖ ^ 2 * ‖L e₀ e₀‖ := by
          gcongr <;> exact Complex.abs_re_le_norm _
    _ = 2 * (‖δ‖ * ‖L e₀ u‖) + ‖δ‖ ^ 2 * ‖L e₀ e₀‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ 2 * (‖δ‖ * (K * ‖e₀‖ * ‖u‖)) + ‖δ‖ ^ 2 * (K * ‖e₀‖ * ‖e₀‖) := by
          gcongr
          · exact hKf e₀ u
          · exact hKf e₀ e₀
    _ ≤ 2 * (‖δ‖ * (K * 1 * (Ku * nv))) + ‖δ‖ ^ 2 * (K * 1 * 1) := by
          rw [he0]; gcongr
    _ = 2 * K * Ku * ‖δ‖ * nv + K * ‖δ‖ ^ 2 := by ring

/-- Upper bound on `|(TauCeti.leviForm (St ^ n) w u u).re|` (`n ≥ 2`) in terms of `A = St w`. -/
private lemma leviForm_pow_re_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {St : V → ℝ} {w u : V} {K_LS K_Hsum nv : ℝ} (hSt_c2 : ContDiffAt ℝ 2 St w)
    (hA_nn : 0 ≤ St w) (_hK_LS : 0 ≤ K_LS) (_hK_Hsum : 0 ≤ K_Hsum) (_hnv : 0 ≤ nv)
    (hLS : |(TauCeti.leviForm St w u u).re| ≤ K_LS * nv ^ 2)
    (hdS_sq : ‖cdiff St w u‖ ^ 2 ≤ K_Hsum * St w * nv ^ 2)
    {n : ℕ} (hn : 2 ≤ n) :
    |(TauCeti.leviForm (fun z ↦ St z ^ n) w u u).re| ≤
      ((n : ℝ) * K_LS + (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * K_Hsum) *
        St w ^ (n - 1) * nv ^ 2 := by
  set A := St w
  have hl := leviForm_pow_apply hSt_c2 hn u u
  have hconj : conj (cdiff St w u) * cdiff St w u = ((‖cdiff St w u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hconj] at hl
  have h4re : ((4 : ℂ)⁻¹).re = 1 / 4 := by norm_num [Complex.inv_re]
  have h4im : ((4 : ℂ)⁻¹).im = 0 := by norm_num [Complex.inv_im]
  have hre : (TauCeti.leviForm (fun z ↦ St z ^ n) w u u).re =
      (n : ℝ) * A ^ (n - 1) * (TauCeti.leviForm St w u u).re +
      (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * A ^ (n - 2) * ‖cdiff St w u‖ ^ 2 := by
    have h := congrArg Complex.re hl
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h4re, h4im] at h
    change _ = _ at h
    linarith
  have hA_pow : A ^ (n - 2) * A = A ^ (n - 1) := by rw [← pow_succ]; congr 1; omega
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [hre]
  calc |(n : ℝ) * A ^ (n - 1) * (TauCeti.leviForm St w u u).re +
          (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * A ^ (n - 2) * ‖cdiff St w u‖ ^ 2|
      ≤ |(n : ℝ) * A ^ (n - 1) * (TauCeti.leviForm St w u u).re| +
        |(1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * A ^ (n - 2) * ‖cdiff St w u‖ ^ 2| := abs_add_le _ _
    _ = (n : ℝ) * A ^ (n - 1) * |(TauCeti.leviForm St w u u).re| +
        (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * A ^ (n - 2) * ‖cdiff St w u‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * A ^ (n - 1)),
            abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * A ^ (n - 2) * ‖cdiff St w u‖ ^ 2)]
    _ ≤ (n : ℝ) * A ^ (n - 1) * (K_LS * nv ^ 2) +
        (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * A ^ (n - 2) * (K_Hsum * A * nv ^ 2) := by gcongr
    _ = (n : ℝ) * K_LS * A ^ (n - 1) * nv ^ 2 +
        (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * K_Hsum * (A ^ (n - 2) * A) * nv ^ 2 := by ring
    _ = ((n : ℝ) * K_LS + (1 / 4) * (n : ℝ) * ((n : ℝ) - 1) * K_Hsum) * A ^ (n - 1) * nv ^ 2 := by
          rw [hA_pow]; ring

/-- Exact `cdiff` expansion of `bumpFun M St Gt` at `(w, u)`. -/
private lemma cdiff_bump_expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {St Gt : V → ℝ} {w u : V} (hSt : DifferentiableAt ℝ St w) (hGt : DifferentiableAt ℝ Gt w)
    (M : ℕ) :
    cdiff (bumpFun M St Gt) w u =
      (((2 * M + 8 : ℕ) : ℝ) * St w ^ (2 * M + 7) : ℂ) * cdiff St w u -
      (2 : ℂ) * ((((2 * M + 4 : ℕ) : ℝ) * St w ^ (2 * M + 3) * Gt w : ℂ) * cdiff St w u +
        (St w ^ (2 * M + 4) : ℂ) * cdiff Gt w u) +
      (3 / 2 : ℂ) * ((((2 * M : ℕ) : ℝ) * St w ^ (2 * M - 1) * Gt w ^ 2 : ℂ) * cdiff St w u +
        (2 * St w ^ (2 * M) * Gt w : ℂ) * cdiff Gt w u) := by
  have hBt_exp : bumpFun M St Gt = fun z ↦
      St z ^ (2 * M + 8) - 2 * (St z ^ (2 * M + 4) * Gt z) +
        (3 / 2) * (St z ^ (2 * M) * Gt z ^ 2) := funext fun z ↦ bumpFun_expand M St Gt z
  have h1d : DifferentiableAt ℝ (fun z ↦ St z ^ (2 * M + 8)) w := hSt.pow _
  have h2d : DifferentiableAt ℝ (fun z ↦ St z ^ (2 * M + 4) * Gt z) w := (hSt.pow _).mul hGt
  have h3d : DifferentiableAt ℝ (fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w :=
    (hSt.pow _).mul (hGt.pow 2)
  have hfd_B : fderiv ℝ (bumpFun M St Gt) w =
      fderiv ℝ (fun z ↦ St z ^ (2 * M + 8)) w -
      (2 : ℝ) • fderiv ℝ (fun z ↦ St z ^ (2 * M + 4) * Gt z) w +
      (3 / 2 : ℝ) • fderiv ℝ (fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w := by
    rw [hBt_exp]
    exact (((h1d.hasFDerivAt.sub (h2d.hasFDerivAt.const_mul 2)).add
      (h3d.hasFDerivAt.const_mul (3 / 2)))).fderiv
  have hcd_lin : cdiff (bumpFun M St Gt) w u =
      cdiff (fun z ↦ St z ^ (2 * M + 8)) w u -
      (2 : ℂ) * cdiff (fun z ↦ St z ^ (2 * M + 4) * Gt z) w u +
      (3 / 2 : ℂ) * cdiff (fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w u := by
    simp only [cdiff_apply, hfd_B, add_apply, sub_apply, smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_div]
    ring
  have hm1 : cdiff (fun z ↦ St z ^ (2 * M + 4) * Gt z) w u =
      (St w ^ (2 * M + 4) : ℂ) * cdiff Gt w u +
        (Gt w : ℂ) * cdiff (fun z ↦ St z ^ (2 * M + 4)) w u := by
    have h := cdiff_mul_apply (f := fun z ↦ St z ^ (2 * M + 4)) (g := Gt) (hSt.pow _) hGt u
    rw [Complex.ofReal_pow] at h; exact h
  have hm2 : cdiff (fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w u =
      (St w ^ (2 * M) : ℂ) * cdiff (fun z ↦ Gt z ^ 2) w u +
        (Gt w ^ 2 : ℂ) * cdiff (fun z ↦ St z ^ (2 * M)) w u := by
    have h := cdiff_mul_apply (f := fun z ↦ St z ^ (2 * M)) (g := fun z ↦ Gt z ^ 2)
      (hSt.pow _) (hGt.pow 2) u
    rw [Complex.ofReal_pow, Complex.ofReal_pow] at h; exact h
  rw [hcd_lin, hm1, hm2, cdiff_pow_apply hSt (2 * M + 8) u, cdiff_pow_apply hSt (2 * M + 4) u,
    cdiff_pow_apply hSt (2 * M) u, cdiff_pow_apply hGt 2 u]
  simp only [show 2 - 1 = 1 by rfl, pow_one]
  push_cast; ring

/-- Exact expansion of `-(TauCeti.leviForm (bumpFun M St Gt) w u u).re`. -/
private lemma neg_re_leviForm_bump_expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {St Gt : V → ℝ} {w u : V} (hSt : ContDiffAt ℝ 2 St w) (hGt : ContDiffAt ℝ 2 Gt w) (M : ℕ) :
    -(TauCeti.leviForm (bumpFun M St Gt) w u u).re =
      -(TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 8)) w u u).re +
      2 * (St w ^ (2 * M + 4) * (TauCeti.leviForm Gt w u u).re +
        Gt w * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4)) w u u).re +
        (1 / 2) * (conj (cdiff (fun z ↦ St z ^ (2 * M + 4)) w u) * cdiff Gt w u).re) -
      (3 / 2) * (St w ^ (2 * M) * (2 * Gt w * (TauCeti.leviForm Gt w u u).re +
          (1 / 2) * ‖cdiff Gt w u‖ ^ 2) +
        Gt w ^ 2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re +
        (1 / 2) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
          cdiff (fun z ↦ Gt z ^ 2) w u).re) := by
  let f1 : V → ℝ := fun z ↦ St z ^ (2 * M + 8)
  let f2 : V → ℝ := (-2 : ℝ) • (fun z ↦ St z ^ (2 * M + 4) * Gt z)
  let f3 : V → ℝ := (3 / 2 : ℝ) • (fun z ↦ St z ^ (2 * M) * Gt z ^ 2)
  have h1c : ContDiffAt ℝ 2 f1 w := hSt.pow _
  have h2c : ContDiffAt ℝ 2 (fun z ↦ St z ^ (2 * M + 4) * Gt z) w := (hSt.pow _).mul hGt
  have h3c : ContDiffAt ℝ 2 (fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w :=
    (hSt.pow _).mul (hGt.pow 2)
  have hBt_add : bumpFun M St Gt = f1 + (f2 + f3) := by
    funext z; rw [bumpFun_expand]; simp [f1, f2, f3, Pi.add_apply]; ring
  have hL_sum : (TauCeti.leviForm (bumpFun M St Gt) w u u).re =
      (TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 8)) w u u).re -
      2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4) * Gt z) w u u).re +
      (3 / 2) * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w u u).re := by
    have h2s : ContDiffAt ℝ 2 f2 w := h2c.const_smul (-2 : ℝ)
    have h3s : ContDiffAt ℝ 2 f3 w := h3c.const_smul (3 / 2 : ℝ)
    have h23 : ContDiffAt ℝ 2 (f2 + f3) w := h2s.add h3s
    rw [hBt_add, TauCeti.leviForm_add h1c h23, TauCeti.leviForm_add h2s h3s]
    have hl2 : TauCeti.leviForm f2 w =
        ((-2 : ℝ) : ℂ) • TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4) * Gt z) w :=
      TauCeti.leviForm_smul (-2 : ℝ) (f := fun z ↦ St z ^ (2 * M + 4) * Gt z) w
    have hl3 : TauCeti.leviForm f3 w =
        ((3 / 2 : ℝ) : ℂ) • TauCeti.leviForm (fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w :=
      TauCeti.leviForm_smul (3 / 2 : ℝ) (f := fun z ↦ St z ^ (2 * M) * Gt z ^ 2) w
    rw [hl2, hl3]
    simp only [f1, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hLG2 : (TauCeti.leviForm (fun z ↦ Gt z ^ 2) w u u).re =
      2 * Gt w * (TauCeti.leviForm Gt w u u).re + (1 / 2) * ‖cdiff Gt w u‖ ^ 2 := by
    have hl := leviForm_pow_apply hGt le_rfl u u
    have hconj : conj (cdiff Gt w u) * cdiff Gt w u = ((‖cdiff Gt w u‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hconj] at hl
    have h4re : ((4 : ℂ)⁻¹).re = 1 / 4 := by norm_num [Complex.inv_re]
    have h4im : ((4 : ℂ)⁻¹).im = 0 := by norm_num [Complex.inv_im]
    have hre := congrArg Complex.re hl
    simp only [show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl, pow_one, pow_zero, mul_one,
      Nat.cast_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, h4re, h4im] at hre
    linarith
  have hmul2 := re_leviForm_mul_self (hSt.pow (2 * M + 4)) hGt u
  have hmul3 := re_leviForm_mul_self (hSt.pow (2 * M)) (hGt.pow 2) u
  rw [hL_sum, hmul2, hmul3, hLG2]
  ring

/-- Outer-zone bound on `‖cdiff (bumpFun M St Gt) w u‖`. -/
private lemma cdiff_bump_outer_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {St Gt : V → ℝ} {w u : V} {M : ℕ} (hM : 3 ≤ M)
    (hSt : DifferentiableAt ℝ St w) (hGt : DifferentiableAt ℝ Gt w)
    {K_dS K_dG nv : ℝ} (_hKdS : 0 ≤ K_dS) (_hKdG : 0 ≤ K_dG) (_hnv : 0 ≤ nv)
    (hA0 : 0 ≤ St w) (hA1 : St w ≤ 1) (hg0 : 0 ≤ Gt w) (hgA : Gt w ≤ St w)
    (hdS : ‖cdiff St w u‖ ≤ K_dS * nv) (hdG : ‖cdiff Gt w u‖ ≤ K_dG * nv) :
    ‖cdiff (bumpFun M St Gt) w u‖ ≤
      ((2 * (M : ℝ) + 8) * K_dS + 2 * (2 * (M : ℝ) + 4) * K_dS + 2 * K_dG +
        3 * (M : ℝ) * K_dS + 3 * K_dG) * St w ^ (2 * M) * nv := by
  rw [cdiff_bump_expand hSt hGt M]
  set A := St w; set g := Gt w; set Mr : ℝ := (M : ℝ)
  have hpow : ∀ {a b : ℕ}, a ≤ b → A ^ b ≤ A ^ a := fun h ↦ pow_le_pow_of_le_one hA0 hA1 h
  have ht1 : ‖(((2 * M + 8 : ℕ) : ℝ) * A ^ (2 * M + 7) : ℂ) * cdiff St w u‖ ≤
      (2 * Mr + 8) * K_dS * A ^ (2 * M) * nv := by
    simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hA0]
    rw [show ((2 * M + 8 : ℕ) : ℝ) = 2 * Mr + 8 by push_cast [Mr]; ring]
    have hp := hpow (show 2 * M ≤ 2 * M + 7 by omega)
    calc (2 * Mr + 8) * A ^ (2 * M + 7) * ‖cdiff St w u‖
        ≤ (2 * Mr + 8) * A ^ (2 * M) * (K_dS * nv) := by gcongr
      _ = (2 * Mr + 8) * K_dS * A ^ (2 * M) * nv := by ring
  have ht2 : ‖(2 : ℂ) * ((((2 * M + 4 : ℕ) : ℝ) * A ^ (2 * M + 3) * g : ℂ) * cdiff St w u +
      (A ^ (2 * M + 4) : ℂ) * cdiff Gt w u)‖ ≤
      (2 * (2 * Mr + 4) * K_dS + 2 * K_dG) * A ^ (2 * M) * nv := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have ha := norm_add_le
      ((((2 * M + 4 : ℕ) : ℝ) * A ^ (2 * M + 3) * g : ℂ) * cdiff St w u)
      ((A ^ (2 * M + 4) : ℂ) * cdiff Gt w u)
    have h1 : ‖(((2 * M + 4 : ℕ) : ℝ) * A ^ (2 * M + 3) * g : ℂ) * cdiff St w u‖ ≤
        (2 * Mr + 4) * K_dS * A ^ (2 * M) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_natCast,
        Real.norm_of_nonneg hA0, Real.norm_of_nonneg hg0]
      rw [show ((2 * M + 4 : ℕ) : ℝ) = 2 * Mr + 4 by push_cast [Mr]; ring]
      have hAg : A ^ (2 * M + 3) * g ≤ A ^ (2 * M) := by
        calc A ^ (2 * M + 3) * g ≤ A ^ (2 * M + 3) * A := by gcongr
          _ = A ^ (2 * M + 4) := by rw [← pow_succ]
          _ ≤ A ^ (2 * M) := hpow (by omega)
      calc (2 * Mr + 4) * A ^ (2 * M + 3) * g * ‖cdiff St w u‖
          = (2 * Mr + 4) * (A ^ (2 * M + 3) * g) * ‖cdiff St w u‖ := by ring
        _ ≤ (2 * Mr + 4) * A ^ (2 * M) * (K_dS * nv) := by gcongr
        _ = (2 * Mr + 4) * K_dS * A ^ (2 * M) * nv := by ring
    have h2 : ‖(A ^ (2 * M + 4) : ℂ) * cdiff Gt w u‖ ≤ K_dG * A ^ (2 * M) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg hA0]
      have hp := hpow (show 2 * M ≤ 2 * M + 4 by omega)
      calc A ^ (2 * M + 4) * ‖cdiff Gt w u‖ ≤ A ^ (2 * M) * (K_dG * nv) := by gcongr
        _ = K_dG * A ^ (2 * M) * nv := by ring
    linarith
  have ht3 : ‖(3 / 2 : ℂ) * ((((2 * M : ℕ) : ℝ) * A ^ (2 * M - 1) * g ^ 2 : ℂ) * cdiff St w u +
      (2 * A ^ (2 * M) * g : ℂ) * cdiff Gt w u)‖ ≤
      (3 * Mr * K_dS + 3 * K_dG) * A ^ (2 * M) * nv := by
    rw [norm_mul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    have ha := norm_add_le
      ((((2 * M : ℕ) : ℝ) * A ^ (2 * M - 1) * g ^ 2 : ℂ) * cdiff St w u)
      ((2 * A ^ (2 * M) * g : ℂ) * cdiff Gt w u)
    have h1 : ‖(((2 * M : ℕ) : ℝ) * A ^ (2 * M - 1) * g ^ 2 : ℂ) * cdiff St w u‖ ≤
        2 * Mr * K_dS * A ^ (2 * M) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_natCast,
        Real.norm_of_nonneg hA0, Real.norm_of_nonneg hg0]
      rw [show ((2 * M : ℕ) : ℝ) = 2 * Mr by push_cast [Mr]; ring]
      have hAg2 : A ^ (2 * M - 1) * g ^ 2 ≤ A ^ (2 * M) := by
        calc A ^ (2 * M - 1) * g ^ 2 ≤ A ^ (2 * M - 1) * A ^ 2 := by gcongr
          _ = A ^ (2 * M + 1) := by rw [← pow_add]; congr 1; omega
          _ ≤ A ^ (2 * M) := hpow (by omega)
      calc 2 * Mr * A ^ (2 * M - 1) * g ^ 2 * ‖cdiff St w u‖
          = 2 * Mr * (A ^ (2 * M - 1) * g ^ 2) * ‖cdiff St w u‖ := by ring
        _ ≤ 2 * Mr * A ^ (2 * M) * (K_dS * nv) := by gcongr
        _ = 2 * Mr * K_dS * A ^ (2 * M) * nv := by ring
    have h2 : ‖(2 * A ^ (2 * M) * g : ℂ) * cdiff Gt w u‖ ≤ 2 * K_dG * A ^ (2 * M) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg hA0,
        Real.norm_of_nonneg hg0]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hg1 : g ≤ 1 := hgA.trans hA1
      calc 2 * A ^ (2 * M) * g * ‖cdiff Gt w u‖ ≤ 2 * A ^ (2 * M) * 1 * (K_dG * nv) := by gcongr
        _ = 2 * K_dG * A ^ (2 * M) * nv := by ring
    linarith
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  linarith

/-- Outer-zone bound on `|(TauCeti.leviForm (bumpFun M St Gt) w u u).re|`. -/
private lemma leviForm_bump_outer_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {St Gt : V → ℝ} {w u : V} {M : ℕ} (hM : 3 ≤ M)
    (hSt : ContDiffAt ℝ 2 St w) (hGt : ContDiffAt ℝ 2 Gt w)
    {K_LS K_LG K_Hsum K_dS K_dG nv : ℝ}
    (hKLS : 0 ≤ K_LS) (_hKLG : 0 ≤ K_LG) (hKH : 0 ≤ K_Hsum)
    (hKdS : 0 ≤ K_dS) (_hKdG : 0 ≤ K_dG) (hnv : 0 ≤ nv)
    (hA0 : 0 ≤ St w) (hA1 : St w ≤ 1) (hg0 : 0 ≤ Gt w) (hgA : Gt w ≤ St w)
    (hLS : |(TauCeti.leviForm St w u u).re| ≤ K_LS * nv ^ 2)
    (hLG : |(TauCeti.leviForm Gt w u u).re| ≤ K_LG * nv ^ 2)
    (hdS_sq : ‖cdiff St w u‖ ^ 2 ≤ K_Hsum * St w * nv ^ 2)
    (hdS : ‖cdiff St w u‖ ≤ K_dS * nv) (hdG : ‖cdiff Gt w u‖ ≤ K_dG * nv) :
    |(TauCeti.leviForm (bumpFun M St Gt) w u u).re| ≤
      (((2 * (M : ℝ) + 8) * K_LS + (1 / 4) * (2 * (M : ℝ) + 8) * (2 * (M : ℝ) + 7) * K_Hsum) +
       (2 * K_LG + 2 * ((2 * (M : ℝ) + 4) * K_LS +
          (1 / 4) * (2 * (M : ℝ) + 4) * (2 * (M : ℝ) + 3) * K_Hsum) +
        (2 * (M : ℝ) + 4) * K_dS * K_dG) +
       ((3 / 2) * (2 * K_LG + (1 / 2) * K_dG ^ 2) +
        (3 / 2) * (2 * (M : ℝ) * K_LS + (1 / 4) * (2 * (M : ℝ)) * (2 * (M : ℝ) - 1) * K_Hsum) +
        3 * (M : ℝ) * K_dS * K_dG)) * St w ^ (2 * M) * nv ^ 2 := by
  set A := St w; set g := Gt w; set Mr : ℝ := (M : ℝ)
  have hSt_d : DifferentiableAt ℝ St w := hSt.differentiableAt (by norm_num)
  have hGt_d : DifferentiableAt ℝ Gt w := hGt.differentiableAt (by norm_num)
  have hpow : ∀ {a b : ℕ}, a ≤ b → A ^ b ≤ A ^ a := fun h ↦ pow_le_pow_of_le_one hA0 hA1 h
  have hAnn : ∀ n : ℕ, 0 ≤ A ^ n := fun n ↦ pow_nonneg hA0 n
  have hM1 : (0 : ℝ) ≤ 2 * Mr - 1 := by
    have : (3 : ℝ) ≤ Mr := by dsimp only [Mr]; exact_mod_cast hM
    linarith
  have hP1 : |(TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 8)) w u u).re| ≤
      ((2 * Mr + 8) * K_LS + (1 / 4) * (2 * Mr + 8) * (2 * Mr + 7) * K_Hsum) *
        A ^ (2 * M) * nv ^ 2 := by
    have h := leviForm_pow_re_le hSt hA0 hKLS hKH hnv hLS hdS_sq (n := 2 * M + 8) (by omega)
    rw [show 2 * M + 8 - 1 = 2 * M + 7 by omega,
      show ((2 * M + 8 : ℕ) : ℝ) = 2 * Mr + 8 by push_cast [Mr]; ring,
      show 2 * Mr + 8 - 1 = 2 * Mr + 7 by ring] at h
    have hp := hpow (show 2 * M ≤ 2 * M + 7 by omega)
    exact h.trans (by gcongr)
  have hP2a : |A ^ (2 * M + 4) * (TauCeti.leviForm Gt w u u).re| ≤ K_LG * A ^ (2 * M) * nv ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hAnn _)]
    have hp := hpow (show 2 * M ≤ 2 * M + 4 by omega)
    calc A ^ (2 * M + 4) * |(TauCeti.leviForm Gt w u u).re|
        ≤ A ^ (2 * M) * (K_LG * nv ^ 2) := by gcongr
      _ = K_LG * A ^ (2 * M) * nv ^ 2 := by ring
  have hP2b : |g * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4)) w u u).re| ≤
      ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
        A ^ (2 * M) * nv ^ 2 := by
    have h := leviForm_pow_re_le hSt hA0 hKLS hKH hnv hLS hdS_sq (n := 2 * M + 4) (by omega)
    rw [show 2 * M + 4 - 1 = 2 * M + 3 by omega,
      show ((2 * M + 4 : ℕ) : ℝ) = 2 * Mr + 4 by push_cast [Mr]; ring,
      show 2 * Mr + 4 - 1 = 2 * Mr + 3 by ring] at h
    rw [abs_mul, abs_of_nonneg hg0]
    have hAg : g * A ^ (2 * M + 3) ≤ A ^ (2 * M) := by
      calc g * A ^ (2 * M + 3) ≤ A * A ^ (2 * M + 3) := by gcongr
        _ = A ^ (2 * M + 4) := by rw [← pow_succ']
        _ ≤ A ^ (2 * M) := hpow (by omega)
    calc g * |(TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4)) w u u).re|
        ≤ g * (((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
            A ^ (2 * M + 3) * nv ^ 2) := mul_le_mul_of_nonneg_left h hg0
      _ = ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
            (g * A ^ (2 * M + 3)) * nv ^ 2 := by ring
      _ ≤ ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
            A ^ (2 * M) * nv ^ 2 := by gcongr
  have hP2c : |(conj (cdiff (fun z ↦ St z ^ (2 * M + 4)) w u) * cdiff Gt w u).re| ≤
      (2 * Mr + 4) * K_dS * K_dG * A ^ (2 * M) * nv ^ 2 := by
    rw [cdiff_pow_apply hSt_d (2 * M + 4) u, show 2 * M + 4 - 1 = 2 * M + 3 by omega]
    have hp := hpow (show 2 * M ≤ 2 * M + 3 by omega)
    have hstep1 := Complex.abs_re_le_norm
      (conj ((((2 * M + 4 : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M + 3) * cdiff St w u) * cdiff Gt w u)
    have hnorm : ‖conj ((((2 * M + 4 : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M + 3) * cdiff St w u) *
        cdiff Gt w u‖ = (2 * Mr + 4) * A ^ (2 * M + 3) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by
      simp only [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_natCast,
        Real.norm_of_nonneg hA0]
      rw [show ((2 * M + 4 : ℕ) : ℝ) = 2 * Mr + 4 by push_cast [Mr]; ring]
    rw [hnorm] at hstep1
    calc |(conj ((((2 * M + 4 : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M + 3) * cdiff St w u) *
            cdiff Gt w u).re|
        ≤ (2 * Mr + 4) * A ^ (2 * M + 3) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := hstep1
      _ ≤ (2 * Mr + 4) * A ^ (2 * M) * (K_dS * nv) * (K_dG * nv) := by gcongr
      _ = (2 * Mr + 4) * K_dS * K_dG * A ^ (2 * M) * nv ^ 2 := by ring
  have hP3a : |A ^ (2 * M) * (2 * g * (TauCeti.leviForm Gt w u u).re +
      (1 / 2) * ‖cdiff Gt w u‖ ^ 2)| ≤
      (2 * K_LG + (1 / 2) * K_dG ^ 2) * A ^ (2 * M) * nv ^ 2 := by
    rw [abs_mul, abs_of_nonneg (hAnn _)]
    have hg1 : g ≤ 1 := hgA.trans hA1
    have h1 : |2 * g * (TauCeti.leviForm Gt w u u).re + (1 / 2) * ‖cdiff Gt w u‖ ^ 2| ≤
        (2 * K_LG + (1 / 2) * K_dG ^ 2) * nv ^ 2 := by
      calc |2 * g * (TauCeti.leviForm Gt w u u).re + (1 / 2) * ‖cdiff Gt w u‖ ^ 2|
          ≤ |2 * g * (TauCeti.leviForm Gt w u u).re| + |(1 / 2) * ‖cdiff Gt w u‖ ^ 2| :=
            abs_add_le _ _
        _ = 2 * g * |(TauCeti.leviForm Gt w u u).re| + (1 / 2) * ‖cdiff Gt w u‖ ^ 2 := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * g),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * ‖cdiff Gt w u‖ ^ 2)]
        _ ≤ 2 * 1 * (K_LG * nv ^ 2) + (1 / 2) * (K_dG * nv) ^ 2 := by gcongr
        _ = (2 * K_LG + (1 / 2) * K_dG ^ 2) * nv ^ 2 := by ring
    calc A ^ (2 * M) * |2 * g * (TauCeti.leviForm Gt w u u).re + (1 / 2) * ‖cdiff Gt w u‖ ^ 2|
        ≤ A ^ (2 * M) * ((2 * K_LG + (1 / 2) * K_dG ^ 2) * nv ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (hAnn _)
      _ = (2 * K_LG + (1 / 2) * K_dG ^ 2) * A ^ (2 * M) * nv ^ 2 := by ring
  have hP3b : |g ^ 2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re| ≤
      (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) * A ^ (2 * M) * nv ^ 2 := by
    have h := leviForm_pow_re_le hSt hA0 hKLS hKH hnv hLS hdS_sq (n := 2 * M) (by omega)
    rw [show ((2 * M : ℕ) : ℝ) = 2 * Mr by push_cast [Mr]; ring] at h
    rw [abs_mul, abs_of_nonneg (sq_nonneg g)]
    have hAg2 : g ^ 2 * A ^ (2 * M - 1) ≤ A ^ (2 * M) := by
      calc g ^ 2 * A ^ (2 * M - 1) ≤ A ^ 2 * A ^ (2 * M - 1) := by gcongr
        _ = A ^ (2 * M + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ A ^ (2 * M) := hpow (by omega)
    calc g ^ 2 * |(TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re|
        ≤ g ^ 2 * ((2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) *
            A ^ (2 * M - 1) * nv ^ 2) := mul_le_mul_of_nonneg_left h (sq_nonneg g)
      _ = (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) *
            (g ^ 2 * A ^ (2 * M - 1)) * nv ^ 2 := by ring
      _ ≤ (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) *
            A ^ (2 * M) * nv ^ 2 := by gcongr
  have hP3c : |(3 / 4) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
      cdiff (fun z ↦ Gt z ^ 2) w u).re| ≤ 3 * Mr * K_dS * K_dG * A ^ (2 * M) * nv ^ 2 := by
    rw [cdiff_pow_apply hSt_d (2 * M) u, cdiff_pow_apply hGt_d 2 u,
      show 2 - 1 = 1 by rfl, pow_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)]
    have hAg : A ^ (2 * M - 1) * g ≤ A ^ (2 * M) := by
      calc A ^ (2 * M - 1) * g ≤ A ^ (2 * M - 1) * A := by gcongr
        _ = A ^ (2 * M) := by rw [← pow_succ]; congr 1; omega
    have hstep := Complex.abs_re_le_norm
      (conj ((((2 * M : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M - 1) * cdiff St w u) *
        ((((2 : ℕ) : ℝ) : ℂ) * (g : ℂ) * cdiff Gt w u))
    have hnorm : ‖conj ((((2 * M : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M - 1) * cdiff St w u) *
        ((((2 : ℕ) : ℝ) : ℂ) * (g : ℂ) * cdiff Gt w u)‖ =
        4 * Mr * (A ^ (2 * M - 1) * g) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by
      simp only [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_natCast,
        Real.norm_of_nonneg hA0, Real.norm_of_nonneg hg0]
      rw [show ((2 * M : ℕ) : ℝ) = 2 * Mr by push_cast [Mr]; ring]
      norm_num; ring
    rw [hnorm] at hstep
    calc (3 / 4) * |(conj ((((2 * M : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M - 1) * cdiff St w u) *
            ((((2 : ℕ) : ℝ) : ℂ) * (g : ℂ) * cdiff Gt w u)).re|
        ≤ (3 / 4) * (4 * Mr * (A ^ (2 * M - 1) * g) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 3 * Mr * (A ^ (2 * M - 1) * g) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by ring
      _ ≤ 3 * Mr * A ^ (2 * M) * (K_dS * nv) * (K_dG * nv) := by gcongr
      _ = 3 * Mr * K_dS * K_dG * A ^ (2 * M) * nv ^ 2 := by ring
  rw [← abs_neg, neg_re_leviForm_bump_expand hSt hGt M]
  have hB2 : |2 * (A ^ (2 * M + 4) * (TauCeti.leviForm Gt w u u).re +
      g * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4)) w u u).re +
      (1 / 2) * (conj (cdiff (fun z ↦ St z ^ (2 * M + 4)) w u) * cdiff Gt w u).re)| ≤
      2 * (|A ^ (2 * M + 4) * (TauCeti.leviForm Gt w u u).re| +
        |g * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4)) w u u).re| +
        (1 / 2) * |(conj (cdiff (fun z ↦ St z ^ (2 * M + 4)) w u) * cdiff Gt w u).re|) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hB3 : |(3 / 2) * (A ^ (2 * M) * (2 * g * (TauCeti.leviForm Gt w u u).re +
        (1 / 2) * ‖cdiff Gt w u‖ ^ 2) +
      g ^ 2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re +
      (1 / 2) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
        cdiff (fun z ↦ Gt z ^ 2) w u).re)| ≤
      (3 / 2) * |A ^ (2 * M) * (2 * g * (TauCeti.leviForm Gt w u u).re +
          (1 / 2) * ‖cdiff Gt w u‖ ^ 2)| +
      (3 / 2) * |g ^ 2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re| +
      |(3 / 4) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
        cdiff (fun z ↦ Gt z ^ 2) w u).re| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2)]
    have h34 : |(3 / 4 : ℝ) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
        cdiff (fun z ↦ Gt z ^ 2) w u).re| =
        (3 / 4) * |(conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
          cdiff (fun z ↦ Gt z ^ 2) w u).re| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)]
    rw [h34]
    have h1 : |A ^ (2 * M) * (2 * g * (TauCeti.leviForm Gt w u u).re +
          (1 / 2) * ‖cdiff Gt w u‖ ^ 2) +
        g ^ 2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re +
        (1 / 2) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
          cdiff (fun z ↦ Gt z ^ 2) w u).re| ≤
        |A ^ (2 * M) * (2 * g * (TauCeti.leviForm Gt w u u).re +
            (1 / 2) * ‖cdiff Gt w u‖ ^ 2)| +
        |g ^ 2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re| +
        (1 / 2) * |(conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
          cdiff (fun z ↦ Gt z ^ 2) w u).re| := by
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    linarith
  have hsub_tri : ∀ x y z : ℝ, |(-x + y) - z| ≤ |x| + |y| + |z| := fun x y z ↦ by
    calc |(-x + y) - z| ≤ |-x + y| + |z| := abs_sub _ _
      _ ≤ |-x| + |y| + |z| := add_le_add (abs_add_le _ _) le_rfl
      _ = |x| + |y| + |z| := by rw [abs_neg]
  refine (hsub_tri _ _ _).trans ?_
  linarith

/-- Inner-zone (`Gt w ≤ (1 / 20) * St w ^ 4`) bound on `‖cdiff (bumpFun M St Gt) w u‖`. -/
private lemma cdiff_bump_inner_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {St Gt : V → ℝ} {w u : V} {M : ℕ} (hM : 3 ≤ M)
    (hSt : DifferentiableAt ℝ St w) (hGt : DifferentiableAt ℝ Gt w)
    {K_dS K_Q nv : ℝ} (_hKdS : 0 ≤ K_dS) (_hKQ : 0 ≤ K_Q) (_hnv : 0 ≤ nv)
    (hA0 : 0 ≤ St w) (hA1 : St w ≤ 1) (hg0 : 0 ≤ Gt w) (hinner : Gt w ≤ (1 / 20) * St w ^ 4)
    (hdS : ‖cdiff St w u‖ ≤ K_dS * nv)
    (hdG_in : ‖cdiff Gt w u‖ ≤ (2 * K_Q + 2) * St w ^ 2 * nv) :
    ‖cdiff (bumpFun M St Gt) w u‖ ≤
      ((2 * (M : ℝ) + 8) * K_dS + 2 * (2 * (M : ℝ) + 4) * K_dS + 2 * (2 * K_Q + 2) +
        3 * (M : ℝ) * K_dS + 3 * (2 * K_Q + 2)) * St w ^ (2 * M + 6) * nv := by
  rw [cdiff_bump_expand hSt hGt M]
  set A := St w; set g := Gt w; set Mr : ℝ := (M : ℝ)
  have hpow : ∀ {a b : ℕ}, a ≤ b → A ^ b ≤ A ^ a := fun h ↦ pow_le_pow_of_le_one hA0 hA1 h
  have hgA4 : g ≤ A ^ 4 := hinner.trans (by nlinarith [pow_nonneg hA0 4])
  have ht1 : ‖(((2 * M + 8 : ℕ) : ℝ) * A ^ (2 * M + 7) : ℂ) * cdiff St w u‖ ≤
      (2 * Mr + 8) * K_dS * A ^ (2 * M + 6) * nv := by
    simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hA0]
    rw [show ((2 * M + 8 : ℕ) : ℝ) = 2 * Mr + 8 by push_cast [Mr]; ring]
    have hp := hpow (show 2 * M + 6 ≤ 2 * M + 7 by omega)
    calc (2 * Mr + 8) * A ^ (2 * M + 7) * ‖cdiff St w u‖
        ≤ (2 * Mr + 8) * A ^ (2 * M + 6) * (K_dS * nv) := by gcongr
      _ = (2 * Mr + 8) * K_dS * A ^ (2 * M + 6) * nv := by ring
  have ht2 : ‖(2 : ℂ) * ((((2 * M + 4 : ℕ) : ℝ) * A ^ (2 * M + 3) * g : ℂ) * cdiff St w u +
      (A ^ (2 * M + 4) : ℂ) * cdiff Gt w u)‖ ≤
      (2 * (2 * Mr + 4) * K_dS + 2 * (2 * K_Q + 2)) * A ^ (2 * M + 6) * nv := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have ha := norm_add_le
      ((((2 * M + 4 : ℕ) : ℝ) * A ^ (2 * M + 3) * g : ℂ) * cdiff St w u)
      ((A ^ (2 * M + 4) : ℂ) * cdiff Gt w u)
    have h1 : ‖(((2 * M + 4 : ℕ) : ℝ) * A ^ (2 * M + 3) * g : ℂ) * cdiff St w u‖ ≤
        (2 * Mr + 4) * K_dS * A ^ (2 * M + 6) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_natCast,
        Real.norm_of_nonneg hA0, Real.norm_of_nonneg hg0]
      rw [show ((2 * M + 4 : ℕ) : ℝ) = 2 * Mr + 4 by push_cast [Mr]; ring]
      have hAg : A ^ (2 * M + 3) * g ≤ A ^ (2 * M + 6) := by
        calc A ^ (2 * M + 3) * g ≤ A ^ (2 * M + 3) * A ^ 4 := by gcongr
          _ = A ^ (2 * M + 7) := by rw [← pow_add]
          _ ≤ A ^ (2 * M + 6) := hpow (by omega)
      calc (2 * Mr + 4) * A ^ (2 * M + 3) * g * ‖cdiff St w u‖
          = (2 * Mr + 4) * (A ^ (2 * M + 3) * g) * ‖cdiff St w u‖ := by ring
        _ ≤ (2 * Mr + 4) * A ^ (2 * M + 6) * (K_dS * nv) := by gcongr
        _ = (2 * Mr + 4) * K_dS * A ^ (2 * M + 6) * nv := by ring
    have h2 : ‖(A ^ (2 * M + 4) : ℂ) * cdiff Gt w u‖ ≤
        (2 * K_Q + 2) * A ^ (2 * M + 6) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg hA0]
      calc A ^ (2 * M + 4) * ‖cdiff Gt w u‖
          ≤ A ^ (2 * M + 4) * ((2 * K_Q + 2) * A ^ 2 * nv) := by gcongr
        _ = (2 * K_Q + 2) * (A ^ (2 * M + 4) * A ^ 2) * nv := by ring
        _ = (2 * K_Q + 2) * A ^ (2 * M + 6) * nv := by rw [← pow_add]
    linarith
  have ht3 : ‖(3 / 2 : ℂ) * ((((2 * M : ℕ) : ℝ) * A ^ (2 * M - 1) * g ^ 2 : ℂ) * cdiff St w u +
      (2 * A ^ (2 * M) * g : ℂ) * cdiff Gt w u)‖ ≤
      (3 * Mr * K_dS + 3 * (2 * K_Q + 2)) * A ^ (2 * M + 6) * nv := by
    rw [norm_mul, show ‖(3 / 2 : ℂ)‖ = 3 / 2 by norm_num]
    have ha := norm_add_le
      ((((2 * M : ℕ) : ℝ) * A ^ (2 * M - 1) * g ^ 2 : ℂ) * cdiff St w u)
      ((2 * A ^ (2 * M) * g : ℂ) * cdiff Gt w u)
    have h1 : ‖(((2 * M : ℕ) : ℝ) * A ^ (2 * M - 1) * g ^ 2 : ℂ) * cdiff St w u‖ ≤
        2 * Mr * K_dS * A ^ (2 * M + 6) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_natCast,
        Real.norm_of_nonneg hA0, Real.norm_of_nonneg hg0]
      rw [show ((2 * M : ℕ) : ℝ) = 2 * Mr by push_cast [Mr]; ring]
      have hAg2 : A ^ (2 * M - 1) * g ^ 2 ≤ A ^ (2 * M + 6) := by
        calc A ^ (2 * M - 1) * g ^ 2 ≤ A ^ (2 * M - 1) * (A ^ 4) ^ 2 := by gcongr
          _ = A ^ (2 * M + 7) := by rw [← pow_mul, ← pow_add]; congr 1; omega
          _ ≤ A ^ (2 * M + 6) := hpow (by omega)
      calc 2 * Mr * A ^ (2 * M - 1) * g ^ 2 * ‖cdiff St w u‖
          = 2 * Mr * (A ^ (2 * M - 1) * g ^ 2) * ‖cdiff St w u‖ := by ring
        _ ≤ 2 * Mr * A ^ (2 * M + 6) * (K_dS * nv) := by gcongr
        _ = 2 * Mr * K_dS * A ^ (2 * M + 6) * nv := by ring
    have h2 : ‖(2 * A ^ (2 * M) * g : ℂ) * cdiff Gt w u‖ ≤
        2 * (2 * K_Q + 2) * A ^ (2 * M + 6) * nv := by
      simp only [norm_mul, Complex.norm_real, norm_pow, Real.norm_of_nonneg hA0,
        Real.norm_of_nonneg hg0]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc 2 * A ^ (2 * M) * g * ‖cdiff Gt w u‖
          ≤ 2 * A ^ (2 * M) * A ^ 4 * ((2 * K_Q + 2) * A ^ 2 * nv) := by gcongr
        _ = 2 * (2 * K_Q + 2) * (A ^ (2 * M) * A ^ 4 * A ^ 2) * nv := by ring
        _ = 2 * (2 * K_Q + 2) * A ^ (2 * M + 6) * nv := by rw [← pow_add, ← pow_add]
    linarith
  refine ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  linarith

/-- Inner-zone (`Gt w ≤ (1 / 20) * St w ^ 4`) lower bound on
`-(TauCeti.leviForm (bumpFun M St Gt) w u u).re`. -/
private lemma leviForm_bump_inner_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {St Gt : V → ℝ} {w u : V} {M : ℕ} (hM : 3 ≤ M)
    (hSt : ContDiffAt ℝ 2 St w) (hGt : ContDiffAt ℝ 2 Gt w)
    {Q K_LS K_RG K_Hsum nv : ℝ} (hQ : 0 ≤ Q) (hKLS : 0 ≤ K_LS) (hKRG : 0 ≤ K_RG)
    (hKH : 0 ≤ K_Hsum) (hnv : 0 ≤ nv)
    (hA0 : 0 ≤ St w) (hA1 : St w ≤ 1) (hg0 : 0 ≤ Gt w) (hinner : Gt w ≤ (1 / 20) * St w ^ 4)
    (hLS : |(TauCeti.leviForm St w u u).re| ≤ K_LS * nv ^ 2)
    (hLG_in : |(TauCeti.leviForm Gt w u u).re - (1 / 2) * Q| ≤ K_RG * St w ^ 2 * nv ^ 2)
    (hdS_sq : ‖cdiff St w u‖ ^ 2 ≤ K_Hsum * St w * nv ^ 2)
    (hdG_sq : ‖cdiff Gt w u‖ ^ 2 ≤ 4 * Gt w * Q) :
    (1 / 4) * St w ^ (2 * M + 4) * Q -
      (((2 * (M : ℝ) + 8) * K_LS + (1 / 4) * (2 * (M : ℝ) + 8) * (2 * (M : ℝ) + 7) * K_Hsum) +
       2 * K_RG +
       2 * ((2 * (M : ℝ) + 4) * K_LS + (1 / 4) * (2 * (M : ℝ) + 4) * (2 * (M : ℝ) + 3) * K_Hsum) +
       (1 / 5) * (2 * (M : ℝ) + 4) ^ 2 * K_Hsum +
       (3 / 20) * K_RG +
       (3 / 2) * (2 * (M : ℝ) * K_LS + (1 / 4) * (2 * (M : ℝ)) * (2 * (M : ℝ) - 1) * K_Hsum) +
       (9 / 5) * (M : ℝ) ^ 2 * K_Hsum) * St w ^ (2 * M + 6) * nv ^ 2 ≤
      -(TauCeti.leviForm (bumpFun M St Gt) w u u).re := by
  set A := St w; set g := Gt w; set Mr : ℝ := (M : ℝ)
  have hSt_d : DifferentiableAt ℝ St w := hSt.differentiableAt (by norm_num)
  have hGt_d : DifferentiableAt ℝ Gt w := hGt.differentiableAt (by norm_num)
  have hpow : ∀ {a b : ℕ}, a ≤ b → A ^ b ≤ A ^ a := fun h ↦ pow_le_pow_of_le_one hA0 hA1 h
  have hgA4 : g ≤ A ^ 4 := hinner.trans (by nlinarith [pow_nonneg hA0 4])
  have hM1 : (0 : ℝ) ≤ 2 * Mr - 1 := by
    have : (3 : ℝ) ≤ Mr := by dsimp only [Mr]; exact_mod_cast hM
    linarith
  have hdG_A4 : ‖cdiff Gt w u‖ ^ 2 ≤ (1 / 5) * A ^ 4 * Q := by
    calc ‖cdiff Gt w u‖ ^ 2 ≤ 4 * g * Q := hdG_sq
      _ ≤ 4 * ((1 / 20) * A ^ 4) * Q := by gcongr
      _ = (1 / 5) * A ^ 4 * Q := by ring
  have hT1 : |(TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 8)) w u u).re| ≤
      ((2 * Mr + 8) * K_LS + (1 / 4) * (2 * Mr + 8) * (2 * Mr + 7) * K_Hsum) *
        A ^ (2 * M + 6) * nv ^ 2 := by
    have h := leviForm_pow_re_le hSt hA0 hKLS hKH hnv hLS hdS_sq (n := 2 * M + 8) (by omega)
    rw [show 2 * M + 8 - 1 = 2 * M + 7 by omega,
      show ((2 * M + 8 : ℕ) : ℝ) = 2 * Mr + 8 by push_cast [Mr]; ring,
      show 2 * Mr + 8 - 1 = 2 * Mr + 7 by ring] at h
    have hp := hpow (show 2 * M + 6 ≤ 2 * M + 7 by omega)
    exact h.trans (by gcongr)
  have hT2a : A ^ (2 * M + 4) * Q - 2 * K_RG * A ^ (2 * M + 6) * nv ^ 2 ≤
      2 * (A ^ (2 * M + 4) * (TauCeti.leviForm Gt w u u).re) := by
    have hlo : (1 / 2) * Q - K_RG * A ^ 2 * nv ^ 2 ≤ (TauCeti.leviForm Gt w u u).re := by
      linarith [(abs_le.mp hLG_in).1]
    have hmul := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2 * A ^ (2 * M + 4) by positivity)
    have hp : A ^ (2 * M + 4) * A ^ 2 = A ^ (2 * M + 6) := by rw [← pow_add]
    have hmul' : A ^ (2 * M + 4) * Q - 2 * K_RG * (A ^ (2 * M + 4) * A ^ 2) * nv ^ 2 ≤
        2 * (A ^ (2 * M + 4) * (TauCeti.leviForm Gt w u u).re) := by linarith
    rwa [hp] at hmul'
  have hT2b : |2 * (g * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4)) w u u).re)| ≤
      2 * ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
        A ^ (2 * M + 6) * nv ^ 2 := by
    have h := leviForm_pow_re_le hSt hA0 hKLS hKH hnv hLS hdS_sq (n := 2 * M + 4) (by omega)
    rw [show 2 * M + 4 - 1 = 2 * M + 3 by omega,
      show ((2 * M + 4 : ℕ) : ℝ) = 2 * Mr + 4 by push_cast [Mr]; ring,
      show 2 * Mr + 4 - 1 = 2 * Mr + 3 by ring] at h
    have hAg : g * A ^ (2 * M + 3) ≤ A ^ (2 * M + 6) := by
      calc g * A ^ (2 * M + 3) ≤ A ^ 4 * A ^ (2 * M + 3) := by gcongr
        _ = A ^ (2 * M + 7) := by rw [← pow_add]; congr 1; omega
        _ ≤ A ^ (2 * M + 6) := hpow (by omega)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_mul, abs_of_nonneg hg0]
    calc 2 * (g * |(TauCeti.leviForm (fun z ↦ St z ^ (2 * M + 4)) w u u).re|)
        ≤ 2 * (g * (((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
            A ^ (2 * M + 3) * nv ^ 2)) := by gcongr
      _ = 2 * ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
            (g * A ^ (2 * M + 3)) * nv ^ 2 := by ring
      _ ≤ 2 * ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) *
            A ^ (2 * M + 6) * nv ^ 2 := by gcongr
  have hT2c : |(conj (cdiff (fun z ↦ St z ^ (2 * M + 4)) w u) * cdiff Gt w u).re| ≤
      (1 / 4) * (A ^ (2 * M + 4) * Q) +
        (1 / 5) * (2 * Mr + 4) ^ 2 * K_Hsum * A ^ (2 * M + 6) * nv ^ 2 := by
    let t := |(conj (cdiff (fun z ↦ St z ^ (2 * M + 4)) w u) * cdiff Gt w u).re|
    have ht : t ≤ (2 * Mr + 4) * A ^ (2 * M + 3) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by
      dsimp only [t]
      rw [cdiff_pow_apply hSt_d (2 * M + 4) u, show 2 * M + 4 - 1 = 2 * M + 3 by omega]
      have hstep := Complex.abs_re_le_norm
        (conj ((((2 * M + 4 : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M + 3) * cdiff St w u) *
          cdiff Gt w u)
      have hnorm : ‖conj ((((2 * M + 4 : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M + 3) * cdiff St w u) *
          cdiff Gt w u‖ = (2 * Mr + 4) * A ^ (2 * M + 3) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by
        simp only [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_natCast,
          Real.norm_of_nonneg hA0]
        rw [show ((2 * M + 4 : ℕ) : ℝ) = 2 * Mr + 4 by push_cast [Mr]; ring]
      rwa [hnorm] at hstep
    have hsq : t ^ 2 ≤ (A ^ (2 * M + 4) * Q) *
        ((1 / 5) * (2 * Mr + 4) ^ 2 * K_Hsum * A ^ (2 * M + 6) * nv ^ 2) := by
      have hp : (A ^ (2 * M + 3)) ^ 2 * A * A ^ 4 ≤ A ^ (2 * M + 4) * A ^ (2 * M + 6) := by
        calc (A ^ (2 * M + 3)) ^ 2 * A * A ^ 4
            = A ^ (2 * M + 4) * A ^ (2 * M + 7) := by
                rw [← pow_mul, ← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
          _ ≤ A ^ (2 * M + 4) * A ^ (2 * M + 6) := by
                have := hpow (show 2 * M + 6 ≤ 2 * M + 7 by omega); gcongr
      calc t ^ 2
          ≤ ((2 * Mr + 4) * A ^ (2 * M + 3) * ‖cdiff St w u‖ * ‖cdiff Gt w u‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) ht 2
        _ = (2 * Mr + 4) ^ 2 * (A ^ (2 * M + 3)) ^ 2 * ‖cdiff St w u‖ ^ 2 * ‖cdiff Gt w u‖ ^ 2 :=
            by ring
        _ ≤ (2 * Mr + 4) ^ 2 * (A ^ (2 * M + 3)) ^ 2 * (K_Hsum * A * nv ^ 2) *
              ((1 / 5) * A ^ 4 * Q) := by gcongr
        _ = (1 / 5) * (2 * Mr + 4) ^ 2 * K_Hsum * ((A ^ (2 * M + 3)) ^ 2 * A * A ^ 4) *
              Q * nv ^ 2 := by ring
        _ ≤ (1 / 5) * (2 * Mr + 4) ^ 2 * K_Hsum * (A ^ (2 * M + 4) * A ^ (2 * M + 6)) *
              Q * nv ^ 2 := by gcongr
        _ = (A ^ (2 * M + 4) * Q) *
              ((1 / 5) * (2 * Mr + 4) ^ 2 * K_Hsum * A ^ (2 * M + 6) * nv ^ 2) := by ring
    exact le_quarter_add_of_sq_le_mul (by positivity) (by positivity) hsq
  have hT3a1 : 3 * A ^ (2 * M) * g * (TauCeti.leviForm Gt w u u).re ≤
      (3 / 40) * A ^ (2 * M + 4) * Q + (3 / 20) * K_RG * A ^ (2 * M + 6) * nv ^ 2 := by
    have hhi : (TauCeti.leviForm Gt w u u).re ≤ (1 / 2) * Q + K_RG * A ^ 2 * nv ^ 2 := by
      linarith [(abs_le.mp hLG_in).2]
    have hp4 : A ^ (2 * M) * A ^ 4 = A ^ (2 * M + 4) := by rw [← pow_add]
    calc 3 * A ^ (2 * M) * g * (TauCeti.leviForm Gt w u u).re
        ≤ 3 * A ^ (2 * M) * g * ((1 / 2) * Q + K_RG * A ^ 2 * nv ^ 2) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
      _ ≤ 3 * A ^ (2 * M) * ((1 / 20) * A ^ 4) * ((1 / 2) * Q + K_RG * A ^ 2 * nv ^ 2) := by
          gcongr
      _ = (3 / 40) * (A ^ (2 * M) * A ^ 4) * Q +
            (3 / 20) * K_RG * ((A ^ (2 * M) * A ^ 4) * A ^ 2) * nv ^ 2 := by ring
      _ = (3 / 40) * A ^ (2 * M + 4) * Q + (3 / 20) * K_RG * A ^ (2 * M + 6) * nv ^ 2 := by
          rw [hp4, ← pow_add]
  have hT3a2 : (3 / 4) * A ^ (2 * M) * ‖cdiff Gt w u‖ ^ 2 ≤ (3 / 20) * A ^ (2 * M + 4) * Q := by
    have hp4 : A ^ (2 * M) * A ^ 4 = A ^ (2 * M + 4) := by rw [← pow_add]
    calc (3 / 4) * A ^ (2 * M) * ‖cdiff Gt w u‖ ^ 2
        ≤ (3 / 4) * A ^ (2 * M) * ((1 / 5) * A ^ 4 * Q) := by gcongr
      _ = (3 / 20) * (A ^ (2 * M) * A ^ 4) * Q := by ring
      _ = (3 / 20) * A ^ (2 * M + 4) * Q := by rw [hp4]
  have hT3b : |(3 / 2) * (g ^ 2 * (TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re)| ≤
      (3 / 2) * (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) *
        A ^ (2 * M + 6) * nv ^ 2 := by
    have h := leviForm_pow_re_le hSt hA0 hKLS hKH hnv hLS hdS_sq (n := 2 * M) (by omega)
    rw [show ((2 * M : ℕ) : ℝ) = 2 * Mr by push_cast [Mr]; ring] at h
    have hAg2 : g ^ 2 * A ^ (2 * M - 1) ≤ A ^ (2 * M + 6) := by
      calc g ^ 2 * A ^ (2 * M - 1) ≤ (A ^ 4) ^ 2 * A ^ (2 * M - 1) := by gcongr
        _ = A ^ (2 * M + 7) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ A ^ (2 * M + 6) := hpow (by omega)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2), abs_mul,
      abs_of_nonneg (sq_nonneg g)]
    calc (3 / 2) * (g ^ 2 * |(TauCeti.leviForm (fun z ↦ St z ^ (2 * M)) w u u).re|)
        ≤ (3 / 2) * (g ^ 2 * ((2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) *
            A ^ (2 * M - 1) * nv ^ 2)) := by gcongr
      _ = (3 / 2) * (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) *
            (g ^ 2 * A ^ (2 * M - 1)) * nv ^ 2 := by ring
      _ ≤ (3 / 2) * (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) *
            A ^ (2 * M + 6) * nv ^ 2 := by gcongr
  have hT3c : |(3 / 4) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
      cdiff (fun z ↦ Gt z ^ 2) w u).re| ≤
      (1 / 4) * (A ^ (2 * M + 4) * Q) + (9 / 5) * Mr ^ 2 * K_Hsum * A ^ (2 * M + 6) * nv ^ 2 := by
    let t := |(3 / 4) * (conj (cdiff (fun z ↦ St z ^ (2 * M)) w u) *
      cdiff (fun z ↦ Gt z ^ 2) w u).re|
    have ht : t ≤ 3 * Mr * A ^ (2 * M - 1) * g * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by
      dsimp only [t]
      rw [cdiff_pow_apply hSt_d (2 * M) u, cdiff_pow_apply hGt_d 2 u,
        show 2 - 1 = 1 by rfl, pow_one, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 4)]
      have hstep := Complex.abs_re_le_norm
        (conj ((((2 * M : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M - 1) * cdiff St w u) *
          ((((2 : ℕ) : ℝ) : ℂ) * (g : ℂ) * cdiff Gt w u))
      have hnorm : ‖conj ((((2 * M : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M - 1) * cdiff St w u) *
          ((((2 : ℕ) : ℝ) : ℂ) * (g : ℂ) * cdiff Gt w u)‖ =
          4 * Mr * A ^ (2 * M - 1) * g * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by
        simp only [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_natCast,
          Real.norm_of_nonneg hA0, Real.norm_of_nonneg hg0]
        rw [show ((2 * M : ℕ) : ℝ) = 2 * Mr by push_cast [Mr]; ring]
        norm_num; ring
      rw [hnorm] at hstep
      calc (3 / 4) * |(conj ((((2 * M : ℕ) : ℝ) : ℂ) * (A : ℂ) ^ (2 * M - 1) * cdiff St w u) *
              ((((2 : ℕ) : ℝ) : ℂ) * (g : ℂ) * cdiff Gt w u)).re|
          ≤ (3 / 4) * (4 * Mr * A ^ (2 * M - 1) * g * ‖cdiff St w u‖ * ‖cdiff Gt w u‖) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 3 * Mr * A ^ (2 * M - 1) * g * ‖cdiff St w u‖ * ‖cdiff Gt w u‖ := by ring
    have hsq : t ^ 2 ≤ (A ^ (2 * M + 4) * Q) *
        ((9 / 5) * Mr ^ 2 * K_Hsum * A ^ (2 * M + 6) * nv ^ 2) := by
      have hp : (A ^ (2 * M - 1)) ^ 2 * (A ^ 4) ^ 2 * A * A ^ 4 ≤
          A ^ (2 * M + 4) * A ^ (2 * M + 6) := by
        calc (A ^ (2 * M - 1)) ^ 2 * (A ^ 4) ^ 2 * A * A ^ 4
            = A ^ (2 * M + 4) * A ^ (2 * M + 7) := by
                rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ, ← pow_add, ← pow_add]
                congr 1; omega
          _ ≤ A ^ (2 * M + 4) * A ^ (2 * M + 6) := by
                have := hpow (show 2 * M + 6 ≤ 2 * M + 7 by omega); gcongr
      calc t ^ 2
          ≤ (3 * Mr * A ^ (2 * M - 1) * g * ‖cdiff St w u‖ * ‖cdiff Gt w u‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) ht 2
        _ = 9 * Mr ^ 2 * (A ^ (2 * M - 1)) ^ 2 * g ^ 2 * ‖cdiff St w u‖ ^ 2 *
              ‖cdiff Gt w u‖ ^ 2 := by ring
        _ ≤ 9 * Mr ^ 2 * (A ^ (2 * M - 1)) ^ 2 * (A ^ 4) ^ 2 * (K_Hsum * A * nv ^ 2) *
              ((1 / 5) * A ^ 4 * Q) := by gcongr
        _ = (9 / 5) * Mr ^ 2 * K_Hsum *
              ((A ^ (2 * M - 1)) ^ 2 * (A ^ 4) ^ 2 * A * A ^ 4) * Q * nv ^ 2 := by ring
        _ ≤ (9 / 5) * Mr ^ 2 * K_Hsum * (A ^ (2 * M + 4) * A ^ (2 * M + 6)) * Q * nv ^ 2 := by
              gcongr
        _ = (A ^ (2 * M + 4) * Q) *
              ((9 / 5) * Mr ^ 2 * K_Hsum * A ^ (2 * M + 6) * nv ^ 2) := by ring
    exact le_quarter_add_of_sq_le_mul (by positivity) (by positivity) hsq
  rw [neg_re_leviForm_bump_expand hSt hGt M]
  have h1 := (abs_le.mp hT1).2
  have h2b := (abs_le.mp hT2b).1
  have h2c := (abs_le.mp hT2c).1
  have h3b := (abs_le.mp hT3b).2
  have h3c := (abs_le.mp hT3c).2
  have hAQ : 0 ≤ A ^ (2 * M + 4) * Q := by positivity
  linarith

/-- Perturbation-shift error bound comparing `(redLevi (φ - ε * B) q v' v').re` with
`(redLevi φ q v' v').re - ε * (TauCeti.leviForm (B ∘ imTailCLM m) (liftZeroCLM m q) u u).re`. -/
private lemma redLevi_perturb_split {m : ℕ} {ρ : ℝ}
    {φ B : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hB : AnalyticOnNhd ℝ B (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))}
    (hq : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2))
    (v' : EuclideanSpace ℂ (Fin (m + 1)))
    {K_φ K_B Ku : ℝ} (hKφ : 0 ≤ K_φ) (hKB : 0 ≤ K_B) (hKu : 0 ≤ Ku)
    (hu : ‖tangLift φ q v'‖ ≤ Ku * ‖v'‖)
    (hLφ : ∀ a b, ‖TauCeti.leviForm (graphDefFn φ) (liftZeroCLM m q) a b‖ ≤ K_φ * ‖a‖ * ‖b‖)
    (hLB : ∀ a b,
      ‖TauCeti.leviForm (fun z ↦ B (imTailCLM m z)) (liftZeroCLM m q) a b‖ ≤ K_B * ‖a‖ * ‖b‖) :
    let φ₁ := fun p ↦ φ p - ε * B p
    let w := liftZeroCLM m q
    let u := tangLift φ q v'
    let Bt := fun z ↦ B (imTailCLM m z)
    let δ := (ε : ℂ) * (normalCoeff φ₁ q)⁻¹ * cdiff Bt w u
    |(redLevi φ₁ q v' v').re - ((redLevi φ q v' v').re - ε * (TauCeti.leviForm Bt w u u).re)| ≤
      2 * (K_φ + K_B) * Ku * ‖δ‖ * ‖v'‖ + (K_φ + K_B) * ‖δ‖ ^ 2 := by
  intro φ₁ w u Bt δ
  have hw_ρ : w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ := liftZeroCLM_mem_ball hq
  have hshift : tangLift φ₁ q v' = u + δ • EuclideanSpace.single 0 1 :=
    tangLift_sub_eq_smul_single_zero hφ hB ε hq v'
  have hφ2 : ContDiffAt ℝ 2 (graphDefFn φ) w :=
    (analyticOnNhd_graphDefFn hφ w hw_ρ).contDiffAt.of_le le_top
  have hB2 : ContDiffAt ℝ 2 Bt w :=
    ((hB _ (imTail_mem_ball hw_ρ)).comp (f := imTailCLM m)
      ((imTailCLM m).analyticAt w)).contDiffAt.of_le le_top
  let fB : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := (-ε) • Bt
  have hB2s : ContDiffAt ℝ 2 fB w := hB2.const_smul (-ε)
  have hgr1 : graphDefFn φ₁ = graphDefFn φ + fB := by
    funext z; simp [graphDefFn_apply, φ₁, Bt, fB, imTailCLM_apply, Pi.add_apply]; ring
  have hred1 : (redLevi φ₁ q v' v').re =
      (TauCeti.leviForm (graphDefFn φ) w (u + δ • EuclideanSpace.single 0 1)
        (u + δ • EuclideanSpace.single 0 1)).re -
      ε * (TauCeti.leviForm Bt w (u + δ • EuclideanSpace.single 0 1)
        (u + δ • EuclideanSpace.single 0 1)).re := by
    change (TauCeti.leviForm (graphDefFn φ₁) w (tangLift φ₁ q v') (tangLift φ₁ q v')).re = _
    rw [hshift, hgr1, TauCeti.leviForm_add hφ2 hB2s]
    have hlB : TauCeti.leviForm fB w = ((-ε : ℝ) : ℂ) • TauCeti.leviForm Bt w :=
      TauCeti.leviForm_smul (-ε) (f := Bt) w
    rw [hlB]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have he0 : ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (m + 2)))‖ = 1 := by simp
  have hsh1 := leviForm_shift_diff_le hφ2 hKφ he0 hu hLφ (δ := δ)
  have hsh2 := leviForm_shift_diff_le hB2 hKB he0 hu hLB (δ := δ)
  have hε0 : 0 ≤ ε := hε.1
  have hε1 : ε ≤ 1 := hε.2
  have hdiff : (redLevi φ₁ q v' v').re -
        ((redLevi φ q v' v').re - ε * (TauCeti.leviForm Bt w u u).re) =
      ((TauCeti.leviForm (graphDefFn φ) w (u + δ • EuclideanSpace.single 0 1)
          (u + δ • EuclideanSpace.single 0 1)).re -
        (TauCeti.leviForm (graphDefFn φ) w u u).re) -
      ε * ((TauCeti.leviForm Bt w (u + δ • EuclideanSpace.single 0 1)
          (u + δ • EuclideanSpace.single 0 1)).re -
        (TauCeti.leviForm Bt w u u).re) := by
    rw [hred1]; change _ - ((TauCeti.leviForm (graphDefFn φ) w u u).re - _) = _; ring
  rw [hdiff]
  calc |((TauCeti.leviForm (graphDefFn φ) w (u + δ • EuclideanSpace.single 0 1)
            (u + δ • EuclideanSpace.single 0 1)).re -
          (TauCeti.leviForm (graphDefFn φ) w u u).re) -
        ε * ((TauCeti.leviForm Bt w (u + δ • EuclideanSpace.single 0 1)
            (u + δ • EuclideanSpace.single 0 1)).re -
          (TauCeti.leviForm Bt w u u).re)|
      ≤ |(TauCeti.leviForm (graphDefFn φ) w (u + δ • EuclideanSpace.single 0 1)
            (u + δ • EuclideanSpace.single 0 1)).re -
          (TauCeti.leviForm (graphDefFn φ) w u u).re| +
        |ε * ((TauCeti.leviForm Bt w (u + δ • EuclideanSpace.single 0 1)
            (u + δ • EuclideanSpace.single 0 1)).re -
          (TauCeti.leviForm Bt w u u).re)| := abs_sub _ _
    _ = |(TauCeti.leviForm (graphDefFn φ) w (u + δ • EuclideanSpace.single 0 1)
            (u + δ • EuclideanSpace.single 0 1)).re -
          (TauCeti.leviForm (graphDefFn φ) w u u).re| +
        ε * |(TauCeti.leviForm Bt w (u + δ • EuclideanSpace.single 0 1)
            (u + δ • EuclideanSpace.single 0 1)).re -
          (TauCeti.leviForm Bt w u u).re| := by rw [abs_mul, abs_of_nonneg hε0]
    _ ≤ (2 * K_φ * Ku * ‖δ‖ * ‖v'‖ + K_φ * ‖δ‖ ^ 2) +
        1 * (2 * K_B * Ku * ‖δ‖ * ‖v'‖ + K_B * ‖δ‖ ^ 2) := by
          have hnn : 0 ≤ 2 * K_B * Ku * ‖δ‖ * ‖v'‖ + K_B * ‖δ‖ ^ 2 := by positivity
          nlinarith
    _ = 2 * (K_φ + K_B) * Ku * ‖δ‖ * ‖v'‖ + (K_φ + K_B) * ‖δ‖ ^ 2 := by ring

/-- Pure real-arithmetic combination step for outer and inner perturbation bounds. -/
private lemma perturb_combine_lower
    {r₁ r₀ b gain C_L C_d K_φ K_B Ku ε p nv dnorm : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hnv : 0 ≤ nv)
    (hKφ : 0 ≤ K_φ) (hKB : 0 ≤ K_B) (hKu : 0 ≤ Ku)
    (hd0 : 0 ≤ dnorm) (hd : dnorm ≤ ε * C_d * p * nv)
    (hL : gain - C_L * p * nv ^ 2 ≤ -b)
    (hsp : |r₁ - (r₀ - ε * b)| ≤ 2 * (K_φ + K_B) * Ku * dnorm * nv + (K_φ + K_B) * dnorm ^ 2) :
    r₀ + ε * gain -
        (1 + C_L + 2 * (K_φ + K_B) * Ku * C_d + (K_φ + K_B) * C_d ^ 2) * ε * p * nv ^ 2 ≤ r₁ := by
  have hsp_lo := (abs_le.mp hsp).1
  have hp_sq : p ^ 2 ≤ p := by simpa [sq] using mul_le_mul_of_nonneg_left hp1 hp0
  have hε_sq : ε ^ 2 ≤ ε := by simpa [sq] using mul_le_mul_of_nonneg_left hε1 hε0
  have hd_sq : dnorm ^ 2 ≤ C_d ^ 2 * ε * p * nv ^ 2 := by
    have h1 : dnorm ^ 2 ≤ C_d ^ 2 * ε ^ 2 * p ^ 2 * nv ^ 2 :=
      (pow_le_pow_left₀ hd0 hd 2).trans_eq (by ring)
    have h2 : C_d ^ 2 * ε ^ 2 ≤ C_d ^ 2 * ε := mul_le_mul_of_nonneg_left hε_sq (sq_nonneg _)
    have h3 : C_d ^ 2 * ε ^ 2 * p ^ 2 ≤ C_d ^ 2 * ε * p :=
      mul_le_mul h2 hp_sq (sq_nonneg _) (mul_nonneg (sq_nonneg _) hε0)
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _))
  have hL_mul : ε * gain - C_L * ε * p * nv ^ 2 ≤ -(ε * b) := by
    have h := mul_le_mul_of_nonneg_left hL hε0
    linarith
  have hlin : 2 * (K_φ + K_B) * Ku * dnorm * nv ≤
      2 * (K_φ + K_B) * Ku * C_d * ε * p * nv ^ 2 := by
    have h1 : 2 * (K_φ + K_B) * Ku * dnorm ≤ 2 * (K_φ + K_B) * Ku * (ε * C_d * p * nv) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 hnv).trans_eq (by ring)
  have hquad : (K_φ + K_B) * dnorm ^ 2 ≤ (K_φ + K_B) * C_d ^ 2 * ε * p * nv ^ 2 :=
    (mul_le_mul_of_nonneg_left hd_sq (add_nonneg hKφ hKB)).trans_eq (by ring)
  have hpos : 0 ≤ ε * p * nv ^ 2 := mul_nonneg (mul_nonneg hε0 hp0) (sq_nonneg _)
  linarith

/-- Inner-zone error bound on `|(leviForm (∑ F_ℓ^2) w u u).re - (1/2) * ∑ ‖cdiff (F_ℓ) w u‖^2|`. -/
private lemma sum_sq_leviForm_inner_err {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {s : ℕ} {Ft : Fin s → V → ℝ} {w u : V}
    (hFt : ∀ ℓ : Fin s, ContDiffAt ℝ 2 (Ft ℓ) w)
    {A Ku nv : ℝ} (hA0 : 0 ≤ A) (hKu : 0 ≤ Ku) (hnv : 0 ≤ nv)
    (hinner : (∑ ℓ : Fin s, (Ft ℓ w) ^ 2) ≤ (1 / 20) * A ^ 4)
    (hu : ‖u‖ ≤ Ku * nv)
    {K_F : Fin s → ℝ} (hKF : ∀ ℓ, 0 ≤ K_F ℓ)
    (hKF_L : ∀ ℓ, ‖TauCeti.leviForm (Ft ℓ) w u u‖ ≤ K_F ℓ * ‖u‖ * ‖u‖) :
    |(TauCeti.leviForm (fun y ↦ ∑ ℓ : Fin s, (Ft ℓ y) ^ 2) w u u).re -
        (1 / 2) * ∑ ℓ : Fin s, ‖cdiff (Ft ℓ) w u‖ ^ 2| ≤
      2 * (∑ ℓ : Fin s, K_F ℓ) * Ku ^ 2 * A ^ 2 * nv ^ 2 := by
  have hexp := re_leviForm_sum_sq_self Finset.univ (F := Ft) (fun ℓ _ ↦ hFt ℓ) u
  have hsub : (TauCeti.leviForm (fun y ↦ ∑ ℓ : Fin s, (Ft ℓ y) ^ 2) w u u).re -
      (1 / 2) * ∑ ℓ : Fin s, ‖cdiff (Ft ℓ) w u‖ ^ 2 =
      2 * ∑ ℓ : Fin s, Ft ℓ w * (TauCeti.leviForm (Ft ℓ) w u u).re := by rw [hexp]; ring
  rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have hsum_le : |∑ ℓ : Fin s, Ft ℓ w * (TauCeti.leviForm (Ft ℓ) w u u).re| ≤
      (∑ ℓ : Fin s, K_F ℓ) * Ku ^ 2 * A ^ 2 * nv ^ 2 := by
    calc |∑ ℓ : Fin s, Ft ℓ w * (TauCeti.leviForm (Ft ℓ) w u u).re|
        ≤ ∑ ℓ : Fin s, |Ft ℓ w * (TauCeti.leviForm (Ft ℓ) w u u).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ℓ : Fin s, K_F ℓ * (Ku ^ 2 * A ^ 2 * nv ^ 2) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          have hFsq : (Ft ℓ w) ^ 2 ≤ (A ^ 2) ^ 2 := by
            have h1 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (Ft j w)) (Finset.mem_univ ℓ)
            have h2 := hinner.trans (mul_le_of_le_one_left (pow_nonneg hA0 4) (by norm_num))
            exact (h1.trans h2).trans_eq (by ring)
          have hFabs : |Ft ℓ w| ≤ A ^ 2 := le_of_sq_le_sq (by rwa [sq_abs]) (sq_nonneg _)
          have hKFℓ := hKF ℓ
          have hLF : |(TauCeti.leviForm (Ft ℓ) w u u).re| ≤ K_F ℓ * Ku ^ 2 * nv ^ 2 := by
            calc |(TauCeti.leviForm (Ft ℓ) w u u).re|
                ≤ ‖TauCeti.leviForm (Ft ℓ) w u u‖ := Complex.abs_re_le_norm _
              _ ≤ K_F ℓ * ‖u‖ * ‖u‖ := hKF_L ℓ
              _ ≤ K_F ℓ * (Ku * nv) * (Ku * nv) := by gcongr
              _ = K_F ℓ * Ku ^ 2 * nv ^ 2 := by ring
          rw [abs_mul]
          exact (mul_le_mul hFabs hLF (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      _ = (∑ ℓ : Fin s, K_F ℓ) * Ku ^ 2 * A ^ 2 * nv ^ 2 := by rw [← Finset.sum_mul]; ring
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- **Core outward bumping perturbation estimate**: for any real-analytic graph `φ` and sums of
squares `G = ∑ F_ℓ^2 ≤ S = ∑ H_i^2` with `S(0) = 0` and `M ≥ 3`, the outward bumping function
`B = bumpFun M S G` vanishes to order `4 * M` at `0`, and for every `ε ∈ [0, 1]` the perturbed
graph `φ₁ = φ - ε * B` satisfies both the global outer-zone Levi lower bound and the inner-zone
(`G ≤ (1 / 20) * S^4`) Levi lower bound. -/
theorem core_bump_perturbation {m s t : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {F : Fin s → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    (hF : ∀ ℓ, AnalyticOnNhd ℝ (F ℓ) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {H : Fin t → (ℝ × EuclideanSpace ℂ (Fin (m + 1))) → ℝ}
    (hH : ∀ i, AnalyticOnNhd ℝ (H i) (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    (hG_le_S : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ,
      (∑ ℓ : Fin s, (F ℓ q) ^ 2) ≤ ∑ i : Fin t, (H i q) ^ 2)
    (hS0 : (∑ i : Fin t, (H i 0) ^ 2) = 0)
    {M : ℕ} (hM : 3 ≤ M) :
    let G : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun q ↦ ∑ ℓ : Fin s, (F ℓ q) ^ 2
    let S : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ := fun q ↦ ∑ i : Fin t, (H i q) ^ 2
    let B : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ := bumpFun M S G
    ∃ (r₀ C_out C_in : ℝ), 0 < r₀ ∧ r₀ < ρ / 2 ∧ 0 < C_out ∧ 0 < C_in ∧
      (∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀, S q ≤ 1) ∧
      AnalyticOnNhd ℝ B (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ) ∧
      Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
        B (fun q ↦ ‖q‖ ^ (4 * M)) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1,
        ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
        ∀ v' : EuclideanSpace ℂ (Fin (m + 1)),
        let φ₁ := fun p ↦ φ p - ε * B p
        (redLevi φ q v' v').re - C_out * ε * S q ^ (2 * M) * ‖v'‖ ^ 2 ≤
          (redLevi φ₁ q v' v').re) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1,
        ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
        G q ≤ (1 / 20) * S q ^ 4 →
        ∀ v' : EuclideanSpace ℂ (Fin (m + 1)),
        let φ₁ := fun p ↦ φ p - ε * B p
        (redLevi φ q v' v').re + (1 / 4) * ε * S q ^ (2 * M + 4) * (quadFormF φ F q v' v').re -
            C_in * ε * S q ^ (2 * M + 6) * ‖v'‖ ^ 2 ≤
          (redLevi φ₁ q v' v').re) := by
  intro G S B
  have hG_an : AnalyticOnNhd ℝ G (ball 0 ρ) := fun q hq ↦
    Finset.analyticAt_fun_sum _ fun ℓ _ ↦ (hF ℓ q hq).pow 2
  have hS_an : AnalyticOnNhd ℝ S (ball 0 ρ) := fun q hq ↦
    Finset.analyticAt_fun_sum _ fun i _ ↦ (hH i q hq).pow 2
  have hB_an : AnalyticOnNhd ℝ B (ball 0 ρ) := fun q hq ↦ by
    have h1 := (hS_an q hq).pow (2 * M)
    have h2 := ((hS_an q hq).pow 4).sub (hG_an q hq)
    exact h1.mul ((h2.pow 2).add (analyticAt_const.mul ((hG_an q hq).pow 2)))
  have hS_cont0 : ContinuousAt S 0 := (hS_an 0 (mem_ball_self hρ)).continuousAt
  have hS_lt1 : ∀ᶠ q in 𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))), S q < 1 := by
    have h : S 0 < 1 := by rw [show S 0 = 0 from hS0]; norm_num
    exact hS_cont0.eventually (Iio_mem_nhds h)
  obtain ⟨r₁, hr₁, hr₁_S⟩ := Metric.eventually_nhds_iff_ball.mp hS_lt1
  let r₀ : ℝ := min (ρ / 4) r₁
  have hr₀ : 0 < r₀ := lt_min (by positivity) hr₁
  have hr₀_half : r₀ < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
  have h2r₀ : 0 < 2 * r₀ := by linarith
  have h2r₀_ρ : 2 * r₀ < ρ := by linarith [min_le_left (ρ / 4) r₁]
  have hr₀_ρ : r₀ < ρ := by linarith
  have hS_le1 : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀, S q ≤ 1 := fun q hq ↦
    (hr₁_S q (ball_subset_ball (min_le_right _ _) hq)).le
  have hB_bigO : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
      B (fun q ↦ ‖q‖ ^ (4 * M)) := by
    have hS_bigO : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
        S (fun q ↦ ‖q‖ ^ 2) :=
      isBigO_sum_sq_of_eq_zero (fun i ↦ hH i 0 (mem_ball_self hρ)) hS0
    have hS_pow : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
        (fun q ↦ S q ^ (2 * M)) (fun q ↦ ‖q‖ ^ (4 * M)) := by
      have hp := hS_bigO.pow (2 * M)
      refine hp.congr_right fun q ↦ ?_
      rw [← pow_mul]; congr 1; ring
    have hB_le : Asymptotics.IsBigO (𝓝 (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))))
        B (fun q ↦ S q ^ (2 * M)) := by
      refine Asymptotics.IsBigO.of_bound (5 / 2) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) hr₀] with q hq
      have hqρ : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ :=
        ball_subset_ball hr₀_ρ.le hq
      have hA0 : 0 ≤ S q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hA1 : S q ≤ 1 := hS_le1 q hq
      have hg0 : 0 ≤ G q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hg1 : G q ≤ 1 := (hG_le_S q hqρ).trans hA1
      have hB0 : 0 ≤ B q := bumpFun_nonneg M S G hA0
      rw [Real.norm_of_nonneg hB0, Real.norm_of_nonneg (pow_nonneg hA0 _)]
      have hfac : (S q ^ 4 - G q) ^ 2 + (1 / 2) * G q ^ 2 ≤ 5 / 2 := by
        have hS4 : S q ^ 4 ≤ 1 := pow_le_one₀ hA0 hA1
        have hS4_0 : 0 ≤ S q ^ 4 := pow_nonneg hA0 4
        nlinarith [sq_nonneg (S q ^ 4), sq_nonneg (G q)]
      calc B q = S q ^ (2 * M) * ((S q ^ 4 - G q) ^ 2 + (1 / 2) * G q ^ 2) := rfl
        _ ≤ S q ^ (2 * M) * (5 / 2) := mul_le_mul_of_nonneg_left hfac (pow_nonneg hA0 _)
        _ = (5 / 2) * S q ^ (2 * M) := by ring
    exact hB_le.trans hS_pow
  let St : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun z ↦ S (imTailCLM m z)
  let Gt : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun z ↦ G (imTailCLM m z)
  let Bt : EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun z ↦ B (imTailCLM m z)
  let Ft : Fin s → EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun ℓ z ↦ F ℓ (imTailCLM m z)
  let Ht : Fin t → EuclideanSpace ℂ (Fin (m + 2)) → ℝ := fun i z ↦ H i (imTailCLM m z)
  have hcomp_an : ∀ {f : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ},
      AnalyticOnNhd ℝ f (ball 0 ρ) →
      AnalyticOnNhd ℝ (fun z ↦ f (imTailCLM m z)) (ball 0 ρ) := fun {f} hf z hz ↦
    AnalyticAt.comp (g := f) (f := imTailCLM m) (hf _ (imTail_mem_ball hz))
      ((imTailCLM m).analyticAt z)
  have hφ_gr : AnalyticOnNhd ℝ (graphDefFn φ) (ball 0 ρ) := analyticOnNhd_graphDefFn hφ
  have hSt_an : AnalyticOnNhd ℝ St (ball 0 ρ) := hcomp_an hS_an
  have hGt_an : AnalyticOnNhd ℝ Gt (ball 0 ρ) := hcomp_an hG_an
  have hBt_an : AnalyticOnNhd ℝ Bt (ball 0 ρ) := hcomp_an hB_an
  have hFt_an : ∀ ℓ, AnalyticOnNhd ℝ (Ft ℓ) (ball 0 ρ) := fun ℓ ↦ hcomp_an (hF ℓ)
  have hHt_an : ∀ i, AnalyticOnNhd ℝ (Ht i) (ball 0 ρ) := fun i ↦ hcomp_an (hH i)
  obtain ⟨K_φ, hKφ, hKφ_d, hKφ_L⟩ := exists_cdiff_leviForm_bound h2r₀ h2r₀_ρ hφ_gr
  obtain ⟨K_B, hKB, -, hKB_L⟩ := exists_cdiff_leviForm_bound h2r₀ h2r₀_ρ hBt_an
  obtain ⟨K_S, hKS, hKS_d, hKS_L⟩ := exists_cdiff_leviForm_bound h2r₀ h2r₀_ρ hSt_an
  obtain ⟨K_G, hKG, hKG_d, hKG_L⟩ := exists_cdiff_leviForm_bound h2r₀ h2r₀_ρ hGt_an
  choose K_F hKF hKF_d hKF_L using fun ℓ ↦ exists_cdiff_leviForm_bound h2r₀ h2r₀_ρ (hFt_an ℓ)
  choose K_H hKH hKH_d _ using fun i ↦ exists_cdiff_leviForm_bound h2r₀ h2r₀_ρ (hHt_an i)
  set Ku : ℝ := 1 + K_φ
  set K_dS : ℝ := K_S * Ku
  set K_dG : ℝ := K_G * Ku
  set K_LS : ℝ := K_S * Ku ^ 2
  set K_LG : ℝ := K_G * Ku ^ 2
  set K_Hsum : ℝ := 4 * ∑ i : Fin t, (K_H i * Ku) ^ 2
  set K_Q : ℝ := ∑ ℓ : Fin s, (K_F ℓ * Ku) ^ 2
  set K_RG : ℝ := 2 * (∑ ℓ : Fin s, K_F ℓ) * Ku ^ 2
  set Mr : ℝ := (M : ℝ)
  obtain ⟨C_d_out, hCd_out_eq⟩ : ∃ x : ℝ, x = (2 * Mr + 8) * K_dS + 2 * (2 * Mr + 4) * K_dS +
      2 * K_dG + 3 * Mr * K_dS + 3 * K_dG := ⟨_, rfl⟩
  obtain ⟨C_L_out, hCL_out_eq⟩ : ∃ x : ℝ, x =
      ((2 * Mr + 8) * K_LS + (1 / 4) * (2 * Mr + 8) * (2 * Mr + 7) * K_Hsum) +
      (2 * K_LG + 2 * ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) +
        (2 * Mr + 4) * K_dS * K_dG) +
      ((3 / 2) * (2 * K_LG + (1 / 2) * K_dG ^ 2) +
        (3 / 2) * (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) +
        3 * Mr * K_dS * K_dG) := ⟨_, rfl⟩
  obtain ⟨C_d_in, hCd_in_eq⟩ : ∃ x : ℝ, x = (2 * Mr + 8) * K_dS + 2 * (2 * Mr + 4) * K_dS +
      2 * (2 * K_Q + 2) + 3 * Mr * K_dS + 3 * (2 * K_Q + 2) := ⟨_, rfl⟩
  obtain ⟨C_L_in, hCL_in_eq⟩ : ∃ x : ℝ, x =
      ((2 * Mr + 8) * K_LS + (1 / 4) * (2 * Mr + 8) * (2 * Mr + 7) * K_Hsum) +
      2 * K_RG +
      2 * ((2 * Mr + 4) * K_LS + (1 / 4) * (2 * Mr + 4) * (2 * Mr + 3) * K_Hsum) +
      (1 / 5) * (2 * Mr + 4) ^ 2 * K_Hsum + (3 / 20) * K_RG +
      (3 / 2) * (2 * Mr * K_LS + (1 / 4) * (2 * Mr) * (2 * Mr - 1) * K_Hsum) +
      (9 / 5) * Mr ^ 2 * K_Hsum := ⟨_, rfl⟩
  obtain ⟨C_out, hCout_eq⟩ : ∃ x : ℝ, x = 1 + C_L_out + 2 * (K_φ + K_B) * Ku * C_d_out +
      (K_φ + K_B) * C_d_out ^ 2 := ⟨_, rfl⟩
  obtain ⟨C_in, hCin_eq⟩ : ∃ x : ℝ, x = 1 + C_L_in + 2 * (K_φ + K_B) * Ku * C_d_in +
      (K_φ + K_B) * C_d_in ^ 2 := ⟨_, rfl⟩
  have hKu : 0 ≤ Ku := by dsimp only [Ku]; positivity
  have hKdS : 0 ≤ K_dS := by dsimp only [K_dS]; positivity
  have hKdG : 0 ≤ K_dG := by dsimp only [K_dG]; positivity
  have hKLS : 0 ≤ K_LS := by dsimp only [K_LS]; positivity
  have hKLG : 0 ≤ K_LG := by dsimp only [K_LG]; positivity
  have hKHsum : 0 ≤ K_Hsum :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hKQ : 0 ≤ K_Q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hKRG : 0 ≤ K_RG :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ ↦ hKF ℓ)) (sq_nonneg _)
  have hM1 : (0 : ℝ) ≤ 2 * Mr - 1 := by
    have : (3 : ℝ) ≤ Mr := by dsimp only [Mr]; exact_mod_cast hM
    linarith
  have hCd_out : 0 ≤ C_d_out := by rw [hCd_out_eq]; positivity
  have hCL_out : 0 ≤ C_L_out := by rw [hCL_out_eq]; positivity
  have hCd_in : 0 ≤ C_d_in := by rw [hCd_in_eq]; positivity
  have hCL_in : 0 ≤ C_L_in := by rw [hCL_in_eq]; positivity
  have hCout : 0 < C_out := by rw [hCout_eq]; positivity
  have hCin : 0 < C_in := by rw [hCin_eq]; positivity
  have hw_cl_of : ∀ {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))},
      q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀ →
      liftZeroCLM m q ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * r₀) := fun {q} hq ↦ by
    rw [mem_closedBall_zero_iff]
    exact (norm_liftZeroCLM_le m q).trans (by linarith [mem_ball_zero_iff.mp hq])
  have hu_le : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
      ∀ v' : EuclideanSpace ℂ (Fin (m + 1)), ‖tangLift φ q v'‖ ≤ Ku * ‖v'‖ := fun q hq v' ↦ by
    have hq_half : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2) :=
      ball_subset_ball hr₀_half.le hq
    have hinv : ‖(normalCoeff φ q)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (one_le_norm_normalCoeff hφ hq_half)
    rw [tangLift_apply]
    calc ‖tailEmb m v' - ((normalCoeff φ q)⁻¹ *
            cdiff (graphDefFn φ) (liftZeroCLM m q) (tailEmb m v')) •
            EuclideanSpace.single 0 1‖
        ≤ ‖tailEmb m v'‖ + ‖((normalCoeff φ q)⁻¹ *
            cdiff (graphDefFn φ) (liftZeroCLM m q) (tailEmb m v')) •
            EuclideanSpace.single 0 1‖ := norm_sub_le _ _
      _ = ‖v'‖ + ‖(normalCoeff φ q)⁻¹‖ *
            ‖cdiff (graphDefFn φ) (liftZeroCLM m q) (tailEmb m v')‖ := by
            rw [norm_tailEmb, norm_smul, norm_mul,
              show ‖(EuclideanSpace.single 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (m + 2)))‖ = 1 by
                simp, mul_one]
      _ ≤ ‖v'‖ + 1 * (K_φ * ‖tailEmb m v'‖) := by
            have := hKφ_d _ (hw_cl_of hq) (tailEmb m v')
            gcongr
      _ = Ku * ‖v'‖ := by rw [norm_tailEmb]; dsimp only [Ku]; ring
  have hdS_sq_of : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) r₀,
      ∀ v' : EuclideanSpace ℂ (Fin (m + 1)),
      ‖cdiff St (liftZeroCLM m q) (tangLift φ q v')‖ ^ 2 ≤
        K_Hsum * St (liftZeroCLM m q) * ‖v'‖ ^ 2 := fun q hq v' ↦ by
    have hw_ρ := liftZeroCLM_mem_ball (ball_subset_ball hr₀_half.le hq)
    have hcs := norm_sq_cdiff_sum_sq_le Finset.univ (F := Ht)
      (fun i _ ↦ (hHt_an i _ hw_ρ).differentiableAt) (tangLift φ q v')
    have hu := hu_le q hq v'
    have hsum : ∑ i : Fin t, ‖cdiff (Ht i) (liftZeroCLM m q) (tangLift φ q v')‖ ^ 2 ≤
        (∑ i : Fin t, (K_H i * Ku) ^ 2) * ‖v'‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖cdiff (Ht i) (liftZeroCLM m q) (tangLift φ q v')‖ ≤ K_H i * Ku * ‖v'‖ :=
        ((hKH_d i _ (hw_cl_of hq) _).trans (mul_le_mul_of_nonneg_left hu (hKH i))).trans_eq
          (mul_assoc _ _ _).symm
      calc ‖cdiff (Ht i) (liftZeroCLM m q) (tangLift φ q v')‖ ^ 2
          ≤ (K_H i * Ku * ‖v'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (K_H i * Ku) ^ 2 * ‖v'‖ ^ 2 := by ring
    have hA0 : 0 ≤ St (liftZeroCLM m q) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc ‖cdiff St (liftZeroCLM m q) (tangLift φ q v')‖ ^ 2
        ≤ 4 * St (liftZeroCLM m q) *
            ∑ i : Fin t, ‖cdiff (Ht i) (liftZeroCLM m q) (tangLift φ q v')‖ ^ 2 := hcs
      _ ≤ 4 * St (liftZeroCLM m q) * ((∑ i : Fin t, (K_H i * Ku) ^ 2) * ‖v'‖ ^ 2) := by gcongr
      _ = K_Hsum * St (liftZeroCLM m q) * ‖v'‖ ^ 2 := by dsimp only [K_Hsum]; ring
  refine ⟨r₀, C_out, C_in, hr₀, hr₀_half, hCout, hCin, hS_le1, hB_an, hB_bigO, ?_, ?_⟩
  · -- Global outer-zone lower bound
    intro ε hε q hq v' φ₁
    have hq_half : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2) :=
      ball_subset_ball hr₀_half.le hq
    have hq_ρ : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ :=
      ball_subset_ball hr₀_ρ.le hq
    let w := liftZeroCLM m q
    let u := tangLift φ q v'
    have hw_ρ : w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ := liftZeroCLM_mem_ball hq_half
    have hw_cl : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * r₀) := hw_cl_of hq
    have hSt_w : St w = S q := by simp [St, w]
    have hGt_w : Gt w = G q := by simp [Gt, w]
    have hA0 : 0 ≤ St w := by rw [hSt_w]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA1 : St w ≤ 1 := by rw [hSt_w]; exact hS_le1 q hq
    have hg0 : 0 ≤ Gt w := by rw [hGt_w]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgA : Gt w ≤ St w := by rw [hSt_w, hGt_w]; exact hG_le_S q hq_ρ
    have hSt2 : ContDiffAt ℝ 2 St w := (hSt_an w hw_ρ).contDiffAt.of_le le_top
    have hGt2 : ContDiffAt ℝ 2 Gt w := (hGt_an w hw_ρ).contDiffAt.of_le le_top
    have hu := hu_le q hq v'
    have hLS : |(TauCeti.leviForm St w u u).re| ≤ K_LS * ‖v'‖ ^ 2 := by
      calc |(TauCeti.leviForm St w u u).re|
          ≤ ‖TauCeti.leviForm St w u u‖ := Complex.abs_re_le_norm _
        _ ≤ K_S * ‖u‖ * ‖u‖ := hKS_L w hw_cl u u
        _ ≤ K_S * (Ku * ‖v'‖) * (Ku * ‖v'‖) := by gcongr
        _ = K_LS * ‖v'‖ ^ 2 := by dsimp only [K_LS]; ring
    have hLG : |(TauCeti.leviForm Gt w u u).re| ≤ K_LG * ‖v'‖ ^ 2 := by
      calc |(TauCeti.leviForm Gt w u u).re|
          ≤ ‖TauCeti.leviForm Gt w u u‖ := Complex.abs_re_le_norm _
        _ ≤ K_G * ‖u‖ * ‖u‖ := hKG_L w hw_cl u u
        _ ≤ K_G * (Ku * ‖v'‖) * (Ku * ‖v'‖) := by gcongr
        _ = K_LG * ‖v'‖ ^ 2 := by dsimp only [K_LG]; ring
    have hdS : ‖cdiff St w u‖ ≤ K_dS * ‖v'‖ :=
      ((hKS_d w hw_cl u).trans (mul_le_mul_of_nonneg_left hu hKS)).trans_eq
        (mul_assoc _ _ _).symm
    have hdG : ‖cdiff Gt w u‖ ≤ K_dG * ‖v'‖ :=
      ((hKG_d w hw_cl u).trans (mul_le_mul_of_nonneg_left hu hKG)).trans_eq
        (mul_assoc _ _ _).symm
    have hL_out : |(TauCeti.leviForm Bt w u u).re| ≤ C_L_out * S q ^ (2 * M) * ‖v'‖ ^ 2 := by
      have h := leviForm_bump_outer_le hM hSt2 hGt2 hKLS hKLG hKHsum hKdS hKdG (norm_nonneg v')
        hA0 hA1 hg0 hgA hLS hLG (hdS_sq_of q hq v') hdS hdG
      rw [hCL_out_eq]; rwa [hSt_w] at h
    have hd_out : ‖cdiff Bt w u‖ ≤ C_d_out * S q ^ (2 * M) * ‖v'‖ := by
      have h := cdiff_bump_outer_le hM (hSt2.differentiableAt (by norm_num))
        (hGt2.differentiableAt (by norm_num)) hKdS hKdG (norm_nonneg v') hA0 hA1 hg0 hgA hdS hdG
      rw [hCd_out_eq]; rwa [hSt_w] at h
    have hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball 0 ρ) := fun p hp ↦
      (hφ p hp).sub (analyticAt_const.mul (hB_an p hp))
    have hinv1 : ‖(normalCoeff φ₁ q)⁻¹‖ ≤ 1 :=
      (norm_inv _).trans_le (inv_le_one_of_one_le₀ (one_le_norm_normalCoeff hφ₁_an hq_half))
    let δ : ℂ := (ε : ℂ) * (normalCoeff φ₁ q)⁻¹ * cdiff Bt w u
    have hδ : ‖δ‖ ≤ ε * C_d_out * S q ^ (2 * M) * ‖v'‖ := by
      dsimp only [δ]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hinv1 hε.1) hd_out (norm_nonneg _)
        (mul_nonneg hε.1 zero_le_one)).trans_eq (by ring)
    have hsp := redLevi_perturb_split hφ hB_an hε hq_half v' hKφ hKB hKu hu
      (hKφ_L w hw_cl) (hKB_L w hw_cl)
    have hL0 : 0 - C_L_out * S q ^ (2 * M) * ‖v'‖ ^ 2 ≤ -(TauCeti.leviForm Bt w u u).re := by
      rw [zero_sub]; exact neg_le_neg (abs_le.mp hL_out).2
    have hres := perturb_combine_lower hε.1 hε.2 (pow_nonneg (hSt_w ▸ hA0) _)
      (pow_le_one₀ (n := 2 * M) (hSt_w ▸ hA0) (hSt_w ▸ hA1)) (norm_nonneg v') hKφ hKB hKu
      (norm_nonneg δ) hδ hL0 hsp
    rw [mul_zero, add_zero, ← hCout_eq] at hres
    exact hres
  · -- Inner-zone (`G q ≤ (1 / 20) * S q ^ 4`) lower bound
    intro ε hε q hq hinner v' φ₁
    have hq_half : q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) (ρ / 2) :=
      ball_subset_ball hr₀_half.le hq
    let w := liftZeroCLM m q
    let u := tangLift φ q v'
    have hw_ρ : w ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 2))) ρ := liftZeroCLM_mem_ball hq_half
    have hw_cl : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin (m + 2))) (2 * r₀) := hw_cl_of hq
    have hSt_w : St w = S q := by simp [St, w]
    have hGt_w : Gt w = G q := by simp [Gt, w]
    have hA0 : 0 ≤ St w := by rw [hSt_w]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA1 : St w ≤ 1 := by rw [hSt_w]; exact hS_le1 q hq
    have hg0 : 0 ≤ Gt w := by rw [hGt_w]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hinner_w : Gt w ≤ (1 / 20) * St w ^ 4 := by rwa [hSt_w, hGt_w]
    have hSt2 : ContDiffAt ℝ 2 St w := (hSt_an w hw_ρ).contDiffAt.of_le le_top
    have hGt2 : ContDiffAt ℝ 2 Gt w := (hGt_an w hw_ρ).contDiffAt.of_le le_top
    have hu := hu_le q hq v'
    have hLS : |(TauCeti.leviForm St w u u).re| ≤ K_LS * ‖v'‖ ^ 2 := by
      calc |(TauCeti.leviForm St w u u).re|
          ≤ ‖TauCeti.leviForm St w u u‖ := Complex.abs_re_le_norm _
        _ ≤ K_S * ‖u‖ * ‖u‖ := hKS_L w hw_cl u u
        _ ≤ K_S * (Ku * ‖v'‖) * (Ku * ‖v'‖) := by gcongr
        _ = K_LS * ‖v'‖ ^ 2 := by dsimp only [K_LS]; ring
    have hdS : ‖cdiff St w u‖ ≤ K_dS * ‖v'‖ :=
      ((hKS_d w hw_cl u).trans (mul_le_mul_of_nonneg_left hu hKS)).trans_eq
        (mul_assoc _ _ _).symm
    let Q : ℝ := (quadFormF φ F q v' v').re
    have hQ_eq : Q = ∑ ℓ : Fin s, ‖cdiff (Ft ℓ) w u‖ ^ 2 := re_quadFormF_self φ F q v'
    have hQ0 : 0 ≤ Q := re_quadFormF_self_nonneg φ F q v'
    have hQ_le : Q ≤ K_Q * ‖v'‖ ^ 2 := by
      rw [hQ_eq]; dsimp only [K_Q]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have h1 : ‖cdiff (Ft ℓ) w u‖ ≤ K_F ℓ * Ku * ‖v'‖ :=
        ((hKF_d ℓ w hw_cl u).trans (mul_le_mul_of_nonneg_left hu (hKF ℓ))).trans_eq
          (mul_assoc _ _ _).symm
      calc ‖cdiff (Ft ℓ) w u‖ ^ 2 ≤ (K_F ℓ * Ku * ‖v'‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (K_F ℓ * Ku) ^ 2 * ‖v'‖ ^ 2 := by ring
    have hdG_sq : ‖cdiff Gt w u‖ ^ 2 ≤ 4 * Gt w * Q := by
      rw [hQ_eq]
      exact norm_sq_cdiff_sum_sq_le Finset.univ (F := Ft)
        (fun ℓ _ ↦ (hFt_an ℓ w hw_ρ).differentiableAt) u
    have hdG_in : ‖cdiff Gt w u‖ ≤ (2 * K_Q + 2) * St w ^ 2 * ‖v'‖ := by
      have hsq : ‖cdiff Gt w u‖ ^ 2 ≤ ((2 * K_Q + 2) * St w ^ 2 * ‖v'‖) ^ 2 := by
        have hKQ_sq : (1 / 5) * K_Q ≤ (2 * K_Q + 2) ^ 2 := by
          have : 0 ≤ 4 * K_Q ^ 2 + (39 / 5) * K_Q + 4 := by positivity
          linarith only [this]
        calc ‖cdiff Gt w u‖ ^ 2 ≤ 4 * Gt w * Q := hdG_sq
          _ ≤ 4 * ((1 / 20) * St w ^ 4) * (K_Q * ‖v'‖ ^ 2) := by gcongr
          _ = ((1 / 5) * K_Q) * (St w ^ 2) ^ 2 * ‖v'‖ ^ 2 := by ring
          _ ≤ (2 * K_Q + 2) ^ 2 * (St w ^ 2) ^ 2 * ‖v'‖ ^ 2 := by gcongr
          _ = ((2 * K_Q + 2) * St w ^ 2 * ‖v'‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq (by positivity)
    have hLG_in : |(TauCeti.leviForm Gt w u u).re - (1 / 2) * Q| ≤
        K_RG * St w ^ 2 * ‖v'‖ ^ 2 := by
      rw [hQ_eq]
      exact sum_sq_leviForm_inner_err (fun ℓ ↦ (hFt_an ℓ w hw_ρ).contDiffAt.of_le le_top)
        hA0 hKu (norm_nonneg v') hinner_w hu hKF (fun ℓ ↦ hKF_L ℓ w hw_cl u u)
    have hL_in : (1 / 4) * S q ^ (2 * M + 4) * Q - C_L_in * S q ^ (2 * M + 6) * ‖v'‖ ^ 2 ≤
        -(TauCeti.leviForm Bt w u u).re := by
      have h := leviForm_bump_inner_le hM hSt2 hGt2 hQ0 hKLS hKRG hKHsum (norm_nonneg v')
        hA0 hA1 hg0 hinner_w hLS hLG_in (hdS_sq_of q hq v') hdG_sq
      rw [hCL_in_eq]; rwa [hSt_w] at h
    have hd_in : ‖cdiff Bt w u‖ ≤ C_d_in * S q ^ (2 * M + 6) * ‖v'‖ := by
      have h := cdiff_bump_inner_le hM (hSt2.differentiableAt (by norm_num))
        (hGt2.differentiableAt (by norm_num)) hKdS hKQ (norm_nonneg v') hA0 hA1 hg0 hinner_w
        hdS hdG_in
      rw [hCd_in_eq]; rwa [hSt_w] at h
    have hφ₁_an : AnalyticOnNhd ℝ φ₁ (ball 0 ρ) := fun p hp ↦
      (hφ p hp).sub (analyticAt_const.mul (hB_an p hp))
    have hinv1 : ‖(normalCoeff φ₁ q)⁻¹‖ ≤ 1 :=
      (norm_inv _).trans_le (inv_le_one_of_one_le₀ (one_le_norm_normalCoeff hφ₁_an hq_half))
    let δ : ℂ := (ε : ℂ) * (normalCoeff φ₁ q)⁻¹ * cdiff Bt w u
    have hδ : ‖δ‖ ≤ ε * C_d_in * S q ^ (2 * M + 6) * ‖v'‖ := by
      dsimp only [δ]; rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hinv1 hε.1) hd_in (norm_nonneg _)
        (mul_nonneg hε.1 zero_le_one)).trans_eq (by ring)
    have hsp := redLevi_perturb_split hφ hB_an hε hq_half v' hKφ hKB hKu hu
      (hKφ_L w hw_cl) (hKB_L w hw_cl)
    have hres := perturb_combine_lower hε.1 hε.2 (pow_nonneg (hSt_w ▸ hA0) _)
      (pow_le_one₀ (n := 2 * M + 6) (hSt_w ▸ hA0) (hSt_w ▸ hA1)) (norm_nonneg v') hKφ hKB hKu
      (norm_nonneg δ) hδ hL_in hsp
    have hgain : ε * ((1 / 4) * S q ^ (2 * M + 4) * Q) = (1 / 4) * ε * S q ^ (2 * M + 4) * Q := by
      ring
    rw [hgain, ← hCin_eq] at hres
    exact hres

end BumpingStepsSec

end

end Complex
