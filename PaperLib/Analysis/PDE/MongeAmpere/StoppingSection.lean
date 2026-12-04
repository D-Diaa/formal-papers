module

public import PaperLib.Analysis.PDE.MongeAmpere.HessianSpectral
public import PaperLib.Analysis.PDE.MongeAmpere.SavinStrict
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Stopping-Time Sections for Interior Monge–Ampère Regularity

Under standard Lean axioms, helper lemmas supporting the De Philippis–Figalli–Savin (2013)
interior `W^{2, 1+ε}`
estimate:

* `TauCeti.PDE.MongeAmpere.laplacian_eq_det_fderiv_gradient_of_finrank_eq_one` — in dimension 1,
  `Δ v x = det D²v x`.
* `TauCeti.PDE.MongeAmpere.exists_gradient_bound_on_sublevel_of_normalized` — uniform gradient
  bound on `{v < -t}` of a normalized Monge–Ampère solution via Aleksandrov maximum principle.
* `TauCeti.PDE.MongeAmpere.laplacian_le_mul_height_frobSq_of_small_section` — asymptotic lower
  bound `(r² / 16) * Δ v x ≤ h * frobSq T.linear` on small normalized sections via 1D quadratic
  comparison.
* `TauCeti.PDE.MongeAmpere.exists_stopping_section_of_dim_ge_two` — discrete dyadic stopping-time
  section selection in dimension `n ≥ 2`.
-/

public section

noncomputable section

namespace TauCeti.PDE.MongeAmpere

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

section StoppingHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- In dimension 1, the Euclidean Laplacian agrees with the Hessian determinant. -/
theorem laplacian_eq_det_fderiv_gradient_of_finrank_eq_one (v : E → ℝ) (x : E)
    (hn1 : finrank ℝ E = 1) : Δ v x = (fderiv ℝ (∇ v) x).det := by
  set b := stdOrthonormalBasis ℝ E
  set i₀ : Fin (finrank ℝ E) := ⟨0, by omega⟩
  have hi : ∀ i : Fin (finrank ℝ E), i = i₀ := fun i ↦ Fin.ext (by omega)
  set A : E →ₗ[ℝ] E := (fderiv ℝ (∇ v) x).toLinearMap
  set M := LinearMap.toMatrix b.toBasis b.toBasis A
  have hdet : A.det = M i₀ i₀ := by
    rw [← LinearMap.det_toMatrix b.toBasis A]
    change M.det = M i₀ i₀
    rw [Matrix.det_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin (finrank ℝ E)), σ = 1 := fun σ ↦
      Equiv.Perm.ext fun i ↦ by rw [hi (σ i), Equiv.Perm.one_apply, hi i]
    rw [Finset.sum_eq_single 1 (fun σ _ hne ↦ absurd (hperm σ) hne) (by simp)]
    simp only [Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, one_smul]
    rw [Finset.prod_eq_single i₀ (fun i _ hne ↦ absurd (hi i) hne) (by simp)]
  have hM : M i₀ i₀ = ⟪fderiv ℝ (∇ v) x (b i₀), b i₀⟫_ℝ := by
    simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, A,
      ContinuousLinearMap.coe_coe, real_inner_comm]
  have hΔ : Δ v x = ⟪fderiv ℝ (∇ v) x (b i₀), b i₀⟫_ℝ := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis v) x,
      Finset.sum_eq_single i₀ (fun i _ hne ↦ absurd (hi i) hne) (by simp)]
    rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero, ← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
  change Δ v x = A.det
  rw [hdet, hM, hΔ]

include μ in
/-- Nonpositivity of a convex function on a bounded open set vanishing on the frontier. -/
private lemma nonpos_on_of_frontier_zero {G : Set E} {v : E → ℝ}
    (hGo : IsOpen G) (hGb : Bornology.IsBounded G) (hv : ConvexOn ℝ G v)
    (hvc : ContinuousOn v (closure G)) (hfr : ∀ x ∈ frontier G, v x = 0)
    {x : E} (hx : x ∈ G) : v x ≤ 0 := by
  classical
  have h0MA : mongeAmpereMeasure μ (fun y ↦ if y ∈ G then ((0 : ℝ) : EReal) else ⊤) ≤
      mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) := by
    rw [mongeAmpereMeasure_ite_const μ 0]
    exact bot_le
  exact le_of_mongeAmpereMeasure_le_of_le_frontier μ hGo hGb (convexOn_const 0 hv.1) hv
    continuousOn_const hvc h0MA (fun y hy ↦ (hfr y hy).le) hx

/-- Uniform gradient bound on a sublevel set `{v < -t}` of a normalized convex solution
`G ⊆ ball 0 1` with `v = 0` on `frontier G` and `MA_v ≤ Lam μ`. -/
theorem exists_gradient_bound_on_sublevel_of_normalized (Lam : ℝ≥0) {t : ℝ}
    (ht : 0 < t) :
    ∃ L_grad : ℝ, 0 < L_grad ∧
      ∀ (G : Set E) [DecidablePred (· ∈ G)] (v : E → ℝ),
        IsOpen G → G ⊆ ball 0 1 → ConvexOn ℝ G v → ContDiffOn ℝ 2 v G →
        ContinuousOn v (closure G) → (∀ x ∈ frontier G, v x = 0) →
        mongeAmpereMeasure μ (fun x ↦ if x ∈ G then (v x : EReal) else ⊤) ≤
          (Lam : ℝ≥0∞) • μ.restrict G →
        ∀ x ∈ G, v x < -t → ‖fderiv ℝ v x‖ ≤ L_grad := by
  classical
  set n := finrank ℝ E
  have hn : 1 ≤ n := finrank_pos
  set K_abp : ℝ := 2 ^ (n + 1) * 2 ^ (n - 1) * ((Lam : ℝ) + 1)
  have hKabp_pos : 0 < K_abp := by positivity
  set C_depth : ℝ := max 1 ((2 * K_abp) ^ (1 / (n : ℝ)))
  have hC_pos : 0 < C_depth := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set d_t : ℝ := t ^ n / K_abp
  have hdt_pos : 0 < d_t := by positivity
  set L_grad : ℝ := 2 * C_depth / d_t
  refine ⟨L_grad, by positivity, fun G _ v hGo hG1 hv hv_cd hvc hfr hMAhi x hxG hvx ↦ ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hG1
  have hdiam : diam G ≤ 2 := by
    calc diam G ≤ diam (ball (0 : E) 1) := diam_mono hG1 isBounded_ball
      _ = 2 := by rw [diam_ball_eq 0 zero_le_one]; ring
  have hMAG_le : mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) G ≤
      ENNReal.ofReal ((Lam : ℝ) + 1) * μ (ball 0 1) := by
    have h1 := Measure.le_iff'.1 hMAhi G
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_self] at h1
    refine h1.trans ?_
    have hLam_le : (Lam : ℝ≥0∞) ≤ ENNReal.ofReal ((Lam : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hμG : μ G ≤ μ (ball 0 1) := measure_mono hG1
    gcongr
  have habp : ∀ z ∈ G, (-v z) ^ n ≤ K_abp * infDist z Gᶜ := fun z hz ↦ by
    have hvle0 : v z ≤ 0 := nonpos_on_of_frontier_zero μ hGo hGb hv hvc hfr hz
    have hamp := ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure μ hGo hGb hv hvc
      (fun y hy ↦ (hfr y hy).ge) hz
    have hB1_ne0 : μ (ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
    have hB1_top : μ (ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have h2 : ENNReal.ofReal ((-v z) ^ n) * μ (ball 0 1) ≤
        ENNReal.ofReal (K_abp * infDist z Gᶜ) * μ (ball 0 1) := by
      rw [ENNReal.ofReal_pow (by linarith : 0 ≤ -v z)]
      refine hamp.trans ?_
      have hdiam_pow : diam G ^ (n - 1) * infDist z Gᶜ ≤ 2 ^ (n - 1) * infDist z Gᶜ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ diam_nonneg hdiam _) infDist_nonneg
      calc 2 ^ (n + 1) * ENNReal.ofReal (diam G ^ (n - 1) * infDist z Gᶜ) *
            mongeAmpereMeasure μ (fun y ↦ if y ∈ G then (v y : EReal) else ⊤) G
          ≤ 2 ^ (n + 1) * ENNReal.ofReal (2 ^ (n - 1) * infDist z Gᶜ) *
              (ENNReal.ofReal ((Lam : ℝ) + 1) * μ (ball 0 1)) := by gcongr
        _ = ENNReal.ofReal (K_abp * infDist z Gᶜ) * μ (ball 0 1) := by
            have h2pow : (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) := by
              rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
            have hnn1 : 0 ≤ (2 : ℝ) ^ (n + 1) * (2 ^ (n - 1) * infDist z Gᶜ) :=
              mul_nonneg (by positivity) (mul_nonneg (by positivity) infDist_nonneg)
            rw [h2pow, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hnn1]
            congr 2; dsimp only [K_abp]; ring
    have h3 := (ENNReal.mul_le_mul_iff_left hB1_ne0 hB1_top).1 h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKabp_pos.le infDist_nonneg)).1 h3
  have hv_lo : -C_depth ≤ v x := by
    have hvle0 : v x ≤ 0 := nonpos_on_of_frontier_zero μ hGo hGb hv hvc hfr hxG
    have hinf_le : infDist x Gᶜ ≤ 2 := by
      have hex : ∃ w ∈ Gᶜ, ‖w‖ = 1 := by
        refine ⟨stdOrthonormalBasis ℝ E ⟨0, hn⟩, fun h ↦ ?_,
          (stdOrthonormalBasis ℝ E).norm_eq_one _⟩
        have h1 := mem_ball_zero_iff.1 (hG1 h)
        rw [(stdOrthonormalBasis ℝ E).norm_eq_one _] at h1
        linarith
      rcases hex with ⟨w, hw, hwn⟩
      calc infDist x Gᶜ ≤ dist x w := infDist_le_dist_of_mem hw
        _ ≤ ‖x‖ + ‖w‖ := by rw [dist_eq_norm]; exact norm_sub_le x w
        _ ≤ 2 := by linarith [mem_ball_zero_iff.1 (hG1 hxG)]
    have hpow : (-v x) ^ n ≤ 2 * K_abp := by
      calc (-v x) ^ n ≤ K_abp * infDist x Gᶜ := habp x hxG
        _ ≤ K_abp * 2 := mul_le_mul_of_nonneg_left hinf_le hKabp_pos.le
        _ = 2 * K_abp := by ring
    have hnv : -v x ≤ (2 * K_abp) ^ (1 / (n : ℝ)) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (by linarith) n) hpow
        (by positivity : (0 : ℝ) ≤ 1 / n)
      rw [← Real.rpow_natCast (-v x) n, ← Real.rpow_mul (by linarith),
        mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one] at h1
      exact h1
    linarith [le_max_right (1 : ℝ) ((2 * K_abp) ^ (1 / (n : ℝ)))]
  have hdist_ge : d_t ≤ infDist x Gᶜ := by
    have h1 : t ^ n ≤ (-v x) ^ n := pow_le_pow_left₀ ht.le (by linarith) n
    exact (div_le_iff₀ hKabp_pos).2 (by linarith [h1.trans (habp x hxG)])
  have hballG : ball x d_t ⊆ G :=
    (ball_subset_ball hdist_ge).trans
      (by simpa using ball_infDist_subset_compl (x := x) (s := Gᶜ))
  have hdiff : DifferentiableAt ℝ v x :=
    (hv_cd.contDiffAt (hGo.mem_nhds hxG)).differentiableAt two_ne_zero
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  set s : ℝ := d_t / (2 * ‖w‖)
  have hs : 0 < s := by positivity
  have hplus : x + s • w ∈ G := by
    refine hballG ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    have : s * ‖w‖ = d_t / 2 := by dsimp only [s]; field_simp
    linarith
  have hminus : x - s • w ∈ G := by
    refine hballG ?_
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
    have : s * ‖w‖ = d_t / 2 := by dsimp only [s]; field_simp
    linarith
  have h1 := fderiv_sub_le_of_convexOn hGo hv hxG hdiff hplus
  have h2 := fderiv_sub_le_of_convexOn hGo hv hxG hdiff hminus
  have hvp : v (x + s • w) ≤ 0 := nonpos_on_of_frontier_zero μ hGo hGb hv hvc hfr hplus
  have hvm : v (x - s • w) ≤ 0 := nonpos_on_of_frontier_zero μ hGo hGb hv hvc hfr hminus
  rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
  rw [sub_sub_cancel_left, map_neg, map_smul, smul_eq_mul] at h2
  have habs : |s * fderiv ℝ v x w| ≤ C_depth := abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hs] at habs
  rw [Real.norm_eq_abs]
  have hle : |fderiv ℝ v x w| ≤ C_depth / s := (le_div_iff₀ hs).2 (by linarith)
  refine hle.trans_eq ?_
  dsimp only [s, L_grad]
  field_simp

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **Asymptotic lower bound on `h * frobSq T.linear` for small sections.**
If `S = convexSection G v x (fderiv ℝ v x).toLinearMap h` is normalized by `ball 0 r ⊆ T '' S`
and lies inside `ball x δ ⊆ G` on which every diagonal Hessian entry drops by at most
`Δ v x / (2 * n)`, then `(r ^ 2 / 16) * Δ v x ≤ h * frobSq T.linear`. -/
theorem laplacian_le_mul_height_frobSq_of_small_section {G : Set E} {v : E → ℝ}
    {x : E} {r h δ : ℝ} {T : E ≃ᵃ[ℝ] E}
    (hGo : IsOpen G) (hv : ConvexOn ℝ G v) (hv_cd : ContDiffOn ℝ 2 v G) (hx : x ∈ G)
    (hr : 0 < r) (_hh : 0 < h) (hΔ : 0 < Δ v x)
    (hballG : ball x δ ⊆ G)
    (hS_ball : convexSection G v x (fderiv ℝ v x).toLinearMap h ⊆ ball x δ)
    (hTr : ball 0 r ⊆ T '' convexSection G v x (fderiv ℝ v x).toLinearMap h)
    (hosc : ∀ y ∈ ball x δ, ∀ i : Fin (finrank ℝ E),
      iteratedFDeriv ℝ 2 v x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] -
        Δ v x / (2 * (finrank ℝ E : ℝ)) ≤
      iteratedFDeriv ℝ 2 v y ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]) :
    (r ^ 2 / 16) * Δ v x ≤ h * frobSq (T.linear : E →ₗ[ℝ] E) := by
  set n := finrank ℝ E
  set b := stdOrthonormalBasis ℝ E
  set S := convexSection G v x (fderiv ℝ v x).toLinearMap h
  have hx_diff : DifferentiableAt ℝ v x :=
    (hv_cd.contDiffAt (hGo.mem_nhds hx)).differentiableAt two_ne_zero
  have hp₀ : T.symm 0 ∈ S := by
    rcases hTr (mem_ball_self hr) with ⟨z, hz, hz0⟩
    simpa [← hz0] using hz
  set p₀ : E := T.symm 0
  have hcoord : ∀ i : Fin n,
      (iteratedFDeriv ℝ 2 v x ![b i, b i] - Δ v x / (2 * (n : ℝ))) * (r ^ 2 / 8) ≤
        h * ‖(T.linear : E →ₗ[ℝ] E) (b i)‖ ^ 2 := fun i ↦ by
    set e : E := b i
    set w : E := (T.linear : E →ₗ[ℝ] E) e
    have hw_ne : w ≠ 0 := by
      intro hw0
      have he0 : e = 0 := T.linear.injective (by simpa [w] using hw0)
      have h1 := b.norm_eq_one i
      rw [show b i = 0 from he0, norm_zero] at h1
      norm_num at h1
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    set s : ℝ := r / (2 * ‖w‖)
    have hs : 0 < s := by positivity
    have hT_line : ∀ t : ℝ, T (p₀ + t • e) = t • w := fun t ↦ by
      have hsub := T.map_vadd p₀ (t • e)
      rw [add_comm p₀]
      simpa only [vadd_eq_add, p₀, AffineEquiv.apply_symm_apply, add_zero, map_smul, w,
        LinearEquiv.coe_coe] using hsub
    have hmem_pm : ∀ t : ℝ, |t| ≤ s → p₀ + t • e ∈ S := fun t ht ↦ by
      have hball : t • w ∈ ball (0 : E) r := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
        have hsr : s * ‖w‖ = r / 2 := by dsimp only [s]; field_simp
        have : |t| * ‖w‖ ≤ s * ‖w‖ := mul_le_mul_of_nonneg_right ht hwn.le
        linarith
      rcases hTr hball with ⟨z, hz, hzw⟩
      have hzeq : z = p₀ + t • e := T.injective (by rw [hzw, hT_line t])
      exact hzeq ▸ hz
    have hseg_S : ∀ t ∈ Icc (-s) s, p₀ + t • e ∈ S := fun t ht ↦
      hmem_pm t (abs_le.2 ht)
    set c : ℝ := iteratedFDeriv ℝ 2 v x ![e, e] - Δ v x / (2 * (n : ℝ))
    set f : ℝ → ℝ := fun t ↦ v (p₀ + t • e) - v x - fderiv ℝ v x (p₀ + t • e - x)
    set g : ℝ → ℝ := fun t ↦ f t - (c / 2) * t ^ 2
    set g' : ℝ → ℝ := fun t ↦ fderiv ℝ v (p₀ + t • e) e - fderiv ℝ v x e - c * t
    have hgd : ∀ t ∈ Icc (-s) s, HasDerivAt g (g' t) t := fun t ht ↦ by
      have htG : p₀ + t • e ∈ G := hballG (hS_ball (hseg_S t ht))
      have hline : HasDerivAt (fun τ : ℝ ↦ p₀ + τ • e) e t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const e).const_add p₀
      have hv_d : HasDerivAt (fun τ ↦ v (p₀ + τ • e)) (fderiv ℝ v (p₀ + t • e) e) t :=
        ((hv_cd.contDiffAt (hGo.mem_nhds htG)).differentiableAt
          two_ne_zero).hasFDerivAt.comp_hasDerivAt t hline
      have hlin_d : HasDerivAt (fun τ ↦ fderiv ℝ v x (p₀ + τ • e - x))
          (fderiv ℝ v x e) t := by
        have h1 : HasDerivAt (fun τ ↦ p₀ + τ • e - x) e t := hline.sub_const x
        exact (fderiv ℝ v x).hasFDerivAt.comp_hasDerivAt t h1
      have hq_d : HasDerivAt (fun τ : ℝ ↦ (c / 2) * τ ^ 2) (c * t) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_mul (c / 2))
        convert h1 using 1
        ring
      exact ((hv_d.sub_const (v x)).sub hlin_d).sub hq_d
    have hg'd : ∀ t ∈ Icc (-s) s,
        HasDerivAt g' (iteratedFDeriv ℝ 2 v (p₀ + t • e) ![e, e] - c) t := fun t ht ↦ by
      have htG : p₀ + t • e ∈ G := hballG (hS_ball (hseg_S t ht))
      have hcd_t : ContDiffAt ℝ 2 v (p₀ + t • e) := hv_cd.contDiffAt (hGo.mem_nhds htG)
      have hline : HasDerivAt (fun τ : ℝ ↦ p₀ + τ • e) e t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const e).const_add p₀
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ v) (p₀ + t • e) :=
        (hcd_t.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hfd_line : HasDerivAt (fun τ ↦ fderiv ℝ v (p₀ + τ • e))
          (fderiv ℝ (fderiv ℝ v) (p₀ + t • e) e) t :=
        hfd_diff.hasFDerivAt.comp_hasDerivAt t hline
      have hev_d : HasDerivAt (fun τ ↦ fderiv ℝ v (p₀ + τ • e) e)
          (iteratedFDeriv ℝ 2 v (p₀ + t • e) ![e, e]) t := by
        have h1 := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt t hfd_line
        have h2 : fderiv ℝ (fderiv ℝ v) (p₀ + t • e) e e =
            iteratedFDeriv ℝ 2 v (p₀ + t • e) ![e, e] := by
          rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_zero]
        rw [← h2]
        exact h1
      have hct : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c
      exact (hev_d.sub_const (fderiv ℝ v x e)).sub hct
    have hg_cont : ContinuousOn g (Icc (-s) s) := fun t ht ↦
      (hgd t ht).continuousAt.continuousWithinAt
    have hg'_cont : ContinuousOn g' (Icc (-s) s) := fun t ht ↦
      (hg'd t ht).continuousAt.continuousWithinAt
    -- Apply MVT to `g` on `[0, s]` and `[-s, 0]`, then to `g'` for `g' t₂ ≤ g' 0 ≤ g' t₁`.
    obtain ⟨t₁, ht₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hs
      (hg_cont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun t ht ↦ hgd t ⟨by linarith [ht.1], ht.2.le⟩)
    obtain ⟨t₂, ht₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : -s < 0)
      (hg_cont.mono (Icc_subset_Icc le_rfl hs.le))
      (fun t ht ↦ hgd t ⟨ht.1.le, by linarith [ht.2]⟩)
    have hg'1 : g' 0 ≤ g' t₁ := by
      obtain ⟨τ, hτ, hτeq⟩ := exists_hasDerivAt_eq_slope g'
        (fun τ ↦ iteratedFDeriv ℝ 2 v (p₀ + τ • e) ![e, e] - c) ht₁.1
        (hg'_cont.mono (Icc_subset_Icc (by linarith) ht₁.2.le))
        (fun τ hτ ↦ hg'd τ ⟨by linarith [hτ.1], hτ.2.le.trans ht₁.2.le⟩)
      have hτ_mem : τ ∈ Icc (-s) s := ⟨by linarith [hτ.1], hτ.2.le.trans ht₁.2.le⟩
      have hnn : 0 ≤ iteratedFDeriv ℝ 2 v (p₀ + τ • e) ![e, e] - c :=
        sub_nonneg.2 (hosc _ (hS_ball (hseg_S τ hτ_mem)) i)
      rw [hτeq, sub_zero] at hnn
      rcases div_nonneg_iff.1 hnn with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith [ht₁.1]
    have hg'2 : g' t₂ ≤ g' 0 := by
      obtain ⟨τ, hτ, hτeq⟩ := exists_hasDerivAt_eq_slope g'
        (fun τ ↦ iteratedFDeriv ℝ 2 v (p₀ + τ • e) ![e, e] - c) ht₂.2
        (hg'_cont.mono (Icc_subset_Icc ht₂.1.le hs.le))
        (fun τ hτ ↦ hg'd τ ⟨ht₂.1.le.trans hτ.1.le, hτ.2.le.trans hs.le⟩)
      have hτ_mem : τ ∈ Icc (-s) s := ⟨ht₂.1.le.trans hτ.1.le, hτ.2.le.trans hs.le⟩
      have hnn : 0 ≤ iteratedFDeriv ℝ 2 v (p₀ + τ • e) ![e, e] - c :=
        sub_nonneg.2 (hosc _ (hS_ball (hseg_S τ hτ_mem)) i)
      rw [hτeq, zero_sub] at hnn
      have hpos : 0 < -t₂ := by linarith [ht₂.2]
      have hnum : 0 ≤ g' 0 - g' t₂ := by
        have := mul_nonneg hnn hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    have hsec_nn : 0 ≤ g s + g (-s) - 2 * g 0 := by
      have hcmp : (g 0 - g (-s)) / (0 - -s) ≤ (g s - g 0) / (s - 0) := by
        rw [← hslope₁, ← hslope₂]; exact hg'2.trans hg'1
      rw [sub_zero, zero_sub, neg_neg] at hcmp
      have := (div_le_div_iff_of_pos_right hs).1 hcmp
      linarith
    have hf0 : 0 ≤ f 0 := by
      have h1 := fderiv_sub_le_of_convexOn hGo hv hx hx_diff (convexSection_subset hp₀)
      dsimp only [f]
      rw [zero_smul, add_zero]
      linarith
    have hfs : f s < h := by
      have h1 := (mem_convexSection_iff.1 (hseg_S s ⟨by linarith, le_rfl⟩)).2
      simp only [ContinuousLinearMap.coe_coe] at h1
      dsimp only [f]; linarith
    have hfms : f (-s) < h := by
      have h1 := (mem_convexSection_iff.1 (hseg_S (-s) ⟨le_rfl, by linarith⟩)).2
      simp only [ContinuousLinearMap.coe_coe] at h1
      dsimp only [f]; linarith
    have hcs2 : c * s ^ 2 ≤ 2 * h := by
      have hgd_exp : g s + g (-s) - 2 * g 0 = f s + f (-s) - 2 * f 0 - c * s ^ 2 := by
        dsimp only [g]; ring
      linarith
    have hs2 : s ^ 2 = r ^ 2 / (4 * ‖w‖ ^ 2) := by
      dsimp only [s]; rw [div_pow, mul_pow]; norm_num
    rw [hs2] at hcs2
    have h4w : 0 < 4 * ‖w‖ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcs2 h4w.le
    have hcancel : c * (r ^ 2 / (4 * ‖w‖ ^ 2)) * (4 * ‖w‖ ^ 2) = c * r ^ 2 := by
      field_simp
    rw [hcancel] at hmul
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← frobSq_eq] at hsum
  have htr : ∑ i : Fin n,
      (iteratedFDeriv ℝ 2 v x ![b i, b i] - Δ v x / (2 * (n : ℝ))) = Δ v x / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis v) x]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by
      have hpos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        have hΔ0 : Δ v x = 0 := by
          rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis v) x]
          exact Finset.sum_eq_zero fun i _ ↦ (by have := i.isLt; omega : False).elim
        linarith
      omega)
    field_simp
    ring
  rw [htr] at hsum
  linarith

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Discrete dyadic stopping-time section at a point `x ∈ A_{k+1}` for `finrank ℝ E ≥ 2`.
Finds a dyadic height `h_x ∈ (0, h_top]` and normalizing affine equivalence `T_x` such that
`T_k < h_x * frobSq T_x.linear ≤ (32 / r²) * T_k` and `S(x, ℓ_x, h_x) ⊆ {v < -t_k}`. -/
theorem exists_stopping_section_of_dim_ge_two {G : Set E}
    {v : E → ℝ} {r h_top C_diam α_diam L_grad C_upper c₀ M_base M : ℝ}
    (hn2 : 2 ≤ finrank ℝ E)
    (hGo : IsOpen G) (hG1 : G ⊆ ball 0 1) (hv : ConvexOn ℝ G v) (hv_cd : ContDiffOn ℝ 2 v G)
    (hr : 0 < r) (hhtop_pos : 0 < h_top) (hhtop_le1 : h_top ≤ 1)
    (hCdiam : 0 < C_diam) (hα : 0 < α_diam) (hα1 : α_diam ≤ 1) (hLgrad : 0 < L_grad)
    (hCupper : 0 < C_upper) (hc₀ : 0 < c₀) (hMbase_pos : 0 < M_base) (hM_ge2 : 2 ≤ M)
    (hM_low : 32 / (r ^ 2 * c₀) ≤ M)
    (hM_pow : (2 : ℝ) ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / α_diam) ≤ M)
    (hMbase_top : c₀ * C_upper / h_top ^ (finrank ℝ E - 1) < M_base)
    (hMbase_dec : c₀ * C_upper *
      (8 * (L_grad * C_diam + 1)) ^ (((finrank ℝ E - 1 : ℕ) : ℝ) / α_diam) ≤ M_base)
    (hnorm : ∀ s : Set E, Convex ℝ s → Bornology.IsBounded s → (interior s).Nonempty →
      ∃ T : E ≃ᵃ[ℝ] E, ball 0 r ⊆ T '' s ∧ T '' s ⊆ ball 0 1)
    (hclose : ∀ z ∈ G, v z < -(1 / 4) →
      closure (convexSection G v z (fderiv ℝ v z).toLinearMap h_top) ⊆ G)
    (hdiam : ∀ z ∈ G, v z < -(1 / 4) → ∀ h : ℝ, 0 < h → h ≤ h_top →
      ∀ y ∈ convexSection G v z (fderiv ℝ v z).toLinearMap h,
        ‖y - z‖ ≤ C_diam * h ^ α_diam)
    (hgrad : ∀ z ∈ G, v z < -(1 / 4) → ‖fderiv ℝ v z‖ ≤ L_grad)
    (hupper : ∀ (z : E) (h : ℝ) (T : E ≃ᵃ[ℝ] E), z ∈ G → 0 < h →
      closure (convexSection G v z (fderiv ℝ v z).toLinearMap h) ⊆ G →
      ball 0 r ⊆ T '' convexSection G v z (fderiv ℝ v z).toLinearMap h →
      T '' convexSection G v z (fderiv ℝ v z).toLinearMap h ⊆ ball 0 1 →
      h * frobSq (T.linear : E →ₗ[ℝ] E) * h ^ (finrank ℝ E - 1) ≤ C_upper)
    (k : ℕ) {x : E} (hxG : x ∈ G)
    (hvx : v x < -(1 / 4 + (1 / 4) * (1 - (1 / 2 : ℝ) ^ (k + 1))))
    (hΔx : M_base * M ^ (k + 1) < Δ v x) :
    ∃ (h_x : ℝ) (T_x : E ≃ᵃ[ℝ] E),
      0 < h_x ∧ h_x ≤ h_top ∧
      ball 0 r ⊆ T_x '' convexSection G v x (fderiv ℝ v x).toLinearMap h_x ∧
      T_x '' convexSection G v x (fderiv ℝ v x).toLinearMap h_x ⊆ ball 0 1 ∧
      (M_base / c₀) * M ^ k < h_x * frobSq (T_x.linear : E →ₗ[ℝ] E) ∧
      h_x * frobSq (T_x.linear : E →ₗ[ℝ] E) ≤ (32 / r ^ 2) * ((M_base / c₀) * M ^ k) ∧
      convexSection G v x (fderiv ℝ v x).toLinearMap h_x ⊆
        {y ∈ G | v y < -(1 / 4 + (1 / 4) * (1 - (1 / 2 : ℝ) ^ k))} := by
  classical
  set n := finrank ℝ E
  set ℓ : E →ₗ[ℝ] ℝ := (fderiv ℝ v x).toLinearMap
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hG1
  have hv_cont : ContinuousOn v G := hv.continuousOn hGo
  have hx_diff : DifferentiableAt ℝ v x :=
    (hv_cd.contDiffAt (hGo.mem_nhds hxG)).differentiableAt two_ne_zero
  have hℓ_supp : ∀ y ∈ G, v x + (ℓ y - ℓ x) ≤ v y := fun y hy ↦ by
    have h1 := fderiv_sub_le_of_convexOn hGo hv hxG hx_diff hy
    simp only [ℓ, ContinuousLinearMap.coe_coe, ← map_sub] at h1 ⊢
    exact h1
  have hvx_q : v x < -(1 / 4) := by
    have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  set hm : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ m * h_top
  have hhm_pos : ∀ m : ℕ, 0 < hm m := fun m ↦ by dsimp only [hm]; positivity
  have hhm_le : ∀ m : ℕ, hm m ≤ h_top := fun m ↦ by
    dsimp only [hm]
    have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hcl_m : ∀ m : ℕ, closure (convexSection G v x ℓ (hm m)) ⊆ G := fun m ↦
    (closure_mono (convexSection_mono_height (hhm_le m))).trans (hclose x hxG hvx_q)
  have hexT : ∀ m : ℕ, ∃ T : E ≃ᵃ[ℝ] E,
      ball 0 r ⊆ T '' convexSection G v x ℓ (hm m) ∧
      T '' convexSection G v x ℓ (hm m) ⊆ ball 0 1 := fun m ↦ by
    have hSo : IsOpen (convexSection G v x ℓ (hm m)) :=
      isOpen_convexSection hGo hv_cont ℓ.continuous_of_finiteDimensional
    have hne : (convexSection G v x ℓ (hm m)).Nonempty :=
      (convexSection_nonempty_iff hxG hℓ_supp).2 (hhm_pos m)
    exact hnorm _ (convex_convexSection hv) (hGb.subset convexSection_subset)
      (by rwa [hSo.interior_eq])
  choose Tm hTm_lo hTm_hi using hexT
  set Km : ℕ → ℝ := fun m ↦ hm m * frobSq ((Tm m).linear : E →ₗ[ℝ] E)
  set Tk : ℝ := (M_base / c₀) * M ^ k
  have hTk_pos : 0 < Tk := by positivity
  have hM_pos : 0 < M := by linarith
  have hex_large : ∃ m : ℕ, Tk < Km m := by
    have hΔ_pos : 0 < Δ v x := lt_trans (by positivity) hΔx
    have hD2_cont : ContinuousAt (iteratedFDeriv ℝ 2 v) x :=
      (hv_cd.contDiffAt (hGo.mem_nhds hxG)).continuousAt_iteratedFDeriv le_rfl
    set ε_osc : ℝ := Δ v x / (2 * (n : ℝ))
    have hε_pos : 0 < ε_osc := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁_G⟩ := Metric.isOpen_iff.1 hGo x hxG
    obtain ⟨δ₂, hδ₂_pos, hδ₂_c⟩ := Metric.continuousAt_iff.1 hD2_cont ε_osc hε_pos
    set δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have hball_G : ball x δ ⊆ G := (ball_subset_ball (min_le_left _ _)).trans hδ₁_G
    have hosc : ∀ y ∈ ball x δ, ∀ i : Fin n,
        iteratedFDeriv ℝ 2 v x ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] -
          ε_osc ≤
        iteratedFDeriv ℝ 2 v y ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] := by
      intro y hy i
      have hdist : dist (iteratedFDeriv ℝ 2 v y) (iteratedFDeriv ℝ 2 v x) < ε_osc :=
        hδ₂_c (lt_of_lt_of_le (mem_ball.1 hy) (min_le_right _ _))
      rw [dist_eq_norm] at hdist
      have heval : ‖(iteratedFDeriv ℝ 2 v y - iteratedFDeriv ℝ 2 v x)
          ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]‖ ≤
          ‖iteratedFDeriv ℝ 2 v y - iteratedFDeriv ℝ 2 v x‖ := by
        have h1 := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ 2 v y - iteratedFDeriv ℝ 2 v x)
          ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
        have hprod : ∏ j : Fin 2, ‖(![stdOrthonormalBasis ℝ E i,
            stdOrthonormalBasis ℝ E i] : Fin 2 → E) j‖ = 1 := by
          rw [Fin.prod_univ_two]
          simp [(stdOrthonormalBasis ℝ E).norm_eq_one i]
        rwa [hprod, mul_one] at h1
      have hdiff : |iteratedFDeriv ℝ 2 v y
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] -
          iteratedFDeriv ℝ 2 v x
            ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]| ≤
          ‖iteratedFDeriv ℝ 2 v y - iteratedFDeriv ℝ 2 v x‖ := by
        simpa only [sub_apply, Real.norm_eq_abs] using heval
      linarith [(abs_le.1 (hdiff.trans hdist.le)).1]
    have htend : Tendsto (fun m : ℕ ↦ C_diam * (hm m) ^ α_diam) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 : Tendsto (fun m : ℕ ↦ hm m) atTop (𝓝 (0 * h_top)) := h0.mul_const h_top
      rw [zero_mul] at h1
      have h2 : Tendsto (fun m : ℕ ↦ (hm m) ^ α_diam) atTop (𝓝 (0 ^ α_diam)) :=
        (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp h1
      rw [Real.zero_rpow hα.ne'] at h2
      simpa only [mul_zero] using h2.const_mul C_diam
    obtain ⟨m, hm_small⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    refine ⟨m, ?_⟩
    have hSm_ball : convexSection G v x ℓ (hm m) ⊆ ball x δ := fun y hy ↦ by
      rw [mem_ball_iff_norm]
      exact (hdiam x hxG hvx_q (hm m) (hhm_pos m) (hhm_le m) y hy).trans_lt hm_small
    have hlow := laplacian_le_mul_height_frobSq_of_small_section hGo hv hv_cd hxG hr
      (hhm_pos m) hΔ_pos hball_G hSm_ball (hTm_lo m) hosc
    have hTk_lt : Tk < (r ^ 2 / 16) * Δ v x := by
      have hstep : Tk ≤ (r ^ 2 / 32) * (M_base * M ^ (k + 1)) := by
        have hM1 : 32 ≤ r ^ 2 * c₀ * M := by
          have := (div_le_iff₀ (by positivity : 0 < r ^ 2 * c₀)).1 hM_low
          linarith
        rw [pow_succ M k]
        have hc32 : 0 < 32 * c₀ := by positivity
        rw [show Tk = (32 * M_base * M ^ k) / (32 * c₀) by dsimp only [Tk]; field_simp,
          show (r ^ 2 / 32) * (M_base * (M ^ k * M)) =
            (r ^ 2 * c₀ * M * M_base * M ^ k) / (32 * c₀) by field_simp]
        refine div_le_div_of_nonneg_right ?_ hc32.le
        have hmul := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ M_base * M ^ k)
        linarith
      have h2 : (r ^ 2 / 32) * (M_base * M ^ (k + 1)) < (r ^ 2 / 16) * Δ v x := by
        have h3 : (r ^ 2 / 32) * (M_base * M ^ (k + 1)) <
            (r ^ 2 / 16) * (M_base * M ^ (k + 1)) :=
          mul_lt_mul_of_pos_right (by linarith [sq_pos_of_pos hr]) (by positivity)
        have h4 : (r ^ 2 / 16) * (M_base * M ^ (k + 1)) < (r ^ 2 / 16) * Δ v x :=
          mul_lt_mul_of_pos_left hΔx (by positivity)
        linarith
      linarith
    exact hTk_lt.trans_le hlow
  set mstar := Nat.find hex_large
  have hKm_gt : Tk < Km mstar := Nat.find_spec hex_large
  have hK0_le : Km 0 ≤ Tk := by
    have hup := hupper x (hm 0) (Tm 0) hxG (hhm_pos 0) (hcl_m 0) (hTm_lo 0) (hTm_hi 0)
    have hhm0 : hm 0 = h_top := by simp [hm]
    rw [hhm0] at hup
    have hK0 : Km 0 ≤ C_upper / h_top ^ (n - 1) := by
      have : Km 0 * h_top ^ (n - 1) ≤ C_upper := by simpa [Km, hhm0] using hup
      exact (le_div_iff₀ (by positivity)).2 this
    have hMk : (1 : ℝ) ≤ M ^ k := one_le_pow₀ (by linarith)
    have hbase : C_upper / h_top ^ (n - 1) < M_base / c₀ := by
      refine (lt_div_iff₀ hc₀).2 ?_
      have heq : C_upper / h_top ^ (n - 1) * c₀ = c₀ * C_upper / h_top ^ (n - 1) := by ring
      linarith
    have : M_base / c₀ ≤ Tk := by
      dsimp only [Tk]
      exact le_mul_of_one_le_right (by positivity) hMk
    linarith
  have hmstar_pos : 0 < mstar := by
    by_contra h0
    have hm0 : mstar = 0 := by omega
    rw [hm0] at hKm_gt
    linarith
  set mprev := mstar - 1
  have hmstar_eq : mstar = mprev + 1 := by omega
  have hKprev_le : Km mprev ≤ Tk := not_lt.1 (Nat.find_min hex_large (by omega : mprev < mstar))
  have hKm_le : Km mstar ≤ (32 / r ^ 2) * Tk := by
    have hhm_half : hm mstar = (1 / 2 : ℝ) * hm mprev := by
      rw [hmstar_eq]; dsimp only [hm]; rw [pow_succ]; ring
    have hcontr : ∀ y ∈ convexSection G v x ℓ (hm mprev),
        x + (1 / 2 : ℝ) • (y - x) ∈ convexSection G v x ℓ (hm mstar) := fun y hy ↦ by
      have hyG : y ∈ G := convexSection_subset hy
      have hxy : x + (1 / 2 : ℝ) • (y - x) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
        module
      have hmemG : x + (1 / 2 : ℝ) • (y - x) ∈ G := by
        rw [hxy]; exact hv.1 hxG hyG (by norm_num) (by norm_num) (by norm_num)
      refine mem_convexSection_iff.2 ⟨hmemG, ?_⟩
      have hconv := hv.2 hxG hyG (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [← hxy] at hconv
      simp only [smul_eq_mul] at hconv
      have hylt := (mem_convexSection_iff.1 hy).2
      rw [map_sub] at hylt ⊢
      have hlin : ℓ (x + (1 / 2 : ℝ) • (y - x)) - ℓ x =
          (1 / 2 : ℝ) * (ℓ y - ℓ x) := by
        simp only [map_add, map_smul, map_sub, smul_eq_mul]; ring
      linarith
    have hfrob := frobSq_le_of_contracted_normalized hr (by norm_num : (0 : ℝ) < 1 / 2)
      (hTm_lo mprev) (hTm_hi mstar) hcontr
    calc Km mstar = ((1 / 2 : ℝ) * hm mprev) * frobSq ((Tm mstar).linear : E →ₗ[ℝ] E) := by
          rw [← hhm_half]
      _ ≤ ((1 / 2 : ℝ) * hm mprev) * ((16 / ((1 / 2 : ℝ) ^ 2 * r ^ 2)) *
            frobSq ((Tm mprev).linear : E →ₗ[ℝ] E)) := by gcongr
      _ = (32 / r ^ 2) * Km mprev := by dsimp only [Km]; ring
      _ ≤ (32 / r ^ 2) * Tk := mul_le_mul_of_nonneg_left hKprev_le (by positivity)
  have hsub_tk : convexSection G v x ℓ (hm mstar) ⊆
      {y ∈ G | v y < -(1 / 4 + (1 / 4) * (1 - (1 / 2 : ℝ) ^ k))} := by
    have hup := hupper x (hm mstar) (Tm mstar) hxG (hhm_pos mstar) (hcl_m mstar)
      (hTm_lo mstar) (hTm_hi mstar)
    have hhm_pow : hm mstar ^ (n - 1) ≤ C_upper / Tk := by
      have h1 : Tk * hm mstar ^ (n - 1) ≤ C_upper :=
        (mul_le_mul_of_nonneg_right hKm_gt.le (by positivity)).trans hup
      exact (le_div_iff₀ hTk_pos).2 (by linarith)
    set p : ℝ := α_diam / ((n - 1 : ℕ) : ℝ)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ n - 1 := by omega
      exact_mod_cast (by omega : 0 < n - 1)
    have hp_pos : 0 < p := div_pos hα hn1_pos
    have hhm_rpow : hm mstar ^ α_diam ≤ (C_upper / Tk) ^ p := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (hhm_pos mstar).le _) hhm_pow hp_pos.le
      rw [← Real.rpow_natCast (hm mstar) (n - 1), ← Real.rpow_mul (hhm_pos mstar).le] at h1
      have hexp : ((n - 1 : ℕ) : ℝ) * p = α_diam := by
        dsimp only [p]; field_simp
      rwa [hexp] at h1
    have hC_split : (C_upper / Tk) ^ p =
        (c₀ * C_upper / M_base) ^ p * (M ^ (-p)) ^ k := by
      have heq : C_upper / Tk = (c₀ * C_upper / M_base) * (M⁻¹) ^ k := by
        dsimp only [Tk]; rw [inv_pow]; field_simp
      rw [heq, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (M⁻¹) k, ← Real.rpow_mul (by positivity),
        Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le,
        ← Real.rpow_natCast (M ^ (-p)) k, ← Real.rpow_mul hM_pos.le]
      congr 2; ring
    have hMp_le : M ^ (-p) ≤ 1 / 2 := by
      have h1 := Real.rpow_le_rpow (by positivity) hM_pow hp_pos.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
      have hinv : (((n - 1 : ℕ) : ℝ) / α_diam) * p = 1 := by
        dsimp only [p]; field_simp
      rw [hinv, Real.rpow_one] at h1
      rw [Real.rpow_neg hM_pos.le, one_div]
      exact inv_anti₀ (by norm_num) h1
    have hbase_le : (L_grad * C_diam + 1) * (c₀ * C_upper / M_base) ^ p ≤ 1 / 8 := by
      have h1 : c₀ * C_upper / M_base ≤
          ((8 * (L_grad * C_diam + 1)) ^ (((n - 1 : ℕ) : ℝ) / α_diam))⁻¹ := by
        have hpos1 : 0 < (8 * (L_grad * C_diam + 1)) ^ (((n - 1 : ℕ) : ℝ) / α_diam) := by
          positivity
        rw [div_le_iff₀ hMbase_pos, inv_mul_eq_div, le_div_iff₀ hpos1]
        linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)] at h2
      have hinv : (((n - 1 : ℕ) : ℝ) / α_diam) * p = 1 := by
        dsimp only [p]; field_simp
      rw [hinv, Real.rpow_one] at h2
      calc (L_grad * C_diam + 1) * (c₀ * C_upper / M_base) ^ p
          ≤ (L_grad * C_diam + 1) * (8 * (L_grad * C_diam + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / 8 := by field_simp
    have hshift : (L_grad * C_diam + 1) * hm mstar ^ α_diam ≤
        (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
      calc (L_grad * C_diam + 1) * hm mstar ^ α_diam
          ≤ (L_grad * C_diam + 1) * ((c₀ * C_upper / M_base) ^ p * (M ^ (-p)) ^ k) := by
            rw [← hC_split]; gcongr
        _ = ((L_grad * C_diam + 1) * (c₀ * C_upper / M_base) ^ p) * (M ^ (-p)) ^ k := by ring
        _ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
            refine mul_le_mul hbase_le (pow_le_pow_left₀ (by positivity) hMp_le k)
              (by positivity) (by norm_num)
    intro y hy
    refine ⟨convexSection_subset hy, ?_⟩
    have hylt := (mem_convexSection_iff.1 hy).2
    rw [map_sub] at hylt
    have hlin : ℓ y - ℓ x ≤ L_grad * ‖y - x‖ := by
      rw [show ℓ y - ℓ x = fderiv ℝ v x (y - x) by simp [ℓ, map_sub]]
      exact (le_abs_self _).trans (((fderiv ℝ v x).le_opNorm (y - x)).trans
        (mul_le_mul_of_nonneg_right (hgrad x hxG hvx_q) (norm_nonneg _)))
    have hnorm_y : ‖y - x‖ ≤ C_diam * hm mstar ^ α_diam :=
      hdiam x hxG hvx_q (hm mstar) (hhm_pos mstar) (hhm_le mstar) y hy
    have hhm_le_rpow : hm mstar ≤ hm mstar ^ α_diam := by
      have h1 : hm mstar ≤ 1 := (hhm_le mstar).trans hhtop_le1
      have := Real.rpow_le_rpow_of_exponent_ge (hhm_pos mstar) h1 hα1
      rwa [Real.rpow_one] at this
    have hdiff_t : (1 / 4 + (1 / 4) * (1 - (1 / 2 : ℝ) ^ (k + 1))) -
        (1 / 4 + (1 / 4) * (1 - (1 / 2 : ℝ) ^ k)) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    nlinarith [hylt, hlin, hnorm_y, hhm_le_rpow, hshift, hdiff_t]
  exact ⟨hm mstar, Tm mstar, hhm_pos mstar, hhm_le mstar, hTm_lo mstar, hTm_hi mstar,
    hKm_gt, hKm_le, hsub_tk⟩

end StoppingHelpers

end TauCeti.PDE.MongeAmpere
