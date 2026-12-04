module

public import PaperLib.Analysis.VeryWeakSolution.OdeNet.SmoothFlow

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Very Weak Solutions: Negligible Perturbation Stability and Witnesses

Layer 3 stability and separation results for nonautonomous ODE characteristic nets:
`C([0, T], E)` and `C([0, T], C^∞)` negligible perturbation stability (`theo_book` uniqueness
modulo negligible nets), compact-support specializations, and `[Nontrivial]` Banach-space
witnesses separating logarithmic from polynomial spatial Jacobians.

## Main declarations

* Negligible perturbation stability: `VeryWeakSolution.isNegligibleTimeNet_nonautFlow_sub`,
  `VeryWeakSolution.isNegligibleTimeSmoothNet_nonautFlow_sub`,
  `VeryWeakSolution.isNegligibleTimeSmoothNet_nonautFlow_sub_of_tsupport_subset`.
* Non-vacuity and sharpness witnesses:
  `VeryWeakSolution.exists_logLipschitz_flow_moderate_witness`,
  `VeryWeakSolution.exists_nonLogLipschitz_flow_not_moderate`.
-/

@[expose] public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff NNReal Nat

namespace VeryWeakSolution

universe u

/-! ### 5. Negligible Perturbation Stability -/

section NegligiblePerturbation

private lemma continuousOn_uncurry_of_iter0' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {g : ℝ → E → F}
    (h0 : ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2) (Icc 0 T ×ˢ univ)) :
    ContinuousOn (uncurry g) (Icc 0 T ×ˢ univ) := by
  have hfun : uncurry g = (continuousMultilinearCurryFin0 ℝ E F) ∘
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ 0 (g p.1) p.2) := by
    ext p; simp [uncurry, continuousMultilinearCurryFin0_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin0 ℝ E F).continuous.comp_continuousOn h0

private lemma lip_of_fderiv_le' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K : ℝ} {g : ℝ → E → E} (hg : ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (g t))
    (hjac : ∀ t ∈ Icc 0 T, ∀ y : E, ‖fderiv ℝ (g t) y‖ ≤ K) :
    ∀ t ∈ Icc 0 T, ∀ x y : E, ‖g t x - g t y‖ ≤ K * ‖x - y‖ := fun t ht x y ↦
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hg t ht).differentiable (by simp) z) (fun z _ ↦ hjac t ht z)
    (mem_univ y) (mem_univ x)

private lemma isModerateNet_pow' {v : ℝ → ℝ} (hv : IsModerateNet v) (k : ℕ) :
    IsModerateNet (fun ε ↦ v ε ^ k) := by
  induction k with
  | zero => simpa using isModerateNet_const (1 : ℝ)
  | succ k ih =>
    refine (ih.mul hv).mono_norm fun ε _ ↦ ?_
    simp [pow_succ]

private lemma isModerateNet_max' {u v : ℝ → ℝ} (hu : IsModerateNet u) (hv : IsModerateNet v)
    (hu0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ u ε) (hv0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ v ε) :
    IsModerateNet (fun ε ↦ max (u ε) (v ε)) := by
  refine (hu.add hv).mono_norm fun ε hε ↦ ?_
  rw [Real.norm_of_nonneg (le_max_iff.mpr (Or.inl (hu0 ε hε))), Pi.add_apply,
    Real.norm_of_nonneg (add_nonneg (hu0 ε hε) (hv0 ε hε))]
  exact max_le (le_add_of_nonneg_right (hv0 ε hε)) (le_add_of_nonneg_left (hu0 ε hε))

private lemma norm_iteratedFDeriv_clm_apply_sub_leading'' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {A : E → E →L[ℝ] E} {b : E → E}
    (hA : ContDiff ℝ m A) (hb : ContDiff ℝ m b) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x -
        (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x)‖ ≤
      ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖ *
        ‖iteratedFDeriv ℝ (m - i) b x‖ := by
  have hsplit : (fun y ↦ A y (b y)) = (fun y ↦ A x (b y)) + (fun y ↦ (A y - A x) (b y)) := by
    ext y; simp
  have hadd : iteratedFDeriv ℝ m (fun y ↦ A y (b y)) x =
      (A x).compContinuousMultilinearMap (iteratedFDeriv ℝ m b x) +
        iteratedFDeriv ℝ m (fun y ↦ (A y - A x) (b y)) x := by
    have h1 : ContDiff ℝ m (fun y ↦ A x (b y)) := (A x).contDiff.comp hb
    have h2 : ContDiff ℝ m (fun y ↦ (A y - A x) (b y)) := (hA.sub contDiff_const).clm_apply hb
    rw [hsplit, iteratedFDeriv_add h1 h2, Pi.add_apply]
    exact congrArg (· + _) ((A x).iteratedFDeriv_comp_left hb.contDiffAt le_rfl)
  rw [hadd, add_sub_cancel_left]
  refine (norm_iteratedFDeriv_clm_apply (hA.sub contDiff_const) hb x le_rfl).trans ?_
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos m),
    Finset.sum_insert (by simp), show Finset.Ico (0 + 1) m.succ = Finset.Icc 1 m by ext; simp]
  simp only [norm_iteratedFDeriv_zero, sub_self, norm_zero, mul_zero, zero_mul, zero_add]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hconst : iteratedFDeriv ℝ i (fun _ : E ↦ A x) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hi).1) (A x),
      Pi.zero_apply]
  have hs := congrFun (iteratedFDeriv_sub
    (hA.of_le (by exact_mod_cast (Finset.mem_Icc.mp hi).2)) (contDiff_const (c := A x))) x
  simp only [Pi.sub_apply, hconst, sub_zero] at hs
  rw [show iteratedFDeriv ℝ i (fun y ↦ A y - A x) x = iteratedFDeriv ℝ i A x from hs]

private lemma norm_iteratedFDeriv_add_le' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (f + g) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ + ‖iteratedFDeriv ℝ k g x‖ :=
  (iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt
    (hg.of_le (by simp)).contDiffAt).symm ▸ norm_add_le _ _

/-- **Trajectory negligible perturbation stability**: if `x₁ - x₂` is negligible, `F₁` is
shifted-logarithmically Lipschitz in `x` on `[0, T]`, `F₂` is Lipschitz per parameter `ε`, and
`F₁ - F₂` is uniformly negligible on `[0, T] × E`, then the ODE trajectory difference
`ODE.nonautFlow (F₁ ε) 0 T t₀ (x₁ ε) t - ODE.nonautFlow (F₂ ε) 0 T t₀ (x₂ ε) t` is
`C([0, T], E)`-negligible. -/
theorem isNegligibleTimeNet_nonautFlow_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc 0 T)
    {F₁ F₂ : ℝ → ℝ → E → E} {x₁ x₂ : ℝ → E}
    (hx : IsNegligibleNet (x₁ - x₂))
    (hF₁_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (uncurry (F₁ ε)) (Icc 0 T ×ˢ univ))
    (hF₂_cont : ∀ ε ∈ Ioc (0 : ℝ) 1, ContinuousOn (uncurry (F₂ ε)) (Icc 0 T ×ˢ univ))
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hF₁_lip : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x y : E,
      ‖F₁ ε t x - F₁ ε t y‖ ≤ c₁ * (1 + |Real.log ε|) * ‖x - y‖)
    (hF₂_lip : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ K₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : E,
      ‖F₂ ε t x - F₂ ε t y‖ ≤ K₂ * ‖x - y‖)
    (hF_diff : ∀ q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖F₁ ε t y - F₂ ε t y‖ ≤ c * ε ^ q) :
    IsNegligibleTimeNet T (fun ε t ↦
      ODE.nonautFlow (F₁ ε) 0 T t₀ (x₁ ε) t - ODE.nonautFlow (F₂ ε) 0 T t₀ (x₂ ε) t) := by
  refine ⟨fun ε hε ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨K₂, hK₂⟩ := hF₂_lip ε hε
    exact (ODE.continuousOn_nonautFlow ht₀ (hF₁_cont ε hε) (hF₁_lip ε hε) (x₁ ε)).sub
      (ODE.continuousOn_nonautFlow ht₀ (hF₂_cont ε hε) hK₂ (x₂ ε))
  · obtain ⟨N_e, c_e, hc_e, hbd_e⟩ := isModerateNet_exp_mul_one_add_abs_log (c₁ * T)
    obtain ⟨c_x, hc_x, hbd_x⟩ := hx (q + N_e)
    obtain ⟨c_F, hc_F, hbd_F⟩ := hF_diff (q + N_e)
    refine ⟨(c_x + c_F * T) * c_e, by positivity, fun ε hε t ht ↦ ?_⟩
    obtain ⟨K₂, hK₂⟩ := hF₂_lip ε hε
    have hK₁ : 0 ≤ c₁ * (1 + |Real.log ε|) :=
      mul_nonneg hc₁.le (add_nonneg zero_le_one (abs_nonneg _))
    have hdist := ODE.dist_nonautFlow_le ht₀ ht (hF₁_cont ε hε) (hF₁_lip ε hε)
      (hF₂_cont ε hε) hK₂ (fun τ hτ y ↦ hbd_F ε hε τ hτ y) (x₁ ε) (x₂ ε)
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hgr := hdist.trans (gronwallBound_le_add_mul_exp hK₁
      (mul_nonneg hc_F.le (pow_nonneg hε.1.le _)))
    have habs : |t - t₀| ≤ T := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    have hexp : Real.exp (c₁ * (1 + |Real.log ε|) * |t - t₀|) ≤
        Real.exp ((c₁ * T) * (1 + |Real.log ε|)) :=
      Real.exp_le_exp.mpr (by
        rw [show (c₁ * T) * (1 + |Real.log ε|) = c₁ * (1 + |Real.log ε|) * T by ring]
        exact mul_le_mul_of_nonneg_left habs hK₁)
    have hbdε := hbd_e ε hε
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hbdε
    have hx_le : ‖x₁ ε - x₂ ε‖ ≤ c_x * ε ^ (q + N_e) := by simpa using hbd_x ε hε
    have hF_le : c_F * ε ^ (q + N_e) * |t - t₀| ≤ c_F * ε ^ (q + N_e) * T :=
      mul_le_mul_of_nonneg_left habs (mul_nonneg hc_F.le (pow_nonneg hε.1.le _))
    have hzpow : ε ^ (q + N_e) * ε ^ (-(N_e : ℤ)) = ε ^ q := by
      rw [← zpow_natCast ε (q + N_e), ← zpow_add₀ hε.1.ne', Nat.cast_add, add_neg_cancel_right,
        zpow_natCast]
    calc ‖ODE.nonautFlow (F₁ ε) 0 T t₀ (x₁ ε) t - ODE.nonautFlow (F₂ ε) 0 T t₀ (x₂ ε) t‖
        ≤ (‖x₁ ε - x₂ ε‖ + c_F * ε ^ (q + N_e) * |t - t₀|) *
            Real.exp (c₁ * (1 + |Real.log ε|) * |t - t₀|) := hgr
      _ ≤ (c_x * ε ^ (q + N_e) + c_F * ε ^ (q + N_e) * T) * (c_e * ε ^ (-(N_e : ℤ))) :=
          mul_le_mul (add_le_add hx_le hF_le) (hexp.trans hbdε) (Real.exp_pos _).le
            (add_nonneg (mul_nonneg hc_x.le (pow_nonneg hε.1.le _))
              (mul_nonneg (mul_nonneg hc_F.le (pow_nonneg hε.1.le _)) hT))
      _ = (c_x + c_F * T) * c_e * (ε ^ (q + N_e) * ε ^ (-(N_e : ℤ))) := by ring
      _ = (c_x + c_F * T) * c_e * ε ^ q := by rw [hzpow]

private lemma norm_iteratedFDeriv_comp_sub_comp_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Gu : Type u} [NormedAddCommGroup Gu] [NormedSpace ℝ Gu]
      {u : E → Gu} {h₁ h₂ : E → E} {x : E} {M_u D η : ℝ},
      0 ≤ M_u → 1 ≤ D → 0 ≤ η → ContDiff ℝ ∞ u → ContDiff ℝ ∞ h₁ → ContDiff ℝ ∞ h₂ →
      (∀ j, 1 ≤ j → j ≤ k + 1 → ∀ y : E, ‖iteratedFDeriv ℝ j u y‖ ≤ M_u) →
      (∀ q, 1 ≤ q → q ≤ k → ‖iteratedFDeriv ℝ q h₁ x‖ ≤ D ^ q) →
      (∀ q, 1 ≤ q → q ≤ k → ‖iteratedFDeriv ℝ q h₂ x‖ ≤ D ^ q) →
      (∀ q ≤ k, ‖iteratedFDeriv ℝ q (h₁ - h₂) x‖ ≤ η) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (u ∘ h₁ - u ∘ h₂) x‖ ≤ C * M_u * D ^ (j + 1) * η := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun {Gu} _ _ {u h₁ h₂ x M_u D η} hMu hD1 hη hu _ _ hu_bd _ _ hη_bd
        j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [norm_iteratedFDeriv_zero, Pi.sub_apply, Function.comp_apply, Function.comp_apply]
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hu.differentiable (by simp) y)
      (fun y _ ↦ by rw [← norm_iteratedFDeriv_one]; exact hu_bd 1 le_rfl le_rfl y)
      (mem_univ (h₂ x)) (mem_univ (h₁ x))
    have h0 : ‖h₁ x - h₂ x‖ ≤ η := by simpa [norm_iteratedFDeriv_zero] using hη_bd 0 le_rfl
    have hD1' : 1 * M_u * 1 * η ≤ 1 * M_u * D ^ (0 + 1) * η := by rw [pow_one]; gcongr
    exact (hmv.trans (mul_le_mul_of_nonneg_left h0 hMu)).trans (by linarith)
  | succ m ih =>
    obtain ⟨C_m, hCm0, hCm⟩ := ih
    let R₁ : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (Nat.factorial i : ℝ)
    let R₂ : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_m
    refine ⟨max C_m (R₁ + R₂), le_max_of_le_left hCm0, ?_⟩
    intro Gu _ _ u h₁ h₂ x M_u D η hMu hD1 hη hu hh₁ hh₂ hu_bd hD₁ hD₂ hη_bd j hjm
    by_cases hj : j ≤ m
    · refine (hCm hMu hD1 hη hu hh₁ hh₂
        (fun q hq1 hqm y ↦ hu_bd q hq1 (hqm.trans (Nat.le_succ _)) y)
        (fun q hq1 hqm ↦ hD₁ q hq1 (hqm.trans (Nat.le_succ _)))
        (fun q hq1 hqm ↦ hD₂ q hq1 (hqm.trans (Nat.le_succ _)))
        (fun q hqm ↦ hη_bd q (hqm.trans (Nat.le_succ _))) j hj).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hMu) (pow_nonneg (by linarith) _)) hη
    · obtain rfl : j = m + 1 := by omega
      have hu' : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
      have hh₁' : ContDiff ℝ ∞ (fderiv ℝ h₁) := hh₁.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
      have hh₂' : ContDiff ℝ ∞ (fderiv ℝ h₂) := hh₂.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
      rw [← (continuousMultilinearCurryRightEquiv' ℝ m E Gu).norm_map]
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
      have hsplit : fderiv ℝ (u ∘ h₁ - u ∘ h₂) =
          (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
            (fderiv ℝ u (h₁ y)) (fderiv ℝ (h₁ - h₂) y)) +
          (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
            (fderiv ℝ u (h₁ y) - fderiv ℝ u (h₂ y)) (fderiv ℝ h₂ y)) := by
        ext y v
        have hd1 : DifferentiableAt ℝ (u ∘ h₁) y := (hu.comp hh₁).differentiable (by simp) y
        have hd2 : DifferentiableAt ℝ (u ∘ h₂) y := (hu.comp hh₂).differentiable (by simp) y
        have hhd1 : DifferentiableAt ℝ h₁ y := hh₁.differentiable (by simp) y
        have hhd2 : DifferentiableAt ℝ h₂ y := hh₂.differentiable (by simp) y
        simp [fderiv_sub hd1 hd2, fderiv_sub hhd1 hhd2,
          fderiv_comp y (hu.differentiable (by simp) _) hhd1,
          fderiv_comp y (hu.differentiable (by simp) _) hhd2]
      have ha1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ u (h₁ y)) := hu'.comp hh₁
      have hb1 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (h₁ - h₂) y) :=
        (hh₁.sub hh₂).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
      have ha2 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ u (h₁ y) - fderiv ℝ u (h₂ y)) :=
        (hu'.comp hh₁).sub (hu'.comp hh₂)
      have hb2 : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ h₂ y) := hh₂'
      rw [hsplit]
      have hadd := norm_iteratedFDeriv_add_le'
        ((ha1.clm_comp hb1).of_le (by simp)) ((ha2.clm_comp hb2).of_le (by simp)) m x
      have ht1 : ‖iteratedFDeriv ℝ m (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
          (fderiv ℝ u (h₁ y)) (fderiv ℝ (h₁ - h₂) y)) x‖ ≤ R₁ * M_u * D ^ (m + 2) * η := by
        have hbil :=
          (ContinuousLinearMap.compL ℝ E E Gu).norm_iteratedFDeriv_le_of_bilinear_of_le_one
            (n := m) (ha1.of_le (by simp)) (hb1.of_le (by simp)) x le_rfl
            (ContinuousLinearMap.norm_compL_le ℝ E E Gu)
        refine hbil.trans ?_
        have hsum : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ u (h₁ y)) x‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun y ↦ fderiv ℝ (h₁ - h₂) y) x‖ ≤
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * ((i.factorial : ℝ) * M_u * D ^ (m + 2)) * η := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hAi : ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ u (h₁ y)) x‖ ≤
              (i.factorial : ℝ) * M_u * D ^ (m + 2) := by
            have hcmp := norm_iteratedFDeriv_comp_le hu' hh₁ (by simp) x
              (fun q hq ↦ by
                rw [norm_iteratedFDeriv_fderiv]; exact hu_bd (q + 1) (by omega) (by omega) _)
              (fun q hq1 hqi ↦ hD₁ q hq1 (hqi.trans (him.trans (Nat.le_succ m))))
            have hDp : D ^ i ≤ D ^ (m + 2) := pow_le_pow_right₀ hD1 (by omega)
            exact hcmp.trans (mul_le_mul_of_nonneg_left hDp (by positivity))
          have hBi : ‖iteratedFDeriv ℝ (m - i) (fun y ↦ fderiv ℝ (h₁ - h₂) y) x‖ ≤ η := by
            rw [norm_iteratedFDeriv_fderiv]; exact hη_bd (m - i + 1) (by omega)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hAi (Nat.cast_nonneg _)) hBi
            (norm_nonneg _) (by positivity)
        refine hsum.trans_eq ?_
        simp only [R₁, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have ht2 : ‖iteratedFDeriv ℝ m (fun y ↦ (ContinuousLinearMap.compL ℝ E E Gu)
          (fderiv ℝ u (h₁ y) - fderiv ℝ u (h₂ y)) (fderiv ℝ h₂ y)) x‖ ≤
          R₂ * M_u * D ^ (m + 2) * η := by
        have hbil :=
          (ContinuousLinearMap.compL ℝ E E Gu).norm_iteratedFDeriv_le_of_bilinear_of_le_one
            (n := m) (ha2.of_le (by simp)) (hb2.of_le (by simp)) x le_rfl
            (ContinuousLinearMap.norm_compL_le ℝ E E Gu)
        refine hbil.trans ?_
        have hsum : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ u (h₁ y) - fderiv ℝ u (h₂ y)) x‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun y ↦ fderiv ℝ h₂ y) x‖ ≤
            ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * (C_m * M_u * D ^ (m + 2) * η) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hAi : ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ u (h₁ y) - fderiv ℝ u (h₂ y)) x‖ ≤
              C_m * M_u * D ^ (i + 1) * η :=
            hCm (u := fderiv ℝ u) hMu hD1 hη hu' hh₁ hh₂
              (fun q hq1 hqm y ↦ by
                rw [norm_iteratedFDeriv_fderiv]; exact hu_bd (q + 1) (by omega) (by omega) y)
              (fun q hq1 hqm ↦ hD₁ q hq1 (hqm.trans (Nat.le_succ _)))
              (fun q hq1 hqm ↦ hD₂ q hq1 (hqm.trans (Nat.le_succ _)))
              (fun q hqm ↦ hη_bd q (hqm.trans (Nat.le_succ _))) i him
          have hBi : ‖iteratedFDeriv ℝ (m - i) (fun y ↦ fderiv ℝ h₂ y) x‖ ≤ D ^ (m - i + 1) := by
            rw [norm_iteratedFDeriv_fderiv]; exact hD₂ (m - i + 1) (by omega) (by omega)
          calc _ ≤ (m.choose i : ℝ) * (C_m * M_u * D ^ (i + 1) * η) * D ^ (m - i + 1) := by gcongr
            _ = (m.choose i : ℝ) * (C_m * M_u * (D ^ (i + 1) * D ^ (m - i + 1)) * η) := by ring
            _ = (m.choose i : ℝ) * (C_m * M_u * D ^ (m + 2) * η) := by
                  rw [← pow_add, show (i + 1) + (m - i + 1) = m + 2 by omega]
        refine hsum.trans_eq ?_
        simp only [R₂, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hfin := hadd.trans (add_le_add ht1 ht2)
      refine hfin.trans ?_
      rw [show R₁ * M_u * D ^ (m + 2) * η + R₂ * M_u * D ^ (m + 2) * η =
        (R₁ + R₂) * M_u * D ^ (m + 2) * η by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hMu) (pow_nonneg (by linarith) _)) hη

private lemma norm_iteratedFDeriv_comp_rhs_diff_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} {G₁ Φ₁ Φ₂ : E → E} {x : E} {K₁ M D η_m C_diff : ℝ}
    (hM : 0 ≤ M) (hD1 : 1 ≤ D) (hη : 0 ≤ η_m) (hC_diff0 : 0 ≤ C_diff)
    (hG₁ : ContDiff ℝ ∞ G₁) (hΦ₁ : ContDiff ℝ ∞ Φ₁) (hΦ₂ : ContDiff ℝ ∞ Φ₂)
    (hK₁ : ‖fderiv ℝ G₁ (Φ₁ x)‖ ≤ K₁)
    (hG₁_bd : ∀ j, 1 ≤ j → j ≤ m + 2 → ∀ y : E, ‖iteratedFDeriv ℝ j G₁ y‖ ≤ M)
    (hD₁ : ∀ q, 1 ≤ q → q ≤ m + 1 → ‖iteratedFDeriv ℝ q Φ₁ x‖ ≤ D ^ q)
    (hD₂ : ∀ q, 1 ≤ q → q ≤ m + 1 → ‖iteratedFDeriv ℝ q Φ₂ x‖ ≤ D ^ q)
    (hη_bd : ∀ q ≤ m, ‖iteratedFDeriv ℝ q (Φ₁ - Φ₂) x‖ ≤ η_m)
    (hdiff_cmp : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fderiv ℝ G₁ ∘ Φ₁ - fderiv ℝ G₁ ∘ Φ₂) x‖ ≤
      C_diff * M * D ^ (i + 1) * η_m)
    (v : Fin (m + 1) → E) :
    ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ G₁ (Φ₁ y) - G₁ (Φ₂ y)) x v‖ ≤
      K₁ * ‖iteratedFDeriv ℝ (m + 1) (Φ₁ - Φ₂) x v‖ +
        ((∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (i.factorial : ℝ)) +
          (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_diff)) *
          M * D ^ (m + 2) * η_m * ∏ i : Fin (m + 1), ‖v i‖ := by
  let A₁ : E → E →L[ℝ] E := fun y ↦ fderiv ℝ G₁ (Φ₁ y)
  let A₂ : E → E →L[ℝ] E := fun y ↦ fderiv ℝ G₁ (Φ₂ y)
  let b₁ : E → E := fun y ↦ fderiv ℝ Φ₁ y (v (Fin.last m))
  let b₂ : E → E := fun y ↦ fderiv ℝ Φ₂ y (v (Fin.last m))
  have hG₁' : ContDiff ℝ ∞ (fderiv ℝ G₁) := hG₁.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
  have hA₁ : ContDiff ℝ m A₁ := (hG₁'.comp hΦ₁).of_le (by simp)
  have hA₁₂ : ContDiff ℝ m (A₁ - A₂) := ((hG₁'.comp hΦ₁).sub (hG₁'.comp hΦ₂)).of_le (by simp)
  have hb₁₂ : ContDiff ℝ m (b₁ - b₂) :=
    (((hΦ₁.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply
      (contDiff_const (n := ∞))).sub
      ((hΦ₂.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply
      (contDiff_const (n := ∞)))).of_le (by simp)
  have hb₂ : ContDiff ℝ m b₂ :=
    ((hΦ₂.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply
      (contDiff_const (n := ∞))).of_le (by simp)
  have hf_eq : fderiv ℝ (fun y ↦ G₁ (Φ₁ y) - G₁ (Φ₂ y)) =
      fun y ↦ (A₁ y).comp (fderiv ℝ (Φ₁ - Φ₂) y) + (A₁ y - A₂ y).comp (fderiv ℝ Φ₂ y) := by
    ext y w
    have hd1 : DifferentiableAt ℝ Φ₁ y := hΦ₁.differentiable (by simp) y
    have hd2 : DifferentiableAt ℝ Φ₂ y := hΦ₂.differentiable (by simp) y
    have hf1 := (hG₁.differentiable (by simp) (Φ₁ y)).hasFDerivAt.comp y hd1.hasFDerivAt
    have hf2 := (hG₁.differentiable (by simp) (Φ₂ y)).hasFDerivAt.comp y hd2.hasFDerivAt
    rw [show (fun y ↦ G₁ (Φ₁ y) - G₁ (Φ₂ y)) = G₁ ∘ Φ₁ - G₁ ∘ Φ₂ from rfl, (hf1.sub hf2).fderiv]
    simp [A₁, A₂, fderiv_sub hd1 hd2]
  have hrhs : iteratedFDeriv ℝ (m + 1) (fun y ↦ G₁ (Φ₁ y) - G₁ (Φ₂ y)) x v =
      iteratedFDeriv ℝ m (fun y ↦ A₁ y (b₁ y - b₂ y)) x (Fin.init v) +
        iteratedFDeriv ℝ m (fun y ↦ (A₁ y - A₂ y) (b₂ y)) x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right, hf_eq]
    have hclm1 : ContDiff ℝ m (fun y ↦ (A₁ y).comp (fderiv ℝ (Φ₁ - Φ₂) y)) :=
      hA₁.clm_comp (((hΦ₁.sub hΦ₂).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).of_le (by simp))
    have hclm2 : ContDiff ℝ m (fun y ↦ (A₁ y - A₂ y).comp (fderiv ℝ Φ₂ y)) :=
      hA₁₂.clm_comp ((hΦ₂.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).of_le (by simp))
    have hadd_f := iteratedFDeriv_add hclm1 hclm2
    have h1 := ((ContinuousLinearMap.apply ℝ E (v (Fin.last m))).iteratedFDeriv_comp_left
      (f := fun y ↦ (A₁ y).comp (fderiv ℝ (Φ₁ - Φ₂) y)) (i := m) (x := x)
      hclm1.contDiffAt le_rfl)
    have h2 := ((ContinuousLinearMap.apply ℝ E (v (Fin.last m))).iteratedFDeriv_comp_left
      (f := fun y ↦ (A₁ y - A₂ y).comp (fderiv ℝ Φ₂ y)) (i := m) (x := x)
      hclm2.contDiffAt le_rfl)
    have hb_eq : (fun y ↦ (ContinuousLinearMap.apply ℝ E (v (Fin.last m)))
        ((A₁ y).comp (fderiv ℝ (Φ₁ - Φ₂) y))) = fun y ↦ A₁ y (b₁ y - b₂ y) := by
      ext y; simp [b₁, b₂, fderiv_sub (hΦ₁.differentiable (by simp) y)
        (hΦ₂.differentiable (by simp) y)]
    have hb2_eq : (fun y ↦ (ContinuousLinearMap.apply ℝ E (v (Fin.last m)))
        ((A₁ y - A₂ y).comp (fderiv ℝ Φ₂ y))) = fun y ↦ (A₁ y - A₂ y) (b₂ y) := by
      ext y; simp [b₂]
    dsimp only [Function.comp_def] at h1 h2
    rw [hb_eq] at h1; rw [hb2_eq] at h2
    have hcomb := congrArg
      (fun L : E [×m]→L[ℝ] (E →L[ℝ] E) ↦ L (Fin.init v) (v (Fin.last m))) (congrFun hadd_f x)
    simp only [Pi.add_apply, add_apply] at hcomb
    change ((iteratedFDeriv ℝ m ((fun y ↦ (A₁ y).comp (fderiv ℝ (Φ₁ - Φ₂) y)) +
        fun y ↦ (A₁ y - A₂ y).comp (fderiv ℝ Φ₂ y)) x) (Fin.init v)) (v (Fin.last m)) = _
    have h1' := congrArg (fun L : E [×m]→L[ℝ] E ↦ L (Fin.init v)) h1
    have h2' := congrArg (fun L : E [×m]→L[ℝ] E ↦ L (Fin.init v)) h2
    rw [hcomb, h1', h2']
    rfl
  have hψ : iteratedFDeriv ℝ (m + 1) (Φ₁ - Φ₂) x v =
      iteratedFDeriv ℝ m (b₁ - b₂) x (Fin.init v) := by
    rw [iteratedFDeriv_succ_apply_right]
    have h3 := ((ContinuousLinearMap.apply ℝ E (v (Fin.last m))).iteratedFDeriv_comp_left
      (f := fun y ↦ fderiv ℝ (Φ₁ - Φ₂) y) (i := m) (x := x)
      (((hΦ₁.sub hΦ₂).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).of_le (by simp)).contDiffAt
      le_rfl)
    have hb_eq : (fun y ↦ (ContinuousLinearMap.apply ℝ E (v (Fin.last m)))
        (fderiv ℝ (Φ₁ - Φ₂) y)) = b₁ - b₂ := by
      ext y; simp [b₁, b₂, fderiv_sub (hΦ₁.differentiable (by simp) y)
        (hΦ₂.differentiable (by simp) y)]
    dsimp only [Function.comp_def] at h3
    rw [hb_eq] at h3
    exact (congrArg (fun L : E [×m]→L[ℝ] E ↦ L (Fin.init v)) h3).symm
  have hterm1 : ‖iteratedFDeriv ℝ m (fun y ↦ A₁ y (b₁ y - b₂ y)) x (Fin.init v)‖ ≤
      K₁ * ‖iteratedFDeriv ℝ (m + 1) (Φ₁ - Φ₂) x v‖ +
        (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (i.factorial : ℝ)) *
          M * D ^ (m + 2) * η_m * ∏ i : Fin (m + 1), ‖v i‖ := by
    have htri : ‖iteratedFDeriv ℝ m (fun y ↦ A₁ y ((b₁ - b₂) y)) x (Fin.init v)‖ ≤
        ‖A₁ x (iteratedFDeriv ℝ (m + 1) (Φ₁ - Φ₂) x v)‖ +
        ‖(iteratedFDeriv ℝ m (fun y ↦ A₁ y ((b₁ - b₂) y)) x -
          (A₁ x).compContinuousMultilinearMap (iteratedFDeriv ℝ m (b₁ - b₂) x)) (Fin.init v)‖ := by
      rw [hψ]; simpa only [sub_apply, ContinuousLinearMap.compContinuousMultilinearMap_coe,
        Function.comp_apply, add_sub_cancel] using
        norm_add_le (A₁ x (iteratedFDeriv ℝ m (b₁ - b₂) x (Fin.init v)))
          (iteratedFDeriv ℝ m (fun y ↦ A₁ y ((b₁ - b₂) y)) x (Fin.init v) -
            A₁ x (iteratedFDeriv ℝ m (b₁ - b₂) x (Fin.init v)))
    refine htri.trans (add_le_add (((A₁ x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg _)))
      ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_))
    have hsum1 : ∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i A₁ x‖ *
        ‖iteratedFDeriv ℝ (m - i) (b₁ - b₂) x‖ ≤
        (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (i.factorial : ℝ)) *
          M * D ^ (m + 2) * η_m * ‖v (Fin.last m)‖ := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have him : i ≤ m := (Finset.mem_Icc.mp hi).2
      have hAi : ‖iteratedFDeriv ℝ i A₁ x‖ ≤ (i.factorial : ℝ) * M * D ^ i :=
        norm_iteratedFDeriv_comp_le hG₁' hΦ₁ (by simp) x
          (fun q hq ↦ by
            rw [norm_iteratedFDeriv_fderiv]; exact hG₁_bd (q + 1) (by omega) (by omega) _)
          (fun q hq1 hqi ↦ hD₁ q hq1 (hqi.trans (him.trans (Nat.le_succ m))))
      have hBi : ‖iteratedFDeriv ℝ (m - i) (b₁ - b₂) x‖ ≤ η_m * ‖v (Fin.last m)‖ := by
        have hclm := (ContinuousLinearMap.apply ℝ E (v (Fin.last m))).norm_iteratedFDeriv_comp_left
          (f := fun y ↦ fderiv ℝ (Φ₁ - Φ₂) y) (x := x) (n := m - i)
          (((hΦ₁.sub hΦ₂).fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).of_le
            (by simp)).contDiffAt le_rfl
        have hbeq : (ContinuousLinearMap.apply ℝ E (v (Fin.last m))) ∘
            (fun y ↦ fderiv ℝ (Φ₁ - Φ₂) y) = b₁ - b₂ := by
          ext y; simp [b₁, b₂, fderiv_sub (hΦ₁.differentiable (by simp) y)
            (hΦ₂.differentiable (by simp) y)]
        rw [hbeq, norm_iteratedFDeriv_fderiv] at hclm
        exact (hclm.trans (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          fun L ↦ (L.le_opNorm _).trans_eq (mul_comm _ _))
          (hη_bd (m - i + 1) (by omega)) (norm_nonneg _) (norm_nonneg _))).trans_eq
          (mul_comm _ _)
      have hDp : D ^ i ≤ D ^ (m + 2) := pow_le_pow_right₀ hD1 (by omega)
      calc _ ≤ (m.choose i : ℝ) * ((i.factorial : ℝ) * M * D ^ i) *
                (η_m * ‖v (Fin.last m)‖) := by gcongr
        _ ≤ (m.choose i : ℝ) * ((i.factorial : ℝ) * M * D ^ (m + 2)) *
                (η_m * ‖v (Fin.last m)‖) := by gcongr
        _ = (m.choose i : ℝ) * (i.factorial : ℝ) * M * D ^ (m + 2) * η_m * ‖v (Fin.last m)‖ := by
                ring
    calc _ ≤ (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (i.factorial : ℝ)) *
            M * D ^ (m + 2) * η_m * ‖v (Fin.last m)‖ * ∏ i : Fin m, ‖Fin.init v i‖ :=
          mul_le_mul_of_nonneg_right
            ((norm_iteratedFDeriv_clm_apply_sub_leading'' hA₁ hb₁₂ x).trans hsum1)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = _ := by
          simp only [Fin.init_def]
          rw [Fin.prod_univ_castSucc (fun i : Fin (m + 1) ↦ ‖v i‖)]; ring
  have hterm2 : ‖iteratedFDeriv ℝ m (fun y ↦ (A₁ y - A₂ y) (b₂ y)) x (Fin.init v)‖ ≤
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_diff) *
        M * D ^ (m + 2) * η_m * ∏ i : Fin (m + 1), ‖v i‖ := by
    have hsum2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (A₁ - A₂) x‖ * ‖iteratedFDeriv ℝ (m - i) b₂ x‖ ≤
        (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_diff) *
          M * D ^ (m + 2) * η_m * ‖v (Fin.last m)‖ := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hAi : ‖iteratedFDeriv ℝ i (A₁ - A₂) x‖ ≤ C_diff * M * D ^ (i + 1) * η_m :=
        hdiff_cmp i him
      have hBi : ‖iteratedFDeriv ℝ (m - i) b₂ x‖ ≤ D ^ (m - i + 1) * ‖v (Fin.last m)‖ := by
        have hclm := (ContinuousLinearMap.apply ℝ E (v (Fin.last m))).norm_iteratedFDeriv_comp_left
          (f := fun y ↦ fderiv ℝ Φ₂ y) (x := x) (n := m - i)
          ((hΦ₂.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).of_le (by simp)).contDiffAt le_rfl
        have hbeq : (ContinuousLinearMap.apply ℝ E (v (Fin.last m))) ∘
            (fun y ↦ fderiv ℝ Φ₂ y) = b₂ := by ext y; rfl
        rw [hbeq, norm_iteratedFDeriv_fderiv] at hclm
        exact (hclm.trans (mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          fun L ↦ (L.le_opNorm _).trans_eq (mul_comm _ _))
          (hD₂ (m - i + 1) (by omega) (by omega)) (norm_nonneg _) (norm_nonneg _))).trans_eq
          (mul_comm _ _)
      calc _ ≤ (m.choose i : ℝ) * (C_diff * M * D ^ (i + 1) * η_m) *
                (D ^ (m - i + 1) * ‖v (Fin.last m)‖) := by gcongr
        _ = (m.choose i : ℝ) * C_diff * M * (D ^ (i + 1) * D ^ (m - i + 1)) *
              η_m * ‖v (Fin.last m)‖ := by ring
        _ = (m.choose i : ℝ) * C_diff * M * D ^ (m + 2) * η_m * ‖v (Fin.last m)‖ := by
              rw [← pow_add, show (i + 1) + (m - i + 1) = m + 2 by omega]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    calc _ ≤ (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_diff) *
            M * D ^ (m + 2) * η_m * ‖v (Fin.last m)‖ * ∏ i : Fin m, ‖Fin.init v i‖ :=
          mul_le_mul_of_nonneg_right
            ((norm_iteratedFDeriv_clm_apply hA₁₂ hb₂ x le_rfl).trans hsum2)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = _ := by
          simp only [Fin.init_def]
          rw [Fin.prod_univ_castSucc (fun i : Fin (m + 1) ↦ ‖v i‖)]; ring
  rw [hrhs]
  exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- **Higher-order negligible perturbation stability**: if `F₁, F₂` satisfy shifted-logarithmic
Jacobian bounds and moderate global spatial derivative bounds, and `F₁ - F₂` has uniformly
negligible spatial derivatives on `[0, T] × E`, then the difference of forward characteristic
flows is `C([0, T], C^∞)`-negligible. -/
theorem isNegligibleTimeSmoothNet_nonautFlow_sub {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T) (ht₀ : t₀ ∈ Icc 0 T)
    {F₁ F₂ : ℝ → ℝ → E → E}
    (hF₁_smooth : IsModerateTimeSmoothNet T F₁) (hF₂_smooth : IsModerateTimeSmoothNet T F₂)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF₁_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F₁ ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF₂_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F₂ ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF_global : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F₁ ε t) y‖ ≤ M ε ∧ ‖iteratedFDeriv ℝ j (F₂ ε t) y‖ ≤ M ε)
    (hF_diff_neg : ∀ k q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖iteratedFDeriv ℝ k (F₁ ε t - F₂ ε t) y‖ ≤ c * ε ^ q) :
    IsNegligibleTimeSmoothNet T
      (fun ε t x ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ x t - ODE.nonautFlow (F₂ ε) 0 T t₀ x t) := by
  have hflow_reg : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∀ t ∈ Icc 0 T, ContDiff ℝ ∞
        (fun x ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ x t - ODE.nonautFlow (F₂ ε) 0 T t₀ x t)) ∧
      ∀ k : ℕ, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ k
        (fun y ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ y p.1 - ODE.nonautFlow (F₂ ε) 0 T t₀ y p.1) p.2)
        (Icc 0 T ×ˢ univ) := fun ε hε ↦ by
    refine ⟨fun t ht ↦ (ODE.contDiff_infty_nonautFlow ht₀ ht ((hF₁_smooth.1 ε hε).1)
        ((hF₁_smooth.1 ε hε).2) (hF₁_jac ε hε)).sub
      (ODE.contDiff_infty_nonautFlow ht₀ ht ((hF₂_smooth.1 ε hε).1)
        ((hF₂_smooth.1 ε hε).2) (hF₂_jac ε hε)), fun k ↦ ?_⟩
    have hc1 := continuousOn_iteratedFDeriv_nonautFlow ht₀ ((hF₁_smooth.1 ε hε).1)
      ((hF₁_smooth.1 ε hε).2) (lip_of_fderiv_le' ((hF₁_smooth.1 ε hε).1) (hF₁_jac ε hε)) k
    have hc2 := continuousOn_iteratedFDeriv_nonautFlow ht₀ ((hF₂_smooth.1 ε hε).1)
      ((hF₂_smooth.1 ε hε).2) (lip_of_fderiv_le' ((hF₂_smooth.1 ε hε).1) (hF₂_jac ε hε)) k
    refine (hc1.sub hc2).congr fun p hp ↦ ?_
    rw [← Pi.sub_def, iteratedFDeriv_sub
      ((ODE.contDiff_infty_nonautFlow ht₀ hp.1 ((hF₁_smooth.1 ε hε).1)
        ((hF₁_smooth.1 ε hε).2) (hF₁_jac ε hε)).of_le (by simp))
      ((ODE.contDiff_infty_nonautFlow ht₀ hp.1 ((hF₂_smooth.1 ε hε).1)
        ((hF₂_smooth.1 ε hε).2) (hF₂_jac ε hε)).of_le (by simp))]
    rfl
  suffices hglob_neg : ∀ k q : ℕ, ∃ c > 0, ∀ j ≤ k, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun y ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ y t -
        ODE.nonautFlow (F₂ ε) 0 T t₀ y t) x‖ ≤ c * ε ^ q from
    ⟨hflow_reg, fun _ _ k q ↦
      let ⟨c, hc, hbd⟩ := hglob_neg k q; ⟨c, hc, fun ε hε t ht x _ ↦ hbd k le_rfl ε hε t ht x⟩⟩
  intro k
  induction k with
  | zero =>
    intro q
    obtain ⟨N_e, c_e, hc_e, hbd_e⟩ := isModerateNet_exp_mul_one_add_abs_log (c_jac * T)
    obtain ⟨c_F, hc_F, hbd_F⟩ := hF_diff_neg 0 (q + N_e)
    refine ⟨c_F * T * c_e + 1, by positivity, fun j hj ε hε t ht x ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rw [norm_iteratedFDeriv_zero]
    have hKε : 0 ≤ c_jac * (1 + |Real.log ε|) :=
      mul_nonneg hc_jac.le (add_nonneg zero_le_one (abs_nonneg _))
    have hdist := ODE.dist_nonautFlow_le ht₀ ht
      (continuousOn_uncurry_of_iter0' ((hF₁_smooth.1 ε hε).2 0))
      (lip_of_fderiv_le' ((hF₁_smooth.1 ε hε).1) (hF₁_jac ε hε))
      (continuousOn_uncurry_of_iter0' ((hF₂_smooth.1 ε hε).2 0))
      (lip_of_fderiv_le' ((hF₂_smooth.1 ε hε).1) (hF₂_jac ε hε))
      (fun τ hτ y ↦ by simpa [norm_iteratedFDeriv_zero] using hbd_F ε hε τ hτ y) x x
    rw [dist_eq_norm, dist_self] at hdist
    have hgr := hdist.trans
      (TauCeti.gronwallBound_zero_le_mul_exp hKε (mul_nonneg hc_F.le (pow_nonneg hε.1.le _)))
    have habs : |t - t₀| ≤ T := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
    have hexp : Real.exp (c_jac * (1 + |Real.log ε|) * |t - t₀|) ≤
        Real.exp ((c_jac * T) * (1 + |Real.log ε|)) :=
      Real.exp_le_exp.mpr (by
        rw [show (c_jac * T) * (1 + |Real.log ε|) = c_jac * (1 + |Real.log ε|) * T by ring]
        exact mul_le_mul_of_nonneg_left habs hKε)
    have hbdε := hbd_e ε hε
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hbdε
    have hzpow : ε ^ (q + N_e) * ε ^ (-(N_e : ℤ)) = ε ^ q := by
      rw [← zpow_natCast ε (q + N_e), ← zpow_add₀ hε.1.ne', Nat.cast_add, add_neg_cancel_right,
        zpow_natCast]
    calc ‖ODE.nonautFlow (F₁ ε) 0 T t₀ x t - ODE.nonautFlow (F₂ ε) 0 T t₀ x t‖
        ≤ c_F * ε ^ (q + N_e) * |t - t₀| * Real.exp (c_jac * (1 + |Real.log ε|) * |t - t₀|) :=
            hgr
      _ ≤ c_F * ε ^ (q + N_e) * T * (c_e * ε ^ (-(N_e : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (mul_nonneg hc_F.le (pow_nonneg hε.1.le _)))
            (hexp.trans hbdε) (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg hc_F.le (pow_nonneg hε.1.le _)) hT)
      _ = c_F * T * c_e * (ε ^ (q + N_e) * ε ^ (-(N_e : ℤ))) := by ring
      _ = c_F * T * c_e * ε ^ q := by rw [hzpow]
      _ ≤ (c_F * T * c_e + 1) * ε ^ q :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (pow_nonneg hε.1.le _)
  | succ m ih =>
    intro q
    obtain ⟨c_ih, hc_ih, hbd_ih⟩ := ih q
    obtain ⟨M, hM_mod, hM0, hM_bd⟩ := hF_global (m + 2) (by omega)
    let D : ℝ → ℝ := fun ε ↦ max 1 (flowDerivBound (m + 1) (M ε) T *
      Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|)))
    have hD_mod : IsModerateNet D :=
      isModerateNet_max' (isModerateNet_const (1 : ℝ))
        ((isModerateNet_flowDerivBound (m + 1) hM_mod hM0 hT).mul
          (isModerateNet_exp_mul_one_add_abs_log (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T))))
        (fun _ _ ↦ zero_le_one) (fun ε hε ↦ mul_nonneg
          (zero_le_one.trans (one_le_flowDerivBound (Nat.succ_pos m))) (Real.exp_pos _).le)
    obtain ⟨N_M, c_M, hc_M, hM_le⟩ := hM_mod
    obtain ⟨N_D, c_D, hc_D, hD_le⟩ := hD_mod
    obtain ⟨N_e, c_e, hc_e, hbd_e⟩ := isModerateNet_exp_mul_one_add_abs_log (c_jac * T)
    obtain ⟨C_diff, hC_diff0, hC_diff⟩ := norm_iteratedFDeriv_comp_sub_comp_le (E := E) m
    let S_m : ℝ := (∑ i ∈ Finset.Icc 1 m, (m.choose i : ℝ) * (i.factorial : ℝ)) +
      (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_diff)
    have hSm0 : 0 ≤ S_m := add_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    let Q_neg : ℕ := q + N_e + N_M + (m + 2) * N_D
    let Q_F : ℕ := q + N_e + (m + 1) * N_D
    obtain ⟨c_η, hc_η, hbd_η⟩ := ih Q_neg
    choose c_Fj hc_Fj hbd_Fj using fun j : Fin (m + 2) ↦ hF_diff_neg j.1 Q_F
    let c_F : ℝ := ∑ j : Fin (m + 2), c_Fj j
    have hc_F : 0 < c_F := lt_of_lt_of_le (hc_Fj 0) (Finset.single_le_sum
      (f := c_Fj) (fun j _ ↦ (hc_Fj j).le) (Finset.mem_univ 0))
    let c_succ : ℝ := (S_m * c_M * c_D ^ (m + 2) * c_η +
      ((m + 1).factorial : ℝ) * c_F * c_D ^ (m + 1)) * T * c_e + 1
    refine ⟨max c_ih c_succ, lt_max_of_lt_left hc_ih, fun j hj ε hε t ht x ↦ ?_⟩
    by_cases hjm : j ≤ m
    · exact (hbd_ih j hjm ε hε t ht x).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.1.le _))
    · obtain rfl : j = m + 1 := by omega
      have hD1 : 1 ≤ D ε := le_max_left _ _
      have hKε : 0 ≤ c_jac * (1 + |Real.log ε|) :=
        mul_nonneg hc_jac.le (add_nonneg zero_le_one (abs_nonneg _))
      have hF₁_cont := continuousOn_uncurry_of_iter0' ((hF₁_smooth.1 ε hε).2 0)
      have hF₂_cont := continuousOn_uncurry_of_iter0' ((hF₂_smooth.1 ε hε).2 0)
      have hF₁_lip := lip_of_fderiv_le' ((hF₁_smooth.1 ε hε).1) (hF₁_jac ε hε)
      have hF₂_lip := lip_of_fderiv_le' ((hF₂_smooth.1 ε hε).1) (hF₂_jac ε hε)
      have hflow₁_D : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ r ∈ Icc 0 T,
          ‖iteratedFDeriv ℝ i (fun y ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ y r) x‖ ≤ D ε ^ i := by
        intro i hi1 him r hr
        have hbd_i := norm_iteratedFDeriv_nonautFlow_le_flowDerivBound hKε (hM0 ε hε) ht₀ hi1
          ((hF₁_smooth.1 ε hε).1) ((hF₁_smooth.1 ε hε).2) (hF₁_jac ε hε)
          (fun p hp1 hpi τ hτ y ↦
            (hM_bd p hp1 (hpi.trans (him.trans (Nat.le_succ _))) ε hε τ hτ y).1) hr x
        have habs : |r - t₀| ≤ T := by
          rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht₀.1, ht₀.2]
        have hA_le : flowDerivBound i (M ε) T ≤ flowDerivBound (m + 1) (M ε) T :=
          flowDerivBound_mono hi1 him
        have hi_le : (i : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast him
        have h_exp : Real.exp ((i : ℝ) ^ 2 * (c_jac * (1 + |Real.log ε|)) * |r - t₀|) ≤
            Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|)) :=
          Real.exp_le_exp.mpr (by
            rw [show ((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|) =
              ((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * (1 + |Real.log ε|)) * T by ring]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
              hi_le 2) hKε) habs (abs_nonneg _) (by positivity))
        have hD_pow : D ε ≤ D ε ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hD1 hi1
        rw [sub_zero] at hbd_i
        exact hbd_i.trans ((mul_le_mul hA_le h_exp (Real.exp_pos _).le
          (zero_le_one.trans (one_le_flowDerivBound (Nat.succ_pos m)))).trans
          ((le_max_right _ _).trans hD_pow))
      have hflow₂_D : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ r ∈ Icc 0 T,
          ‖iteratedFDeriv ℝ i (fun y ↦ ODE.nonautFlow (F₂ ε) 0 T t₀ y r) x‖ ≤ D ε ^ i := by
        intro i hi1 him r hr
        have hbd_i := norm_iteratedFDeriv_nonautFlow_le_flowDerivBound hKε (hM0 ε hε) ht₀ hi1
          ((hF₂_smooth.1 ε hε).1) ((hF₂_smooth.1 ε hε).2) (hF₂_jac ε hε)
          (fun p hp1 hpi τ hτ y ↦
            (hM_bd p hp1 (hpi.trans (him.trans (Nat.le_succ _))) ε hε τ hτ y).2) hr x
        have habs : |r - t₀| ≤ T := by
          rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht₀.1, ht₀.2]
        have hA_le : flowDerivBound i (M ε) T ≤ flowDerivBound (m + 1) (M ε) T :=
          flowDerivBound_mono hi1 him
        have hi_le : (i : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast him
        have h_exp : Real.exp ((i : ℝ) ^ 2 * (c_jac * (1 + |Real.log ε|)) * |r - t₀|) ≤
            Real.exp (((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|)) :=
          Real.exp_le_exp.mpr (by
            rw [show ((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * T) * (1 + |Real.log ε|) =
              ((m + 1 : ℕ) : ℝ) ^ 2 * (c_jac * (1 + |Real.log ε|)) * T by ring]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
              hi_le 2) hKε) habs (abs_nonneg _) (by positivity))
        have hD_pow : D ε ≤ D ε ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hD1 hi1
        rw [sub_zero] at hbd_i
        exact hbd_i.trans ((mul_le_mul hA_le h_exp (Real.exp_pos _).le
          (zero_le_one.trans (one_le_flowDerivBound (Nat.succ_pos m)))).trans
          ((le_max_right _ _).trans hD_pow))
      let E_tot : ℝ := (S_m * M ε * D ε ^ (m + 2) * (c_η * ε ^ Q_neg) +
        ((m + 1).factorial : ℝ) * (c_F * ε ^ Q_F) * D ε ^ (m + 1))
      have hE_nn : 0 ≤ E_tot := add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg hSm0 (hM0 ε hε)) (pow_nonneg (by linarith) _))
          (mul_nonneg hc_η.le (pow_nonneg hε.1.le _)))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc_F.le (pow_nonneg hε.1.le _)))
          (pow_nonneg (by linarith) _))
      have hop : ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ y t -
          ODE.nonautFlow (F₂ ε) 0 T t₀ y t) x‖ ≤
          E_tot * T * Real.exp ((c_jac * T) * (1 + |Real.log ε|)) := by
        refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
        let ψ : ℝ → E := fun r ↦ iteratedFDeriv ℝ (m + 1)
          (fun y ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ y r - ODE.nonautFlow (F₂ ε) 0 T t₀ y r) x v
        let ψ' : ℝ → E := fun r ↦ iteratedFDeriv ℝ (m + 1)
          (fun y ↦ F₁ ε r (ODE.nonautFlow (F₁ ε) 0 T t₀ y r) -
            F₂ ε r (ODE.nonautFlow (F₂ ε) 0 T t₀ y r)) x v
        have hψ_cont : ContinuousOn ψ (Icc 0 T) := by
          have hc := (hflow_reg ε hε).2 (m + 1)
          exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ E) E
            v).continuous.comp_continuousOn
            (hc.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨hr, mem_univ _⟩))
        have hψ_init : ψ t₀ = 0 := by
          have hf1 := ODE.contDiff_infty_nonautFlow ht₀ ht₀ ((hF₁_smooth.1 ε hε).1)
            ((hF₁_smooth.1 ε hε).2) (hF₁_jac ε hε)
          have hf2 := ODE.contDiff_infty_nonautFlow ht₀ ht₀ ((hF₂_smooth.1 ε hε).1)
            ((hF₂_smooth.1 ε hε).2) (hF₂_jac ε hε)
          have hsub := congrArg (fun L : E [×(m + 1)]→L[ℝ] E ↦ L v)
            (congrFun (iteratedFDeriv_sub (hf1.of_le (by simp)) (hf2.of_le (by simp))) x)
          have hi1 := iteratedFDeriv_nonautFlow_eq_integral ht₀ ht₀ ((hF₁_smooth.1 ε hε).1)
            ((hF₁_smooth.1 ε hε).2) hF₁_lip (Nat.succ_pos m) x v
          have hi2 := iteratedFDeriv_nonautFlow_eq_integral ht₀ ht₀ ((hF₂_smooth.1 ε hε).1)
            ((hF₂_smooth.1 ε hε).2) hF₂_lip (Nat.succ_pos m) x v
          rw [intervalIntegral.integral_same, sub_eq_zero] at hi1 hi2
          simp only [ψ, ← Pi.sub_def]
          rw [hsub, Pi.sub_apply, sub_apply, hi1, hi2, sub_self]
        have hψ_deriv : ∀ r ∈ Ioo 0 T, HasDerivAt ψ (ψ' r) r := fun r hr ↦ by
          have hrIcc := Ioo_subset_Icc_self hr
          have hd1 := hasDerivAt_iteratedFDeriv_nonautFlow ht₀ hr ((hF₁_smooth.1 ε hε).1)
            ((hF₁_smooth.1 ε hε).2) hF₁_lip (Nat.succ_pos m) x v
          have hd2 := hasDerivAt_iteratedFDeriv_nonautFlow ht₀ hr ((hF₂_smooth.1 ε hε).1)
            ((hF₂_smooth.1 ε hε).2) hF₂_lip (Nat.succ_pos m) x v
          have hsub_eq : ψ =ᶠ[𝓝 r] fun s ↦
              iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ y s) x v -
              iteratedFDeriv ℝ (m + 1) (fun y ↦ ODE.nonautFlow (F₂ ε) 0 T t₀ y s) x v := by
            filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
            have hf1 := ODE.contDiff_infty_nonautFlow ht₀ hs ((hF₁_smooth.1 ε hε).1)
              ((hF₁_smooth.1 ε hε).2) (hF₁_jac ε hε)
            have hf2 := ODE.contDiff_infty_nonautFlow ht₀ hs ((hF₂_smooth.1 ε hε).1)
              ((hF₂_smooth.1 ε hε).2) (hF₂_jac ε hε)
            have hs1 := congrArg (fun L : E [×(m + 1)]→L[ℝ] E ↦ L v)
              (congrFun (iteratedFDeriv_sub (hf1.of_le (by simp)) (hf2.of_le (by simp))) x)
            simpa only [ψ, Pi.sub_def, Pi.sub_apply, sub_apply] using hs1
          have hsub_rhs : ψ' r =
              iteratedFDeriv ℝ (m + 1) (fun y ↦ F₁ ε r (ODE.nonautFlow (F₁ ε) 0 T t₀ y r)) x v -
              iteratedFDeriv ℝ (m + 1) (fun y ↦ F₂ ε r (ODE.nonautFlow (F₂ ε) 0 T t₀ y r)) x v := by
            have hg1 : ContDiff ℝ (m + 1)
                (fun y ↦ F₁ ε r (ODE.nonautFlow (F₁ ε) 0 T t₀ y r)) :=
              (((hF₁_smooth.1 ε hε).1 r hrIcc).comp (ODE.contDiff_infty_nonautFlow ht₀
                hrIcc ((hF₁_smooth.1 ε hε).1) ((hF₁_smooth.1 ε hε).2) (hF₁_jac ε hε))).of_le
                (by simp)
            have hg2 : ContDiff ℝ (m + 1)
                (fun y ↦ F₂ ε r (ODE.nonautFlow (F₂ ε) 0 T t₀ y r)) :=
              (((hF₂_smooth.1 ε hε).1 r hrIcc).comp (ODE.contDiff_infty_nonautFlow ht₀
                hrIcc ((hF₂_smooth.1 ε hε).1) ((hF₂_smooth.1 ε hε).2) (hF₂_jac ε hε))).of_le
                (by simp)
            have hs2 := congrArg (fun L : E [×(m + 1)]→L[ℝ] E ↦ L v)
              (congrFun (iteratedFDeriv_sub hg1 hg2) x)
            simpa only [ψ', Pi.sub_def, Pi.sub_apply, sub_apply] using hs2
          rw [hsub_rhs]
          exact (hd1.sub hd2).congr_of_eventuallyEq hsub_eq
        have hψ_bd : ∀ r ∈ Ioo 0 T,
            ‖ψ' r‖ ≤ c_jac * (1 + |Real.log ε|) * ‖ψ r‖ + E_tot * ∏ i : Fin (m + 1), ‖v i‖ := by
          intro r hr
          have hrIcc := Ioo_subset_Icc_self hr
          let Φ₁ : E → E := fun y ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ y r
          let Φ₂ : E → E := fun y ↦ ODE.nonautFlow (F₂ ε) 0 T t₀ y r
          have hΦ₁ : ContDiff ℝ ∞ Φ₁ := ODE.contDiff_infty_nonautFlow ht₀ hrIcc
            ((hF₁_smooth.1 ε hε).1) ((hF₁_smooth.1 ε hε).2) (hF₁_jac ε hε)
          have hΦ₂ : ContDiff ℝ ∞ Φ₂ := ODE.contDiff_infty_nonautFlow ht₀ hrIcc
            ((hF₂_smooth.1 ε hε).1) ((hF₂_smooth.1 ε hε).2) (hF₂_jac ε hε)
          have hG₁ : ContDiff ℝ ∞ (F₁ ε r) := (hF₁_smooth.1 ε hε).1 r hrIcc
          have hG₂ : ContDiff ℝ ∞ (F₂ ε r) := (hF₂_smooth.1 ε hε).1 r hrIcc
          have hsplit : (fun y ↦ F₁ ε r (Φ₁ y) - F₂ ε r (Φ₂ y)) =
              (fun y ↦ F₁ ε r (Φ₁ y) - F₁ ε r (Φ₂ y)) + (fun y ↦ (F₁ ε r - F₂ ε r) (Φ₂ y)) := by
            ext y; simp [sub_add_sub_cancel]
          have hadd := congrArg (fun L : E [×(m + 1)]→L[ℝ] E ↦ L v) (congrFun
            (iteratedFDeriv_add ((hG₁.comp hΦ₁).sub (hG₁.comp hΦ₂) |>.of_le (by simp))
              (((hG₁.sub hG₂).comp hΦ₂).of_le (by simp))) x)
          have hdiff_cmp : ∀ i ≤ m,
              ‖iteratedFDeriv ℝ i (fderiv ℝ (F₁ ε r) ∘ Φ₁ - fderiv ℝ (F₁ ε r) ∘ Φ₂) x‖ ≤
                C_diff * M ε * D ε ^ (i + 1) * (c_η * ε ^ Q_neg) := fun i hi ↦
            hC_diff (hM0 ε hε) hD1 (mul_nonneg hc_η.le (pow_nonneg hε.1.le _))
              (hG₁.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)) hΦ₁ hΦ₂
              (fun p hp1 hpm y ↦ by
                rw [norm_iteratedFDeriv_fderiv]
                exact (hM_bd (p + 1) (by omega) (by omega) ε hε r hrIcc y).1)
              (fun q hq1 hqm ↦ hflow₁_D q hq1 (hqm.trans (Nat.le_succ _)) r hrIcc)
              (fun q hq1 hqm ↦ hflow₂_D q hq1 (hqm.trans (Nat.le_succ _)) r hrIcc)
              (fun q hqm ↦ hbd_η q hqm ε hε r hrIcc x) i hi
          have h1 := norm_iteratedFDeriv_comp_rhs_diff_le (hM0 ε hε) hD1
            (mul_nonneg hc_η.le (pow_nonneg hε.1.le _)) hC_diff0 hG₁ hΦ₁ hΦ₂
            (hF₁_jac ε hε r hrIcc (Φ₁ x))
            (fun p hp1 hpm y ↦ (hM_bd p hp1 hpm ε hε r hrIcc y).1)
            (fun q hq1 hqm ↦ hflow₁_D q hq1 hqm r hrIcc)
            (fun q hq1 hqm ↦ hflow₂_D q hq1 hqm r hrIcc)
            (fun q hqm ↦ hbd_η q hqm ε hε r hrIcc x) hdiff_cmp v
          have h2_op : ‖iteratedFDeriv ℝ (m + 1) (fun y ↦ (F₁ ε r - F₂ ε r) (Φ₂ y)) x v‖ ≤
              ((m + 1).factorial : ℝ) * (c_F * ε ^ Q_F) * D ε ^ (m + 1) *
                ∏ i : Fin (m + 1), ‖v i‖ := by
            have hcmp := norm_iteratedFDeriv_comp_le (hG₁.sub hG₂) hΦ₂ (by simp) x
              (C := c_F * ε ^ Q_F) (D := D ε)
              (fun p hp ↦ (hbd_Fj ⟨p, Nat.lt_succ_of_le hp⟩ ε hε r hrIcc (Φ₂ x)).trans
                (mul_le_mul_of_nonneg_right
                  (Finset.single_le_sum (f := c_Fj) (fun j _ ↦ (hc_Fj j).le)
                    (Finset.mem_univ (⟨p, Nat.lt_succ_of_le hp⟩ : Fin (m + 2))))
                  (pow_nonneg hε.1.le _)))
              (fun q hq1 hqm ↦ hflow₂_D q hq1 hqm r hrIcc)
            refine (ContinuousMultilinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hcmp (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          have hψ'eq : ψ' r = iteratedFDeriv ℝ (m + 1) (fun y ↦ F₁ ε r (Φ₁ y) - F₁ ε r (Φ₂ y)) x v +
              iteratedFDeriv ℝ (m + 1) (fun y ↦ (F₁ ε r - F₂ ε r) (Φ₂ y)) x v := by
            have hsplit' : (fun y ↦ F₁ ε r (ODE.nonautFlow (F₁ ε) 0 T t₀ y r) -
                F₂ ε r (ODE.nonautFlow (F₂ ε) 0 T t₀ y r)) =
                (fun y ↦ F₁ ε r (Φ₁ y) - F₁ ε r (Φ₂ y)) +
                (fun y ↦ (F₁ ε r - F₂ ε r) (Φ₂ y)) := hsplit
            change iteratedFDeriv ℝ (m + 1) (fun y ↦ F₁ ε r (ODE.nonautFlow (F₁ ε) 0 T t₀ y r) -
              F₂ ε r (ODE.nonautFlow (F₂ ε) 0 T t₀ y r)) x v = _
            rw [hsplit']; exact hadd
          have hψeq : iteratedFDeriv ℝ (m + 1) (Φ₁ - Φ₂) x v = ψ r := rfl
          rw [hψ'eq, ← hψeq]
          refine ((norm_add_le _ _).trans (add_le_add h1 h2_op)).trans_eq ?_
          simp only [E_tot, S_m]; ring
        have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le ht₀ hψ_cont hψ_deriv
          (by rw [hψ_init, norm_zero]) hψ_bd t ht
        have hgr2 := hgr.trans (TauCeti.gronwallBound_zero_le_mul_exp hKε
          (mul_nonneg hE_nn (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
        have habs : |t - t₀| ≤ T := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
        have hexp : Real.exp (c_jac * (1 + |Real.log ε|) * |t - t₀|) ≤
            Real.exp ((c_jac * T) * (1 + |Real.log ε|)) :=
          Real.exp_le_exp.mpr (by
            rw [show (c_jac * T) * (1 + |Real.log ε|) = c_jac * (1 + |Real.log ε|) * T by ring]
            exact mul_le_mul_of_nonneg_left habs hKε)
        calc ‖ψ t‖ ≤ E_tot * (∏ i : Fin (m + 1), ‖v i‖) * |t - t₀| *
              Real.exp (c_jac * (1 + |Real.log ε|) * |t - t₀|) := hgr2
          _ ≤ E_tot * (∏ i : Fin (m + 1), ‖v i‖) * T *
              Real.exp ((c_jac * T) * (1 + |Real.log ε|)) := by gcongr
          _ = E_tot * T * Real.exp ((c_jac * T) * (1 + |Real.log ε|)) *
              ∏ i : Fin (m + 1), ‖v i‖ := by ring
      have hMε := hM_le ε hε
      rw [Real.norm_of_nonneg (hM0 ε hε)] at hMε
      have hDε := hD_le ε hε
      rw [Real.norm_of_nonneg (zero_le_one.trans hD1)] at hDε
      have heε := hbd_e ε hε
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at heε
      have hD_pow1 : D ε ^ (m + 2) ≤ c_D ^ (m + 2) * ε ^ (-(((m + 2) * N_D : ℕ) : ℤ)) := by
        calc D ε ^ (m + 2) ≤ (c_D * ε ^ (-(N_D : ℤ))) ^ (m + 2) :=
              pow_le_pow_left₀ (zero_le_one.trans hD1) hDε _
          _ = c_D ^ (m + 2) * (ε ^ (-(N_D : ℤ))) ^ (m + 2) := by rw [mul_pow]
          _ = c_D ^ (m + 2) * ε ^ (-(((m + 2) * N_D : ℕ) : ℤ)) := by
              rw [← zpow_natCast (ε ^ (-(N_D : ℤ))) (m + 2), ← zpow_mul]; congr 2; push_cast; ring
      have hD_pow2 : D ε ^ (m + 1) ≤ c_D ^ (m + 1) * ε ^ (-(((m + 1) * N_D : ℕ) : ℤ)) := by
        calc D ε ^ (m + 1) ≤ (c_D * ε ^ (-(N_D : ℤ))) ^ (m + 1) :=
              pow_le_pow_left₀ (zero_le_one.trans hD1) hDε _
          _ = c_D ^ (m + 1) * (ε ^ (-(N_D : ℤ))) ^ (m + 1) := by rw [mul_pow]
          _ = c_D ^ (m + 1) * ε ^ (-(((m + 1) * N_D : ℕ) : ℤ)) := by
              rw [← zpow_natCast (ε ^ (-(N_D : ℤ))) (m + 1), ← zpow_mul]; congr 2; push_cast; ring
      have hz1 : ε ^ (-(N_M : ℤ) + -(((m + 2) * N_D : ℕ) : ℤ) + -(N_e : ℤ)) * ε ^ Q_neg =
          ε ^ q := by
        rw [← zpow_natCast ε Q_neg, ← zpow_natCast ε q, ← zpow_add₀ hε.1.ne']
        congr 1; change -(N_M : ℤ) + -(((m + 2) * N_D : ℕ) : ℤ) + -(N_e : ℤ) +
          ((q + N_e + N_M + (m + 2) * N_D : ℕ) : ℤ) = (q : ℤ); push_cast; ring
      have hz2 : ε ^ (-(((m + 1) * N_D : ℕ) : ℤ) + -(N_e : ℤ)) * ε ^ Q_F = ε ^ q := by
        rw [← zpow_natCast ε Q_F, ← zpow_natCast ε q, ← zpow_add₀ hε.1.ne']
        congr 1; change -(((m + 1) * N_D : ℕ) : ℤ) + -(N_e : ℤ) +
          ((q + N_e + (m + 1) * N_D : ℕ) : ℤ) = (q : ℤ); push_cast; ring
      have hE_bound : E_tot * T * Real.exp ((c_jac * T) * (1 + |Real.log ε|)) ≤
          (S_m * c_M * c_D ^ (m + 2) * c_η +
            ((m + 1).factorial : ℝ) * c_F * c_D ^ (m + 1)) * T * c_e * ε ^ q := by
        have hEt_le : E_tot ≤
            S_m * (c_M * ε ^ (-(N_M : ℤ))) *
              (c_D ^ (m + 2) * ε ^ (-(((m + 2) * N_D : ℕ) : ℤ))) * (c_η * ε ^ Q_neg) +
            ((m + 1).factorial : ℝ) * (c_F * ε ^ Q_F) *
              (c_D ^ (m + 1) * ε ^ (-(((m + 1) * N_D : ℕ) : ℤ))) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hMε hSm0) hD_pow1
              (pow_nonneg (by linarith) _) (mul_nonneg hSm0 (mul_nonneg hc_M.le
              (zpow_nonneg hε.1.le _)))) le_rfl (mul_nonneg hc_η.le (pow_nonneg hε.1.le _))
              (mul_nonneg (mul_nonneg hSm0 (mul_nonneg hc_M.le (zpow_nonneg hε.1.le _)))
                (mul_nonneg (pow_nonneg hc_D.le _) (zpow_nonneg hε.1.le _)))
          · exact mul_le_mul_of_nonneg_left hD_pow2
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc_F.le (pow_nonneg hε.1.le _)))
        calc E_tot * T * Real.exp ((c_jac * T) * (1 + |Real.log ε|))
            ≤ (S_m * (c_M * ε ^ (-(N_M : ℤ))) *
                  (c_D ^ (m + 2) * ε ^ (-(((m + 2) * N_D : ℕ) : ℤ))) * (c_η * ε ^ Q_neg) +
                ((m + 1).factorial : ℝ) * (c_F * ε ^ Q_F) *
                  (c_D ^ (m + 1) * ε ^ (-(((m + 1) * N_D : ℕ) : ℤ)))) *
                T * (c_e * ε ^ (-(N_e : ℤ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hEt_le hT) heε (Real.exp_pos _).le
                (mul_nonneg hE_nn hT |>.trans (mul_le_mul_of_nonneg_right hEt_le hT))
          _ = S_m * c_M * c_D ^ (m + 2) * c_η * T * c_e *
                (ε ^ (-(N_M : ℤ)) * ε ^ (-(((m + 2) * N_D : ℕ) : ℤ)) * ε ^ (-(N_e : ℤ)) *
                  ε ^ Q_neg) +
              ((m + 1).factorial : ℝ) * c_F * c_D ^ (m + 1) * T * c_e *
                (ε ^ (-(((m + 1) * N_D : ℕ) : ℤ)) * ε ^ (-(N_e : ℤ)) * ε ^ Q_F) := by ring
          _ = S_m * c_M * c_D ^ (m + 2) * c_η * T * c_e * ε ^ q +
              ((m + 1).factorial : ℝ) * c_F * c_D ^ (m + 1) * T * c_e * ε ^ q := by
              rw [← zpow_add₀ hε.1.ne', ← zpow_add₀ hε.1.ne', hz1,
                ← zpow_add₀ hε.1.ne', hz2]
          _ = (S_m * c_M * c_D ^ (m + 2) * c_η +
                ((m + 1).factorial : ℝ) * c_F * c_D ^ (m + 1)) * T * c_e * ε ^ q := by ring
      refine hop.trans (hE_bound.trans ?_)
      have hc_le : (S_m * c_M * c_D ^ (m + 2) * c_η +
          ((m + 1).factorial : ℝ) * c_F * c_D ^ (m + 1)) * T * c_e ≤ c_succ := by
        simp only [c_succ]; linarith
      exact mul_le_mul_of_nonneg_right (hc_le.trans (le_max_right _ _)) (pow_nonneg hε.1.le _)

/-- **Compactly supported higher-order negligible perturbation stability**: if `F₁ ε t` and
`F₂ ε t` are supported in a fixed compact set `K₀` and satisfy shifted-logarithmic Jacobian
bounds on `K₀`, and `F₁ - F₂` is `C([0, T], C^∞)`-negligible, then the difference of forward
characteristic flows is `C([0, T], C^∞)`-negligible. -/
theorem isNegligibleTimeSmoothNet_nonautFlow_sub_of_tsupport_subset {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {T t₀ : ℝ} (hT : 0 ≤ T)
    (ht₀ : t₀ ∈ Icc 0 T) {K₀ : Set E} (hK₀ : IsCompact K₀) {F₁ F₂ : ℝ → ℝ → E → E}
    (hF₁_smooth : IsModerateTimeSmoothNet T F₁) (hF₂_smooth : IsModerateTimeSmoothNet T F₂)
    (hsupp₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, tsupport (F₁ ε t) ⊆ K₀)
    (hsupp₂ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, tsupport (F₂ ε t) ⊆ K₀)
    {c_jac : ℝ} (hc_jac : 0 < c_jac)
    (hF₁_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y ∈ K₀,
      ‖fderiv ℝ (F₁ ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF₂_jac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y ∈ K₀,
      ‖fderiv ℝ (F₂ ε t) y‖ ≤ c_jac * (1 + |Real.log ε|))
    (hF_diff : IsNegligibleTimeSmoothNet T (F₁ - F₂)) :
    IsNegligibleTimeSmoothNet T
      (fun ε t x ↦ ODE.nonautFlow (F₁ ε) 0 T t₀ x t - ODE.nonautFlow (F₂ ε) 0 T t₀ x t) := by
  classical
  have hjac₁ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F₁ ε t) y‖ ≤ c_jac * (1 + |Real.log ε|) := fun ε hε t ht y ↦ by
    by_cases hy : y ∈ K₀
    · exact hF₁_jac ε hε t ht y hy
    · have h0 : iteratedFDeriv ℝ 1 (F₁ ε t) y = 0 :=
        notMem_support.mp fun h ↦ hy (hsupp₁ ε hε t ht (support_iteratedFDeriv_subset 1 h))
      rw [← norm_iteratedFDeriv_one, h0, norm_zero]
      exact mul_nonneg hc_jac.le (add_nonneg zero_le_one (abs_nonneg _))
  have hjac₂ : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F₂ ε t) y‖ ≤ c_jac * (1 + |Real.log ε|) := fun ε hε t ht y ↦ by
    by_cases hy : y ∈ K₀
    · exact hF₂_jac ε hε t ht y hy
    · have h0 : iteratedFDeriv ℝ 1 (F₂ ε t) y = 0 :=
        notMem_support.mp fun h ↦ hy (hsupp₂ ε hε t ht (support_iteratedFDeriv_subset 1 h))
      rw [← norm_iteratedFDeriv_one, h0, norm_zero]
      exact mul_nonneg hc_jac.le (add_nonneg zero_le_one (abs_nonneg _))
  have hglob : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F₁ ε t) y‖ ≤ M ε ∧ ‖iteratedFDeriv ℝ j (F₂ ε t) y‖ ≤ M ε := by
    intro k _
    choose N₁ c₁ hc₁ hbd₁ using fun j : Fin (k + 1) ↦ hF₁_smooth.2 K₀ hK₀ j.1
    choose N₂ c₂ hc₂ hbd₂ using fun j : Fin (k + 1) ↦ hF₂_smooth.2 K₀ hK₀ j.1
    let M : ℝ → ℝ := fun ε ↦
      ∑ j : Fin (k + 1), (c₁ j * ε ^ (-(N₁ j : ℤ)) + c₂ j * ε ^ (-(N₂ j : ℤ)))
    have hM_mod : IsModerateNet M := (IsModerateNet.sum Finset.univ
        (v := fun j ε ↦ c₁ j * ε ^ (-(N₁ j : ℤ)) + c₂ j * ε ^ (-(N₂ j : ℤ))) fun j _ ↦
        IsModerateNet.add
          ⟨N₁ j, c₁ j, hc₁ j, fun ε hε ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hc₁ j).le (zpow_nonneg hε.1.le _))]⟩
          ⟨N₂ j, c₂ j, hc₂ j, fun ε hε ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hc₂ j).le (zpow_nonneg hε.1.le _))]⟩).mono_norm
        fun ε _ ↦ by simp [M]
    have hM0 : ∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε := fun ε hε ↦ Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_nonneg (hc₁ j).le (zpow_nonneg hε.1.le _))
        (mul_nonneg (hc₂ j).le (zpow_nonneg hε.1.le _))
    refine ⟨M, hM_mod, hM0, fun j _ hjk ε hε t ht y ↦ ⟨?_, ?_⟩⟩
    · by_cases hy : y ∈ K₀
      · exact (hbd₁ ⟨j, Nat.lt_succ_of_le hjk⟩ ε hε t ht y hy).trans
          ((le_add_of_nonneg_right (mul_nonneg (hc₂ _).le (zpow_nonneg hε.1.le _))).trans
            (Finset.single_le_sum (f := fun i : Fin (k + 1) ↦
              c₁ i * ε ^ (-(N₁ i : ℤ)) + c₂ i * ε ^ (-(N₂ i : ℤ)))
              (fun i _ ↦ add_nonneg (mul_nonneg (hc₁ i).le (zpow_nonneg hε.1.le _))
                (mul_nonneg (hc₂ i).le (zpow_nonneg hε.1.le _)))
              (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hjk⟩ : Fin (k + 1)))))
      · have h0 : iteratedFDeriv ℝ j (F₁ ε t) y = 0 :=
          notMem_support.mp fun h ↦ hy (hsupp₁ ε hε t ht (support_iteratedFDeriv_subset j h))
        rw [h0, norm_zero]; exact hM0 ε hε
    · by_cases hy : y ∈ K₀
      · exact (hbd₂ ⟨j, Nat.lt_succ_of_le hjk⟩ ε hε t ht y hy).trans
          ((le_add_of_nonneg_left (mul_nonneg (hc₁ _).le (zpow_nonneg hε.1.le _))).trans
            (Finset.single_le_sum (f := fun i : Fin (k + 1) ↦
              c₁ i * ε ^ (-(N₁ i : ℤ)) + c₂ i * ε ^ (-(N₂ i : ℤ)))
              (fun i _ ↦ add_nonneg (mul_nonneg (hc₁ i).le (zpow_nonneg hε.1.le _))
                (mul_nonneg (hc₂ i).le (zpow_nonneg hε.1.le _)))
              (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hjk⟩ : Fin (k + 1)))))
      · have h0 : iteratedFDeriv ℝ j (F₂ ε t) y = 0 :=
          notMem_support.mp fun h ↦ hy (hsupp₂ ε hε t ht (support_iteratedFDeriv_subset j h))
        rw [h0, norm_zero]; exact hM0 ε hε
  have hdiff : ∀ k q : ℕ, ∃ c > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖iteratedFDeriv ℝ k (F₁ ε t - F₂ ε t) y‖ ≤ c * ε ^ q := fun k q ↦ by
    obtain ⟨c, hc, hbd⟩ := hF_diff.2 K₀ hK₀ k q
    refine ⟨c, hc, fun ε hε t ht y ↦ ?_⟩
    by_cases hy : y ∈ K₀
    · exact hbd ε hε t ht y hy
    · have h0 : iteratedFDeriv ℝ k (F₁ ε t - F₂ ε t) y = 0 := by
        have h1 : iteratedFDeriv ℝ k (F₁ ε t) y = 0 :=
          notMem_support.mp fun h ↦ hy (hsupp₁ ε hε t ht (support_iteratedFDeriv_subset k h))
        have h2 : iteratedFDeriv ℝ k (F₂ ε t) y = 0 :=
          notMem_support.mp fun h ↦ hy (hsupp₂ ε hε t ht (support_iteratedFDeriv_subset k h))
        rw [iteratedFDeriv_sub (((hF₁_smooth.1 ε hε).1 t ht).of_le (by simp))
          (((hF₂_smooth.1 ε hε).1 t ht).of_le (by simp)), Pi.sub_apply, h1, h2, sub_zero]
      rw [h0, norm_zero]; exact mul_nonneg hc.le (pow_nonneg hε.1.le _)
  exact isNegligibleTimeSmoothNet_nonautFlow_sub hT ht₀ hF₁_smooth hF₂_smooth hc_jac hjac₁ hjac₂
    hglob hdiff

end NegligiblePerturbation

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma not_isModerateNet_exp_inv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {x₀ : E} (hx₀ : x₀ ≠ 0) :
    ¬ IsModerateNet (fun ε : ℝ ↦ Real.exp (T * ε⁻¹) • x₀) := by
  rintro ⟨N, c, hc, hbd⟩
  have hxpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let M : ℝ := (c / ‖x₀‖) * ((N + 1).factorial : ℝ) / T ^ (N + 1) + 1
  have hMpos : 0 < M := by positivity
  let ε : ℝ := min 1 (1 / (2 * M))
  have hε_pos : 0 < ε := lt_min one_pos (by positivity)
  have hε_mem : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε_pos, min_le_left _ _⟩
  have hε_le : ε ≤ 1 / (2 * M) := min_le_right _ _
  have hM_le : 2 * M ≤ ε⁻¹ := by
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le hε_pos hε_le
  have harg : 0 ≤ T * ε⁻¹ := mul_nonneg hT.le (inv_nonneg.mpr hε_pos.le)
  have htay : (T * ε⁻¹) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ Real.exp (T * ε⁻¹) :=
    Real.pow_div_factorial_le_exp (T * ε⁻¹) harg (N + 1)
  have h1 : Real.exp (T * ε⁻¹) * ‖x₀‖ ≤ c * ε ^ (-(N : ℤ)) := by
    simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] using hbd ε hε_mem
  have hzpow : ε ^ (-(N : ℤ)) = (ε⁻¹) ^ N := by rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hzpow] at h1
  have h2 : (T * ε⁻¹) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤ c / ‖x₀‖ * (ε⁻¹) ^ N :=
    htay.trans (((le_div_iff₀ hxpos).mpr h1).trans_eq (div_mul_eq_mul_div _ _ _).symm)
  have h3 : T ^ (N + 1) * (ε⁻¹) ^ (N + 1) ≤ (c / ‖x₀‖ * ((N + 1).factorial : ℝ)) * (ε⁻¹) ^ N := by
    have hfac : (0 : ℝ) < ((N + 1).factorial : ℝ) := by positivity
    rw [mul_pow, div_le_iff₀ hfac] at h2
    linarith
  have hpow_pos : 0 < (ε⁻¹) ^ N := pow_pos (inv_pos.mpr hε_pos) N
  have h4 : T ^ (N + 1) * ε⁻¹ ≤ c / ‖x₀‖ * ((N + 1).factorial : ℝ) := by
    have h3' : (T ^ (N + 1) * ε⁻¹) * (ε⁻¹) ^ N ≤
        (c / ‖x₀‖ * ((N + 1).factorial : ℝ)) * (ε⁻¹) ^ N := by
      calc (T ^ (N + 1) * ε⁻¹) * (ε⁻¹) ^ N
          = T ^ (N + 1) * (ε⁻¹) ^ (N + 1) := by rw [pow_succ]; ring
        _ ≤ (c / ‖x₀‖ * ((N + 1).factorial : ℝ)) * (ε⁻¹) ^ N := h3
    exact le_of_mul_le_mul_right h3' hpow_pos
  have h5 : ε⁻¹ ≤ c / ‖x₀‖ * ((N + 1).factorial : ℝ) / T ^ (N + 1) :=
    (le_div_iff₀' (pow_pos hT (N + 1))).mpr h4
  linarith

/-- **Logarithmic-Lipschitz moderate flow witness**: over any nontrivial real Banach space `E` and
`T ≥ 1`, the linear log-Lipschitz field `F ε t x = (-Real.log ε) • x` generates the flow
`ODE.nonautFlow (F ε) 0 T 0 x t = Real.exp ((-Real.log ε) * t) • x`, which is
`C([0, T], C^∞)`-moderate and bi-Lipschitz, while at `t = 1` for `x₀ ≠ 0` its trajectory net
`ε ↦ ε⁻¹ • x₀` is moderate yet fails `IsLogModerateOneAddNet`. -/
theorem exists_logLipschitz_flow_moderate_witness {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {T : ℝ} (hT : 1 ≤ T) :
    ∃ F : ℝ → ℝ → E → E, ∃ x₀ : E, x₀ ≠ 0 ∧
      IsModerateTimeSmoothNet T F ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖fderiv ℝ (F ε t) y‖ ≤ 1 * (1 + |Real.log ε|)) ∧
      IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (F ε) 0 T 0 x t) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
        ODE.nonautFlow (F ε) 0 T 0 x t = Real.exp ((-Real.log ε) * t) • x) ∧
      IsModerateNet (fun ε ↦ ODE.nonautFlow (F ε) 0 T 0 x₀ 1) ∧
      ¬ IsLogModerateOneAddNet (fun ε ↦ ODE.nonautFlow (F ε) 0 T 0 x₀ 1) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let F : ℝ → ℝ → E → E := fun ε _ x ↦ (-Real.log ε) • x
  have hT0 : 0 ≤ T := by linarith
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT0⟩
  have hF_mod : IsModerateNet (fun ε : ℝ ↦ -Real.log ε) :=
    ⟨1, 1, one_pos, fun ε hε ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonpos (Real.log_nonpos hε.1.le hε.2),
        zpow_neg, zpow_natCast, pow_one, one_mul]
      have h1 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hε.1)
      rw [Real.log_inv] at h1
      linarith [inv_pos.mpr hε.1]⟩
  have hF_smooth : IsModerateTimeSmoothNet T F := by
    refine ⟨fun ε _ ↦ ⟨fun _ _ ↦ (contDiff_id.const_smul (-Real.log ε)), fun k ↦ ?_⟩,
        fun K hK k ↦ ?_⟩
    · have hconst : (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (F ε p.1) p.2) =
          fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun x : E ↦ (-Real.log ε) • x) p.2 := rfl
      rw [hconst]
      exact (((contDiff_id (𝕜 := ℝ) (E := E) (n := ω)).const_smul
        (-Real.log ε)).continuous_iteratedFDeriv (m := k) le_top).comp
        continuous_snd |>.continuousOn
    · rcases k with _ | k
      · obtain ⟨R_K, hR_K⟩ := hK.isBounded.exists_norm_le
        obtain ⟨N, c, hc, hbd⟩ := hF_mod
        refine ⟨N, c * max R_K 0 + 1, by positivity, fun ε hε _ _ x hx ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero]
        have h1 : |-Real.log ε| ≤ c * ε ^ (-(N : ℤ)) := by simpa [Real.norm_eq_abs] using hbd ε hε
        calc ‖(-Real.log ε) • x‖ = |-Real.log ε| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ (c * ε ^ (-(N : ℤ))) * max R_K 0 :=
              mul_le_mul h1 ((hR_K x hx).trans (le_max_left _ _)) (norm_nonneg _)
                (mul_nonneg hc.le (zpow_nonneg hε.1.le _))
          _ ≤ (c * max R_K 0 + 1) * ε ^ (-(N : ℤ)) := by
              rw [mul_assoc, mul_comm (ε ^ (-(N : ℤ))) (max R_K 0), ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
                (zpow_nonneg hε.1.le _)
      · rcases k with _ | k
        · obtain ⟨N, c, hc, hbd⟩ := hF_mod
          refine ⟨N, c, hc, fun ε hε t _ x _ ↦ ?_⟩
          have hf1 : fderiv ℝ (F ε t) x = (-Real.log ε) • ContinuousLinearMap.id ℝ E :=
            ((hasFDerivAt_id x).const_smul (-Real.log ε)).fderiv
          rw [norm_iteratedFDeriv_one, hf1]
          refine (norm_smul_le _ _).trans ?_
          have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          calc ‖-Real.log ε‖ * ‖ContinuousLinearMap.id ℝ E‖
              ≤ (c * ε ^ (-(N : ℤ))) * 1 := mul_le_mul (hbd ε hε) hid (norm_nonneg _)
                (mul_nonneg hc.le (zpow_nonneg hε.1.le _))
            _ = c * ε ^ (-(N : ℤ)) := mul_one _
        · refine ⟨0, 1, one_pos, fun ε _ t _ x _ ↦ ?_⟩
          have hf2 : iteratedFDeriv ℝ (k + 2) (F ε t) x = 0 := by
            rw [← (continuousMultilinearCurryRightEquiv' ℝ (k + 1) E E).map_eq_zero_iff,
              iteratedFDeriv_succ_eq_comp_right]
            simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
            have hfd : fderiv ℝ (F ε t) = fun _ ↦ (-Real.log ε) • ContinuousLinearMap.id ℝ E := by
              ext1 y; exact ((hasFDerivAt_id y).const_smul (-Real.log ε)).fderiv
            rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
          rw [hf2, norm_zero]; simp
  have hjac : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
      ‖fderiv ℝ (F ε t) y‖ ≤ 1 * (1 + |Real.log ε|) := fun ε _ t _ y ↦ by
    have hf1 : fderiv ℝ (F ε t) y = (-Real.log ε) • ContinuousLinearMap.id ℝ E :=
      ((hasFDerivAt_id y).const_smul (-Real.log ε)).fderiv
    rw [hf1]
    refine (norm_smul_le _ _).trans ?_
    have hid : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc ‖-Real.log ε‖ * ‖ContinuousLinearMap.id ℝ E‖
        ≤ |Real.log ε| * 1 := by rw [Real.norm_eq_abs, abs_neg]; gcongr
      _ ≤ 1 * (1 + |Real.log ε|) := by linarith
  have hglob : ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → ℝ, IsModerateNet M ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, 0 ≤ M ε) ∧
      ∀ j, 1 ≤ j → j ≤ k → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ y : E,
        ‖iteratedFDeriv ℝ j (F ε t) y‖ ≤ M ε := fun k _ ↦ by
    refine ⟨fun ε ↦ 1 + |Real.log ε|, (isModerateNet_const (1 : ℝ)).add
      (hF_mod.mono_norm fun ε _ ↦ by simp),
      fun _ _ ↦ add_nonneg zero_le_one (abs_nonneg _), fun j hj _ ε hε t ht y ↦ ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [norm_iteratedFDeriv_one]; exact (hjac ε hε t ht y).trans_eq (one_mul _)
    · obtain ⟨k', hk'⟩ : ∃ k', j = k' + 2 := ⟨j - 2, by omega⟩
      subst hk'
      have hf2 : iteratedFDeriv ℝ (k' + 2) (F ε t) y = 0 := by
        rw [← (continuousMultilinearCurryRightEquiv' ℝ (k' + 1) E E).map_eq_zero_iff,
          iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
        have hfd : fderiv ℝ (F ε t) = fun _ ↦ (-Real.log ε) • ContinuousLinearMap.id ℝ E := by
          ext1 z; exact ((hasFDerivAt_id z).const_smul (-Real.log ε)).fderiv
        rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k'), Pi.zero_apply]
      rw [hf2, norm_zero]; exact add_nonneg zero_le_one (abs_nonneg _)
  have hflow_eq : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
      ODE.nonautFlow (F ε) 0 T 0 x t = Real.exp ((-Real.log ε) * t) • x := by
    intro ε hε t ht x
    have hcont : ContinuousOn (uncurry (F ε)) (Icc 0 T ×ˢ univ) :=
      continuousOn_uncurry_of_iter0' ((hF_smooth.1 ε hε).2 0)
    have hlip := lip_of_fderiv_le' ((hF_smooth.1 ε hε).1) (hjac ε hε)
    refine (ODE.eq_nonautFlow_of_hasDerivAt ht₀ hcont hlip
      (γ := fun s ↦ Real.exp ((-Real.log ε) * s) • x)
      (Continuous.continuousOn (by fun_prop)) (by simp) (fun s _ ↦ ?_) ht).symm
    have hder : HasDerivAt (fun s ↦ Real.exp ((-Real.log ε) * s))
        (Real.exp ((-Real.log ε) * s) * (-Real.log ε)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-Real.log ε)).exp
    convert hder.smul_const x using 1
    simp [F, mul_comm, smul_smul]
  have hflow_mod := isModerateTimeSmoothNet_nonautFlow hT0 ht₀ hF_smooth one_pos hjac hglob
  have ht1 : (1 : ℝ) ∈ Icc 0 T := ⟨zero_le_one, hT⟩
  have h1_mod : IsModerateNet (fun ε ↦ ODE.nonautFlow (F ε) 0 T 0 x₀ 1) := by
    obtain ⟨N, c, hc, hbd⟩ := hflow_mod.2 {x₀} isCompact_singleton 0
    exact ⟨N, c, hc, fun ε hε ↦ by
      simpa [norm_iteratedFDeriv_zero] using hbd ε hε 1 ht1 x₀ (mem_singleton x₀)⟩
  have h1_not_log : ¬ IsLogModerateOneAddNet (fun ε ↦ ODE.nonautFlow (F ε) 0 T 0 x₀ 1) := by
    rintro ⟨c, hc, hbd⟩
    have hxpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    let r : ℝ := 2 * (3 * c / ‖x₀‖ + 1)
    have hrpos : 1 < r := by
      have : 0 ≤ 3 * c / ‖x₀‖ := div_nonneg (mul_nonneg (by norm_num) hc.le) hxpos.le
      linarith
    let ε : ℝ := (r ^ 2)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (pow_pos (by linarith) 2)
    have hε_le1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h1 := hbd ε ⟨hε_pos, hε_le1⟩
    dsimp only at h1
    rw [hflow_eq ε ⟨hε_pos, hε_le1⟩ 1 ht1 x₀, mul_one, Real.exp_neg, Real.exp_log hε_pos,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)] at h1
    have hlog_le : |Real.log ε| ≤ 2 * r := by
      rw [abs_of_nonpos (Real.log_nonpos hε_pos.le hε_le1), show -Real.log ε = Real.log (r ^ 2) by
        simp [ε, Real.log_inv], Real.log_pow, Nat.cast_ofNat]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < r)]
    have hinv_eq : ε⁻¹ = r ^ 2 := inv_inv (r ^ 2)
    rw [hinv_eq] at h1
    have h2 : r ^ 2 * ‖x₀‖ ≤ c * (1 + 2 * r) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hc.le)
    have h3 : r ^ 2 * ‖x₀‖ ≤ 3 * c * r := h2.trans (by nlinarith)
    have h4 : r * ‖x₀‖ ≤ 3 * c := by nlinarith
    have h5 : r ≤ 3 * c / ‖x₀‖ := (le_div_iff₀ hxpos).mpr h4
    linarith
  exact ⟨F, x₀, hx₀, hF_smooth, hjac, hflow_mod, hflow_eq, h1_mod, h1_not_log⟩

/-- **Non-logarithmic polynomial-Jacobian counterexample**: over any nontrivial real Banach space
`E` and `T > 0`, the smooth net `G ε t x = ε⁻¹ • x` is `C([0, T], C^∞)`-moderate (and
`C^∞([0, T] × E)`-moderate) with global polynomial Jacobian bound `‖fderiv ℝ (G ε t) x‖ ≤ ε⁻¹`,
yet its characteristic flow `ODE.nonautFlow (G ε) 0 T 0 x₀ t = Real.exp (t * ε⁻¹) • x₀` fails both
`IsModerateTimeNet T` and `IsModerateTimeSmoothNet T`. -/
theorem exists_nonLogLipschitz_flow_not_moderate {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {T : ℝ} (hT : 0 < T) :
    ∃ G : ℝ → ℝ → E → E, ∃ x₀ : E, x₀ ≠ 0 ∧
      IsModerateTimeSmoothNet T G ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
        ODE.nonautFlow (G ε) 0 T 0 x t = Real.exp (t * ε⁻¹) • x) ∧
      ¬ IsModerateTimeNet T (fun ε t ↦ ODE.nonautFlow (G ε) 0 T 0 x₀ t) ∧
      ¬ IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (G ε) 0 T 0 x t) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  let G : ℝ → ℝ → E → E := fun ε _ x ↦ ε⁻¹ • x
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hG_smooth : IsModerateTimeSmoothNet T G := by
    refine ⟨fun ε _ ↦ ⟨fun _ _ ↦ contDiff_id.const_smul ε⁻¹, fun k ↦ ?_⟩, fun K hK k ↦ ?_⟩
    · have hconst : (fun p : ℝ × E ↦ iteratedFDeriv ℝ k (G ε p.1) p.2) =
          fun p : ℝ × E ↦ iteratedFDeriv ℝ k (fun x : E ↦ ε⁻¹ • x) p.2 := rfl
      rw [hconst]
      exact (((contDiff_id (𝕜 := ℝ) (E := E) (n := ω)).const_smul ε⁻¹).continuous_iteratedFDeriv
        (m := k) le_top).comp continuous_snd |>.continuousOn
    · rcases k with _ | k
      · obtain ⟨R_K, hR_K⟩ := hK.isBounded.exists_norm_le
        refine ⟨1, max R_K 0 + 1, by positivity, fun ε hε _ _ x hx ↦ ?_⟩
        rw [norm_iteratedFDeriv_zero, zpow_neg, zpow_natCast, pow_one]
        change ‖ε⁻¹ • x‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le), mul_comm]
        exact mul_le_mul ((hR_K x hx).trans (le_max_left _ _ |>.trans (le_add_of_nonneg_right
          zero_le_one))) le_rfl (inv_nonneg.mpr hε.1.le) (by positivity)
      · rcases k with _ | k
        · refine ⟨1, 1, one_pos, fun ε hε t _ x _ ↦ ?_⟩
          have hf1 : fderiv ℝ (G ε t) x = ε⁻¹ • ContinuousLinearMap.id ℝ E :=
            ((hasFDerivAt_id x).const_smul ε⁻¹).fderiv
          rw [norm_iteratedFDeriv_one, zpow_neg, zpow_natCast, pow_one, one_mul, hf1]
          refine (norm_smul_le _ _).trans ?_
          rw [Real.norm_of_nonneg (inv_nonneg.mpr hε.1.le)]
          exact mul_le_of_le_one_right (inv_nonneg.mpr hε.1.le) ContinuousLinearMap.norm_id_le
        · refine ⟨0, 1, one_pos, fun ε _ t _ x _ ↦ ?_⟩
          have hf2 : iteratedFDeriv ℝ (k + 2) (G ε t) x = 0 := by
            rw [← (continuousMultilinearCurryRightEquiv' ℝ (k + 1) E E).map_eq_zero_iff,
              iteratedFDeriv_succ_eq_comp_right]
            simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
            have hfd : fderiv ℝ (G ε t) = fun _ ↦ ε⁻¹ • ContinuousLinearMap.id ℝ E := by
              ext1 y; exact ((hasFDerivAt_id y).const_smul ε⁻¹).fderiv
            rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
          rw [hf2, norm_zero]; simp
  have hflow_eq : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ x : E,
      ODE.nonautFlow (G ε) 0 T 0 x t = Real.exp (t * ε⁻¹) • x := by
    intro ε hε t ht x
    have hcont : ContinuousOn (uncurry (G ε)) (Icc 0 T ×ˢ univ) :=
      continuousOn_uncurry_of_iter0' ((hG_smooth.1 ε hε).2 0)
    have hlip : ∀ τ ∈ Icc 0 T, ∀ u v : E, ‖G ε τ u - G ε τ v‖ ≤ ε⁻¹ * ‖u - v‖ :=
      fun _ _ u v ↦ by simp only [G, ← smul_sub, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hε.1.le)]; exact le_rfl
    refine (ODE.eq_nonautFlow_of_hasDerivAt ht₀ hcont hlip
      (γ := fun s ↦ Real.exp (s * ε⁻¹) • x)
      (Continuous.continuousOn (by fun_prop)) (by simp) (fun s _ ↦ ?_) ht).symm
    have hder : HasDerivAt (fun s ↦ Real.exp (s * ε⁻¹)) (Real.exp (s * ε⁻¹) * ε⁻¹) s := by
      simpa using ((hasDerivAt_id s).mul_const ε⁻¹).exp
    convert hder.smul_const x using 1
    simp [G, smul_smul, mul_comm]
  have hnot_time : ¬ IsModerateTimeNet T (fun ε t ↦ ODE.nonautFlow (G ε) 0 T 0 x₀ t) := by
    intro hmod
    have hTmod : IsModerateNet (fun ε ↦ ODE.nonautFlow (G ε) 0 T 0 x₀ T) :=
      hmod.eval_time ⟨hT.le, le_rfl⟩
    apply not_isModerateNet_exp_inv' hT hx₀
    refine hTmod.mono_norm fun ε hε ↦ ?_
    rw [hflow_eq ε hε T ⟨hT.le, le_rfl⟩ x₀]
  have hnot_smooth :
      ¬ IsModerateTimeSmoothNet T (fun ε t x ↦ ODE.nonautFlow (G ε) 0 T 0 x t) := by
    intro hmod
    have hTmod : IsModerateNet (fun ε ↦ ODE.nonautFlow (G ε) 0 T 0 x₀ T) := by
      obtain ⟨N, c, hc, hbd⟩ := hmod.2 {x₀} isCompact_singleton 0
      exact ⟨N, c, hc, fun ε hε ↦ by
        simpa [norm_iteratedFDeriv_zero] using hbd ε hε T ⟨hT.le, le_rfl⟩ x₀ (mem_singleton x₀)⟩
    apply not_isModerateNet_exp_inv' hT hx₀
    refine hTmod.mono_norm fun ε hε ↦ ?_
    rw [hflow_eq ε hε T ⟨hT.le, le_rfl⟩ x₀]
  exact ⟨G, x₀, hx₀, hG_smooth, hflow_eq, hnot_time, hnot_smooth⟩

end Witnesses

end VeryWeakSolution
