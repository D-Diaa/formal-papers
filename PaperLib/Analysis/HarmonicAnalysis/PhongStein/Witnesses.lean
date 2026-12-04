module

public import PaperLib.Analysis.HarmonicAnalysis.PhongStein.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Witnesses for Scale-Dependent $(1+1)$-Dimensional Phong--Stein Estimates

This module provides positive intended-domain and negative sharpness witnesses for
`MeasureTheory.phongStein_L2_bound`.

## Main declarations

* `MeasureTheory.phongStein_quadratic_phase_witness`: positive intended-domain witness for the
  bilinear phase $\mathcal{S}(x, t) = x t$ on $[0, 1]^2$.
* `MeasureTheory.not_phongStein_with_support_only_nondegeneracy`: negative/sharpness witness
  showing that even when $\mathrm{supp}\,\psi_M \subseteq [0, 3M + 1] \times [0, 1]$ lies inside a
  single product rectangle of height $\delta = 1$ with smooth $C^\infty$ data, polynomial degree
  $1$ in $t$, and uniform $t$-derivative bound $C_0 \ge 1$, assuming non-degeneracy
  $|\partial_{xt}^2 \mathcal{S}_M| = 1$ only on $\mathrm{supp}\,\psi_M$ rather than throughout the
  connected rectangle $J \times I$ yields unbounded $L^2 \to L^2$ operator norms at $\lambda = 2$.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set Filter
open scoped ContDiff ENNReal NNReal Topology Interval

namespace MeasureTheory

/-- Positive intended-domain witness for `phongStein_L2_bound`: for the bilinear phase
$\mathcal{S}(x, t) = x t$ and a smooth amplitude $\psi \in C_c^2(\mathbb{R}^2; \mathbb{C})$
supported in $[0, 1] \times [0, 1]$, all hypotheses of `phongStein_L2_bound` hold with
$J = I = [0, 1]$, $\delta = 1$, $d = 1$, $\mu = 1$, and $A = 1$, while $\mathcal{T}_2 \neq 0$. -/
theorem phongStein_quadratic_phase_witness :
    ∃ (S : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (C : ℝ),
      (∀ x t : ℝ, S x t = x * t) ∧
      0 ≤ C ∧
      ∃ (hS : ContDiff ℝ 2 (Function.uncurry S)) (hψ : ContDiff ℝ 2 (Function.uncurry ψ))
        (hsupp : tsupport (Function.uncurry ψ) ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1),
        (∀ lam > 0, ‖phongSteinOp S ψ lam hS.continuous hψ.continuous
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
            ((subset_tsupport _).trans hsupp))‖ ≤
          phongSteinConst 1 1 C * lam ^ (-(1 / 2 : ℝ))) ∧
        (phongSteinOp S ψ 2 hS.continuous hψ.continuous
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
            ((subset_tsupport _).trans hsupp)) ≠ 0) := by
  let η : ℝ → ℝ := fun s ↦ Real.smoothTransition (4 * s) * Real.smoothTransition (4 * (1 - s))
  have hη_smooth : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hη_supp : tsupport η ⊆ Set.Icc 0 1 := by
    refine closure_minimal (fun s hs ↦ ?_) isClosed_Icc
    by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hs0 | hs1
    · exact hs (by simp [η, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s ≤ 0)])
    · exact hs (by simp [η, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (1 - s) ≤ 0)])
  have hη_one : ∀ s ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), η s = 1 := fun s hs ↦ by
    simp [η, Real.smoothTransition.one_of_one_le (by linarith [hs.1] : 1 ≤ 4 * s),
      Real.smoothTransition.one_of_one_le (by linarith [hs.2] : 1 ≤ 4 * (1 - s))]
  let S : ℝ → ℝ → ℝ := fun x t ↦ x * t
  let ψ : ℝ → ℝ → ℂ := fun x t ↦ ((η x * η t : ℝ) : ℂ)
  have hS : ContDiff ℝ 2 (Function.uncurry S) :=
    (contDiff_fst.mul contDiff_snd).of_le le_top
  have hψ : ContDiff ℝ 2 (Function.uncurry ψ) :=
    ((Complex.ofRealCLM.contDiff (n := 2)).comp
      (((hη_smooth.comp contDiff_fst).mul (hη_smooth.comp contDiff_snd)).of_le (by simp)))
  have hsupp : tsupport (Function.uncurry ψ) ⊆ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
    refine closure_minimal (fun p hp ↦ ?_) (isClosed_Icc.prod isClosed_Icc)
    have hne : η p.1 * η p.2 ≠ 0 := fun h0 ↦ hp (by
      dsimp only [Function.uncurry, ψ]
      rw [h0, Complex.ofReal_zero])
    exact ⟨hη_supp (subset_tsupport _ (left_ne_zero_of_mul hne)),
      hη_supp (subset_tsupport _ (right_ne_zero_of_mul hne))⟩
  have hbnd : ∀ N : ℕ, N ≤ 2 → ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, ‖iteratedDeriv N η s‖ ≤ M := by
    intro N _
    have htsupp_N : tsupport (iteratedDeriv N η) ⊆ Set.Icc 0 1 := by
      refine closure_minimal (fun s hs ↦ ?_) isClosed_Icc
      by_contra hnot
      have hev : η =ᶠ[𝓝 s] 0 :=
        Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hnot) fun u hu ↦
          (notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hu (hη_supp hm))).eq_of_nhds
      have h0 : iteratedDeriv N η s = 0 := by
        rw [hev.iteratedDeriv_eq N]
        simp
      exact hs h0
    have hcpt : HasCompactSupport (iteratedDeriv N η) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans htsupp_N)
    obtain ⟨M, hM⟩ :=
      (hη_smooth.continuous_iteratedDeriv N (mod_cast le_top)).bounded_above_of_compact_support hcpt
    exact ⟨max M 0, le_max_right _ _, fun s ↦ (hM s).trans (le_max_left _ _)⟩
  obtain ⟨M0, hM0_nn, hM0⟩ := hbnd 0 (by norm_num)
  obtain ⟨M1, hM1_nn, hM1⟩ := hbnd 1 (by norm_num)
  obtain ⟨M2, hM2_nn, hM2⟩ := hbnd 2 (by norm_num)
  let C : ℝ := M0 * max (max M0 M1) M2
  refine ⟨S, ψ, C, fun _ _ ↦ rfl, by positivity, hS, hψ, hsupp, fun lam hlam ↦ ?_, ?_⟩
  · have hderiv : ∀ (x t : ℝ) (N : ℕ), N ≤ 2 →
        ‖iteratedDeriv N (fun s ↦ ψ x s) t‖ ≤ C * (1 : ℝ)⁻¹ ^ N := by
      intro x t N hN
      have hid_all : ∀ (m : ℕ) (s : ℝ), iteratedDeriv m (fun u ↦ ψ x u) s =
          (η x : ℂ) * ((iteratedDeriv m η s : ℝ) : ℂ) := by
        intro m
        induction m with
        | zero => intro s; simp [ψ]
        | succ m ih =>
          intro s
          rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
          have hd : DifferentiableAt ℝ (iteratedDeriv m η) s :=
            ((hη_smooth.of_le (by simp)).differentiable_iteratedDeriv m
              (Nat.cast_lt.mpr (Nat.lt_succ_self m))).differentiableAt
          rw [deriv_const_mul _ hd.hasDerivAt.ofReal_comp.differentiableAt,
            hd.hasDerivAt.ofReal_comp.deriv]
      have hid := hid_all N t
      rw [hid, norm_mul, Complex.norm_real, Complex.norm_real]
      have hx0 : ‖η x‖ ≤ M0 := by simpa using hM0 x
      simp only [inv_one, one_pow, mul_one]
      rcases Nat.le_succ_iff.mp hN with hN1 | rfl
      · rcases Nat.le_succ_iff.mp hN1 with hN0 | rfl
        · obtain rfl := Nat.le_zero.mp hN0
          exact mul_le_mul hx0 (hM0 t) (norm_nonneg _) hM0_nn |>.trans
            (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) (le_max_left _ _)) hM0_nn)
        · exact mul_le_mul hx0 (hM1 t) (norm_nonneg _) hM0_nn |>.trans
            (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (le_max_left _ _)) hM0_nn)
      · exact mul_le_mul hx0 (hM2 t) (norm_nonneg _) hM0_nn |>.trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hM0_nn)
    have hpoly : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ P : ℝ[X], P.natDegree ≤ 1 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, S x t = P.eval t := fun x _ ↦
      ⟨Polynomial.C x * Polynomial.X,
        (Polynomial.natDegree_mul_le.trans
          (add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le)).trans_eq
          (by norm_num),
        fun t _ ↦ by simp [S]⟩
    have hmix : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 : ℝ) ≤ ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ∧
        ‖deriv (fun z ↦ deriv (fun s ↦ S z s) t) x‖ ≤ 1 * 1 := by
      intro x _ t _
      have hd : deriv (fun z ↦ deriv (fun s ↦ S z s) t) x = 1 := by
        have h1 : (fun z : ℝ ↦ deriv (fun s ↦ S z s) t) = fun z : ℝ ↦ z := by
          ext z
          dsimp only [S]
          simp
        rw [h1]
        simp
      rw [hd, norm_one, one_mul]
      exact ⟨le_rfl, le_rfl⟩
    simpa only [mul_one] using
      phongStein_L2_bound hS hψ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) - 0 ≤ 1)
        zero_lt_one hsupp hderiv hpoly hmix hlam
  · have hsupp_cpt : HasCompactSupport (Function.uncurry ψ) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
        ((subset_tsupport _).trans hsupp)
    intro h0
    let g_fn : ℝ → ℂ := fun t ↦ (η t : ℂ)
    have hg_mem : MemLp g_fn 2 volume :=
      (Complex.continuous_ofReal.comp hη_smooth.continuous).memLp_of_hasCompactSupport
        ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
          ((subset_tsupport _).trans hη_supp)).comp_left Complex.ofReal_zero)
    let g : Lp ℂ 2 volume := hg_mem.toLp g_fn
    have hTg : phongSteinOp S ψ 2 hS.continuous hψ.continuous hsupp_cpt g = 0 := by
      rw [h0, zero_apply]
    have hae : (fun x : ℝ ↦ oscillatoryIntegral1D S ψ 2 g x) =ᵐ[volume] 0 :=
      (coeFn_phongSteinOp S ψ 2 hS.continuous hψ.continuous hsupp_cpt g).symm.trans
        (by rw [hTg]; exact Lp.coeFn_zero _ _ _)
    have hcont_op : Continuous (fun x : ℝ ↦ oscillatoryIntegral1D S ψ 2 g x) := by
      have h_eq : (fun x : ℝ ↦ oscillatoryIntegral1D S ψ 2 g x) =
          fun x : ℝ ↦ ∫ t : ℝ,
            Complex.exp (((2 * S x t : ℝ) : ℂ) * Complex.I) * ψ x t * g_fn t := by
        ext x
        rw [oscillatoryIntegral1D_def]
        refine integral_congr_ae ((MemLp.coeFn_toLp hg_mem).mono fun t ht ↦ ?_)
        dsimp only [g]
        rw [ht]
      rw [h_eq]
      refine continuousOn_univ.mp <|
        continuousOn_integral_of_compact_support (isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
      · exact (((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul hS.continuous)).mul
            continuous_const)).mul hψ.continuous).mul
          ((Complex.continuous_ofReal.comp hη_smooth.continuous).comp continuous_snd)).continuousOn
      · intro x t _ hnot
        have h0' : η t = 0 := (notMem_tsupport_iff_eventuallyEq.mp
          (fun hm ↦ hnot (hη_supp hm))).eq_of_nhds
        simp [g_fn, h0']
    have hval0 : oscillatoryIntegral1D S ψ 2 g (1 / 4 : ℝ) = 0 :=
      congrFun ((hcont_op.ae_eq_iff_eq volume continuous_zero).mp hae) (1 / 4 : ℝ)
    have h_eq2 : oscillatoryIntegral1D S ψ 2 g (1 / 4 : ℝ) =
        ∫ t : ℝ, Complex.exp (((2 * ((1 / 4 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
          ψ (1 / 4 : ℝ) t * g_fn t := by
      rw [oscillatoryIntegral1D_def]
      refine integral_congr_ae ((MemLp.coeFn_toLp hg_mem).mono fun t ht ↦ ?_)
      dsimp only [g, S]
      rw [ht]
    rw [h_eq2] at hval0
    have hre0 : (∫ t : ℝ, (Complex.exp (((2 * ((1 / 4 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
        ψ (1 / 4 : ℝ) t * g_fn t).re) = 0 := by
      have hint : Integrable (fun t : ℝ ↦
          Complex.exp (((2 * ((1 / 4 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
            ψ (1 / 4 : ℝ) t * g_fn t) := by
        refine Continuous.integrable_of_hasCompactSupport ?_ ?_
        · exact ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul hS.continuous)).mul
              continuous_const)).mul hψ.continuous).comp
            (continuous_const.prodMk continuous_id) |>.mul
            (Complex.continuous_ofReal.comp hη_smooth.continuous)
        · exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            ((subset_tsupport _).trans hη_supp)).comp_left Complex.ofReal_zero |>.mul_left
      have hcomm := Complex.reCLM.integral_comp_comm hint
      dsimp only [Complex.reCLM_apply] at hcomm
      rw [hcomm, hval0, Complex.zero_re]
    have hnonneg : ∀ t : ℝ, 0 ≤ (Complex.exp (((2 * ((1 / 4 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
        ψ (1 / 4 : ℝ) t * g_fn t).re := by
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
      · have hθ : |2 * ((1 / 4 : ℝ) * t)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hθ_b := abs_le.mp hθ
        have hcos : 0 ≤ Real.cos (2 * ((1 / 4 : ℝ) * t)) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi, hθ_b.1],
            by linarith [Real.two_le_pi, hθ_b.2]⟩
        have hη1 : 0 ≤ η (1 / 4 : ℝ) :=
          mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
        have hη2 : 0 ≤ η t :=
          mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
        have hre_eq : (Complex.exp (((2 * ((1 / 4 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
            ψ (1 / 4 : ℝ) t * g_fn t).re =
            Real.cos (2 * ((1 / 4 : ℝ) * t)) * (η (1 / 4 : ℝ) * η t * η t) := by
          simp only [ψ, g_fn, Complex.exp_ofReal_mul_I]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          ring
        rw [hre_eq]
        exact mul_nonneg hcos (mul_nonneg (mul_nonneg hη1 hη2) hη2)
      · have h0' : η t = 0 := (notMem_tsupport_iff_eventuallyEq.mp
          (fun hm ↦ ht (hη_supp hm))).eq_of_nhds
        simp [g_fn, h0']
    have hcont_re : Continuous (fun t : ℝ ↦
        (Complex.exp (((2 * ((1 / 4 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
          ψ (1 / 4 : ℝ) t * g_fn t).re) := by
      refine Complex.continuous_re.comp ?_
      exact (((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul hS.continuous)).mul
          continuous_const)).mul hψ.continuous).comp
        (continuous_const.prodMk continuous_id)).mul
        (Complex.continuous_ofReal.comp hη_smooth.continuous)
    have hint_re : Integrable (fun t : ℝ ↦
        (Complex.exp (((2 * ((1 / 4 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
          ψ (1 / 4 : ℝ) t * g_fn t).re) := by
      refine hcont_re.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
      by_contra hnot
      have h0' : η t = 0 := (notMem_tsupport_iff_eventuallyEq.mp
        (fun hm ↦ hnot (hη_supp hm))).eq_of_nhds
      exact ht (by simp [g_fn, h0'])
    have hat := (integral_eq_zero_iff_of_nonneg hnonneg hint_re).mp hre0
    have h12 : (Complex.exp (((2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
        ψ (1 / 4 : ℝ) (1 / 2 : ℝ) * g_fn (1 / 2 : ℝ)).re = 0 :=
      congrFun ((hcont_re.ae_eq_iff_eq volume continuous_zero).mp hat) (1 / 2 : ℝ)
    have hre_val : (Complex.exp (((2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) *
        ψ (1 / 4 : ℝ) (1 / 2 : ℝ) * g_fn (1 / 2 : ℝ)).re = Real.cos (1 / 4 : ℝ) := by
      have h1 : η (1 / 4 : ℝ) = 1 := hη_one (1 / 4 : ℝ) (by norm_num)
      have h2 : η (1 / 2 : ℝ) = 1 := hη_one (1 / 2 : ℝ) (by norm_num)
      simp only [ψ, g_fn, h1, h2, mul_one, Complex.ofReal_one]
      rw [show (2 * ((1 / 4 : ℝ) * (1 / 2 : ℝ)) : ℝ) = 1 / 4 by norm_num,
        Complex.exp_ofReal_mul_I]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    rw [hre_val] at h12
    have hcos_pos : 0 < Real.cos (1 / 4 : ℝ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    linarith

/-- Negative/sharpness witness for `phongStein_L2_bound`: if non-degeneracy
$|\partial_{xt}^2 \mathcal{S}| = 1$ is required only on $\mathrm{supp}\,\psi$ rather than throughout
the connected rectangle $J \times I$, then even for smooth phases $\mathcal{S}_M \in
C^\infty(\mathbb{R}^2; \mathbb{R})$ of polynomial degree at most $1$ in $t$ and compactly supported
smooth amplitudes $\psi_M \in C_c^\infty(\mathbb{R}^2; \mathbb{C})$ supported in the single product
rectangle $[0, 3M + 1] \times [0, 1]$ (with $\delta = 1$, $d = 1$, $\mu = 1$, $A = 1$, and uniform
amplitude constant $C_0 \ge 1$), the operator norm at $\lambda = 2$ satisfies
$\|\mathcal{T}_{2, M}\|_{L^2 \to L^2}^2 \ge M / 64$ for every $M \in \mathbb{N}$. -/
theorem not_phongStein_with_support_only_nondegeneracy :
    ∃ (C₀ : ℝ), 1 ≤ C₀ ∧
      ∃ (S : ℕ → ℝ → ℝ → ℝ) (ψ : ℕ → ℝ → ℝ → ℂ),
        (∀ M : ℕ, ∃ (hS : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (S M)))
          (hψ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (ψ M)))
          (hsupp : HasCompactSupport (Function.uncurry (ψ M))),
          tsupport (Function.uncurry (ψ M)) ⊆
            Set.Icc 0 (3 * (M : ℝ) + 1) ×ˢ Set.Icc 0 1 ∧
          (∀ x : ℝ, tsupport (fun t ↦ ψ M x t) ⊆ Set.Icc 0 1) ∧
          (∀ (x t : ℝ) (N : ℕ), N ≤ 2 →
            ‖iteratedDeriv N (fun s ↦ ψ M x s) t‖ ≤ C₀ * (1 : ℝ)⁻¹ ^ N) ∧
          (∀ x : ℝ, ∃ P : ℝ[X], P.natDegree ≤ 1 ∧ ∀ t : ℝ, S M x t = P.eval t) ∧
          (∀ p ∈ tsupport (Function.uncurry (ψ M)),
            (1 : ℝ) ≤ ‖deriv (fun z ↦ deriv (fun s ↦ S M z s) p.2) p.1‖ ∧
            ‖deriv (fun z ↦ deriv (fun s ↦ S M z s) p.2) p.1‖ ≤ 1 * 1) ∧
          (M : ℝ) / 64 ≤
            ‖phongSteinOp (S M) (ψ M) 2 hS.continuous hψ.continuous hsupp‖ ^ 2) := by
  let χ : ℝ → ℝ := fun u ↦ Real.smoothTransition (2 * (u + 1)) * Real.smoothTransition (2 * (1 - u))
  let χt : ℝ → ℝ := fun u ↦
    Real.smoothTransition (4 * (u + 7 / 4)) * Real.smoothTransition (4 * (7 / 4 - u))
  let η : ℝ → ℝ := fun t ↦ Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))
  have hχ_sm : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hχt_sm : ContDiff ℝ ∞ χt :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hη_sm : ContDiff ℝ ∞ η :=
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hχ_supp : ∀ u : ℝ, u ∉ Set.Ioo (-1 : ℝ) 1 → χ u = 0 := fun u hu ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
    rcases hu with hu | hu
    · simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (u + 1) ≤ 0)]
    · simp [χ, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (1 - u) ≤ 0)]
  have hχ_one : ∀ u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), χ u = 1 := fun u hu ↦ by
    simp [χ, Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 * (u + 1)),
      Real.smoothTransition.one_of_one_le (by linarith [hu.2] : 1 ≤ 2 * (1 - u))]
  have hχ_nonneg : ∀ u : ℝ, 0 ≤ χ u := fun u ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχ_le_one : ∀ u : ℝ, χ u ≤ 1 := fun u ↦
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans (by norm_num)
  have hχt_supp : ∀ u : ℝ, u ∉ Set.Ioo (-7 / 4 : ℝ) (7 / 4) → χt u = 0 := fun u hu ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hu
    rcases hu with hu | hu
    · simp [χt, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (u + 7 / 4) ≤ 0)]
    · simp [χt, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (7 / 4 - u) ≤ 0)]
  have hχt_one : ∀ u ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), χt u = 1 := fun u hu ↦ by
    simp [χt, Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 4 * (u + 7 / 4)),
      Real.smoothTransition.one_of_one_le (by linarith [hu.2] : 1 ≤ 4 * (7 / 4 - u))]
  have hη_supp : ∀ t : ℝ, t ∉ Set.Ioo (0 : ℝ) 1 → η t = 0 := fun t ht ↦ by
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · simp [η, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t ≤ 0)]
    · simp [η, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * (1 - t) ≤ 0)]
  have hη_one : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), η t = 1 := fun t ht ↦ by
    simp [η, Real.smoothTransition.one_of_one_le (by linarith [ht.1] : 1 ≤ 4 * t),
      Real.smoothTransition.one_of_one_le (by linarith [ht.2] : 1 ≤ 4 * (1 - t))]
  have hη_nonneg : ∀ t : ℝ, 0 ≤ η t := fun t ↦
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hη_le_one : ∀ t : ℝ, η t ≤ 1 := fun t ↦
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans (by norm_num)
  have hη_tsupp : tsupport η ⊆ Set.Icc 0 1 := by
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    by_contra hnot
    exact ht (hη_supp t fun h ↦ hnot (Set.Ioo_subset_Icc_self h))
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport η).trans hη_tsupp)
  have hbnd_η : ∀ N : ℕ, N ≤ 2 → ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖iteratedDeriv N η t‖ ≤ M := by
    intro N _
    have htsupp_N : tsupport (iteratedDeriv N η) ⊆ Set.Icc 0 1 := by
      refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
      by_contra hnot
      have hev : η =ᶠ[𝓝 t] 0 :=
        Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hnot) fun s hs ↦
          (notMem_tsupport_iff_eventuallyEq.mp (fun hm ↦ hs (hη_tsupp hm))).eq_of_nhds
      have h0 : iteratedDeriv N η t = 0 := by
        rw [hev.iteratedDeriv_eq N]
        simp
      exact ht h0
    have hcpt : HasCompactSupport (iteratedDeriv N η) :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport _).trans htsupp_N)
    obtain ⟨M, hM⟩ :=
      (hη_sm.continuous_iteratedDeriv N (mod_cast le_top)).bounded_above_of_compact_support hcpt
    exact ⟨max M 0, le_max_right _ _, fun t ↦ (hM t).trans (le_max_left _ _)⟩
  obtain ⟨M0, hM0_nn, hM0⟩ := hbnd_η 0 (by norm_num)
  obtain ⟨M1, hM1_nn, hM1⟩ := hbnd_η 1 (by norm_num)
  obtain ⟨M2, hM2_nn, hM2⟩ := hbnd_η 2 (by norm_num)
  let C₀ : ℝ := max (max (max M0 M1) M2) 1
  have hC₀_ge : 1 ≤ C₀ := le_max_right _ _
  let ψ : ℕ → ℝ → ℝ → ℂ := fun M x t ↦
    (((∑ j ∈ Finset.range M, χ (x - 3 * ((j + 1 : ℕ) : ℝ))) * η t : ℝ) : ℂ)
  let S : ℕ → ℝ → ℝ → ℝ := fun M x t ↦
    (∑ j ∈ Finset.range M, (x - 3 * ((j + 1 : ℕ) : ℝ)) * χt (x - 3 * ((j + 1 : ℕ) : ℝ))) * t
  refine ⟨C₀, hC₀_ge, S, ψ, fun M ↦ ?_⟩
  have hS_sm : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (S M)) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
        ∑ j ∈ Finset.range M, (x - 3 * ((j + 1 : ℕ) : ℝ)) * χt (x - 3 * ((j + 1 : ℕ) : ℝ))) :=
      ContDiff.sum fun j _ ↦ (contDiff_id.sub contDiff_const).mul
        (hχt_sm.comp (contDiff_id.sub contDiff_const))
    exact (hf.comp contDiff_fst).mul contDiff_snd
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (ψ M)) := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦
        ∑ j ∈ Finset.range M, χ (x - 3 * ((j + 1 : ℕ) : ℝ))) :=
      ContDiff.sum fun j _ ↦ hχ_sm.comp (contDiff_id.sub contDiff_const)
    exact Complex.ofRealCLM.contDiff.comp ((hf.comp contDiff_fst).mul (hη_sm.comp contDiff_snd))
  have hψ_rect : tsupport (Function.uncurry (ψ M)) ⊆
      Set.Icc 0 (3 * (M : ℝ) + 1) ×ˢ Set.Icc 0 1 := by
    refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
    rintro ⟨x, t⟩ hne
    have hη_ne : η t ≠ 0 := fun h0 ↦ hne (by
      dsimp only [Function.uncurry, ψ]
      rw [h0, mul_zero, Complex.ofReal_zero])
    have ht_mem : t ∈ Set.Icc 0 1 := hη_tsupp (subset_tsupport _ hη_ne)
    have hsum_ne : (∑ j ∈ Finset.range M, χ (x - 3 * ((j + 1 : ℕ) : ℝ))) ≠ 0 := fun h0 ↦ hne (by
      dsimp only [Function.uncurry, ψ]
      rw [h0, zero_mul, Complex.ofReal_zero])
    obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hj_mem : x - 3 * ((j + 1 : ℕ) : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
      by_contra hnot
      exact hj_ne (hχ_supp _ hnot)
    have hj_le : ((j : ℝ) + 1) ≤ M := by
      exact_mod_cast (Finset.mem_range.mp hj)
    have hj_mem' : -1 < x - 3 * ((j : ℝ) + 1) ∧ x - 3 * ((j : ℝ) + 1) < 1 := by
      simpa using hj_mem
    refine ⟨⟨?_, ?_⟩, ht_mem⟩
    · change 0 ≤ x
      linarith [hj_mem'.1, show (0 : ℝ) ≤ j by positivity]
    · change x ≤ 3 * (M : ℝ) + 1
      linarith [hj_mem'.2, hj_le]
  have hψ_cpt : HasCompactSupport (Function.uncurry (ψ M)) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 3 * (M : ℝ) + 1) |>.prod
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      ((subset_tsupport _).trans hψ_rect)
  have hsep : ∀ j k : ℕ, j ≠ k →
      3 ≤ |(3 * ((j + 1 : ℕ) : ℝ)) - (3 * ((k + 1 : ℕ) : ℝ))| := by
    intro j k hjk
    have hne : (j : ℤ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - k| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |(3 * ((j + 1 : ℕ) : ℝ)) - (3 * ((k + 1 : ℕ) : ℝ))| = 3 * |(j : ℝ) - k| := by
      push_cast
      rw [show (3 * ((j : ℝ) + 1) - 3 * ((k : ℝ) + 1)) = 3 * ((j : ℝ) - k) by ring,
        abs_mul, abs_of_pos (by norm_num)]
    linarith
  refine ⟨hS_sm, hψ_sm, hψ_cpt, hψ_rect, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
    have hη_ne : η t ≠ 0 := fun h0 ↦ ht (by simp [ψ, h0])
    exact hη_tsupp (subset_tsupport _ hη_ne)
  · intro x t N hN
    have hdisj : ∀ j ∈ Finset.range M, ∀ k ∈ Finset.range M, j ≠ k →
        χ (x - 3 * ((j + 1 : ℕ) : ℝ)) = 0 ∨ χ (x - 3 * ((k + 1 : ℕ) : ℝ)) = 0 := by
      intro j _ k _ hjk
      by_cases hj1 : x - 3 * ((j + 1 : ℕ) : ℝ) ∈ Set.Ioo (-1 : ℝ) 1
      · refine Or.inr (hχ_supp _ fun hk1 ↦ ?_)
        have hdiff : |(3 * ((j + 1 : ℕ) : ℝ)) - (3 * ((k + 1 : ℕ) : ℝ))| < 2 := by
          rw [abs_lt]
          constructor <;> linarith [hj1.1, hj1.2, hk1.1, hk1.2]
        linarith [hsep j k hjk]
      · exact Or.inl (hχ_supp _ hj1)
    have hsum_bnd : |∑ j ∈ Finset.range M, χ (x - 3 * ((j + 1 : ℕ) : ℝ))| ≤ 1 := by
      by_cases hex : ∃ j ∈ Finset.range M, χ (x - 3 * ((j + 1 : ℕ) : ℝ)) ≠ 0
      · obtain ⟨j₀, hj₀, hj₀_ne⟩ := hex
        have hsingle : (∑ j ∈ Finset.range M, χ (x - 3 * ((j + 1 : ℕ) : ℝ))) =
            χ (x - 3 * ((j₀ + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_eq_single j₀ (fun k hk hkj ↦ ?_) (fun h ↦ (h hj₀).elim)
          rcases hdisj j₀ hj₀ k hk hkj.symm with h0 | h0
          · exact (hj₀_ne h0).elim
          · exact h0
        rw [hsingle, abs_of_nonneg (hχ_nonneg _)]
        exact hχ_le_one _
      · push Not at hex
        rw [Finset.sum_eq_zero hex, abs_zero]
        exact zero_le_one
    have hid_all : ∀ (m : ℕ) (s : ℝ), iteratedDeriv m (fun u ↦ ψ M x u) s =
        ((∑ j ∈ Finset.range M, χ (x - 3 * ((j + 1 : ℕ) : ℝ))) : ℂ) *
          ((iteratedDeriv m η s : ℝ) : ℂ) := by
      intro m
      induction m with
      | zero => intro s; simp [ψ]
      | succ m ih =>
        intro s
        rw [iteratedDeriv_succ, iteratedDeriv_succ, funext ih]
        have hd : DifferentiableAt ℝ (iteratedDeriv m η) s :=
          ((hη_sm.of_le (by simp)).differentiable_iteratedDeriv m
            (Nat.cast_lt.mpr (Nat.lt_succ_self m))).differentiableAt
        rw [deriv_const_mul _ hd.hasDerivAt.ofReal_comp.differentiableAt,
          hd.hasDerivAt.ofReal_comp.deriv]
    have hid := hid_all N t
    rw [hid, ← Complex.ofReal_sum, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    simp only [inv_one, one_pow, mul_one]
    have hM0_C : M0 ≤ C₀ :=
      ((le_max_left M0 M1).trans (le_max_left _ M2)).trans (le_max_left _ 1)
    have hM1_C : M1 ≤ C₀ :=
      ((le_max_right M0 M1).trans (le_max_left _ M2)).trans (le_max_left _ 1)
    have hM2_C : M2 ≤ C₀ :=
      (le_max_right (max M0 M1) M2).trans (le_max_left _ 1)
    rcases Nat.le_succ_iff.mp hN with hN1 | rfl
    · rcases Nat.le_succ_iff.mp hN1 with hN0 | rfl
      · obtain rfl := Nat.le_zero.mp hN0
        exact (mul_le_mul hsum_bnd (hM0 t) (norm_nonneg _) zero_le_one).trans (by linarith)
      · exact (mul_le_mul hsum_bnd (hM1 t) (norm_nonneg _) zero_le_one).trans (by linarith)
    · exact (mul_le_mul hsum_bnd (hM2 t) (norm_nonneg _) zero_le_one).trans (by linarith)
  · intro x
    refine ⟨Polynomial.C (∑ j ∈ Finset.range M,
        (x - 3 * ((j + 1 : ℕ) : ℝ)) * χt (x - 3 * ((j + 1 : ℕ) : ℝ))) * Polynomial.X,
      ?_, fun t ↦ by simp [S, ← Polynomial.coe_evalRingHom, map_sum]; simp⟩
    calc (Polynomial.C _ * Polynomial.X).natDegree
        ≤ (Polynomial.C _).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := add_le_add (Polynomial.natDegree_C _).le Polynomial.natDegree_X_le
      _ = 1 := by norm_num
  · intro ⟨x, t⟩ hp
    have hsupp_union : tsupport (Function.uncurry (ψ M)) ⊆
        ⋃ j ∈ Finset.range M, {q : ℝ × ℝ | |q.1 - 3 * ((j + 1 : ℕ) : ℝ)| ≤ 1} := by
      have hclosed : IsClosed
          (⋃ j ∈ Finset.range M, {q : ℝ × ℝ | |q.1 - 3 * ((j + 1 : ℕ) : ℝ)| ≤ 1}) :=
        isClosed_biUnion_finset fun j _ ↦
          isClosed_Iic.preimage (continuous_abs.comp (continuous_fst.sub continuous_const))
      refine closure_minimal (fun q hq ↦ ?_) hclosed
      have hsum_ne : (∑ j ∈ Finset.range M, χ (q.1 - 3 * ((j + 1 : ℕ) : ℝ))) ≠ 0 :=
        fun h0 ↦ hq (by dsimp only [Function.uncurry, ψ]; rw [h0, zero_mul, Complex.ofReal_zero])
      obtain ⟨j, hj, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hj_mem : q.1 - 3 * ((j + 1 : ℕ) : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by
        by_contra hnot
        exact hj_ne (hχ_supp _ hnot)
      exact Set.mem_biUnion hj (abs_le.mpr ⟨hj_mem.1.le, hj_mem.2.le⟩)
    obtain ⟨j, hj, hj_le⟩ := Set.mem_iUnion₂.mp (hsupp_union hp)
    have hS_ball : ∀ z ∈ Metric.ball x (1 / 8 : ℝ),
        (∑ k ∈ Finset.range M, (z - 3 * ((k + 1 : ℕ) : ℝ)) * χt (z - 3 * ((k + 1 : ℕ) : ℝ))) =
        z - 3 * ((j + 1 : ℕ) : ℝ) := by
      intro z hz
      have hzx : |z - x| < 1 / 8 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hz
      have hzj : |z - 3 * ((j + 1 : ℕ) : ℝ)| < 9 / 8 := by
        calc |z - 3 * ((j + 1 : ℕ) : ℝ)|
            = |(z - x) + (x - 3 * ((j + 1 : ℕ) : ℝ))| := by ring_nf
          _ ≤ |z - x| + |x - 3 * ((j + 1 : ℕ) : ℝ)| := abs_add_le _ _
          _ < 1 / 8 + 1 := add_lt_add_of_lt_of_le hzx hj_le
          _ = 9 / 8 := by norm_num
      have hzj_mem : z - 3 * ((j + 1 : ℕ) : ℝ) ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
        rw [abs_lt] at hzj
        exact ⟨by linarith, by linarith⟩
      have hsingle : (∑ k ∈ Finset.range M,
          (z - 3 * ((k + 1 : ℕ) : ℝ)) * χt (z - 3 * ((k + 1 : ℕ) : ℝ))) =
          (z - 3 * ((j + 1 : ℕ) : ℝ)) * χt (z - 3 * ((j + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ (h hj).elim)
        have h3 := hsep j k hkj.symm
        have hzk_gt : 7 / 4 < |z - 3 * ((k + 1 : ℕ) : ℝ)| := by
          have htri : |(3 * ((j + 1 : ℕ) : ℝ)) - (3 * ((k + 1 : ℕ) : ℝ))| ≤
              |z - 3 * ((j + 1 : ℕ) : ℝ)| + |z - 3 * ((k + 1 : ℕ) : ℝ)| := by
            rw [show (3 * ((j + 1 : ℕ) : ℝ)) - (3 * ((k + 1 : ℕ) : ℝ)) =
              (z - 3 * ((k + 1 : ℕ) : ℝ)) - (z - 3 * ((j + 1 : ℕ) : ℝ)) by ring]
            exact (abs_sub _ _).trans_eq (add_comm _ _)
          linarith
        have hzk_not : z - 3 * ((k + 1 : ℕ) : ℝ) ∉ Set.Ioo (-7 / 4 : ℝ) (7 / 4) := by
          intro hmem
          have hmem' := Set.mem_Ioo.mp hmem
          have habs : |z - 3 * ((k + 1 : ℕ) : ℝ)| < 7 / 4 :=
            abs_lt.mpr ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩
          linarith
        rw [hχt_supp _ hzk_not, mul_zero]
      rw [hsingle, hχt_one _ hzj_mem, mul_one]
    have hev_deriv : (fun z : ℝ ↦ deriv (fun s ↦ S M z s) t) =ᶠ[𝓝 x]
        fun z : ℝ ↦ z - 3 * ((j + 1 : ℕ) : ℝ) := by
      refine eventually_of_mem (Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 8))
        fun z hz ↦ ?_
      dsimp only
      have hfn : (fun s ↦ S M z s) = fun s ↦ (z - 3 * ((j + 1 : ℕ) : ℝ)) * s := by
        ext s
        simp only [S, hS_ball z hz]
      rw [hfn]
      simp
    have hd_eq : deriv (fun z : ℝ ↦ deriv (fun s ↦ S M z s) t) x = 1 := by
      rw [hev_deriv.deriv_eq]
      simp
    rw [hd_eq, norm_one, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · simp only [CharP.cast_eq_zero, zero_div]
      exact sq_nonneg _
    · set T := phongSteinOp (S M) (ψ M) 2 hS_sm.continuous hψ_sm.continuous hψ_cpt
      let g_fn : ℝ → ℂ := fun t ↦ (η t : ℂ)
      have hg_mem : MemLp g_fn 2 volume :=
        (Complex.continuous_ofReal.comp hη_sm.continuous).memLp_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact isCompact_Icc
            ((subset_tsupport _).trans hη_tsupp)).comp_left Complex.ofReal_zero)
      let g : Lp ℂ 2 volume := hg_mem.toLp g_fn
      have hg_norm_le : ‖g‖ ≤ 1 := by
        rw [Lp.norm_def]
        have he1 : eLpNorm g 2 volume = eLpNorm g_fn 2 volume :=
          eLpNorm_congr_ae (MemLp.coeFn_toLp hg_mem)
        have he2 : eLpNorm g_fn 2 volume ≤
            eLpNorm ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 2 volume := by
          refine eLpNorm_mono hg_mem.aestronglyMeasurable fun t ↦ ?_
          rw [Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hη_nonneg t)]
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem ht, abs_one]
            exact hη_le_one t
          · rw [Set.indicator_of_notMem ht, abs_zero]
            have h0 : η t = 0 := (notMem_tsupport_iff_eventuallyEq.mp
              (fun hm ↦ ht (hη_tsupp hm))).eq_of_nhds
            exact h0.le
        have he3 : eLpNorm ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))) 2 volume ≤ 1 := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (aestronglyMeasurable_const.indicator measurableSet_Icc)]
          have hint_ind :
              ∫⁻ t : ℝ, ‖(Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t‖ₑ ^
                (2 : ℝ≥0∞).toReal ∂volume = 1 := by
            have heq :
                (fun t : ℝ ↦ ‖(Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t‖ₑ ^
                  (2 : ℝ≥0∞).toReal) =
                  (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
              ext t
              by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
            rw [heq, lintegral_indicator measurableSet_Icc]
            simp [Real.volume_Icc]
          rw [hint_ind, ENNReal.one_rpow]
        have hle_enn : eLpNorm g 2 volume ≤ 1 := he1 ▸ (he2.trans he3)
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_enn
      have hTg_op : ‖T g‖ ^ 2 ≤ ‖T‖ ^ 2 := by
        have h1 : ‖T g‖ ≤ ‖T‖ := (T.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg T)
          hg_norm_le)
        exact sq_le_sq' (by linarith [norm_nonneg (T g), norm_nonneg T]) h1
      have hTg_sq : ‖T g‖ ^ 2 =
          ∫ x : ℝ, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume := by
        have h1 : (‖T g‖ ^ 2 : ℂ) = inner (𝕜 := ℂ) (T g) (T g) :=
          (inner_self_eq_norm_sq_to_K (T g)).symm
        rw [L2.inner_def] at h1
        have h2 : (fun x : ℝ ↦ inner (𝕜 := ℂ) ((T g : ℝ → ℂ) x) ((T g : ℝ → ℂ) x)) =ᵐ[volume]
            fun x : ℝ ↦ ((‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [coeFn_phongSteinOp (S M) (ψ M) 2 hS_sm.continuous hψ_sm.continuous
            hψ_cpt g] with x hx
          rw [hx, inner_self_eq_norm_sq_to_K]
          push_cast
          rfl
        have h3 : (∫ a : ℝ, ((‖oscillatoryIntegral1D (S M) (ψ M) 2 g a‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ a : ℝ, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g a‖ ^ 2 : ℝ) : ℂ) :=
          integral_ofReal
        rw [integral_congr_ae h2, h3, ← Complex.ofReal_pow] at h1
        exact Complex.ofReal_injective h1
      have hint_sq : Integrable
          (fun x : ℝ ↦ ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2) volume := by
        have hmem_T : MemLp (fun x : ℝ ↦ ‖(T g : ℝ → ℂ) x‖) 2 volume := (Lp.memLp (T g)).norm
        have hint_T : Integrable (fun x : ℝ ↦ ‖(T g : ℝ → ℂ) x‖ ^ 2) volume := by
          simpa using hmem_T.integrable_sq
        refine hint_T.congr ?_
        filter_upwards [coeFn_phongSteinOp (S M) (ψ M) 2 hS_sm.continuous hψ_sm.continuous
          hψ_cpt g] with x hx
        rw [hx]
      let I : ℕ → Set ℝ := fun j ↦
        Set.Icc (3 * ((j + 1 : ℕ) : ℝ) - 1 / 4) (3 * ((j + 1 : ℕ) : ℝ) + 1 / 4)
      have hI_lower : ∀ j ∈ Finset.range M, ∀ x ∈ I j,
          (1 / 16 : ℝ) ≤ ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 := by
        intro j hj x hx
        set cj : ℝ := 3 * ((j + 1 : ℕ) : ℝ)
        have hxc : |x - cj| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hψ_eq : ∀ t : ℝ, ψ M x t = (η t : ℂ) := fun t ↦ by
          have hsum_x : (∑ k ∈ Finset.range M, χ (x - 3 * ((k + 1 : ℕ) : ℝ))) = 1 := by
            have hsingle : (∑ k ∈ Finset.range M, χ (x - 3 * ((k + 1 : ℕ) : ℝ))) =
                χ (x - cj) := by
              refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ (h hj).elim)
              have h3 := hsep j k hkj.symm
              have hxk : 1 < |x - 3 * ((k + 1 : ℕ) : ℝ)| := by
                have htri : |cj - 3 * ((k + 1 : ℕ) : ℝ)| ≤
                    |x - cj| + |x - 3 * ((k + 1 : ℕ) : ℝ)| := by
                  rw [show cj - 3 * ((k + 1 : ℕ) : ℝ) =
                    (x - 3 * ((k + 1 : ℕ) : ℝ)) - (x - cj) by ring]
                  exact (abs_sub _ _).trans_eq (add_comm _ _)
                linarith
              refine hχ_supp _ fun hmem ↦ ?_
              have hmem' := Set.mem_Ioo.mp hmem
              have habs_lt : |x - 3 * ((k + 1 : ℕ) : ℝ)| < 1 := abs_lt.mpr ⟨hmem'.1, hmem'.2⟩
              linarith
            rw [hsingle]
            exact hχ_one _ ⟨by linarith [(abs_le.mp hxc).1], by linarith [(abs_le.mp hxc).2]⟩
          dsimp only [ψ]
          rw [hsum_x, one_mul]
        have hS_eq : ∀ t : ℝ, S M x t = (x - cj) * t := fun t ↦ by
          have hsum_x : (∑ k ∈ Finset.range M,
              (x - 3 * ((k + 1 : ℕ) : ℝ)) * χt (x - 3 * ((k + 1 : ℕ) : ℝ))) = x - cj := by
            have hsingle : (∑ k ∈ Finset.range M,
                (x - 3 * ((k + 1 : ℕ) : ℝ)) * χt (x - 3 * ((k + 1 : ℕ) : ℝ))) =
                (x - cj) * χt (x - cj) := by
              refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ (h hj).elim)
              have h3 := hsep j k hkj.symm
              have hxk : 7 / 4 < |x - 3 * ((k + 1 : ℕ) : ℝ)| := by
                have htri : |cj - 3 * ((k + 1 : ℕ) : ℝ)| ≤
                    |x - cj| + |x - 3 * ((k + 1 : ℕ) : ℝ)| := by
                  rw [show cj - 3 * ((k + 1 : ℕ) : ℝ) =
                    (x - 3 * ((k + 1 : ℕ) : ℝ)) - (x - cj) by ring]
                  exact (abs_sub _ _).trans_eq (add_comm _ _)
                linarith
              have hnot_mem : x - 3 * ((k + 1 : ℕ) : ℝ) ∉ Set.Ioo (-7 / 4 : ℝ) (7 / 4) := by
                intro hmem
                have hmem' := Set.mem_Ioo.mp hmem
                have habs_lt : |x - 3 * ((k + 1 : ℕ) : ℝ)| < 7 / 4 :=
                  abs_lt.mpr ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩
                linarith
              rw [hχt_supp _ hnot_mem, mul_zero]
            rw [hsingle]
            have hxc_mem : x - cj ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) :=
              ⟨by linarith [(abs_le.mp hxc).1], by linarith [(abs_le.mp hxc).2]⟩
            rw [hχt_one _ hxc_mem, mul_one]
          dsimp only [S]
          rw [hsum_x]
        have hop_eq : oscillatoryIntegral1D (S M) (ψ M) 2 g x =
            ∫ t : ℝ, Complex.exp (((2 * ((x - cj) * t) : ℝ) : ℂ) * Complex.I) *
              ((η t * η t : ℝ) : ℂ) := by
          rw [oscillatoryIntegral1D_def]
          refine integral_congr_ae ((MemLp.coeFn_toLp hg_mem).mono fun t ht ↦ ?_)
          dsimp only [g]
          rw [ht, hS_eq t, hψ_eq t]
          simp only [g_fn, Complex.ofReal_mul]
          ring
        have hint_integrand : Integrable (fun t : ℝ ↦
            Complex.exp (((2 * ((x - cj) * t) : ℝ) : ℂ) * Complex.I) *
              ((η t * η t : ℝ) : ℂ)) volume := by
          refine Continuous.integrable_of_hasCompactSupport ?_ ?_
          · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_const.mul continuous_id))).mul
              continuous_const)).mul
              (Complex.continuous_ofReal.comp (hη_sm.continuous.mul hη_sm.continuous))
          · refine HasCompactSupport.of_support_subset_isCompact
              (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht ↦ ?_
            by_contra hnot
            have h0 : η t = 0 := (notMem_tsupport_iff_eventuallyEq.mp
              (fun hm ↦ hnot (hη_tsupp hm))).eq_of_nhds
            exact ht (by simp [h0])
        have hre_eq : (oscillatoryIntegral1D (S M) (ψ M) 2 g x).re =
            ∫ t : ℝ, Real.cos (2 * ((x - cj) * t)) * (η t * η t) ∂volume := by
          rw [hop_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_integrand]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only [Complex.reCLM_apply]
          rw [Complex.exp_ofReal_mul_I]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        have hcos_nonneg : ∀ t : ℝ,
            0 ≤ Real.cos (2 * ((x - cj) * t)) * (η t * η t) := by
          intro t
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have habs_prod : |(x - cj) * t| ≤ 1 / 4 := by
              rw [abs_mul]
              exact (mul_le_mul hxc ht_abs (abs_nonneg t) (by norm_num)).trans (by norm_num)
            have hθ : |2 * ((x - cj) * t)| ≤ 1 / 2 := by
              rw [abs_mul, abs_of_pos (by norm_num)]
              linarith
            have hθ_b := abs_le.mp hθ
            have hcos : 0 ≤ Real.cos (2 * ((x - cj) * t)) :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.two_le_pi, hθ_b.1],
                by linarith [Real.two_le_pi, hθ_b.2]⟩
            exact mul_nonneg hcos (mul_nonneg (hη_nonneg t) (hη_nonneg t))
          · have h0 : η t = 0 := (notMem_tsupport_iff_eventuallyEq.mp
              (fun hm ↦ ht (hη_tsupp hm))).eq_of_nhds
            simp [h0]
        have hint_re_integrand : Integrable
            (fun t : ℝ ↦ Real.cos (2 * ((x - cj) * t)) * (η t * η t)) volume :=
          Complex.reCLM.integrable_comp hint_integrand |>.congr
            (.of_forall fun t ↦ by
              dsimp only [Complex.reCLM_apply]
              rw [Complex.exp_ofReal_mul_I]
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero])
        have hsub_ge : (1 / 4 : ℝ) ≤ (oscillatoryIntegral1D (S M) (ψ M) 2 g x).re := by
          have hle1 : ∫ t in Set.Icc (1 / 4 : ℝ) (3 / 4),
              Real.cos (2 * ((x - cj) * t)) * (η t * η t) ∂volume ≤
              ∫ t : ℝ, Real.cos (2 * ((x - cj) * t)) * (η t * η t) ∂volume :=
            setIntegral_le_integral hint_re_integrand (.of_forall hcos_nonneg)
          have hle2 : ∫ _ in Set.Icc (1 / 4 : ℝ) (3 / 4), (1 / 2 : ℝ) ∂volume ≤
              ∫ t in Set.Icc (1 / 4 : ℝ) (3 / 4),
                Real.cos (2 * ((x - cj) * t)) * (η t * η t) ∂volume := by
            refine setIntegral_mono_on (integrableOn_const (by simp))
              hint_re_integrand.integrableOn measurableSet_Icc fun t ht ↦ ?_
            rw [hη_one t ht, mul_one, mul_one]
            have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            have habs_prod : |(x - cj) * t| ≤ 1 / 4 := by
              rw [abs_mul]
              exact (mul_le_mul hxc ht_abs (abs_nonneg t) (by norm_num)).trans (by norm_num)
            have hθ : |2 * ((x - cj) * t)| ≤ 1 / 2 := by
              rw [abs_mul, abs_of_pos (by norm_num)]
              linarith
            have hθ_b := abs_le.mp hθ
            have hθ_pi : |2 * ((x - cj) * t)| ≤ Real.pi / 3 := by
              linarith [Real.two_le_pi, hθ_b.2]
            have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |2 * ((x - cj) * t)| :=
              Real.strictAntiOn_cos.antitoneOn
                ⟨abs_nonneg _, (abs_le.mpr ⟨by linarith [Real.two_le_pi, hθ_b.1],
                  by linarith [Real.two_le_pi, hθ_b.2]⟩)⟩
                ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩ hθ_pi
            rw [Real.cos_abs, Real.cos_pi_div_three] at hcos_ge
            exact hcos_ge
          have hconst : ∫ _ in Set.Icc (1 / 4 : ℝ) (3 / 4), (1 / 2 : ℝ) ∂volume = 1 / 4 := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
            norm_num
          linarith
        have hnorm_ge : (1 / 4 : ℝ) ≤ ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ :=
          hsub_ge.trans (Complex.re_le_norm _)
        nlinarith
      have hdisj_I : (↑(Finset.range M) : Set ℕ).PairwiseDisjoint I := by
        intro j _ k _ hjk
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        intro x hxj hxk
        have h3 := hsep j k hjk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hle : (3 * ((j + 1 : ℕ) : ℝ)) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
            gcongr
          have hsub : 3 ≤ 3 * ((k + 1 : ℕ) : ℝ) - 3 * ((j + 1 : ℕ) : ℝ) := by
            rwa [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at h3
          linarith [hxj.2, hxk.1]
        · have hle : (3 * ((k + 1 : ℕ) : ℝ)) ≤ 3 * ((j + 1 : ℕ) : ℝ) := by
            gcongr
          have hsub : 3 ≤ 3 * ((j + 1 : ℕ) : ℝ) - 3 * ((k + 1 : ℕ) : ℝ) := by
            rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h3
          linarith [hxj.1, hxk.2]
      have hint_union : ∫ x in ⋃ j ∈ Finset.range M, I j,
          ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume ≤
          ∫ x : ℝ, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume :=
        setIntegral_le_integral hint_sq (.of_forall fun x ↦ sq_nonneg _)
      have hsum_eq : ∫ x in ⋃ j ∈ Finset.range M, I j,
          ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume =
          ∑ j ∈ Finset.range M,
            ∫ x in I j, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume :=
        integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_Icc) hdisj_I
          fun j _ ↦ hint_sq.integrableOn
      have hterm_ge : ∀ j ∈ Finset.range M,
          (1 / 32 : ℝ) ≤ ∫ x in I j, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume := by
        intro j hj
        have hle : ∫ _ in I j, (1 / 16 : ℝ) ∂volume ≤
            ∫ x in I j, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume :=
          setIntegral_mono_on (integrableOn_const (by simp [I])) hint_sq.integrableOn
            measurableSet_Icc (hI_lower j hj)
        have hval : ∫ _ in I j, (1 / 16 : ℝ) ∂volume = 1 / 32 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
          norm_num
        linarith
      have hsum_ge : (M : ℝ) / 32 ≤
          ∑ j ∈ Finset.range M,
            ∫ x in I j, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume := by
        calc (M : ℝ) / 32
            = ∑ _ ∈ Finset.range M, (1 / 32 : ℝ) := by simp; ring
          _ ≤ ∑ j ∈ Finset.range M,
              ∫ x in I j, ‖oscillatoryIntegral1D (S M) (ψ M) 2 g x‖ ^ 2 ∂volume :=
            Finset.sum_le_sum hterm_ge
      have hm_div : (M : ℝ) / 64 ≤ (M : ℝ) / 32 := by
        have hm0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
        linarith
      linarith

end MeasureTheory
