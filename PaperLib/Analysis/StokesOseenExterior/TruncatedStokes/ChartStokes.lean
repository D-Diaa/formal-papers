module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.ChartPull
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Boundary-Chart Stokes Pullback, Pushforward, and $L^r$ Regularity Lift

This module transfers localized Dirichlet Stokes resolvent fields on an open domain $D \subseteq
\mathbb{R}^3$ across a $C^{1,1}$ boundary-flattening chart `chartF z Q ψ` onto the bent
half-space Stokes system (`BentStokes`) on $\mathbb{R}^3_+$, and recovers both $L^q(D)$ norms
(for Part A a priori estimates) and $L^r(D)$ membership (for Part B regularity lifting).
-/

@[expose] public section

open scoped ENNReal NNReal Topology ContDiff
open MeasureTheory Metric Set Filter

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open PaperLib.Analysis.PDE

private noncomputable abbrev e3S (k : Fin 3) : Euclid3 := EuclideanSpace.single k (1 : ℝ)

private abbrev pQS (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private noncomputable abbrev μHsS : Measure Euclid3 := volume.restrict halfSpace3

/-! ### Section 1: Zero Dirichlet Trace Pullback onto $\mathbb{R}^3_+$ -/

section TracePull

private lemma test_memLp_and_grad {D : Set Euclid3} {q : ℝ} {Φ : Euclid3 → Vec3C}
    (hΦ : IsSmoothCompactVec3TestOn D Φ) :
    MemLp Φ (pQS q) (volume.restrict D) ∧
      MemLp (classicalGradVec3C Φ) (pQS q) (volume.restrict D) := by
  refine ⟨memLp_toLp fun j ↦ ?_, memLp_toLp fun jk ↦ ?_⟩
  · have hre := ((hΦ j).1.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      (hΦ j).1.1 (p := pQS q)).restrict D
    have him := ((hΦ j).2.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      (hΦ j).2.1 (p := pQS q)).restrict D
    exact ((Complex.ofRealCLM.comp_memLp' hre).add
      ((Complex.ofRealCLM.comp_memLp' him).const_mul Complex.I)).ae_eq
      (Eventually.of_forall fun x ↦ by
        change ((Φ x j).re : ℂ) + Complex.I * ((Φ x j).im : ℂ) = Φ x j
        rw [mul_comm, Complex.re_add_im])
  · have hd1 := (hΦ jk.1).1.partialDerivReal jk.2
    have hd2 := (hΦ jk.1).2.partialDerivReal jk.2
    have hre := (hd1.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      hd1.1 (p := pQS q)).restrict D
    have him := (hd2.2.1.continuous.memLp_of_hasCompactSupport (μ := volume)
      hd2.1 (p := pQS q)).restrict D
    exact (Complex.ofRealCLM.comp_memLp' hre).add
      ((Complex.ofRealCLM.comp_memLp' him).const_mul Complex.I)

private lemma hasZeroDirichletTraceOn_chartPull {D : Set Euclid3} {R q : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hψ_cd : ContDiff ℝ 1 ψ)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn D q (locVec η u) (locGrad η u Du))
    (hgrad_hs : HasWeakSpatialGradVec halfSpace3
      (chartPullVec z Q ψ (locVec η u)) (chartPullGrad z Q ψ (locGrad η u Du)))
    (hv_m : MemLp (chartPullVec z Q ψ (locVec η u)) (pQS q) μHsS)
    (hDv_m : MemLp (chartPullGrad z Q ψ (locGrad η u Du)) (pQS q) μHsS) :
    HasZeroDirichletTraceOn halfSpace3 q
      (chartPullVec z Q ψ (locVec η u)) (chartPullGrad z Q ψ (locGrad η u Du)) := by
  refine hasZeroDirichletTraceOn_halfSpace3_of_zeroExtension hq hv_m hDv_m hgrad_hs ?_
  set w := locVec η u
  set Dw := locGrad η u Du
  set K := tsupport η
  have hK_sub : K ⊆ ball z (ρ / 2) := hη.2.2
  obtain ⟨hw_m, hDw_m, Φseq, hΦ, htend⟩ :=
    hasZeroDirichletTraceOn_approx_on_bounded hD hR hD_sub htrace
  obtain ⟨θ, hθ_cd, _, hθ_one, hθ_cpt, hθ_ts⟩ :=
    (isCompact_closedBall z (ρ / 2)).exists_contDiff_cutoff (U := ball z (3 * ρ / 4))
      isOpen_ball (closedBall_subset_ball (by linarith))
  have hθ_u : IsSmoothCompactSupportedOn Set.univ θ := ⟨hθ_cpt, hθ_cd, subset_univ _⟩
  obtain ⟨Bθ, hBθ_pos, hBθ0, hBθ1, _, _⟩ := smooth_lipschitz_bound hθ_u
  let Ψseq (n : ℕ) (x : Euclid3) : Vec3C := (θ x : ℂ) • Φseq n x
  have hΨ_test (n : ℕ) : IsSmoothCompactVec3TestOn D (Ψseq n) := fun j ↦ by
    rw [isSmoothCompactComplexTestOn_iff,
      show (fun x ↦ (Ψseq n x j).re) = fun x ↦ θ x * (Φseq n x j).re by ext; simp [Ψseq],
      show (fun x ↦ (Ψseq n x j).im) = fun x ↦ θ x * (Φseq n x j).im by ext; simp [Ψseq]]
    exact ⟨⟨hθ_cpt.mul_right, hθ_cd.mul (hΦ n j).1.2.1,
        tsupport_mul_subset_right.trans (hΦ n j).1.2.2⟩,
      ⟨hθ_cpt.mul_right, hθ_cd.mul (hΦ n j).2.2.1,
        tsupport_mul_subset_right.trans (hΦ n j).2.2.2⟩⟩
  have hΨ_supp (n : ℕ) (x : Euclid3) (hx : x ∉ tsupport θ) :
      Ψseq n x = 0 ∧ classicalGradVec3C (Ψseq n) x = 0 := by
    have h0 : θ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have h1 (k : Fin 3) : partialDerivReal k θ x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (tsupport_partialDerivReal_subset k θ hm)
    refine ⟨by ext j; simp [Ψseq, h0], ?_⟩
    ext jk
    have hre : partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).re) x = 0 := by
      have heq : (fun y ↦ (Ψseq n y jk.1).re) = fun y ↦ θ y * (Φseq n y jk.1).re := by
        ext; simp [Ψseq]
      rw [heq, partialDerivReal_apply,
        fderiv_fun_mul (hθ_cd.differentiable (by simp) x)
          ((hΦ n jk.1).1.2.1.differentiable (by simp) x)]
      simp [h0, ← partialDerivReal_apply, h1]
    have him : partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).im) x = 0 := by
      have heq : (fun y ↦ (Ψseq n y jk.1).im) = fun y ↦ θ y * (Φseq n y jk.1).im := by
        ext; simp [Ψseq]
      rw [heq, partialDerivReal_apply,
        fderiv_fun_mul (hθ_cd.differentiable (by simp) x)
          ((hΦ n jk.1).2.2.1.differentiable (by simp) x)]
      simp [h0, ← partialDerivReal_apply, h1]
    change (partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).re) x : ℂ) +
      Complex.I * (partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).im) x : ℂ) = 0
    rw [hre, him]; simp
  have hθ_on_K (x : Euclid3) (hx : x ∈ K) :
      θ x = 1 ∧ ∀ k : Fin 3, partialDerivReal k θ x = 0 := by
    have hball : x ∈ ball z (ρ / 2) := hK_sub hx
    refine ⟨interior_subset (hθ_one (ball_subset_closedBall hball)), fun k ↦ ?_⟩
    have hev : θ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hball) fun y hy ↦
        interior_subset (hθ_one (ball_subset_closedBall hy))
    rw [partialDerivReal_apply, hev.fderiv_eq, fderiv_const_apply]; simp
  have hθ_w_eq : (fun x ↦ (θ x : ℂ) • w x) = w := by
    ext x j
    by_cases hx : x ∈ K
    · simp [(hθ_on_K x hx).1]
    · have hw0 := (loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (u := u) (Du := Du)
        (D2u := 0) (pi := 0) (Dpi := 0) hx).1
      simp [w, hw0]
  have hθ_Dw_eq : (fun x ↦ WithLp.toLp 2 fun jk : Fin 3 × Fin 3 ↦
      (θ x : ℂ) * Dw x jk + (partialDerivReal jk.2 θ x : ℂ) * w x jk.1) = Dw := by
    ext x jk
    by_cases hx : x ∈ K
    · simp only [(hθ_on_K x hx).1, (hθ_on_K x hx).2 jk.2, Complex.ofReal_one,
        one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    · have h0 := loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (u := u) (Du := Du)
        (D2u := 0) (pi := 0) (Dpi := 0) hx
      simp [w, Dw, h0.1, h0.2.1]
  have hΨ_grad_eq (n : ℕ) (x : Euclid3) (jk : Fin 3 × Fin 3) :
      classicalGradVec3C (Ψseq n) x jk =
        (θ x : ℂ) * classicalGradVec3C (Φseq n) x jk +
          (partialDerivReal jk.2 θ x : ℂ) * Φseq n x jk.1 := by
    have hre : partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).re) x =
        θ x * partialDerivReal jk.2 (fun y ↦ (Φseq n y jk.1).re) x +
          partialDerivReal jk.2 θ x * (Φseq n x jk.1).re := by
      have heq : (fun y ↦ (Ψseq n y jk.1).re) = fun y ↦ θ y * (Φseq n y jk.1).re := by
        ext; simp [Ψseq]
      rw [heq, partialDerivReal_apply,
        fderiv_fun_mul (hθ_cd.differentiable (by simp) x)
          ((hΦ n jk.1).1.2.1.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply]; ring
    have him : partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).im) x =
        θ x * partialDerivReal jk.2 (fun y ↦ (Φseq n y jk.1).im) x +
          partialDerivReal jk.2 θ x * (Φseq n x jk.1).im := by
      have heq : (fun y ↦ (Ψseq n y jk.1).im) = fun y ↦ θ y * (Φseq n y jk.1).im := by
        ext; simp [Ψseq]
      rw [heq, partialDerivReal_apply,
        fderiv_fun_mul (hθ_cd.differentiable (by simp) x)
          ((hΦ n jk.1).2.2.1.differentiable (by simp) x)]
      simp only [add_apply, smul_apply, smul_eq_mul, ← partialDerivReal_apply]; ring
    change (partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).re) x : ℂ) +
      Complex.I * (partialDerivReal jk.2 (fun y ↦ (Ψseq n y jk.1).im) x : ℂ) =
      (θ x : ℂ) * ((partialDerivReal jk.2 (fun y ↦ (Φseq n y jk.1).re) x : ℂ) +
        Complex.I * (partialDerivReal jk.2 (fun y ↦ (Φseq n y jk.1).im) x : ℂ)) +
      (partialDerivReal jk.2 θ x : ℂ) * (Φseq n x jk.1)
    rw [hre, him]
    conv_rhs => rw [← Complex.re_add_im (Φseq n x jk.1)]
    push_cast; ring
  have hΨ_mem (n : ℕ) := test_memLp_and_grad (q := q) (hΨ_test n)
  have hΦ_mem (n : ℕ) := test_memLp_and_grad (q := q) (hΦ n)
  have htend_w (j : Fin 3) : Tendsto (fun n ↦ lpNorm (fun x ↦ Ψseq n x j - w x j) (pQS q)
      (volume.restrict D)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using htend.const_mul Bθ)
    have hdiff : (fun x ↦ Ψseq n x j - w x j) =
        fun x ↦ ((-(θ x) : ℝ) : ℂ) * (w x j - Φseq n x j) := by
      ext x
      have hw := congrArg (fun f : Euclid3 → Vec3C ↦ f x j) hθ_w_eq
      dsimp only at hw; simp only [Ψseq, PiLp.smul_apply, smul_eq_mul] at hw ⊢
      conv_lhs => rw [← hw]
      push_cast; ring
    have hbd := (lpNorm_real_mul_le_bs hBθ_pos.le
      hθ_cd.continuous.neg.aestronglyMeasurable
      (fun x ↦ by dsimp only [Pi.neg_apply]; rw [abs_neg]; exact hBθ0 x)
      ((memLp_coord_bs hw_m j).sub (memLp_coord_bs (hΦ_mem n).1 j))).2
    rw [hdiff]
    calc lpNorm (fun x ↦ ((-(θ x) : ℝ) : ℂ) * (w x j - Φseq n x j)) (pQS q) (volume.restrict D)
        ≤ Bθ * lpNorm (fun x ↦ w x j - Φseq n x j) (pQS q) (volume.restrict D) := hbd
      _ ≤ Bθ * lpNorm (fun x ↦ w x - Φseq n x) (pQS q) (volume.restrict D) :=
          mul_le_mul_of_nonneg_left (lpNorm_coord_le_bs (hw_m.sub (hΦ_mem n).1) j) hBθ_pos.le
      _ ≤ Bθ * sobolevW1qNormOn q D (fun x ↦ w x - Φseq n x)
            (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) := by
          refine mul_le_mul_of_nonneg_left ?_ hBθ_pos.le
          have hnn : 0 ≤ lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQS q)
              (volume.restrict D) := ENNReal.toReal_nonneg
          change lpNorm _ _ _ ≤ lpNorm (fun x ↦ w x - Φseq n x) (pQS q) (volume.restrict D) +
            lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQS q) (volume.restrict D)
          linarith
  have htend_Dw (j r : Fin 3) : Tendsto (fun n ↦ lpNorm (fun x ↦
      classicalGradVec3C (Ψseq n) x (j, r) - Dw x (j, r)) (pQS q) (volume.restrict D))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using htend.const_mul Bθ)
    have hdiff : (fun x ↦ classicalGradVec3C (Ψseq n) x (j, r) - Dw x (j, r)) =
        fun x ↦ ((-(θ x) : ℝ) : ℂ) * (Dw x (j, r) - classicalGradVec3C (Φseq n) x (j, r)) +
          ((-(partialDerivReal r θ x) : ℝ) : ℂ) * (w x j - Φseq n x j) := by
      ext x
      have hdw := congrArg (fun f : Euclid3 → Mat3C ↦ f x (j, r)) hθ_Dw_eq
      dsimp only at hdw
      rw [hΨ_grad_eq n x (j, r)]
      conv_lhs => rw [← hdw]
      push_cast; ring
    have h1 := lpNorm_real_mul_le_bs hBθ_pos.le
      hθ_cd.continuous.neg.aestronglyMeasurable
      (fun x ↦ by dsimp only [Pi.neg_apply]; rw [abs_neg]; exact hBθ0 x)
      ((memLp_coord_bs hDw_m (j, r)).sub (memLp_coord_bs (hΦ_mem n).2 (j, r)))
    have h2 := lpNorm_real_mul_le_bs hBθ_pos.le
      (hθ_u.partialDerivReal r).2.1.continuous.neg.aestronglyMeasurable
      (fun x ↦ by dsimp only [Pi.neg_apply]; rw [abs_neg]; exact hBθ1 r x)
      ((memLp_coord_bs hw_m j).sub (memLp_coord_bs (hΦ_mem n).1 j))
    rw [hdiff]
    have hadd := lpNorm_add_le_bs hq h1.1 h2.1
    have hc1 := lpNorm_coord_le_bs (hDw_m.sub (hΦ_mem n).2) (j, r)
    have hc2 := lpNorm_coord_le_bs (hw_m.sub (hΦ_mem n).1) j
    have hso : sobolevW1qNormOn q D (fun x ↦ w x - Φseq n x)
        (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) =
        lpNorm (fun x ↦ w x - Φseq n x) (pQS q) (volume.restrict D) +
        lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQS q) (volume.restrict D) := rfl
    rw [hso]
    have h1b : lpNorm (fun x ↦ ((-(θ x) : ℝ) : ℂ) *
          (Dw x (j, r) - classicalGradVec3C (Φseq n) x (j, r))) (pQS q) (volume.restrict D) ≤
        Bθ * lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQS q) (volume.restrict D) :=
      h1.2.trans (mul_le_mul_of_nonneg_left hc1 hBθ_pos.le)
    have h2b : lpNorm (fun x ↦ ((-(partialDerivReal r θ x) : ℝ) : ℂ) *
          (w x j - Φseq n x j)) (pQS q) (volume.restrict D) ≤
        Bθ * lpNorm (fun x ↦ w x - Φseq n x) (pQS q) (volume.restrict D) :=
      h2.2.trans (mul_le_mul_of_nonneg_left hc2 hBθ_pos.le)
    calc lpNorm (fun x ↦ ((-(θ x) : ℝ) : ℂ) *
            (Dw x (j, r) - classicalGradVec3C (Φseq n) x (j, r)) +
          ((-(partialDerivReal r θ x) : ℝ) : ℂ) * (w x j - Φseq n x j)) (pQS q) (volume.restrict D)
        ≤ lpNorm (fun x ↦ ((-(θ x) : ℝ) : ℂ) *
            (Dw x (j, r) - classicalGradVec3C (Φseq n) x (j, r))) (pQS q) (volume.restrict D) +
          lpNorm (fun x ↦ ((-(partialDerivReal r θ x) : ℝ) : ℂ) *
            (w x j - Φseq n x j)) (pQS q) (volume.restrict D) := hadd
      _ ≤ Bθ * lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQS q) (volume.restrict D) +
          Bθ * lpNorm (fun x ↦ w x - Φseq n x) (pQS q) (volume.restrict D) := add_le_add h1b h2b
      _ = Bθ * (lpNorm (fun x ↦ w x - Φseq n x) (pQS q) (volume.restrict D) +
          lpNorm (fun x ↦ Dw x - classicalGradVec3C (Φseq n) x) (pQS q) (volume.restrict D)) := by
        ring
  have hts_sub : tsupport θ ⊆ ball z ρ := hθ_ts.trans (ball_subset_ball (by linarith))
  have hK_ts : K ⊆ tsupport θ := fun x hx ↦
    subset_tsupport θ (show θ x ≠ 0 by rw [(hθ_on_K x hx).1]; exact one_ne_zero)
  intro m φ hφ
  have hibp_n (n : ℕ) :
      ∫ u in halfSpace3, chartPullVec z Q ψ (Ψseq n) u m * (partialDerivReal 2 φ u : ℂ) =
        -∫ u in halfSpace3, chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2) *
          (φ u : ℂ) := by
    have hwk_n : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex 2)
        (fun u ↦ chartPullVec z Q ψ (Ψseq n) u m)
        (fun u ↦ chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2)) := by
      have hcomp (j : Fin 3) : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex 2)
          (fun u ↦ (Q (e3S m) j : ℂ) * Ψseq n (chartF z Q ψ u) j)
          (fun u ↦ (Q (e3S m) j : ℂ) * ∑ r : Fin 3, (Q (e3S 2) r : ℂ) *
            classicalGradVec3C (Ψseq n) (chartF z Q ψ u) (j, r)) := by
        have hre := hasWeakGrad_pullback_scalar_univ_two (z := z) (Q := Q) hψ_cd
          (hΨ_test n j).1.2.1
        have him := hasWeakGrad_pullback_scalar_univ_two (z := z) (Q := Q) hψ_cd
          (hΨ_test n j).2.2.1
        have hc : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex 2)
            (fun u ↦ Ψseq n (chartF z Q ψ u) j)
            (fun u ↦ ∑ r : Fin 3, (Q (e3S 2) r : ℂ) *
              classicalGradVec3C (Ψseq n) (chartF z Q ψ u) (j, r)) := by
          refine ⟨hre.congr_ae EventuallyEq.rfl (Eventually.of_forall fun u ↦ ?_),
            him.congr_ae EventuallyEq.rfl (Eventually.of_forall fun u ↦ ?_)⟩
          · simp only [Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, e3S]
            simp [classicalGradVec3C_apply]
          · simp only [Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, add_zero, e3S]
            simp [classicalGradVec3C_apply]
        exact hc.smul (Q (e3S m) j : ℂ)
      have hsum := ((hcomp 0).add (hcomp 1)).add (hcomp 2)
      refine hsum.congr_ae (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
      · simp only [chartPullVec_apply, Pi.add_apply, Fin.sum_univ_three, e3S]
      · simp only [chartPullGrad_apply, Pi.add_apply, Fin.sum_univ_three,
          zero_mul, add_zero, e3S]; ring
    have hI := hwk_n.setIntegral_mul_eq hφ
    rw [Measure.restrict_univ, multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex,
      pow_one, neg_one_mul] at hI
    have hzero_out (u : Euclid3) (hu : u ∉ halfSpace3) :
        chartPullVec z Q ψ (Ψseq n) u m = 0 ∧
        chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2) = 0 := by
      by_cases hθu : chartF z Q ψ u ∈ tsupport θ
      · have hnotD : chartF z Q ψ u ∉ D := fun hFD ↦
          hu ((chartF_mem_iff_halfSpace3 hmatch (hts_sub hθu)).mp hFD)
        have hv0 (j : Fin 3) : Ψseq n (chartF z Q ψ u) j = 0 := by
          have hre0 := image_eq_zero_of_notMem_tsupport
            (f := fun y ↦ (Ψseq n y j).re) fun hm ↦ hnotD ((hΨ_test n j).1.2.2 hm)
          have him0 := image_eq_zero_of_notMem_tsupport
            (f := fun y ↦ (Ψseq n y j).im) fun hm ↦ hnotD ((hΨ_test n j).2.2.2 hm)
          exact Complex.ext hre0 him0
        have hdv0 (j r : Fin 3) : classicalGradVec3C (Ψseq n) (chartF z Q ψ u) (j, r) = 0 := by
          have hre0 := image_eq_zero_of_notMem_tsupport
            (f := partialDerivReal r (fun y ↦ (Ψseq n y j).re)) fun hm ↦
              hnotD ((hΨ_test n j).1.2.2 (tsupport_partialDerivReal_subset r _ hm))
          have him0 := image_eq_zero_of_notMem_tsupport
            (f := partialDerivReal r (fun y ↦ (Ψseq n y j).im)) fun hm ↦
              hnotD ((hΨ_test n j).2.2.2 (tsupport_partialDerivReal_subset r _ hm))
          change (partialDerivReal r (fun y ↦ (Ψseq n y j).re) (chartF z Q ψ u) : ℂ) +
            Complex.I * (partialDerivReal r (fun y ↦ (Ψseq n y j).im) (chartF z Q ψ u) : ℂ) = 0
          rw [hre0, him0]; simp
        exact ⟨by simp [chartPullVec_apply, hv0],
          by simp only [chartPullGrad_apply, hdv0, mul_zero, Finset.sum_const_zero]⟩
      · obtain ⟨hz1, hz2⟩ := hΨ_supp n (chartF z Q ψ u) hθu
        exact ⟨by simp [chartPullVec_apply, hz1], by simp [chartPullGrad_apply, hz2]⟩
    have hL : ∫ u in halfSpace3, chartPullVec z Q ψ (Ψseq n) u m * (partialDerivReal 2 φ u : ℂ) =
        ∫ u : Euclid3, chartPullVec z Q ψ (Ψseq n) u m * (partialDerivReal 2 φ u : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
        rw [(hzero_out u hu).1, zero_mul]
    have hR : ∫ u in halfSpace3, chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2) *
          (φ u : ℂ) =
        ∫ u : Euclid3, chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2) * (φ u : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by
        rw [(hzero_out u hu).2, zero_mul]
    rw [hL, hR]
    exact hI
  have hvn_tend : Tendsto (fun n ↦ lpNorm (fun u ↦
      chartPullVec z Q ψ (Ψseq n) u m - chartPullVec z Q ψ w u m) (pQS q) μHsS) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by simpa using ((htend_w 0).add (htend_w 1)).add (htend_w 2))
    have hdiff (u : Euclid3) : chartPullVec z Q ψ (Ψseq n) u m - chartPullVec z Q ψ w u m =
        ∑ j : Fin 3, (Q (e3S m) j : ℂ) * (Ψseq n (chartF z Q ψ u) j - w (chartF z Q ψ u) j) := by
      simp only [chartPullVec_apply, ← Finset.sum_sub_distrib, ← mul_sub, e3S]
    have hterm (j : Fin 3) : MemLp (fun u ↦ (Q (e3S m) j : ℂ) *
        (Ψseq n (chartF z Q ψ u) j - w (chartF z Q ψ u) j)) (pQS q) μHsS ∧
        lpNorm (fun u ↦ (Q (e3S m) j : ℂ) *
          (Ψseq n (chartF z Q ψ u) j - w (chartF z Q ψ u) j)) (pQS q) μHsS ≤
        lpNorm (fun x ↦ Ψseq n x j - w x j) (pQS q) (volume.restrict D) := by
      have hpb := chartF_memLp_pullback hD hψ_cd hmatch hts_sub
        ((memLp_coord_bs (hΨ_mem n).1 j).sub (memLp_coord_bs hw_m j))
        (fun x hx ↦ by
          have hz1 := (hΨ_supp n x hx).1
          have hz2 := (loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (u := u) (Du := Du)
            (D2u := 0) (pi := 0) (Dpi := 0) fun hm ↦ hx (hK_ts hm)).1
          simp only [Pi.sub_apply, w, hz1, hz2, PiLp.zero_apply, sub_zero])
      have hmul := lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3S m) j)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q m j) hpb.1
      refine ⟨hmul.1, hmul.2.trans ?_⟩
      rw [one_mul]
      exact hpb.2.le
    simp_rw [hdiff]
    calc lpNorm (fun u ↦ ∑ j : Fin 3, (Q (e3S m) j : ℂ) *
            (Ψseq n (chartF z Q ψ u) j - w (chartF z Q ψ u) j)) (pQS q) μHsS
        ≤ ∑ j : Fin 3, lpNorm (fun u ↦ (Q (e3S m) j : ℂ) *
            (Ψseq n (chartF z Q ψ u) j - w (chartF z Q ψ u) j)) (pQS q) μHsS :=
          lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
            fun j ↦ (hterm j).1
      _ ≤ ∑ j : Fin 3, lpNorm (fun x ↦ Ψseq n x j - w x j) (pQS q) (volume.restrict D) :=
          Finset.sum_le_sum fun j _ ↦ (hterm j).2
      _ = _ := by simp [Fin.sum_univ_three]
  have hDvn_tend : Tendsto (fun n ↦ lpNorm (fun u ↦
      chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2) -
        chartPullGrad z Q ψ Dw u (m, 2)) (pQS q) μHsS) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
      (by
        have h0 : Tendsto (fun n ↦ ∑ j : Fin 3, ∑ r : Fin 3,
            lpNorm (fun x ↦ classicalGradVec3C (Ψseq n) x (j, r) - Dw x (j, r))
              (pQS q) (volume.restrict D)) atTop (𝓝 0) := by
          simp_rw [Fin.sum_univ_three]
          simpa using ((((htend_Dw 0 0).add (htend_Dw 0 1)).add (htend_Dw 0 2)).add
            (((htend_Dw 1 0).add (htend_Dw 1 1)).add (htend_Dw 1 2))).add
            (((htend_Dw 2 0).add (htend_Dw 2 1)).add (htend_Dw 2 2))
        exact h0)
    have hdiff (u : Euclid3) :
        chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2) -
          chartPullGrad z Q ψ Dw u (m, 2) =
        ∑ jr : Fin 3 × Fin 3, ((Q (e3S m) jr.1 * Q (e3S 2) jr.2 : ℝ) : ℂ) *
          (classicalGradVec3C (Ψseq n) (chartF z Q ψ u) jr - Dw (chartF z Q ψ u) jr) := by
      simp only [chartPullGrad_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
        zero_mul, add_zero, Complex.ofReal_mul, e3S]; ring
    have hterm (jr : Fin 3 × Fin 3) :
        MemLp (fun u ↦ ((Q (e3S m) jr.1 * Q (e3S 2) jr.2 : ℝ) : ℂ) *
          (classicalGradVec3C (Ψseq n) (chartF z Q ψ u) jr - Dw (chartF z Q ψ u) jr))
          (pQS q) μHsS ∧
        lpNorm (fun u ↦ ((Q (e3S m) jr.1 * Q (e3S 2) jr.2 : ℝ) : ℂ) *
          (classicalGradVec3C (Ψseq n) (chartF z Q ψ u) jr - Dw (chartF z Q ψ u) jr))
          (pQS q) μHsS ≤
        lpNorm (fun x ↦ classicalGradVec3C (Ψseq n) x jr - Dw x jr)
          (pQS q) (volume.restrict D) := by
      have hpb := chartF_memLp_pullback hD hψ_cd hmatch hts_sub
        ((memLp_coord_bs (hΨ_mem n).2 jr).sub (memLp_coord_bs hDw_m jr))
        (fun x hx ↦ by
          have hz1 := (hΨ_supp n x hx).2
          have hz2 := (loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (u := u) (Du := Du)
            (D2u := 0) (pi := 0) (Dpi := 0) fun hm ↦ hx (hK_ts hm)).2.1
          simp only [Pi.sub_apply, Dw, hz1, hz2, PiLp.zero_apply, sub_zero])
      have hmul := lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3S m) jr.1 * Q (e3S 2) jr.2)).aestronglyMeasurable
        (fun _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (abs_q_entry_le_one Q m jr.1) (abs_q_entry_le_one Q 2 jr.2)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) hpb.1
      refine ⟨hmul.1, hmul.2.trans ?_⟩
      rw [one_mul]
      exact hpb.2.le
    simp_rw [hdiff]
    calc lpNorm (fun u ↦ ∑ jr : Fin 3 × Fin 3, ((Q (e3S m) jr.1 * Q (e3S 2) jr.2 : ℝ) : ℂ) *
            (classicalGradVec3C (Ψseq n) (chartF z Q ψ u) jr - Dw (chartF z Q ψ u) jr))
            (pQS q) μHsS
        ≤ ∑ jr : Fin 3 × Fin 3, lpNorm (fun u ↦ ((Q (e3S m) jr.1 * Q (e3S 2) jr.2 : ℝ) : ℂ) *
            (classicalGradVec3C (Ψseq n) (chartF z Q ψ u) jr - Dw (chartF z Q ψ u) jr))
            (pQS q) μHsS :=
          lpNorm_sum_apply_le (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hq.le)
            fun jr ↦ (hterm jr).1
      _ ≤ ∑ jr : Fin 3 × Fin 3, lpNorm (fun x ↦ classicalGradVec3C (Ψseq n) x jr - Dw x jr)
            (pQS q) (volume.restrict D) := Finset.sum_le_sum fun jr _ ↦ (hterm jr).2
      _ = ∑ j : Fin 3, ∑ r : Fin 3, lpNorm (fun x ↦ classicalGradVec3C (Ψseq n) x (j, r) -
            Dw x (j, r)) (pQS q) (volume.restrict D) := Fintype.sum_prod_type _
  have hvn_m (n : ℕ) : MemLp (fun u ↦ chartPullVec z Q ψ (Ψseq n) u m) (pQS q) μHsS :=
    memLp_finsetSum Finset.univ fun j _ ↦
      (lpNorm_real_mul_le_bs zero_le_one (continuous_const (y := Q (e3S m) j)).aestronglyMeasurable
        (fun _ ↦ abs_q_entry_le_one Q m j)
        (chartF_memLp_pullback hD hψ_cd hmatch hts_sub (memLp_coord_bs (hΨ_mem n).1 j)
          (fun x hx ↦ by simp [(hΨ_supp n x hx).1])).1).1
  have hDvn_m (n : ℕ) : MemLp (fun u ↦ chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2))
      (pQS q) μHsS := by
    have heq : (fun u ↦ chartPullGrad z Q ψ (classicalGradVec3C (Ψseq n)) u (m, 2)) =
        fun u ↦ ∑ j : Fin 3, ∑ r : Fin 3, ((Q (e3S m) j * Q (e3S 2) r : ℝ) : ℂ) *
          classicalGradVec3C (Ψseq n) (chartF z Q ψ u) (j, r) := by
      ext u; simp [chartPullGrad_apply, e3S, mul_assoc]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun j _ ↦ memLp_finsetSum Finset.univ fun r _ ↦
      (lpNorm_real_mul_le_bs zero_le_one
        (continuous_const (y := Q (e3S m) j * Q (e3S 2) r)).aestronglyMeasurable
        (fun _ ↦ by
          rw [abs_mul]
          exact (mul_le_mul (abs_q_entry_le_one Q m j) (abs_q_entry_le_one Q 2 r)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
        (chartF_memLp_pullback hD hψ_cd hmatch hts_sub (memLp_coord_bs (hΨ_mem n).2 (j, r))
          (fun x hx ↦ by simp [(hΨ_supp n x hx).2])).1).1
  have htend_int {fn : ℕ → Euclid3 → ℂ} {f : Euclid3 → ℂ} {χ : Euclid3 → ℝ}
      (hfn : ∀ n, MemLp (fn n) (pQS q) μHsS) (hf : MemLp f (pQS q) μHsS)
      (ht : Tendsto (fun n ↦ lpNorm (fun u ↦ fn n u - f u) (pQS q) μHsS) atTop (𝓝 0))
      (hχ : IsSmoothCompactSupportedOn Set.univ χ) :
      Tendsto (fun n ↦ ∫ u in halfSpace3, fn n u * (χ u : ℂ)) atTop
        (𝓝 (∫ u in halfSpace3, f u * (χ u : ℂ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using ht.mul_const (lpNorm (fun u ↦ (χ u : ℂ)) (pQS (q / (q - 1))) μHsS))
    have hi1 := (integrable_mul_cc_bs hq (hfn n) hχ).1
    have hi2 := (integrable_mul_cc_bs hq hf hχ).1
    have hsub : (∫ u in halfSpace3, fn n u * (χ u : ℂ)) - ∫ u in halfSpace3, f u * (χ u : ℂ) =
        ∫ u in halfSpace3, (fn n u - f u) * (χ u : ℂ) := by
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [hsub]
    exact (integrable_mul_cc_bs hq ((hfn n).sub hf) hχ).2
  have hL := htend_int hvn_m (memLp_coord_bs hv_m m) hvn_tend (hφ.partialDerivReal 2)
  have hR := (htend_int hDvn_m (memLp_coord_bs hDv_m (m, 2)) hDvn_tend hφ).neg
  exact tendsto_nhds_unique hL (hR.congr fun n ↦ (hibp_n n).symm)

end TracePull

/-! ### Section 2: Main Pullback, Data-Bound, Pushforward, and $L^r$ Lift Theorems -/

section MainChartStokes

/-- Boundary-chart Stokes pullback: for a Dirichlet Stokes resolvent solution on $D$ localized by
$\eta \in C_c^\infty(B(z, \rho/2))$, the pulled-back fields solve the shifted bent half-space
Stokes system (`BentStokes`) on $\mathbb{R}^3_+$ with zero Dirichlet trace, curl-free pressure
gradient, weak divergence gradient, compact support in a fixed ball, and zero mean divergence. -/
theorem boundary_chart_stokes_pullback {D : Set Euclid3} {R q s lam₀ : ℝ}
    (hD : IsOpen D) (hR : 0 < R) (hD_sub : D ⊆ ball 0 R) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {F u : Euclid3 → Vec3C} {Du : Euclid3 → Mat3C} {D2u : Euclid3 → Hess3C}
    {pi : Euclid3 → ℂ} {Dpi : Euclid3 → Vec3C}
    (hsol : IsDirichletStokesResolventOn D q s F u Du D2u pi Dpi)
    (hF : MemLp F (ENNReal.ofReal q) (volume.restrict D))
    (hu : MemLp u (ENNReal.ofReal q) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal q) (volume.restrict D))
    (hD2u : MemLp D2u (ENNReal.ofReal q) (volume.restrict D))
    (hpi : MemLp pi (ENNReal.ofReal q) (volume.restrict D))
    (hDpi : MemLp Dpi (ENNReal.ofReal q) (volume.restrict D)) :
    let v := chartPullVec z Q ψ (locVec η u)
    let Dv := chartPullGrad z Q ψ (locGrad η u Du)
    let D2v := chartPullHess z Q ψ (locGrad η u Du) (locHess η u Du D2u)
    let P := chartPullCov z Q ψ (locPresGrad η pi Dpi)
    let g := fun y ↦ locDiv η u (chartF z Q ψ y)
    let Dg := chartPullCov z Q ψ (locDivGrad η u Du)
    let F_p := chartPullVec z Q ψ (locRhs η lam₀ F u Du pi)
    let lam : ℂ := (lam₀ : ℂ) + Complex.I * (s : ℂ)
    let p := ENNReal.ofReal q
    let μH := volume.restrict halfSpace3
    HasWeakSpatialHessVec halfSpace3 v Dv D2v ∧
    HasZeroDirichletTraceOn halfSpace3 q v Dv ∧
    IsCurlFreeOn halfSpace3 P ∧
    HasWeakGradScalarOn halfSpace3 g Dg ∧
    MemLp v p μH ∧ MemLp Dv p μH ∧ MemLp D2v p μH ∧ MemLp P p μH ∧
    MemLp g p μH ∧ MemLp Dg p μH ∧ MemLp F_p p μH ∧
    (fun y ↦ lam • v y - laplacianOfHess (D2v y) + P y -
      bentStokesLap ψ Dv D2v y + bentStokesPres ψ P y) =ᵐ[μH] F_p ∧
    (fun y ↦ divOfGrad (Dv y) - bentStokesDiv ψ Dv y) =ᵐ[μH] g ∧
    (∀ y, y ∉ ball 0 (‖chartFinv z Q ψ z‖ + ρ + 1) → g y = 0) ∧
    ∫ y in halfSpace3, g y = 0 := by
  intro v Dv D2v P g Dg F_p lam p μH
  have hη_u : IsSmoothCompactSupportedOn Set.univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  obtain ⟨hhess_D, htr_D, hpres_D, hdiv_D, hm_uD, hm_DuD, hm_D2uD, _, hm_DpiD,
      hm_divD, hm_divGD, hm_rhsD, hae_momD, hae_divD, hint_divD⟩ :=
    localized_stokes_on_domain hD hR hD_sub hq hη_u hsol hF hu hDu hD2u hpi hDpi
  set K := tsupport η
  have hK_cl : IsClosed K := isClosed_tsupport η
  have hK_sub : K ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  have hz_all (x : Euclid3) (hx : x ∉ K) :=
    loc_vanishes_outside_tsupport (lam₀ := lam₀) (F := F) (u := u) (Du := Du) (D2u := D2u)
      (pi := pi) (Dpi := Dpi) hx
  have hhess_hs : HasWeakSpatialHessVec halfSpace3 v Dv D2v :=
    hasWeakSpatialHessVec_chartPull hD hM hψ_cd hDψ_bd hDψ_lip hmatch hK_cl hK_sub hhess_D
      (fun x hx ↦ (hz_all x hx).1) (fun x hx ↦ (hz_all x hx).2.1)
      (fun x hx ↦ (hz_all x hx).2.2.1)
  have hm_v : MemLp v p μH :=
    (pullVec_memLp_and_norm hD hq hψ_cd hmatch hK_sub hm_uD fun x hx ↦ (hz_all x hx).1).1
  have hm_Dv : MemLp Dv p μH :=
    pullGrad_memLp hD hψ_cd hDψ_bd hmatch hK_sub hm_DuD fun x hx ↦ (hz_all x hx).2.1
  have hm_D2v : MemLp D2v p μH :=
    pullHess_memLp hD hM hψ_cd hDψ_bd hDψ_lip hmatch hK_sub hm_DuD hm_D2uD
      (fun x hx ↦ (hz_all x hx).2.1) (fun x hx ↦ (hz_all x hx).2.2.1)
  have hm_P : MemLp P p μH :=
    (pullCov_memLp_and_norm hD hq hψ_cd hDψ_bd hmatch hK_sub hm_DpiD
      fun x hx ↦ (hz_all x hx).2.2.2.2.1).1
  have hm_g : MemLp g p μH :=
    (chartF_memLp_pullback hD hψ_cd hmatch hK_sub hm_divD
      fun x hx ↦ (hz_all x hx).2.2.2.2.2.1).1
  have hm_Dg : MemLp Dg p μH :=
    (pullCov_memLp_and_norm hD hq hψ_cd hDψ_bd hmatch hK_sub hm_divGD
      fun x hx ↦ (hz_all x hx).2.2.2.2.2.2.1).1
  have hm_Fp : MemLp F_p p μH :=
    (pullVec_memLp_and_norm hD hq hψ_cd hmatch hK_sub hm_rhsD
      fun x hx ↦ (hz_all x hx).2.2.2.2.2.2.2).1
  have htr_hs : HasZeroDirichletTraceOn halfSpace3 q v Dv :=
    hasZeroDirichletTraceOn_chartPull hD hR hD_sub hq hρ hψ_cd hmatch hη
      htr_D hhess_hs.1 hm_v hm_Dv
  have hpres_hs : HasWeakGradScalarOn halfSpace3 (fun y ↦ locPres η pi (chartF z Q ψ y)) P :=
    hasWeakGradScalar_chartPull hD hψ_cd hDψ_bd hmatch hK_cl hK_sub hpres_D
      (fun x hx ↦ (hz_all x hx).2.2.2.1) (fun x hx ↦ (hz_all x hx).2.2.2.2.1)
  have hcurl_hs : IsCurlFreeOn halfSpace3 P := isCurlFreeOn_of_hasWeakGradScalarOn hpres_hs
  have hdiv_hs : HasWeakGradScalarOn halfSpace3 g Dg :=
    hasWeakGradScalar_chartPull hD hψ_cd hDψ_bd hmatch hK_cl hK_sub hdiv_D
      (fun x hx ↦ (hz_all x hx).2.2.2.2.2.1) (fun x hx ↦ (hz_all x hx).2.2.2.2.2.2.1)
  have hmp := measurePreserving_chartF z Q hψ_cd
  have hae_mom_hs : (fun y ↦ lam • v y - laplacianOfHess (D2v y) + P y -
      bentStokesLap ψ Dv D2v y + bentStokesPres ψ P y) =ᵐ[μH] F_p := by
    have hD_ae := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' hD.measurableSet).mp hae_momD)
    refine (ae_restrict_iff' measurableSet_halfSpace3).mpr ?_
    filter_upwards [hD_ae] with y hy hyH
    have hcomb : lam • v y - laplacianOfHess (D2v y) + P y -
        bentStokesLap ψ Dv D2v y + bentStokesPres ψ P y =
        chartPullVec z Q ψ (fun x ↦ lam • locVec η u x -
          laplacianOfHess (locHess η u Du D2u x) + locPresGrad η pi Dpi x) y := by
      have h1 := chartPullCov_add_bentStokesPres z Q ψ (locPresGrad η pi Dpi) y
      have h2 := laplacianOfHess_chartPullHess_add_bentStokesLap z Q ψ
        (locGrad η u Du) (locHess η u Du D2u) y
      ext m
      have h1m := congrArg (fun a : Vec3C ↦ a m) h1
      have h2m := congrArg (fun a : Vec3C ↦ a m) h2
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        chartPullVec_apply, v, P] at h1m h2m ⊢
      have h3 : lam * (∑ j : Fin 3, (Q (e3S m) j : ℂ) * locVec η u (chartF z Q ψ y) j) -
          (∑ j : Fin 3, (Q (e3S m) j : ℂ) *
            laplacianOfHess (locHess η u Du D2u (chartF z Q ψ y)) j) +
          (∑ j : Fin 3, (Q (e3S m) j : ℂ) * locPresGrad η pi Dpi (chartF z Q ψ y) j) =
          ∑ j : Fin 3, (Q (e3S m) j : ℂ) * (lam * locVec η u (chartF z Q ψ y) j -
            laplacianOfHess (locHess η u Du D2u (chartF z Q ψ y)) j +
            locPresGrad η pi Dpi (chartF z Q ψ y) j) := by
        simp only [Fin.sum_univ_three]; ring
      change lam * _ - _ + _ - _ + _ = _
      linear_combination h1m - h2m + h3
    rw [hcomb]
    by_cases hK : chartF z Q ψ y ∈ K
    · have hFD : chartF z Q ψ y ∈ D := (chartF_mem_iff_halfSpace3 hmatch (hK_sub hK)).mpr hyH
      ext m; simp only [chartPullVec_apply, F_p]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hy hFD]
    · have hz := hz_all (chartF z Q ψ y) hK
      ext m
      simp only [chartPullVec_apply, F_p, hz.1, hz.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2.2.2,
        smul_zero, laplacianOfHess_zero, sub_zero, add_zero]
  have hae_div_hs : (fun y ↦ divOfGrad (Dv y) - bentStokesDiv ψ Dv y) =ᵐ[μH] g := by
    have hD_ae := hmp.quasiMeasurePreserving.ae ((ae_restrict_iff' hD.measurableSet).mp hae_divD)
    refine (ae_restrict_iff' measurableSet_halfSpace3).mpr ?_
    filter_upwards [hD_ae] with y hy hyH
    rw [divOfGrad_chartPullGrad_sub_bentStokesDiv]
    by_cases hK : chartF z Q ψ y ∈ K
    · exact hy ((chartF_mem_iff_halfSpace3 hmatch (hK_sub hK)).mpr hyH)
    · have hz := hz_all (chartF z Q ψ y) hK
      dsimp only [g]
      rw [hz.2.1, hz.2.2.2.2.2.1, divOfGrad_zero]
  have hsupp_g : ∀ y, y ∉ ball 0 (‖chartFinv z Q ψ z‖ + ρ + 1) → g y = 0 := fun y hy ↦
    (hz_all _ (chartF_support_in_ball z Q hψ_cd hDψ_bd hη.2.2 hy)).2.2.2.2.2.1
  have hint_g : ∫ y in halfSpace3, g y = 0 := by
    rw [chartF_integral_eq hD hψ_cd hmatch hK_sub fun x hx ↦ (hz_all x hx).2.2.2.2.2.1]
    exact hint_divD
  exact ⟨hhess_hs, htr_hs, hcurl_hs, hdiv_hs, hm_v, hm_Dv, hm_D2v, hm_P, hm_g, hm_Dg, hm_Fp,
    hae_mom_hs, hae_div_hs, hsupp_g, hint_g⟩

/-- Uniform $L^q(\mathbb{R}^3_+)$ bounds for the pulled-back boundary-chart Stokes data
$(F_p, g, Dg)$ requiring only $F, u, Du, \pi \in L^q(D)$ (used in both Part A and Part B). -/
theorem boundary_chart_data_bounds {D : Set Euclid3} {q : ℝ} (hD : IsOpen D) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hψ_cd : ContDiff ℝ 1 ψ) (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam₀ : ℝ) (F u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C)
      (pi : Euclid3 → ℂ),
      MemLp F (ENNReal.ofReal q) (volume.restrict D) →
      MemLp u (ENNReal.ofReal q) (volume.restrict D) →
      MemLp Du (ENNReal.ofReal q) (volume.restrict D) →
      MemLp pi (ENNReal.ofReal q) (volume.restrict D) →
      let F_p := chartPullVec z Q ψ (locRhs η lam₀ F u Du pi)
      let g := fun y ↦ locDiv η u (chartF z Q ψ y)
      let Dg := chartPullCov z Q ψ (locDivGrad η u Du)
      let p := ENNReal.ofReal q
      let μD := volume.restrict D
      let μH := volume.restrict halfSpace3
      MemLp F_p p μH ∧ MemLp g p μH ∧ MemLp Dg p μH ∧
      lpNorm F_p p μH ≤
        C * (lpNorm F p μD + (1 + |lam₀|) * lpNorm u p μD + lpNorm Du p μD + lpNorm pi p μD) ∧
      lpNorm g p μH ≤ C * lpNorm u p μD ∧
      lpNorm Dg p μH ≤ C * (lpNorm u p μD + lpNorm Du p μD) ∧
      (∀ y, y ∉ ball 0 (‖chartFinv z Q ψ z‖ + ρ + 1) → g y = 0) := by
  have hη_u : IsSmoothCompactSupportedOn Set.univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  obtain ⟨C₀, hC₀_pos, hdata⟩ := localized_data_bounds_on_domain (D := D) hq hη_u
  have hK_sub : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  refine ⟨18 * C₀, by positivity, fun lam₀ F u Du pi hF hu hDu hpi ↦ ?_⟩
  obtain ⟨hm_rhs, hm_div, hm_divG, hb_rhs, hb_div, hb_divG⟩ :=
    hdata lam₀ F u Du pi hF hu hDu hpi
  have hz_all (x : Euclid3) (hx : x ∉ tsupport η) :=
    loc_vanishes_outside_tsupport (lam₀ := lam₀) (F := F) (u := u) (Du := Du) (D2u := 0)
      (pi := pi) (Dpi := 0) hx
  obtain ⟨hFp_m, hFp_bd⟩ := pullVec_memLp_and_norm hD hq hψ_cd hmatch hK_sub hm_rhs
    fun x hx ↦ (hz_all x hx).2.2.2.2.2.2.2
  obtain ⟨hg_m, hg_eq⟩ := chartF_memLp_pullback hD hψ_cd hmatch hK_sub hm_div
    fun x hx ↦ (hz_all x hx).2.2.2.2.2.1
  obtain ⟨hDg_m, hDg_bd⟩ := pullCov_memLp_and_norm hD hq hψ_cd hDψ_bd hmatch hK_sub hm_divG
    fun x hx ↦ (hz_all x hx).2.2.2.2.2.2.1
  have hsupp_g : ∀ y, y ∉ ball 0 (‖chartFinv z Q ψ z‖ + ρ + 1) →
      locDiv η u (chartF z Q ψ y) = 0 := fun y hy ↦
    (hz_all _ (chartF_support_in_ball z Q hψ_cd hDψ_bd hη.2.2 hy)).2.2.2.2.2.1
  have hnn_F : 0 ≤ lpNorm F (pQS q) (volume.restrict D) := ENNReal.toReal_nonneg
  have hnn_u : 0 ≤ lpNorm u (pQS q) (volume.restrict D) := ENNReal.toReal_nonneg
  have hnn_Du : 0 ≤ lpNorm Du (pQS q) (volume.restrict D) := ENNReal.toReal_nonneg
  have hnn_pi : 0 ≤ lpNorm pi (pQS q) (volume.restrict D) := ENNReal.toReal_nonneg
  have hnn_lam : 0 ≤ (1 + |lam₀|) * lpNorm u (pQS q) (volume.restrict D) := by positivity
  refine ⟨hFp_m, hg_m, hDg_m, ?_, ?_, ?_, hsupp_g⟩
  · nlinarith
  · rw [hg_eq]; nlinarith
  · nlinarith

/-- Pushforward norm recovery on a boundary chart: bounds the $L^q(D)$ norms of
$\eta u, \eta Du, \eta D^2 u, \eta D\pi$ in terms of the pulled-back $L^q(\mathbb{R}^3_+)$
norms and lower-order terms on $D$. -/
theorem boundary_chart_pushforward_bounds {D : Set Euclid3} {q : ℝ} (hD : IsOpen D) (hq : 1 < q)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Euclid3 → Vec3C) (Du : Euclid3 → Mat3C) (D2u : Euclid3 → Hess3C)
      (pi : Euclid3 → ℂ) (Dpi : Euclid3 → Vec3C),
      MemLp u (ENNReal.ofReal q) (volume.restrict D) →
      MemLp Du (ENNReal.ofReal q) (volume.restrict D) →
      MemLp D2u (ENNReal.ofReal q) (volume.restrict D) →
      MemLp pi (ENNReal.ofReal q) (volume.restrict D) →
      MemLp Dpi (ENNReal.ofReal q) (volume.restrict D) →
      let v := chartPullVec z Q ψ (locVec η u)
      let Dv := chartPullGrad z Q ψ (locGrad η u Du)
      let D2v := chartPullHess z Q ψ (locGrad η u Du) (locHess η u Du D2u)
      let P := chartPullCov z Q ψ (locPresGrad η pi Dpi)
      let p := ENNReal.ofReal q
      let μD := volume.restrict D
      let μH := volume.restrict halfSpace3
      lpNorm (fun x ↦ (η x : ℂ) • u x) p μD ≤ C * lpNorm v p μH ∧
      lpNorm (fun x ↦ (η x : ℂ) • Du x) p μD ≤ C * (lpNorm Dv p μH + lpNorm u p μD) ∧
      lpNorm (fun x ↦ (η x : ℂ) • D2u x) p μD ≤
        C * (lpNorm D2v p μH + lpNorm Dv p μH + lpNorm Du p μD + lpNorm u p μD) ∧
      lpNorm (fun x ↦ (η x : ℂ) • Dpi x) p μD ≤ C * (lpNorm P p μH + lpNorm pi p μD) := by
  have hη_u : IsSmoothCompactSupportedOn Set.univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  obtain ⟨C_loc, hCloc_pos, hloc⟩ := lpNorm_smul_eta_le_of_loc (D := D) hq hη_u
  have hK_sub : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  let C : ℝ := max (C_loc + 1) (7000 * (1 + M_lip))
  refine ⟨C, by positivity, fun u Du D2u pi Dpi hu hDu hD2u hpi hDpi ↦ ?_⟩
  set w := locVec η u
  set Dw := locGrad η u Du
  set D2w := locHess η u Du D2u
  set Dp := locPresGrad η pi Dpi
  set v := chartPullVec z Q ψ w
  set Dv := chartPullGrad z Q ψ Dw
  set D2v := chartPullHess z Q ψ Dw D2w
  set P := chartPullCov z Q ψ Dp
  set μD := volume.restrict D
  set p := pQS q
  obtain ⟨hsu, hsDu, hsD2u, hsDpi⟩ := hloc u Du D2u pi Dpi hu hDu hD2u hpi hDpi
  have hz_all (x : Euclid3) (hx : x ∉ tsupport η) :=
    loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (u := u) (Du := Du) (D2u := D2u)
      (pi := pi) (Dpi := Dpi) hx
  obtain ⟨Bη, hBη_pos, hBη0, hBη1, _, _⟩ := smooth_lipschitz_bound hη_u
  have hm_w : MemLp w p μD :=
    memLp_toLp fun j ↦ (lpNorm_real_mul_le_bs hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
      hBη0 (memLp_coord_bs hu j)).1
  have hm_Dw : MemLp Dw p μD :=
    memLp_toLp fun jk ↦
      (lpNorm_real_mul_le_bs hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
        hBη0 (memLp_coord_bs hDu jk)).1.add
      (lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal jk.2).2.1.continuous.aestronglyMeasurable
        (hBη1 jk.2) (memLp_coord_bs hu jk.1)).1
  have hm_D2w : MemLp D2w p μD := by
    have hm2 (k l : Fin 3) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
        |multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) η x| ≤ B := by
      obtain ⟨B, hB⟩ := (hη_u.multiIndexPartialDeriv _).1.exists_bound_of_continuous
        (hη_u.multiIndexPartialDeriv _).2.1.continuous
      exact ⟨max B 0, le_max_right _ _, fun x ↦ (Real.norm_eq_abs _ ▸ hB x).trans (le_max_left _ _)⟩
    choose B2 hB2_nn hB2 using hm2
    exact memLp_toLp fun jkl ↦
      (((lpNorm_real_mul_le_bs hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
        hBη0 (memLp_coord_bs hD2u jkl)).1.add
      (lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal jkl.2.1).2.1.continuous.aestronglyMeasurable
        (hBη1 jkl.2.1) (memLp_coord_bs hDu (jkl.1, jkl.2.2))).1).add
      (lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal jkl.2.2).2.1.continuous.aestronglyMeasurable
        (hBη1 jkl.2.2) (memLp_coord_bs hDu (jkl.1, jkl.2.1))).1).add
      (lpNorm_real_mul_le_bs (hB2_nn jkl.2.1 jkl.2.2)
        (hη_u.multiIndexPartialDeriv _).2.1.continuous.aestronglyMeasurable
        (hB2 jkl.2.1 jkl.2.2) (memLp_coord_bs hu jkl.1)).1
  have hm_Dp : MemLp Dp p μD :=
    memLp_toLp fun k ↦
      (lpNorm_real_mul_le_bs hBη_pos.le hη.2.1.continuous.aestronglyMeasurable
        hBη0 (memLp_coord_bs hDpi k)).1.add
      (lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal k).2.1.continuous.aestronglyMeasurable
        (hBη1 k) hpi).1
  have hm_v : MemLp v p μHsS :=
    (pullVec_memLp_and_norm hD hq hψ_cd hmatch hK_sub hm_w fun x hx ↦ (hz_all x hx).1).1
  have hm_Dv : MemLp Dv p μHsS :=
    pullGrad_memLp hD hψ_cd hDψ_bd hmatch hK_sub hm_Dw fun x hx ↦ (hz_all x hx).2.1
  have hm_D2v : MemLp D2v p μHsS :=
    pullHess_memLp hD hM hψ_cd hDψ_bd hDψ_lip hmatch hK_sub hm_Dw hm_D2w
      (fun x hx ↦ (hz_all x hx).2.1) (fun x hx ↦ (hz_all x hx).2.2.1)
  have hm_P : MemLp P p μHsS :=
    (pullCov_memLp_and_norm hD hq hψ_cd hDψ_bd hmatch hK_sub hm_Dp
      fun x hx ↦ (hz_all x hx).2.2.2.2.1).1
  have hbw := pushVec_lpNorm_le hD hq hψ_cd hmatch hK_sub hm_w hm_v
    fun x hx ↦ (hz_all x hx).1
  have hbDp := pushCov_lpNorm_le hD hq hψ_cd hDψ_bd hmatch hK_sub hm_Dp hm_P
    fun x hx ↦ (hz_all x hx).2.2.2.2.1
  have hbDw := pushGrad_lpNorm_le hD hq hψ_cd hDψ_bd hmatch hK_sub hm_Dw hm_Dv
    fun x hx ↦ (hz_all x hx).2.1
  have hbD2w := pushHess_lpNorm_le hD hq hM hψ_cd hDψ_bd hDψ_lip hmatch hK_sub hm_D2w hm_Dv hm_D2v
    fun x hx ↦ (hz_all x hx).2.2.1
  have hC1 : C_loc ≤ C := by
    have : C_loc + 1 ≤ C := le_max_left _ _
    linarith
  have hC2 : 7000 * (1 + M_lip) ≤ C := le_max_right _ _
  have hnn_v : 0 ≤ lpNorm v p μHsS := ENNReal.toReal_nonneg
  have hnn_Dv : 0 ≤ lpNorm Dv p μHsS := ENNReal.toReal_nonneg
  have hnn_D2v : 0 ≤ lpNorm D2v p μHsS := ENNReal.toReal_nonneg
  have hnn_P : 0 ≤ lpNorm P p μHsS := ENNReal.toReal_nonneg
  have hnn_u : 0 ≤ lpNorm u p μD := ENNReal.toReal_nonneg
  have hnn_Du : 0 ≤ lpNorm Du p μD := ENNReal.toReal_nonneg
  have hnn_pi : 0 ≤ lpNorm pi p μD := ENNReal.toReal_nonneg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsu]; nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- Boundary-chart $L^r$ regularity lift (Part B): if the pulled-back fields agree a.e. on
$\mathbb{R}^3_+$ with $L^r(\mathbb{R}^3_+)$ fields and $u, Du, \pi \in L^r(D)$, then
$\eta u, \eta Du, \eta D^2 u, \eta D\pi \in L^r(D)$. -/
theorem boundary_chart_lift_memLp {D : Set Euclid3} {r : ℝ} (hD : IsOpen D)
    {z : Euclid3} {Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3} {ρ M_lip : ℝ} {ψ : Euc2 → ℝ}
    (hρ : 0 < ρ) (hM : 0 < M_lip) (hψ_cd : ContDiff ℝ 1 ψ)
    (hDψ_bd : ∀ y' : Euc2, ‖fderiv ℝ ψ y'‖ ≤ 1)
    (hDψ_lip : ∀ a b : Euc2, ‖fderiv ℝ ψ a - fderiv ℝ ψ b‖ ≤ M_lip * ‖a - b‖)
    (hmatch : ∀ y : Euclid3, ‖y‖ < ρ → (z + Q y ∈ D ↔ ψ (tangentialCoord y) < verticalCoord y))
    {η : Euclid3 → ℝ} (hη : IsSmoothCompactSupportedOn (ball z (ρ / 2)) η)
    {u v_r : Euclid3 → Vec3C} {Du Dv_r : Euclid3 → Mat3C}
    {D2u D2v_r : Euclid3 → Hess3C} {pi : Euclid3 → ℂ} {Dpi P_r : Euclid3 → Vec3C}
    (hu : MemLp u (ENNReal.ofReal r) (volume.restrict D))
    (hDu : MemLp Du (ENNReal.ofReal r) (volume.restrict D))
    (hpi : MemLp pi (ENNReal.ofReal r) (volume.restrict D))
    (hv : MemLp v_r (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hDv : MemLp Dv_r (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hD2v : MemLp D2v_r (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (hP : MemLp P_r (ENNReal.ofReal r) (volume.restrict halfSpace3))
    (heu : chartPullVec z Q ψ (locVec η u) =ᵐ[volume.restrict halfSpace3] v_r)
    (heDu : chartPullGrad z Q ψ (locGrad η u Du) =ᵐ[volume.restrict halfSpace3] Dv_r)
    (heD2u : chartPullHess z Q ψ (locGrad η u Du) (locHess η u Du D2u)
      =ᵐ[volume.restrict halfSpace3] D2v_r)
    (heP : chartPullCov z Q ψ (locPresGrad η pi Dpi) =ᵐ[volume.restrict halfSpace3] P_r) :
    let μD := volume.restrict D
    let p := ENNReal.ofReal r
    MemLp (fun x ↦ (η x : ℂ) • u x) p μD ∧
    MemLp (fun x ↦ (η x : ℂ) • Du x) p μD ∧
    MemLp (fun x ↦ (η x : ℂ) • D2u x) p μD ∧
    MemLp (fun x ↦ (η x : ℂ) • Dpi x) p μD := by
  intro μD p
  have hη_u : IsSmoothCompactSupportedOn Set.univ η := ⟨hη.1, hη.2.1, subset_univ _⟩
  have hK_sub : tsupport η ⊆ ball z ρ := hη.2.2.trans (ball_subset_ball (by linarith))
  have hz_all (x : Euclid3) (hx : x ∉ tsupport η) :=
    loc_vanishes_outside_tsupport (lam₀ := 0) (F := 0) (u := u) (Du := Du) (D2u := D2u)
      (pi := pi) (Dpi := Dpi) hx
  have hm_v : MemLp (chartPullVec z Q ψ (locVec η u)) p μHsS := hv.ae_eq heu.symm
  have hm_Dv : MemLp (chartPullGrad z Q ψ (locGrad η u Du)) p μHsS := hDv.ae_eq heDu.symm
  have hm_D2v : MemLp (chartPullHess z Q ψ (locGrad η u Du) (locHess η u Du D2u)) p μHsS :=
    hD2v.ae_eq heD2u.symm
  have hm_P : MemLp (chartPullCov z Q ψ (locPresGrad η pi Dpi)) p μHsS := hP.ae_eq heP.symm
  have hm_w : MemLp (locVec η u) p μD :=
    pushVec_memLp hD hψ_cd hmatch hK_sub hm_v fun x hx ↦ (hz_all x hx).1
  have hm_Dw : MemLp (locGrad η u Du) p μD :=
    pushGrad_memLp hD hψ_cd hDψ_bd hmatch hK_sub hm_Dv fun x hx ↦ (hz_all x hx).2.1
  have hm_D2w : MemLp (locHess η u Du D2u) p μD :=
    pushHess_memLp hD hM hψ_cd hDψ_bd hDψ_lip hmatch hK_sub hm_Dv hm_D2v
      fun x hx ↦ (hz_all x hx).2.2.1
  have hm_Dp : MemLp (locPresGrad η pi Dpi) p μD :=
    pushCov_memLp hD hψ_cd hDψ_bd hmatch hK_sub hm_P fun x hx ↦ (hz_all x hx).2.2.2.2.1
  obtain ⟨Bη, hBη_pos, _, hBη1, _, _⟩ := smooth_lipschitz_bound hη_u
  have hm2 (k l : Fin 3) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      |multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex l) η x| ≤ B := by
    obtain ⟨B, hB⟩ := (hη_u.multiIndexPartialDeriv _).1.exists_bound_of_continuous
      (hη_u.multiIndexPartialDeriv _).2.1.continuous
    exact ⟨max B 0, le_max_right _ _, fun x ↦ (Real.norm_eq_abs _ ▸ hB x).trans (le_max_left _ _)⟩
  choose B2 hB2_nn hB2 using hm2
  have hm_Du : MemLp (fun x ↦ (η x : ℂ) • Du x) p μD := by
    have hsplit : (fun x ↦ (η x : ℂ) • Du x) =
        fun x ↦ locGrad η u Du x - WithLp.toLp 2 fun qk : Fin 3 × Fin 3 ↦
          (partialDerivReal qk.2 η x : ℂ) * u x qk.1 := by
      ext x qk; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locGrad_apply]; ring
    rw [hsplit]
    exact hm_Dw.sub (memLp_toLp fun qk ↦
      (lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal qk.2).2.1.continuous.aestronglyMeasurable
        (hBη1 qk.2) (memLp_coord_bs hu qk.1)).1)
  have hm_D2u : MemLp (fun x ↦ (η x : ℂ) • D2u x) p μD := by
    have hsplit : (fun x ↦ (η x : ℂ) • D2u x) =
        fun x ↦ locHess η u Du D2u x - WithLp.toLp 2 fun qkl : Fin 3 × Fin 3 × Fin 3 ↦
          (partialDerivReal qkl.2.1 η x : ℂ) * Du x (qkl.1, qkl.2.2) +
          (partialDerivReal qkl.2.2 η x : ℂ) * Du x (qkl.1, qkl.2.1) +
          (multiIndexPartialDeriv (unitMultiIndex qkl.2.1 + unitMultiIndex qkl.2.2) η x : ℂ) *
            u x qkl.1 := by
      ext x qkl; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locHess_apply]; ring
    rw [hsplit]
    exact hm_D2w.sub (memLp_toLp fun qkl ↦
      ((lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal qkl.2.1).2.1.continuous.aestronglyMeasurable
        (hBη1 qkl.2.1) (memLp_coord_bs hDu (qkl.1, qkl.2.2))).1.add
      (lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal qkl.2.2).2.1.continuous.aestronglyMeasurable
        (hBη1 qkl.2.2) (memLp_coord_bs hDu (qkl.1, qkl.2.1))).1).add
      (lpNorm_real_mul_le_bs (hB2_nn qkl.2.1 qkl.2.2)
        (hη_u.multiIndexPartialDeriv _).2.1.continuous.aestronglyMeasurable
        (hB2 qkl.2.1 qkl.2.2) (memLp_coord_bs hu qkl.1)).1)
  have hm_Dpi : MemLp (fun x ↦ (η x : ℂ) • Dpi x) p μD := by
    have hsplit : (fun x ↦ (η x : ℂ) • Dpi x) =
        fun x ↦ locPresGrad η pi Dpi x - WithLp.toLp 2 fun k : Fin 3 ↦
          (partialDerivReal k η x : ℂ) * pi x := by
      ext x k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, locPresGrad_apply]; ring
    rw [hsplit]
    exact hm_Dp.sub (memLp_toLp fun k ↦
      (lpNorm_real_mul_le_bs hBη_pos.le
        (hη_u.partialDerivReal k).2.1.continuous.aestronglyMeasurable (hBη1 k) hpi).1)
  exact ⟨hm_w, hm_Du, hm_D2u, hm_Dpi⟩

end MainChartStokes

end TauCeti.PDE
