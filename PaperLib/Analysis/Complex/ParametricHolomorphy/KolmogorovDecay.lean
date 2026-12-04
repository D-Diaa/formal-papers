module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.Analysis.Complex.ParametricHolomorphy.Basic
public import PaperLib.Analysis.Complex.ParametricHolomorphy.Majorant
public import PaperLib.Analysis.Complex.ParametricHolomorphy.MultivariateChebyshev
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Algebraic Kolmogorov Width Decay and Sparse Chebyshev Rates for Parametric Holomorphy

This module proves the quantitative approximation theorems for $(b, p, \varepsilon)$-holomorphic
Banach-space-valued maps on `Analysis.paramCube` ($[-1, 1]^{\mathbb{N}}$) using the Stechkin tail
inequalities, multivariate Chebyshev bounds, and Cohen–DeVore $\ell^p$ majorant from
`PaperLib.Analysis.Complex.ParametricHolomorphy.MultivariateChebyshev` and
`PaperLib.Analysis.Complex.ParametricHolomorphy.Majorant`:

1. **Algebraic Kolmogorov $L$-width decay** (`Analysis.kolmogorovWidth_image_paramCube_le`,
   Cohen and DeVore 2015): every $(b, p, \varepsilon)$-holomorphic map into a complex Banach space
   $X$ satisfies $d_L(u([-1, 1]^{\mathbb{N}}))_X \le C (L + 1)^{-(1/p - 1)}$.
2. **Finite-dimensional lower-set Chebyshev $L^\infty$ and $L^2$ approximation rates**
   (`Analysis.exists_lowerSet_chebyshev_approx_truncParamCube`): for every
   $(b, p, \varepsilon)$-holomorphic map into $\mathbb{C}^m$, the real part $\mathrm{Re}\,u$
   admits $n$-term lower-set real Chebyshev approximations on $[-1, 1]^J$ converging at rate
   $n^{-(1/p - 1/2)}$ simultaneously in $L^\infty([-1, 1]^J)$ and $L^2(\mu_J)$.
3. **Hypothesis-sharpness counterexample**
   (`Analysis.exists_coordHolomorphic_bounded_not_kolmogorovWidth_decay`): a globally norm-bounded,
   coordinatewise entire holomorphic map
   $\mathbb{C}^{\mathbb{N}} \to \ell^2(\mathbb{N}; \mathbb{C})$ whose image of
   $[-1, 1]^{\mathbb{N}}$ fails $(L + 1)^{-1}$ Kolmogorov width decay because it lacks continuity
   for the product topology.

## Main declarations

* `Analysis.kolmogorovWidth_image_paramCube_le`
* `Analysis.exists_lowerSet_chebyshev_approx_truncParamCube`
* `Analysis.exists_coordHolomorphic_bounded_not_kolmogorovWidth_decay`
-/

public section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology ComplexInnerProductSpace

namespace Analysis

/-! ### Kolmogorov width decay, lower-set Chebyshev rates, and sharpness -/

/-- **Algebraic Kolmogorov $L$-width decay** (Cohen and DeVore 2015):
every $(b, p, \varepsilon)$-holomorphic map $u \colon \mathbb{R}^{\mathbb{N}} \to X$ into a complex
Banach space $X$ satisfies $d_L(u([-1, 1]^{\mathbb{N}}))_X \le C (L + 1)^{-(1/p - 1)}$ for all
$L \in \mathbb{N}$. -/
theorem kolmogorovWidth_image_paramCube_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {b : ℕ → ℝ} {p ε : ℝ} {u : (ℕ → ℝ) → X}
    (hu : IsBpeHolomorphic b p ε u) :
    ∃ C > (0 : ℝ), ∀ L : ℕ, Metric.kolmogorovWidth ℂ (u '' paramCube) L ≤
      C * ((L : ℝ) + 1) ^ (-(1 / p - 1)) := by
  classical
  obtain ⟨hp0, hp1, hε, hb, hbs, hcont, -, C_ε, hC, hex⟩ := hu
  obtain ⟨B, hB_nn, hB_p, hB_sum, hB_bnd⟩ :=
    exists_cohenDeVore_majorant hp0 hp1 hε hC hb hbs hex
  let S_p : ℝ := ∑' ν : ℕ →₀ ℕ, (B ν) ^ p
  have hSp_nn : 0 ≤ S_p := tsum_nonneg fun ν ↦ Real.rpow_nonneg (hB_nn ν) p
  let C : ℝ := S_p ^ (1 / p) + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith [Real.rpow_nonneg hSp_nn (1 / p)]
  refine ⟨C, hC_pos, fun L ↦ ?_⟩
  obtain ⟨Λ, hΛ_card, -, htail_le⟩ :=
    exists_finset_card_le_tsum_compl_le hp0 hp1 hB_nn hB_p L
  have h_unif : ∀ δ > (0 : ℝ), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ y ∈ paramCube,
      ‖u y - u (paramZeroPad m (fun j : Fin m ↦ y j.1))‖ ≤ δ := by
    intro δ hδ
    have hcomp : IsCompact paramCube := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcover : ∀ y ∈ paramCube, ∃ (N : ℕ) (η : ℝ), 0 < η ∧
        ∀ z ∈ paramCube, (∀ j < N, |z j - y j| < η) → ‖u z - u y‖ < δ / 2 := by
      intro y hy
      have hc : ContinuousWithinAt u paramCube y := hcont y hy
      have hU : {z : ℕ → ℝ | ‖u z - u y‖ < δ / 2} ∈ nhdsWithin y paramCube := by
        have hmem : u ⁻¹' Metric.ball (u y) (δ / 2) ∈ nhdsWithin y paramCube :=
          hc (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
        filter_upwards [hmem] with z hz
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      obtain ⟨t, ht_open, hy_t, ht_sub⟩ := mem_nhdsWithin.mp hU
      obtain ⟨I, u_i, hu_open, hI_sub⟩ := (isOpen_pi_iff.mp ht_open) y hy_t
      let N : ℕ := if hne : I.Nonempty then I.sup id + 1 else 0
      have h_η : ∀ i ∈ I, ∃ η_i > (0 : ℝ), Metric.ball (y i) η_i ⊆ u_i i := fun i hi ↦
        Metric.isOpen_iff.mp (hu_open i hi).1 (y i) (hu_open i hi).2
      choose η_i hη_pos hη_sub using h_η
      let η : ℝ := if hne : I.Nonempty then
        I.inf' hne (fun i ↦ if hi : i ∈ I then η_i i hi else 1) else 1
      have hη_gt0 : 0 < η := by
        dsimp [η]
        split_ifs with hne
        · rw [Finset.lt_inf'_iff]; intro i hi
          rw [dite_eq_left hi]
          exact hη_pos i hi
        · norm_num
      refine ⟨N, η, hη_gt0, fun z hz hclose ↦ ?_⟩
      have hz_mem : z ∈ Set.pi (I : Set ℕ) u_i := by
        intro i hi
        have hne : I.Nonempty := ⟨i, hi⟩
        have hiN : i < N := by
          have hNeq : N = I.sup id + 1 := by simp [N, hne]
          rw [hNeq]
          exact (Finset.le_sup (f := id) hi).trans_lt (Nat.lt_succ_self _)
        have hlt_η : |z i - y i| < η := hclose i hiN
        have hle_i : η ≤ η_i i hi := by
          have hηeq : η = I.inf' hne (fun j ↦ if hj : j ∈ I then η_i j hj else 1) := by
            simp [η, hne]
          rw [hηeq]
          have h1 := Finset.inf'_le (fun j ↦ if hj : j ∈ I then η_i j hj else 1) hi
          have h2 : (if hj : i ∈ I then η_i i hj else 1) = η_i i hi := dite_eq_left hi
          exact h1.trans_eq h2
        exact hη_sub i hi (by simpa [Metric.mem_ball, Real.dist_eq] using hlt_η.trans_le hle_i)
      exact ht_sub ⟨hI_sub hz_mem, hz⟩
    choose N_of η_of hη_of_pos h_of_sub using hcover
    let openSet : (ℕ → ℝ) → Set (ℕ → ℝ) := fun y ↦
      if hy : y ∈ paramCube then {z : ℕ → ℝ | ∀ j < N_of y hy, |z j - y j| < η_of y hy} else ∅
    have h_isOpen : ∀ y ∈ paramCube, IsOpen (openSet y) := fun y hy ↦ by
      dsimp [openSet]
      rw [dite_eq_left hy]
      have heq : {z : ℕ → ℝ | ∀ j < N_of y hy, |z j - y j| < η_of y hy} =
          Set.pi ((Finset.range (N_of y hy) : Finset ℕ) : Set ℕ)
            (fun j ↦ Metric.ball (y j) (η_of y hy)) := by
        ext z; simp [Metric.mem_ball, Real.dist_eq]
      rw [heq]
      exact isOpen_set_pi (Finset.finite_toSet _) fun j _ ↦ Metric.isOpen_ball
    have h_cov : paramCube ⊆ ⋃ y ∈ paramCube, openSet y := fun y hy ↦
      Set.mem_iUnion₂.mpr ⟨y, hy, by
        dsimp [openSet]; rw [dite_eq_left hy]
        intro j _; simpa using hη_of_pos y hy⟩
    obtain ⟨b', hb'_sub, hb'_fin, hb'_cov⟩ := hcomp.elim_finite_subcover_image h_isOpen h_cov
    let F : Finset (ℕ → ℝ) := hb'_fin.toFinset
    let m₀ : ℕ := F.sup (fun y ↦ if hy : y ∈ paramCube then N_of y hy else 0)
    refine ⟨m₀, fun m hm y hy ↦ ?_⟩
    have hy_mem_cov := hb'_cov hy
    rcases Set.mem_iUnion₂.mp hy_mem_cov with ⟨y₀, hy₀_b', hy_open⟩
    have hy₀_cube : y₀ ∈ paramCube := hb'_sub hy₀_b'
    have hy₀_F : y₀ ∈ F := hb'_fin.mem_toFinset.mpr hy₀_b'
    have hN_le : N_of y₀ hy₀_cube ≤ m := by
      have h1 : (if hy : y₀ ∈ paramCube then N_of y₀ hy else 0) ≤ m₀ :=
        Finset.le_sup (f := fun y ↦ if hy : y ∈ paramCube then N_of y hy else 0) hy₀_F
      rw [dite_eq_left hy₀_cube] at h1
      exact h1.trans hm
    have hy_close : ∀ j < N_of y₀ hy₀_cube, |y j - y₀ j| < η_of y₀ hy₀_cube := by
      dsimp [openSet] at hy_open
      rwa [dite_eq_left hy₀_cube] at hy_open
    have hypad_cube : paramZeroPad m (fun j : Fin m ↦ y j.1) ∈ paramCube :=
      paramZeroPad_mem_paramCube (mem_truncParamCube.mpr fun j ↦ mem_paramCube.mp hy j.1)
    have hypad_close : ∀ j < N_of y₀ hy₀_cube,
        |paramZeroPad m (fun j : Fin m ↦ y j.1) j - y₀ j| < η_of y₀ hy₀_cube := fun j hj ↦ by
      rw [paramZeroPad_apply_of_lt _ (hj.trans_le hN_le)]
      exact hy_close j hj
    have h1 := h_of_sub y₀ hy₀_cube y hy hy_close
    have h2 := h_of_sub y₀ hy₀_cube _ hypad_cube hypad_close
    have htri : ‖u y - u (paramZeroPad m (fun j : Fin m ↦ y j.1))‖ ≤
        ‖u y - u y₀‖ + ‖u y₀ - u (paramZeroPad m (fun j : Fin m ↦ y j.1))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (u y₀) _] at htri
    linarith
  let rate : ℝ := ((L : ℝ) + 1) ^ (-(1 / p - 1))
  have hrate_pos : 0 < rate := Real.rpow_pos_of_pos (by positivity) _
  have h_delta : Metric.kolmogorovWidth ℂ (u '' paramCube) L ≤
      S_p ^ (1 / p) * rate + rate := by
    obtain ⟨m₀, hm₀⟩ := h_unif rate hrate_pos
    let MΛ : ℕ := Λ.sup (fun ν ↦ ν.support.sup id + 1)
    let m : ℕ := max m₀ MΛ
    have hm_ge_m0 : m₀ ≤ m := le_max_left m₀ MΛ
    obtain ⟨ρ, hρ⟩ := exists_isBpeAdmissible hb hε
    obtain ⟨uExt, hext, hcont_ext, hdiff_ext, hbnd_ext⟩ := hex ρ hρ
    let r : Fin m → ℝ := fun j ↦ (1 + ρ j.1) / 2
    have hr1 : ∀ j : Fin m, 1 < r j := fun j ↦ by dsimp [r]; linarith [hρ.1 j.1]
    have hrρ : ∀ j : Fin m, r j < ρ j.1 := fun j ↦ by dsimp [r]; linarith [hρ.1 j.1]
    have hmap_K := embedPoly_mapsTo_closed hρ.1 fun j ↦ (hrρ j).le
    have hmap_E := embedPoly_mapsTo_open hρ.1 hr1 fun j ↦ (hrρ j).le
    let G : (Fin m → ℂ) → X := fun z ↦ uExt (embedPoly m z)
    have hG_cont : ContinuousOn G
        (Set.pi Set.univ fun j : Fin m ↦ Complex.closedBernsteinEllipse (r j)) :=
      hcont_ext.comp (continuous_embedPoly m).continuousOn hmap_K
    have hG_diff : ∀ z ∈ Set.pi Set.univ fun j : Fin m ↦ Complex.bernsteinEllipse (r j),
        ∀ j : Fin m, DifferentiableAt ℂ (fun ζ ↦ G (Function.update z j ζ)) (z j) :=
      fun z hz j ↦ embedPoly_update_differentiableAt hρ.1 hr1 (fun j ↦ (hrρ j).le) hdiff_ext hz j
    have hG_bnd : ∀ z ∈ Set.pi Set.univ fun j : Fin m ↦ Complex.bernsteinEllipse (r j),
        ‖G z‖ ≤ C_ε := fun z hz ↦ hbnd_ext _ (hmap_E hz)
    have hG_real : Set.EqOn
        (fun y : Fin m → ℝ ↦ u (paramZeroPad m y))
        (fun y : Fin m → ℝ ↦ G (fun j ↦ (y j : ℂ)))
        (truncParamCube m) := fun y hy ↦ by
      have hp := hext (paramZeroPad m y) (paramZeroPad_mem_paramCube hy)
      dsimp [G]; rw [embedPoly_ofReal_eq_paramZeroPad, hp]
    obtain ⟨-, hm_sum⟩ :=
      norm_multiChebyshevCoeff_le_and_hasSum m r hr1 G C_ε hC.le hG_cont hG_diff hG_bnd
    let c_m : (Fin m → ℕ) → X := fun μ ↦
      multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ u (paramZeroPad m y)) μ
    have hcm_eq : ∀ μ : Fin m → ℕ,
        c_m μ = multiChebyshevCoeff m (fun y : Fin m → ℝ ↦ G (fun j ↦ (y j : ℂ))) μ :=
      fun μ ↦ multiChebyshevCoeff_congr hG_real μ
    let Λ_m : Finset (Fin m → ℕ) := Λ.image (finsuppToFin (m := m))
    let V : Submodule ℂ X := Submodule.span ℂ ((Λ_m.image c_m : Finset X) : Set X)
    have hV_rank : Module.rank ℂ V ≤ (L : Cardinal) := by
      have h1 : Module.rank ℂ V ≤ ((Λ_m.image c_m).card : Cardinal) :=
        (rank_span_le ((Λ_m.image c_m : Finset X) : Set X)).trans_eq (by simp)
      have h2 : (Λ_m.image c_m).card ≤ Λ.card :=
        Finset.card_image_le.trans Finset.card_image_le
      exact h1.trans (Nat.cast_le.mpr (h2.trans hΛ_card))
    refine Metric.kolmogorovWidth_le_of_forall_infDist_le hV_rank (by positivity) ?_
    rintro _ ⟨y, hy, rfl⟩
    let y_fin : Fin m → ℝ := fun j ↦ y j.1
    have hy_fin : y_fin ∈ truncParamCube m :=
      mem_truncParamCube.mpr fun j ↦ mem_paramCube.mp hy j.1
    let approx : X := ∑ μ ∈ Λ_m,
      ((∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ j)).eval (y_fin j)) : ℝ) • c_m μ
    have happrox_mem : approx ∈ V := by
      refine Submodule.sum_mem V fun μ hμ ↦ Submodule.smul_mem V _ ?_
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem c_m hμ))
    have hdist_le : Metric.infDist (u y) (V : Set X) ≤ ‖u y - approx‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem happrox_mem
    have h1 : ‖u y - u (paramZeroPad m y_fin)‖ ≤ rate := hm₀ m hm_ge_m0 y hy
    obtain ⟨hsumm_y, hhas_y⟩ := hm_sum y_fin hy_fin
    have hhas_cm : HasSum (fun μ : Fin m → ℕ ↦
        (∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ j)).eval (y_fin j)) • c_m μ)
        (u (paramZeroPad m y_fin)) := by
      have hGu : G (fun j ↦ (y_fin j : ℂ)) = u (paramZeroPad m y_fin) :=
        (hG_real hy_fin).symm
      rw [← hGu]
      exact hhas_y.congr_fun fun μ ↦ by rw [hcm_eq μ]
    have hsumm_cm : Summable (fun μ : Fin m → ℕ ↦
        (∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ j)).eval (y_fin j)) • c_m μ) :=
      hhas_cm.summable
    have hsumm_norm_cm : Summable (fun μ : Fin m → ℕ ↦
        ‖(∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ j)).eval (y_fin j)) • c_m μ‖) :=
      hsumm_y.congr fun μ ↦ by rw [hcm_eq μ]
    have h_diff_eq : u (paramZeroPad m y_fin) - approx =
        ∑' μ : {μ : Fin m → ℕ // μ ∉ Λ_m},
          (∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ.1 j)).eval (y_fin j)) • c_m μ.1 := by
      rw [← hhas_cm.tsum_eq, ← hsumm_cm.sum_add_tsum_compl (s := Λ_m)]
      have h_eq_sum : (∑ μ ∈ Λ_m,
          (∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ j)).eval (y_fin j)) • c_m μ) = approx :=
        rfl
      rw [h_eq_sum]; abel
    let finToFinsupp : (Fin m → ℕ) → (ℕ →₀ ℕ) := fun μ ↦
      (Finsupp.equivFunOnFinite.symm μ).embDomain ⟨Fin.val, Fin.val_injective⟩
    have hfin_inj : Function.Injective finToFinsupp := by
      intro μ₁ μ₂ heq
      ext j
      have h1 := congrArg (fun f : ℕ →₀ ℕ ↦ f j.1) heq
      dsimp [finToFinsupp] at h1
      change (Finsupp.embDomain ⟨Fin.val, Fin.val_injective⟩ (Finsupp.equivFunOnFinite.symm μ₁))
          ((⟨Fin.val, Fin.val_injective⟩ : Fin m ↪ ℕ) j) =
        (Finsupp.embDomain ⟨Fin.val, Fin.val_injective⟩ (Finsupp.equivFunOnFinite.symm μ₂))
          ((⟨Fin.val, Fin.val_injective⟩ : Fin m ↪ ℕ) j) at h1
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self] at h1
      simpa using h1
    have hfin_supp : ∀ μ : Fin m → ℕ, ∀ j ∈ (finToFinsupp μ).support, j < m := by
      intro μ j hj
      rw [Finsupp.mem_support_iff] at hj
      by_contra hnot
      rw [Finsupp.embDomain_of_notMem_range] at hj
      · exact hj rfl
      · rintro ⟨i, hi⟩; exact hnot (hi ▸ i.2)
    have hfin_left : ∀ μ : Fin m → ℕ, finsuppToFin (m := m) (finToFinsupp μ) = μ := fun μ ↦ by
      ext j; rw [finsuppToFin_apply]; dsimp [finToFinsupp]
      change (Finsupp.embDomain ⟨Fin.val, Fin.val_injective⟩ (Finsupp.equivFunOnFinite.symm μ))
          ((⟨Fin.val, Fin.val_injective⟩ : Fin m ↪ ℕ) j) = μ j
      rw [Finsupp.embDomain_apply_self]; simp
    have hfin_not_mem : ∀ μ : Fin m → ℕ, μ ∉ Λ_m → finToFinsupp μ ∉ Λ := by
      intro μ hμ hmem
      exact hμ (Finset.mem_image.mpr ⟨finToFinsupp μ, hmem, hfin_left μ⟩)
    have h_term_le : ∀ μ : {μ : Fin m → ℕ // μ ∉ Λ_m},
        ‖(∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ.1 j)).eval (y_fin j)) • c_m μ.1‖ ≤
          B (finToFinsupp μ.1) := fun μ ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      have hT : |∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ.1 j)).eval (y_fin j)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦
          Polynomial.Chebyshev.abs_eval_T_real_le_one (μ.1 j)
            (abs_le.mpr (mem_truncParamCube.mp hy_fin j))
      calc |∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ.1 j)).eval (y_fin j)| * ‖c_m μ.1‖
          ≤ 1 * ‖c_m μ.1‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg _)
        _ = ‖c_m (finsuppToFin (finToFinsupp μ.1))‖ := by rw [one_mul, hfin_left μ.1]
        _ ≤ B (finToFinsupp μ.1) := hB_bnd (finToFinsupp μ.1) m (hfin_supp μ.1)
    let embed_sub : {μ : Fin m → ℕ // μ ∉ Λ_m} → {ν : ℕ →₀ ℕ // ν ∉ Λ} := fun μ ↦
      ⟨finToFinsupp μ.1, hfin_not_mem μ.1 μ.2⟩
    have hembed_inj : Function.Injective embed_sub := fun μ₁ μ₂ h ↦
      Subtype.ext (hfin_inj (congrArg Subtype.val h))
    have h2 : ‖u (paramZeroPad m y_fin) - approx‖ ≤ S_p ^ (1 / p) * rate := by
      rw [h_diff_eq]
      calc ‖∑' μ : {μ : Fin m → ℕ // μ ∉ Λ_m},
              (∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ.1 j)).eval (y_fin j)) • c_m μ.1‖
          ≤ ∑' μ : {μ : Fin m → ℕ // μ ∉ Λ_m},
              ‖(∏ j : Fin m, (Polynomial.Chebyshev.T ℝ (μ.1 j)).eval (y_fin j)) • c_m μ.1‖ :=
            norm_tsum_le_tsum_norm (hsumm_norm_cm.subtype _)
        _ ≤ ∑' μ : {μ : Fin m → ℕ // μ ∉ Λ_m}, B (finToFinsupp μ.1) := by
            refine (hsumm_norm_cm.subtype _).tsum_le_tsum h_term_le ?_
            exact (hB_sum.subtype _).comp_injective hembed_inj
        _ ≤ ∑' ν : {ν : ℕ →₀ ℕ // ν ∉ Λ}, B ν.1 :=
            ((hB_sum.subtype _).comp_injective hembed_inj).tsum_le_tsum_of_inj
              embed_sub hembed_inj (fun ν _ ↦ hB_nn ν.1) (fun _ ↦ le_rfl) (hB_sum.subtype _)
        _ ≤ S_p ^ (1 / p) * rate := htail_le
    have htri : ‖u y - approx‖ ≤ ‖u y - u (paramZeroPad m y_fin)‖ +
        ‖u (paramZeroPad m y_fin) - approx‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    exact hdist_le.trans (htri.trans (by linarith))
  exact h_delta.trans_eq (by dsimp [C, rate]; ring)

/-- **Finite-dimensional lower-set real Chebyshev $L^\infty$ and $L^2$ approximation rates**:
any $(b, p, \varepsilon)$-holomorphic map $u \colon \mathbb{R}^{\mathbb{N}} \to \mathbb{C}^m$
has real part $\mathrm{Re}\,u$ admitting $n$-term lower-set real Chebyshev approximations on
$[-1, 1]^J$ converging at rate $n^{-(1/p - 1/2)}$ in both $L^\infty$ and $L^2(\mu_J)$. -/
theorem exists_lowerSet_chebyshev_approx_truncParamCube (m J : ℕ) {b : ℕ → ℝ} {p ε : ℝ}
    {u : (ℕ → ℝ) → EuclideanSpace ℂ (Fin m)} (hu : IsBpeHolomorphic b p ε u) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∃ (Λ : Finset (Fin J → ℕ)) (c : (Fin J → ℕ) → Fin m → ℝ),
        Λ.card ≤ n ∧ IsLowerSet (Λ : Set (Fin J → ℕ)) ∧ (∀ ν ∈ Λ, ∑ j, ν j < n) ∧
        (∀ y ∈ truncParamCube J,
          ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
              ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ≤
            C * (n : ℝ) ^ (-(1 / p - 1 / 2))) ∧
        (∫ y : Fin J → ℝ,
          ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
              ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ^ 2
            ∂(truncParamMeasure J) ≤ C ^ 2 * (n : ℝ) ^ (-(2 * (1 / p - 1 / 2)))) := by
  obtain ⟨hp0, hp1, hε, hb, hbs, hcont, -, C_ε, hC, hex⟩ := hu
  obtain ⟨ρ, hρ⟩ := exists_isBpeAdmissible hb hε
  obtain ⟨uExt, hext, hcont_ext, hdiff_ext, hbnd_ext⟩ := hex ρ hρ
  let r : Fin J → ℝ := fun j ↦ (1 + ρ j.1) / 2
  have hr1 : ∀ j : Fin J, 1 < r j := fun j ↦ by dsimp [r]; linarith [hρ.1 j.1]
  have hrρ : ∀ j : Fin J, r j < ρ j.1 := fun j ↦ by dsimp [r]; linarith [hρ.1 j.1]
  have hmap_K := embedPoly_mapsTo_closed hρ.1 fun j ↦ (hrρ j).le
  have hmap_E := embedPoly_mapsTo_open hρ.1 hr1 fun j ↦ (hrρ j).le
  let G : (Fin J → ℂ) → EuclideanSpace ℂ (Fin m) := fun z ↦ uExt (embedPoly J z)
  have hG_cont : ContinuousOn G
      (Set.pi Set.univ fun j : Fin J ↦ Complex.closedBernsteinEllipse (r j)) :=
    hcont_ext.comp (continuous_embedPoly J).continuousOn hmap_K
  have hG_diff : ∀ z ∈ Set.pi Set.univ fun j : Fin J ↦ Complex.bernsteinEllipse (r j),
      ∀ j : Fin J, DifferentiableAt ℂ (fun ζ ↦ G (Function.update z j ζ)) (z j) :=
    fun z hz j ↦ embedPoly_update_differentiableAt hρ.1 hr1 (fun j ↦ (hrρ j).le) hdiff_ext hz j
  have hG_bnd : ∀ z ∈ Set.pi Set.univ fun j : Fin J ↦ Complex.bernsteinEllipse (r j),
      ‖G z‖ ≤ C_ε := fun z hz ↦ hbnd_ext _ (hmap_E hz)
  have hG_real : ∀ y ∈ truncParamCube J, G (fun j ↦ (y j : ℂ)) = u (paramZeroPad J y) :=
    fun y hy ↦ by
      have hp := hext (paramZeroPad J y) (paramZeroPad_mem_paramCube hy)
      dsimp [G]; rw [embedPoly_ofReal_eq_paramZeroPad, hp]
  obtain ⟨hm_bnd, hm_sum⟩ :=
    norm_multiChebyshevCoeff_le_and_hasSum J r hr1 G C_ε hC.le hG_cont hG_diff hG_bnd
  let d_coeff : (Fin J → ℕ) → EuclideanSpace ℂ (Fin m) := fun ν ↦
    multiChebyshevCoeff J (fun y : Fin J → ℝ ↦ G (fun j ↦ (y j : ℂ))) ν
  let B : (Fin J → ℕ) → ℝ := fun ν ↦ C_ε * (2 : ℝ) ^ J * ∏ j : Fin J, (r j) ^ (-(ν j : ℤ))
  have hB_nn : ∀ ν, 0 ≤ B ν := fun ν ↦
    mul_nonneg (mul_nonneg hC.le (by positivity))
      (Finset.prod_nonneg fun j _ ↦ zpow_nonneg (zero_lt_one.trans (hr1 j)).le _)
  have hB_anti : Antitone B := fun ν₁ ν₂ hν ↦ by
    dsimp [B]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (by positivity))
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro j _; exact zpow_nonneg (zero_lt_one.trans (hr1 j)).le _
    · intro j _
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
      exact pow_le_pow_of_le_one (inv_nonneg.mpr (zero_lt_one.trans (hr1 j)).le)
        (inv_le_one_of_one_le₀ (hr1 j).le) (hν j)
  have hd_le_B : ∀ ν : Fin J → ℕ, ‖d_coeff ν‖ ≤ B ν := fun ν ↦ by
    have h2 : (2 : ℝ) ^ ({j : Fin J | ν j ≠ 0}.toFinset.card) ≤ (2 : ℝ) ^ J := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      calc ({j : Fin J | ν j ≠ 0}.toFinset.card) ≤ (Finset.univ : Finset (Fin J)).card :=
            Finset.card_le_univ _
        _ = J := Fintype.card_fin J
    refine (hm_bnd ν).trans ?_
    dsimp [B]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le)
      (Finset.prod_nonneg fun j _ ↦ zpow_nonneg (zero_lt_one.trans (hr1 j)).le _)
  let q : ℝ := 2 * p / (2 + p)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (by linarith)]; linarith
  have h_inv_q : 1 / q - 1 = 1 / p - 1 / 2 := by
    dsimp [q]; field_simp [hp0.ne']; ring
  have hB_q_summ : Summable (fun ν : Fin J → ℕ ↦ (B ν) ^ q) := by
    have hprod_q : Summable (fun ν : Fin J → ℕ ↦
        (C_ε * (2 : ℝ) ^ J) ^ q * ∏ j : Fin J, ((r j) ^ q)⁻¹ ^ (ν j)) :=
      (summable_prod_inv_pow (fun j : Fin J ↦ (r j) ^ q) fun j ↦
        Real.one_lt_rpow (hr1 j) hq0).mul_left ((C_ε * (2 : ℝ) ^ J) ^ q)
    refine hprod_q.congr fun ν ↦ ?_
    dsimp [B]
    rw [Real.mul_rpow (mul_nonneg hC.le (by positivity))
      (Finset.prod_nonneg fun _ _ ↦ zpow_nonneg (zero_lt_one.trans (hr1 _)).le _),
      prod_rpow_eq_finset Finset.univ (fun _ _ ↦ zpow_nonneg (zero_lt_one.trans (hr1 _)).le _) q]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_intCast, ← Real.rpow_mul (zero_lt_one.trans (hr1 j)).le,
      ← Real.rpow_neg (zero_lt_one.trans (hr1 j)).le, ← Real.rpow_natCast,
      ← Real.rpow_mul (zero_lt_one.trans (hr1 j)).le]
    push_cast; ring_nf
  let S_q : ℝ := ∑' ν : Fin J → ℕ, (B ν) ^ q
  have hSq_nn : 0 ≤ S_q := tsum_nonneg fun ν ↦ Real.rpow_nonneg (hB_nn ν) q
  let C : ℝ := S_q ^ (1 / q) + 1
  have hC_pos : 0 < C := by dsimp [C]; linarith [Real.rpow_nonneg hSq_nn (1 / q)]
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩
  obtain ⟨Λ, hΛ_card, hΛ_lower, hΛ_deg, hB_summ, htail_le⟩ :=
    exists_lowerSet_card_le_tsum_compl_le hq0 hq1 hB_nn hB_anti hB_q_summ hn
  let c : (Fin J → ℕ) → Fin m → ℝ := fun ν k ↦ (d_coeff ν k).re
  have h_linf : ∀ y ∈ truncParamCube J,
      ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ≤
        C * (n : ℝ) ^ (-(1 / p - 1 / 2)) := by
    intro y hy
    obtain ⟨hsumm_y, hhas_y⟩ := hm_sum y hy
    have hre_proj : ∀ k : Fin m, (u (paramZeroPad J y) k).re =
        ∑' ν : Fin J → ℕ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j) := by
      intro k
      let proj_k : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) k).comp
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ ℂ)).toContinuousLinearMap
      have hhas_k := proj_k.hasSum hhas_y
      have hhas_re := Complex.reCLM.hasSum hhas_k
      rw [hG_real y hy] at hhas_re
      have hts := hhas_re.tsum_eq.symm
      refine hts.trans (tsum_congr fun ν ↦ ?_)
      simp only [Complex.reCLM_apply, proj_k, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_apply,
        ContinuousLinearMap.proj_apply]
      change (((∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) •
          d_coeff ν).ofLp k).re = _
      rw [PiLp.smul_apply, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    have h_norm_re : ∀ v : EuclideanSpace ℂ (Fin m),
        ‖WithLp.toLp 2 (fun k : Fin m ↦ (v k).re)‖ ≤ ‖v‖ := by
      intro v
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      change ((v k).re) ^ 2 ≤ ‖v k‖ ^ 2
      have hsq : ((v k).re) ^ 2 ≤ ((v k).re) ^ 2 + ((v k).im) ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have hnorm : ‖v k‖ ^ 2 = (v k).re ^ 2 + (v k).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      linarith
    let err_term : (Fin J → ℕ) → EuclideanSpace ℝ (Fin m) := fun ν ↦
      (∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) •
        WithLp.toLp 2 (fun k : Fin m ↦ c ν k)
    have h_summ_err_norm : Summable (fun ν : Fin J → ℕ ↦ ‖err_term ν‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_) hsumm_y
      dsimp [err_term]
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (h_norm_re (d_coeff ν)) (abs_nonneg _)
    have h_summ_err : Summable err_term := Summable.of_norm h_summ_err_norm
    have h_diff_eq : WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) =
        ∑' ν : {ν // ν ∉ Λ}, err_term ν.1 := by
      ext k
      let proj_k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).toContinuousLinearMap
      have hk_summ : Summable (fun ν : Fin J → ℕ ↦ (err_term ν) k) :=
        proj_k.summable h_summ_err
      have hk_eq : (∑' ν : Fin J → ℕ, (err_term ν) k) = (u (paramZeroPad J y) k).re := by
        rw [hre_proj k]
        refine tsum_congr fun ν ↦ ?_
        simp only [err_term, PiLp.smul_apply, smul_eq_mul]; ring
      have hsum_k : (∑ ν ∈ Λ, (err_term ν) k) =
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        simp only [err_term, PiLp.smul_apply, smul_eq_mul]; ring
      have htsum_k : (∑' ν : {ν // ν ∉ Λ}, (err_term ν.1) k) =
          (∑' ν : {ν // ν ∉ Λ}, err_term ν.1) k := by
        have hp := proj_k.map_tsum (h_summ_err.subtype (fun ν ↦ ν ∉ Λ))
        exact hp.symm
      change (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j) =
        (∑' ν : {ν // ν ∉ Λ}, err_term ν.1) k
      rw [← hk_eq, ← hk_summ.sum_add_tsum_compl (s := Λ), hsum_k]
      have hcompl_eq : (∑' x : ↑(↑Λ : Set (Fin J → ℕ))ᶜ, (err_term ↑x) k) =
          ∑' (ν : {ν // ν ∉ Λ}), (err_term ν.1) k := by
        refine tsum_congr fun _ ↦ rfl
      rw [hcompl_eq, htsum_k]
      ring
    rw [h_diff_eq]
    have h_norm_tsum := norm_tsum_le_tsum_norm (h_summ_err_norm.subtype (fun ν ↦ ν ∉ Λ))
    have h_term_le : ∀ ν : {ν // ν ∉ Λ}, ‖err_term ν.1‖ ≤ B ν.1 := fun ν ↦ by
      dsimp [err_term]
      rw [norm_smul, Real.norm_eq_abs]
      have hT : |∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν.1 j)).eval (y j)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun j _ ↦ abs_nonneg _) fun j _ ↦
          Polynomial.Chebyshev.abs_eval_T_real_le_one (ν.1 j)
            (abs_le.mpr (mem_truncParamCube.mp hy j))
      calc |∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν.1 j)).eval (y j)| *
            ‖WithLp.toLp 2 (fun k : Fin m ↦ c ν.1 k)‖
          ≤ 1 * ‖d_coeff ν.1‖ := mul_le_mul hT (h_norm_re (d_coeff ν.1)) (norm_nonneg _) zero_le_one
        _ ≤ B ν.1 := by simpa using hd_le_B ν.1
    have h_sum_le := Summable.tsum_le_tsum h_term_le (h_summ_err_norm.subtype (fun ν ↦ ν ∉ Λ))
      (hB_summ.subtype (fun ν ↦ ν ∉ Λ))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h_rate : ((n : ℝ) + 1) ^ (-(1 / q - 1)) ≤ (n : ℝ) ^ (-(1 / p - 1 / 2)) := by
      rw [h_inv_q, Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) ?_
      refine Real.rpow_le_rpow hn_pos.le (by linarith) ?_
      rw [← h_inv_q]; exact sub_nonneg.mpr ((one_le_div hq0).mpr hq1.le)
    calc ‖∑' ν : {ν // ν ∉ Λ}, err_term ν.1‖
        ≤ ∑' ν : {ν // ν ∉ Λ}, ‖err_term ν.1‖ := h_norm_tsum
      _ ≤ ∑' ν : {ν // ν ∉ Λ}, B ν.1 := h_sum_le
      _ ≤ S_q ^ (1 / q) * ((n : ℝ) + 1) ^ (-(1 / q - 1)) := htail_le
      _ ≤ S_q ^ (1 / q) * (n : ℝ) ^ (-(1 / p - 1 / 2)) :=
          mul_le_mul_of_nonneg_left h_rate (Real.rpow_nonneg hSq_nn _)
      _ ≤ C * (n : ℝ) ^ (-(1 / p - 1 / 2)) := by
          gcongr; dsimp [C]; linarith
  refine ⟨Λ, c, hΛ_card, hΛ_lower, hΛ_deg, h_linf, ?_⟩
  have h_bound_sq : ∀ᵐ y ∂(truncParamMeasure J),
      ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ^ 2 ≤
        C ^ 2 * (n : ℝ) ^ (-(2 * (1 / p - 1 / 2))) := by
    filter_upwards [ae_mem_truncParamCube J] with y hy
    have h1 := h_linf y hy
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / p - 1 / 2))),
      ← Real.rpow_mul hn_pos.le]
    push_cast; ring_nf
  have h_int_const : Integrable (fun _ : Fin J → ℝ ↦
      C ^ 2 * (n : ℝ) ^ (-(2 * (1 / p - 1 / 2)))) (truncParamMeasure J) :=
    integrable_const _
  have h_cont_f : ContinuousOn (fun y : Fin J → ℝ ↦
      ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ^ 2)
      (truncParamCube J) := by
    have hcu : ContinuousOn (fun y : Fin J → ℝ ↦ u (paramZeroPad J y)) (truncParamCube J) :=
      hcont.comp (continuous_paramZeroPad J).continuousOn fun _ hy ↦ paramZeroPad_mem_paramCube hy
    have hcomp_k : ∀ k : Fin m, ContinuousOn (fun y : Fin J → ℝ ↦
        (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))
        (truncParamCube J) := fun k ↦ by
      let proj_k : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m ↦ ℂ) k).comp
          (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin m ↦ ℂ)).toContinuousLinearMap
      have h1 : ContinuousOn (fun y : Fin J → ℝ ↦
          (u (paramZeroPad J y) k).re) (truncParamCube J) :=
        Complex.continuous_re.comp_continuousOn
          (proj_k.continuous.comp_continuousOn hcu)
      have h2 : Continuous (fun y : Fin J → ℝ ↦
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)) := by
        refine continuousOn_univ.mp <| continuousOn_finsetSum Λ fun ν _ ↦
          (continuous_const.mul ?_).continuousOn
        exact continuousOn_univ.mp <| continuousOn_finsetProd Finset.univ fun j _ ↦
          ((Polynomial.Chebyshev.T ℝ (ν j)).continuous.comp (continuous_apply j)).continuousOn
      exact h1.sub h2.continuousOn
    have hlp : ContinuousOn (fun y : Fin J → ℝ ↦
        WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j)))
        (truncParamCube J) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hpi : Continuous (fun y : truncParamCube J ↦ fun k : Fin m ↦
          (u (paramZeroPad J y.1) k).re -
            ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y.1 j)) :=
        continuous_pi fun k ↦ continuousOn_iff_continuous_domRestrict.mp (hcomp_k k)
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin m ↦ ℝ)).comp hpi
    exact (hlp.norm).pow 2
  have h_meas_f : AEStronglyMeasurable (fun y : Fin J → ℝ ↦
      ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ^ 2)
      (truncParamMeasure J) := by
    have h_restr := h_cont_f.aestronglyMeasurable (μ := truncParamMeasure J)
      (measurableSet_truncParamCube J)
    have h_eq_m : (truncParamMeasure J).restrict (truncParamCube J) = truncParamMeasure J :=
      Measure.restrict_eq_self_of_ae_mem (ae_mem_truncParamCube J)
    rwa [h_eq_m] at h_restr
  have h_int_f : Integrable (fun y : Fin J → ℝ ↦
      ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
          ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ^ 2)
      (truncParamMeasure J) :=
    h_int_const.mono' h_meas_f (by
      filter_upwards [h_bound_sq] with y hy
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hy)
  calc ∫ y : Fin J → ℝ,
        ‖WithLp.toLp 2 (fun k : Fin m ↦ (u (paramZeroPad J y) k).re -
            ∑ ν ∈ Λ, c ν k * ∏ j : Fin J, (Polynomial.Chebyshev.T ℝ (ν j)).eval (y j))‖ ^ 2
          ∂(truncParamMeasure J)
      ≤ ∫ _ : Fin J → ℝ, C ^ 2 * (n : ℝ) ^ (-(2 * (1 / p - 1 / 2))) ∂(truncParamMeasure J) :=
        integral_mono_ae h_int_f h_int_const h_bound_sq
    _ = C ^ 2 * (n : ℝ) ^ (-(2 * (1 / p - 1 / 2))) := by simp

/-- **Hypothesis-sharpness counterexample for Kolmogorov width decay**:
a tail-limit map $\mathbb{C}^{\mathbb{N}} \to \ell^2(\mathbb{N}; \mathbb{C})$ that is uniformly
bounded by $1$ and coordinatewise entire holomorphic everywhere on $\mathbb{C}^{\mathbb{N}}$, yet
lacks product continuity and satisfies $d_L(u([-1, 1]^{\mathbb{N}}))_{\ell^2} \ge (L + 1)^{-1/2}$
for every $L \in \mathbb{N}$, violating $(L + 1)^{-1}$ decay. -/
theorem exists_coordHolomorphic_bounded_not_kolmogorovWidth_decay :
    ∃ u : (ℕ → ℂ) → lp (fun _ : ℕ ↦ ℂ) 2,
      (∀ z : ℕ → ℂ, ‖u z‖ ≤ 1) ∧
      (∀ z : ℕ → ℂ, ∀ j : ℕ, Differentiable ℂ (fun ζ : ℂ ↦ u (Function.update z j ζ))) ∧
      (∀ L : ℕ, ((L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
        Metric.kolmogorovWidth ℂ (u '' {z : ℕ → ℂ | ∃ y ∈ paramCube, z = fun j ↦ (y j : ℂ)}) L) ∧
      ¬ ∃ C > (0 : ℝ), ∀ L : ℕ,
        Metric.kolmogorovWidth ℂ (u '' {z : ℕ → ℂ | ∃ y ∈ paramCube, z = fun j ↦ (y j : ℂ)}) L ≤
          C * ((L : ℝ) + 1) ^ (-1 : ℝ) := by
  classical
  let α : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 1)
  have hα_inj : Function.Injective α := fun m₁ m₂ h ↦ by
    have h1 : ((m₁ : ℝ) + 1)⁻¹ = ((m₂ : ℝ) + 1)⁻¹ := by
      dsimp [α] at h; simp only [one_div] at h; linarith
    have h2 : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := inv_injective h1
    have h3 : (m₁ : ℝ) = (m₂ : ℝ) := add_right_cancel h2
    exact Nat.cast_injective h3
  have hα_mem : ∀ m : ℕ, α m ∈ Set.Icc (-1 : ℝ) 1 := fun m ↦ by
    dsimp [α]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hm.le
    exact ⟨by linarith, by linarith [show 0 < 1 / ((m : ℝ) + 1) by positivity]⟩
  let P : (ℕ → ℂ) → Prop := fun z ↦ ∃ m : ℕ, Filter.Tendsto z atTop (𝓝 (α m : ℂ))
  let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun m ↦ lp.single 2 m (1 : ℂ)
  let u : (ℕ → ℂ) → lp (fun _ : ℕ ↦ ℂ) 2 := fun z ↦
    if h : P z then e (Classical.choose h) else 0
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    dsimp [e]
    rw [lp.inner_single_left, lp.single_apply]
    split_ifs with h
    · subst h; simp
    · simp [Ne.symm h]
  have he_norm : ∀ m : ℕ, ‖e m‖ = 1 := fun m ↦ by
    dsimp [e]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) m (1 : ℂ), norm_one]
  have h_tail_inv : ∀ (z : ℕ → ℂ) (j : ℕ) (ζ : ℂ) (m : ℕ),
      Filter.Tendsto (Function.update z j ζ) atTop (𝓝 (α m : ℂ)) ↔
        Filter.Tendsto z atTop (𝓝 (α m : ℂ)) := fun z j ζ m ↦ by
    refine tendsto_congr' ?_
    filter_upwards [eventually_gt_atTop j] with k hk
    exact Function.update_of_ne hk.ne' ζ z
  have hu_const_coord : ∀ (z : ℕ → ℂ) (j : ℕ) (ζ : ℂ), u (Function.update z j ζ) = u z := by
    intro z j ζ
    have hP_iff : P (Function.update z j ζ) ↔ P z :=
      exists_congr fun m ↦ h_tail_inv z j ζ m
    dsimp [u]
    by_cases h1 : P (Function.update z j ζ)
    · have h2 : P z := hP_iff.mp h1
      rw [dite_eq_left h1, dite_eq_left h2]
      congr 1
      have hm1 := (h_tail_inv z j ζ (Classical.choose h1)).mp (Classical.choose_spec h1)
      have hm2 := Classical.choose_spec h2
      exact hα_inj (Complex.ofReal_injective (tendsto_nhds_unique hm1 hm2))
    · have h2 : ¬ P z := fun hz ↦ h1 (hP_iff.mpr hz)
      rw [dite_eq_right h1, dite_eq_right h2]
  let S : Set (lp (fun _ : ℕ ↦ ℂ) 2) :=
    u '' {z : ℕ → ℂ | ∃ y ∈ paramCube, z = fun j ↦ (y j : ℂ)}
  have he_mem_S : ∀ m : ℕ, e m ∈ S := fun m ↦ by
    let y : ℕ → ℝ := fun _ ↦ α m
    have hy : y ∈ paramCube := mem_paramCube.mpr fun _ ↦ hα_mem m
    refine ⟨fun j ↦ (y j : ℂ), ⟨y, hy, rfl⟩, ?_⟩
    have hPm : P (fun j ↦ (y j : ℂ)) := ⟨m, tendsto_const_nhds⟩
    dsimp [u]; rw [dite_eq_left hPm]
    have hchosen : Classical.choose hPm = m := by
      have heq := tendsto_nhds_unique (Classical.choose_spec hPm) (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℕ ↦ (α m : ℂ)) atTop (𝓝 (α m : ℂ)))
      exact hα_inj (Complex.ofReal_injective heq)
    rw [hchosen]
  have hu_bnd : ∀ z : ℕ → ℂ, ‖u z‖ ≤ 1 := fun z ↦ by
    dsimp [u]; split_ifs with h
    · rw [he_norm]
    · simp
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset fun x hx ↦ by
      rcases hx with ⟨z, -, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu_bnd z
  have hwidth_ge : ∀ L : ℕ, ((L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ Metric.kolmogorovWidth ℂ S L := by
    intro L
    rw [Metric.le_kolmogorovWidth_iff hS_bdd]
    intro V hV
    have hfin_mod : Module.Finite ℂ V :=
      Module.rank_lt_aleph0_iff.mp (hV.trans_lt (Cardinal.natCast_lt_aleph0))
    have hfin_V : Module.finrank ℂ V ≤ L := by
      have h1 : (Module.finrank ℂ V : Cardinal) = Module.rank ℂ V := Module.finrank_eq_rank ℂ V
      exact_mod_cast (h1 ▸ hV)
    obtain ⟨w, b, hw_coe⟩ := exists_orthonormalBasis ℂ V
    have hcard_w : w.card ≤ L := by
      have hcard_b : w.card = Module.finrank ℂ V := by
        simpa [Fintype.card_coe] using (Module.finrank_eq_card_basis b.toBasis).symm
      omega
    have hV_proj : ∀ m : ℕ, Metric.infDist (e m) (V : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ^ 2 =
        1 - ∑ i : w, ‖@inner ℂ (lp (fun _ : ℕ ↦ ℂ) 2) _ (i.1 : lp (fun _ : ℕ ↦ ℂ) 2) (e m)‖ ^ 2 :=
      fun m ↦ by
      rw [Metric.infDist_eq_norm_sub_starProjection V (e m)]
      have hpyth := V.norm_sq_eq_add_norm_sq_starProjection (e m)
      have horth : ‖Vᗮ.starProjection (e m)‖ = ‖e m - V.starProjection (e m)‖ := by
        rw [V.starProjection_orthogonal_val (e m)]
      have hnorm_proj : ‖V.starProjection (e m)‖ ^ 2 =
          ∑ i : w, ‖@inner ℂ (lp (fun _ : ℕ ↦ ℂ) 2) _ (b i : lp (fun _ : ℕ ↦ ℂ) 2) (e m)‖ ^ 2 := by
        let p : V := V.orthogonalProjectionOnto (e m)
        have hp_coe : (p : lp (fun _ : ℕ ↦ ℂ) 2) = V.starProjection (e m) := rfl
        rw [← hp_coe, Submodule.norm_coe]
        have hsum_sq : ∑ i : w, ‖@inner ℂ V _ (b i) p‖ ^ 2 = ‖p‖ ^ 2 :=
          b.sum_sq_norm_inner_right p
        rw [← hsum_sq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi_eq : @inner ℂ V _ (b i) p =
            @inner ℂ (lp (fun _ : ℕ ↦ ℂ) 2) _ (b i : lp (fun _ : ℕ ↦ ℂ) 2) (e m) := by
          dsimp [p]
          exact V.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (e m)
        rw [hi_eq]
      rw [horth, he_norm m, one_pow] at hpyth
      have hcoe_b : ∀ i : w, (b i : lp (fun _ : ℕ ↦ ℂ) 2) = (i.1 : lp (fun _ : ℕ ↦ ℂ) 2) :=
        fun i ↦ congrArg Subtype.val (congrFun hw_coe i)
      simp_rw [hcoe_b] at hnorm_proj
      linarith
    have hsum_bessel : ∀ i : w,
        ∑ m ∈ Finset.range (L + 1),
          ‖@inner ℂ (lp (fun _ : ℕ ↦ ℂ) 2) _ (i.1 : lp (fun _ : ℕ ↦ ℂ) 2) (e m)‖ ^ 2 ≤ 1 :=
      fun i ↦ by
      have hi_norm : ‖(i.1 : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by
        have hbi : (i.1 : lp (fun _ : ℕ ↦ ℂ) 2) = (b i : lp (fun _ : ℕ ↦ ℂ) 2) :=
          congrArg Subtype.val (congrFun hw_coe i).symm
        rw [hbi, Submodule.norm_coe, b.orthonormal.1 i]
      have hbes := he_ortho.sum_inner_products_le (i.1 : lp (fun _ : ℕ ↦ ℂ) 2)
        (s := Finset.range (L + 1))
      rw [hi_norm, one_pow] at hbes
      refine hbes.trans_eq' (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [← Complex.norm_conj, inner_conj_symm]
    have hsum_dist : (1 : ℝ) ≤
        ∑ m ∈ Finset.range (L + 1),
          Metric.infDist (e m) (V : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ^ 2 := by
      simp_rw [hV_proj, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      rw [Finset.sum_comm (s := Finset.range (L + 1)) (t := (Finset.univ : Finset w))]
      have h_le : ∑ i : w, ∑ m ∈ Finset.range (L + 1),
            ‖@inner ℂ (lp (fun _ : ℕ ↦ ℂ) 2) _ (i.1 : lp (fun _ : ℕ ↦ ℂ) 2) (e m)‖ ^ 2 ≤
          (L : ℝ) := by
        calc ∑ i : w, ∑ m ∈ Finset.range (L + 1),
              ‖@inner ℂ (lp (fun _ : ℕ ↦ ℂ) 2) _ (i.1 : lp (fun _ : ℕ ↦ ℂ) 2) (e m)‖ ^ 2
            ≤ ∑ _i : w, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hsum_bessel i
          _ = (w.card : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
          _ ≤ (L : ℝ) := by exact_mod_cast hcard_w
      have hL_cast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      linarith
    have hbdd_dist := Metric.bddAbove_image_infDist_of_isBounded hS_bdd V
    have h_each : ∀ m ∈ Finset.range (L + 1),
        Metric.infDist (e m) (V : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ^ 2 ≤
          Metric.worstApproxError S V ^ 2 := fun m _ ↦ by
      have h1 := Metric.infDist_le_worstApproxError hbdd_dist (he_mem_S m)
      have h0 : 0 ≤ Metric.infDist (e m) (V : Set (lp (fun _ : ℕ ↦ ℂ) 2)) :=
        Metric.infDist_nonneg
      exact pow_le_pow_left₀ h0 h1 2
    have h_mul : (1 : ℝ) ≤ ((L : ℝ) + 1) * Metric.worstApproxError S V ^ 2 := by
      calc (1 : ℝ) ≤ ∑ m ∈ Finset.range (L + 1),
              Metric.infDist (e m) (V : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ^ 2 := hsum_dist
        _ ≤ ∑ _m ∈ Finset.range (L + 1), Metric.worstApproxError S V ^ 2 :=
            Finset.sum_le_sum h_each
        _ = ((L : ℝ) + 1) * Metric.worstApproxError S V ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h_sq_ge : ((L : ℝ) + 1)⁻¹ ≤ Metric.worstApproxError S V ^ 2 :=
      (inv_le_iff_one_le_mul₀' hL1_pos).mpr h_mul
    have h_sqrt := Real.sqrt_le_sqrt h_sq_ge
    rw [Real.sqrt_sq (Metric.worstApproxError_nonneg S V)] at h_sqrt
    refine h_sqrt.trans_eq' ?_
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hL1_pos.le, Real.inv_rpow hL1_pos.le]
  refine ⟨u, hu_bnd, fun z j ↦ ?_, hwidth_ge, ?_⟩
  · have hconst : (fun ζ : ℂ ↦ u (Function.update z j ζ)) = fun _ ↦ u z :=
      funext (hu_const_coord z j)
    rw [hconst]
    exact differentiable_const (u z)
  · rintro ⟨C, hC, hC_le⟩
    obtain ⟨L, hL⟩ := exists_nat_gt (C ^ 2)
    have h1 := hwidth_ge L
    have h2 := hC_le L
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h_le : ((L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ C * ((L : ℝ) + 1) ^ (-1 : ℝ) := h1.trans h2
    have h_mul := mul_le_mul_of_nonneg_right h_le hL1_pos.le
    have h_lhs : ((L : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((L : ℝ) + 1) =
        ((L : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      conv_rhs => rw [show (1 / 2 : ℝ) = -(1 / 2 : ℝ) + 1 by norm_num]
      rw [Real.rpow_add hL1_pos, Real.rpow_one]
    have h_rhs : C * ((L : ℝ) + 1) ^ (-1 : ℝ) * ((L : ℝ) + 1) = C := by
      rw [mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hL1_pos.ne', mul_one]
    rw [h_lhs, h_rhs] at h_mul
    have hsq : (L : ℝ) + 1 ≤ C ^ 2 := by
      have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hL1_pos.le _) h_mul 2
      refine h3.trans_eq' ?_
      rw [← Real.rpow_natCast (((L : ℝ) + 1) ^ (1 / 2 : ℝ)), ← Real.rpow_mul hL1_pos.le]
      norm_num
    linarith

end Analysis


